"""Check malformed PTX containers and strict ABI admission."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from runtime.backend.mlir_nvvm import (decode_assembly_string, extract_ptx, ptx_instructions, source_fma_types,
                                      externalize_dynamic_shared_memory, source_launch_binding,
                                      validate_launch, validate_ptx)

PTX = b""".version 8.0
.target sm_80
.address_size 64
.visible .entry relu(
.param .u64 .ptr .align 1 input,
.param .u64 .ptr .align 1 output
) {
ld.global.b32 %r0, [%rd0];
setp.le.f32 %p0, %r0, 0f00000000;
selp.f32 %r1, 0f00000000, %r0, %p0;
st.global.b32 [%rd1], %r1;
ret;
}
"""

# Synthetic typed kernel for the arithmetic checks (#549). BODY is replaced.
ARITHMETIC = b""".version 8.0
.target sm_80
.address_size 64
.visible .entry k(
.param .u64 .ptr .align 1 k_param_0
) {
.reg .f32 %f<5>;
$L__BB0_1:
BODY
ret;
}
"""
ABI = ["pointer"]
FMA = b"fma.rn.f32 %f3, %f1, %f2, %f0;"
F32_FMA_SOURCE = b"      %3 = math.fma %0, %1, %2 : f32\n"


def arithmetic(body: bytes) -> bytes:
    return ARITHMETIC.replace(b"BODY", body)


class MlirNvvmBackendTests(unittest.TestCase):
    def test_exact_assembly_bytes(self):
        self.assertEqual(decode_assembly_string(r"A\0AB\09\22\5C"), b'A\nB\t"\\')
        self.assertEqual(extract_ptx(r'#gpu.object<x, assembly = "A\0AB">'), b"A\nB")

    def test_malformed_or_multiple_assembly(self):
        for text in ('#gpu.object<x>', '#gpu.object<x, assembly = "bad\\z">',
                     '#gpu.object<x, assembly = "A"> #gpu.object<x, assembly = "B">'):
            with self.assertRaises(ValueError):
                extract_ptx(text)
        for text in ("\\", "\\q", "\\0"):
            with self.assertRaises(ValueError):
                decode_assembly_string(text)

    def test_strict_static_pointer_abi(self):
        validate_ptx(PTX, "relu", ["input:pointer", "output:pointer"])
        for altered in (PTX.replace(b"sm_80", b"sm_90"), PTX.replace(b"8.0", b"8.5"),
                        PTX.replace(b"setp.le.f32", b"setp.le.ftz.f32"),
                        PTX.replace(b"selp.f32", b"max.f32"),
                        PTX.replace(b".align 1 output", b".align 1 output, .param .u64 count")):
            with self.assertRaises(ValueError):
                validate_ptx(altered, "relu", ["input:pointer", "output:pointer"])

    def test_contracted_fma_is_refused(self):
        for body in (FMA, b"@%p1 " + FMA, b"mad.rn.f32 %f3, %f1, %f2, %f0;",
                     b"fma.rn.f64 %fd3, %fd1, %fd2, %fd0;",
                     b"ld.global.v2.f32 {%f1, %f2}, [%rd1]; " + FMA):
            with self.assertRaisesRegex(ValueError, "fused multiply-add"):
                validate_ptx(arithmetic(body), "k", ABI)
        # An FP32 source fma admits no other type and no modified form.
        for body in (b"fma.rn.f64 %fd3, %fd1, %fd2, %fd0;", b"fma.rn.sat.f32 %f3, %f1, %f2, %f0;",
                     b"fma.rz.f32 %f3, %f1, %f2, %f0;"):
            with self.assertRaisesRegex(ValueError, "fused multiply-add"):
                validate_ptx(arithmetic(body), "k", ABI, source=F32_FMA_SOURCE)

    def test_declared_fma_is_accepted(self):
        for source in (F32_FMA_SOURCE, b"%3 = llvm.intr.fma(%0, %1, %2) : (f32, f32, f32) -> f32\n",
                       b"%3 = math.fma %0, %1, %2 : vector<4xf32>\n",
                       b'%3 = llvm.inline_asm "fma.rn.f32 $0, $1, $2, $3;", "=f,f,f,f" %0, %1, %2 : (f32, f32, f32) -> f32\n'):
            validate_ptx(arithmetic(FMA), "k", ABI, source=source)
        validate_ptx(arithmetic(b"fma.rn.f16 %rs3, %rs1, %rs2, %rs0;"), "k", ABI,
                     source=b'%3 = llvm.call_intrinsic "llvm.nvvm.fma.rn.f16"(%0, %1, %2) : (f16, f16, f16) -> f16\n')
        # Integer multiply-add is not floating arithmetic.
        validate_ptx(arithmetic(b"mad.lo.s32 %r3, %r1, %r2, %r0;"), "k", ABI)

    def test_widened_fp16_fma_is_refused(self):
        # The widened FP16 route of study/compiler_requests/fp16-fma-native-lowering double-rounds.
        source = b'%v11 = "math.fma"(%v8, %v9, %v10) <{fastmath = #arith.fastmath<none>}> : (f16, f16, f16) -> (f16)\n'
        with self.assertRaisesRegex(ValueError, "fused multiply-add"):
            validate_ptx(arithmetic(FMA), "k", ABI, source=source)

    def test_fma_in_comments_and_names_is_ignored(self):
        body = (b"// fma.rn.f32 %f3, %f1, %f2, %f0; div.full.f32 %f1, %f2, %f3;\n"
                b"/* fma.rn.f32 %f3, %f1, %f2, %f0; */\n"
                b"ld.param.u64 %rd1, [k_param_0];\nmov.u64 %rd2, fma_rn_f32;\n"
                b"mov.b32 {fma, div}, %r1;\nadd.rn.f32 %f1, %f2, %f3;")
        validate_ptx(arithmetic(body), "k", ABI)
        # A commented source fma declares nothing.
        commented = b"// %3 = math.fma %0, %1, %2 : f32\n"
        self.assertEqual(source_fma_types(commented), frozenset())
        with self.assertRaisesRegex(ValueError, "fused multiply-add"):
            validate_ptx(arithmetic(FMA), "k", ABI, source=commented)

    def test_non_ieee_division_and_root_are_refused(self):
        for body in (b"div.full.f32 %f3, %f1, %f2;", b"div.f32 %f3, %f1, %f2;",
                     b"sqrt.f32 %f3, %f1;", b"rcp.f64 %fd3, %fd1;"):
            with self.assertRaisesRegex(ValueError, "non-IEEE"):
                validate_ptx(arithmetic(body), "k", ABI)
        for body in (b"div.approx.f32 %f3, %f1, %f2;", b"sqrt.approx.f32 %f3, %f1;",
                     b"rsqrt.approx.f32 %f3, %f1;", b"rcp.approx.f32 %f3, %f1;"):
            with self.assertRaises(ValueError):
                validate_ptx(arithmetic(body), "k", ABI)
        for body in (b"div.rn.f32 %f3, %f1, %f2;", b"sqrt.rn.f32 %f3, %f1;", b"rcp.rn.f64 %fd3, %fd1;",
                     b"div.s32 %r3, %r1, %r2;", b"div.u64 %rd3, %rd1, %rd2;"):
            validate_ptx(arithmetic(body), "k", ABI)
        # The declared hardware reciprocal stays admitted.
        validate_ptx(arithmetic(b"rcp.approx.f32 %f3, %f1;"), "k", ABI, frozenset({"rcp.approx.f32"}))

    def test_instructions_are_found_by_opcode(self):
        code = ("$L__BB0_1:\n@!%p2 bra $L__BB0_1;\n{ .reg .b32 a; add.rn.f16x2 a, a, a; }\n"
                ".reg .f32 %f<2>;\nmov.b32 {%f1, %f2}, %rd1;")
        self.assertEqual(ptx_instructions(code), ["bra", "add.rn.f16x2", "mov.b32"])

    def test_exact_launch_dimensions(self):
        valid = {"grid_dim": [3145728, 1, 1], "block_dim": [128, 1, 1]}
        validate_launch(valid)
        for dimensions in ([True, 1, 1], [256.0, 1, 1], [2048, 1, 1], [0, 1, 1]):
            with self.assertRaises(ValueError):
                validate_launch({**valid, "block_dim": dimensions})

    def test_cooperative_binding_preserves_the_visible_abi(self):
        description = {"entry_point": "rnn", "argument_abi": ["pointer"] * 8,
                       "grid_dim": [4, 1, 1], "block_dim": [32, 1, 1], "dynamic_smem_bytes": 0,
                       "target": {}, "target_profile": "a100@v0", "numerical_contract": {},
                       "numerical_evidence": {}, "cooperative": True}
        emission = (b"function_type = (" + 8 * b"memref<1xf32>, " + b"memref<1xi32>) -> ()\n"
                    b"%kgrid_counter: memref<1xi32>\natom.add.release.gpu.global.u32")
        binding = source_launch_binding(description, emission)
        self.assertIs(binding["cooperative"], True)
        self.assertEqual(binding["argument_abi"], ["pointer"] * 8)
        for invalid, text in (({k: v for k, v in description.items() if k != "cooperative"}, emission),
                              ({**description, "cooperative": 1}, emission),
                              ({**description, "target_profile": "b200@v0"}, emission),
                              (description, emission.replace(b" -> ()", b", i32) -> ()"))):
            with self.subTest(invalid=invalid, text=text), self.assertRaises(ValueError):
                source_launch_binding(invalid, text)

    def test_dynamic_launch_requires_an_emitted_arena_and_optin(self):
        description = {"entry_point": "kernel", "argument_abi": ["pointer"], "grid_dim": [1, 1, 1],
                       "block_dim": [128, 1, 1], "dynamic_smem_bytes": 0, "target": {},
                       "numerical_contract": {}, "numerical_evidence": {}}
        request = b"      // kcert.dynamic_smem_bytes = 55220\n"
        arena = b"      %arena = gpu.dynamic_shared_memory : memref<?xi8, #gpu.address_space<workgroup>>\n"
        binding = source_launch_binding(description, request + arena)
        self.assertEqual(binding["dynamic_smem_bytes"], 55220)
        self.assertIs(binding["smem_optin"], True)
        validate_launch(binding)
        for altered in ({**binding, "smem_optin": False}, {**binding, "dynamic_smem_bytes": 166913}):
            with self.assertRaisesRegex(ValueError, "opt-in"):
                validate_launch(altered)
        for emission in (request, arena, request + arena + arena):
            with self.assertRaisesRegex(ValueError, "inconsistent"):
                source_launch_binding(description, emission)

    def test_g3_attribute_dynamic_smem_cross_check(self):
        """G3 Form (b): function attribute kcert.dynamic_smem_bytes = N : i64 cross-checks description."""
        description = {"entry_point": "kernel", "argument_abi": ["pointer"], "grid_dim": [1, 1, 1],
                       "block_dim": [128, 1, 1], "dynamic_smem_bytes": 512, "target": {},
                       "numerical_contract": {}, "numerical_evidence": {}}
        arena = b"      %kdyn_raw = gpu.dynamic_shared_memory : memref<?xi8, #gpu.address_space<workgroup>>\n"
        attr = b"    }) {sym_name = \"kernel\", gpu.kernel, kcert.dynamic_smem_bytes = 512 : i64} : () -> ()\n"
        binding = source_launch_binding(description, arena + attr)
        self.assertEqual(binding["dynamic_smem_bytes"], 512)
        self.assertIs(binding["smem_optin"], True)
        validate_launch(binding)
        # Mismatch against description, missing arena, duplicate arena, or mixed comment+attribute must fail.
        for bad_desc, bad_text in (
            ({**description, "dynamic_smem_bytes": 0}, arena + attr),
            ({**description, "dynamic_smem_bytes": 1024}, arena + attr),
            (description, attr),
            (description, arena + arena + attr),
            (description, b"      // kcert.dynamic_smem_bytes = 512\n" + arena + attr),
        ):
            with self.subTest(bad_desc=bad_desc["dynamic_smem_bytes"], bad_text=bad_text):
                with self.assertRaisesRegex(ValueError, "inconsistent"):
                    source_launch_binding(bad_desc, bad_text)

    def test_h100_launch_accepts_the_227_kb_optin(self):
        """#599: h100@v0 accepts a dynamic arena up to its 227 KB per-block opt-in, and no more."""
        binding = {"grid_dim": [132, 1, 1], "block_dim": [384, 1, 1], "dynamic_smem_bytes": 196608, "smem_optin": True}
        validate_launch(binding, "h100@v0")
        validate_launch({**binding, "dynamic_smem_bytes": 232448}, "h100@v0")
        with self.assertRaisesRegex(ValueError, "opt-in"):
            validate_launch(binding, "a100@v0")
        for altered in ({**binding, "dynamic_smem_bytes": 232449}, {**binding, "smem_optin": False}):
            with self.assertRaisesRegex(ValueError, "opt-in"):
                validate_launch(altered, "h100@v0")

    def test_dynamic_arena_requires_the_pinned_aligned_lowering(self):
        declaration = ("    llvm.mlir.global internal @__dynamic_shmem__0() "
                       "{addr_space = 3 : i32, alignment = 16 : i64} : !llvm.array<0 x i8>\n")
        with TemporaryDirectory() as directory:
            path = Path(directory) / "nvvm.mlir"
            path.write_text(declaration)
            externalize_dynamic_shared_memory(path)
            self.assertEqual(path.read_text(), declaration.replace("internal", "external"))
            for malformed in (declaration + declaration, declaration.replace("16 : i64", "4 : i64")):
                path.write_text(malformed)
                with self.assertRaisesRegex(ValueError, "aligned dynamic"):
                    externalize_dynamic_shared_memory(path)


if __name__ == "__main__":
    unittest.main()
