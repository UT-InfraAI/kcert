#!/usr/bin/env python3
"""Decode the kernels printed by PrintKernels.v and check them with mlir-opt."""
import pathlib
import re
import subprocess
import sys

KERNELS = {
    # name: (role conditionals, TMA loads with box bytes)
    "wgmma_two_ring_r2": (5, 3), "wgmma_two_ring_r3": (5, 3), "wgmma_two_ring_r4": (5, 3),
    "wgmma_epilogue_r2": (8, 3), "wgmma_epilogue_r3": (8, 3), "wgmma_epilogue_r4": (8, 3),
    "cp_async_ring_s3": (4, 0), "cp_async_ring_s4": (5, 0), "cp_async_ring_s5": (6, 0),
    # op examples (#1702), not certified instances
    "vote_example": (1, 0), "im2col_example": (2, 2),
    # printer extension example (#1697), not a certified instance
    "async_ext_example": (0, 0),
    "async_ext_acc_example": (0, 0), "async_ext_acc_flat_example": (0, 0),
    "async_ext_cp_lines_example": (0, 0),
    "async_ext_g8_example": (0, 0),
}

# Lines the extension example must contain: the counter nest with the printed
# increment and yields, the aligned dynamic shared memory base and a rendered
# primitive in generic form.
EXT_LINES = [
    "%k_out = scf.for %t = %c0 to %T step %c1 iter_args(%k = %c0) -> (index) {",
    "%kin_out = scf.for %i = %c0 to %K step %c1 iter_args(%kin = %k) -> (index) {",
    "%kin_next = arith.addi %kin, %c1 : index",
    "scf.yield %kin_next : index",
    "scf.yield %kin_out : index",
    "%kc_dsm_al = arith.andi %kc_dsm_up, %kc_al_mask : i64",
    '%v21 = "arith.addi"(%v20, %v1) <{overflowFlags = #arith.overflow<none>}> : (i32, i32) -> (i32)',
]

# Lines the accumulator examples must contain: the carried sum in iter_args,
# the result list and the yield, with matching types.
ACC_LINES = {
    "async_ext_acc_example": [
        "%kin_out, %v33 = scf.for %i = %c0 to %K step %c1 iter_args(%kin = %k, %v31 = %v30) -> (index, i32) {",
        "scf.yield %kin_next, %v32 : index, i32",
        "scf.yield %kin_out : index",
    ],
    "async_ext_acc_flat_example": [
        "%v33 = scf.for %i = %c0 to %K step %c1 iter_args(%v31 = %v30) -> (i32) {",
        "scf.yield %v32 : i32",
    ],
    # per-buffer regions (review 026 Q2) and the two clamped lines of a multi-copy cp.async (review 029)
    "async_ext_cp_lines_example": [
        "%kc_rb1 = arith.constant 1024 : i64",
        "%kc_sb1 = arith.constant 64 : i64",
        "%cpn_0_m = arith.minui %v40, %cpn_0_cap : i64",
        "%cpn_1_cb = arith.constant 32 : i64",
        "nvvm.cp.async.shared.global %cpn_0_p, %gsrc, 16, cache = cg : !llvm.ptr<3>, !llvm.ptr<1>",
        "nvvm.cp.async.shared.global %cpn_1_p, %gsrc, 16, cache = cg : !llvm.ptr<3>, !llvm.ptr<1>",
    ],
    # the Group 8 ops, the review 031 Q1 primitives in generic form and the two new branches
    "async_ext_g8_example": [
        '%v64 = "math.absf"(%v60) : (f32) -> (f32)',
        '%v66 = "arith.minui"(%v2, %v3) : (index, index) -> (index)',
        '%v67 = "arith.maxui"(%v66, %v3) : (index, index) -> (index)',
        '%v65 = "arith.maximumf"(%v64, %v61) : (f32, f32) -> (f32)',
        "%v71 = scf.if %v70 -> (f32) {",
        "scf.yield %v65 : f32",
        "scf.yield %v54 : f32",
        "scf.if %v73 {",
        "%v72_b = llvm.inttoptr %v72_i : i64 to !llvm.ptr<1>",
        "vector.store %vs, %v5[%v66] {alignment = 8} : memref<?xf32>, vector<2xf32>",
        "%v58 = llvm.load %lbw_0_p : !llvm.ptr<3> -> i32",
    ],
}

def decode(out_file: pathlib.Path) -> str:
    text = out_file.read_text()
    # print_async_composite returns [Some text]; [None] means the gate refused.
    if '"' not in text or "Some" not in text[:text.index('"')]:
        raise SystemExit(f"FAIL {out_file.stem}: print_async_composite refused (None)")
    start, end = text.index('"'), text.rindex('"')
    return text[start + 1:end].replace('""', '"')

def main(tmp: pathlib.Path) -> int:
    for name, (role_ifs, tma_loads) in KERNELS.items():
        mlir = tmp / f"{name}.mlir"
        mlir.write_text(decode(tmp / f"{name}.out"))
        src = mlir.read_text()
        got_roles = src.count("kcert.active_roles = ")
        got_tma = len(re.findall(r"cp\.async\.bulk\.tensor\.shared\.cluster\.global .*kcert\.box_bytes = \d+ : i64", src))
        assert got_roles == role_ifs, (name, "role conditionals", got_roles)
        assert got_tma == tma_loads, (name, "TMA loads", got_tma)
        # The epilogue adds one fence.proxy.async: its staging writes must reach the bulk stores.
        fences = src.count("nvvm.fence.proxy {kind = #nvvm.proxy_kind<async.shared>")
        want = 2 if name.startswith("wgmma_epilogue") else 1 if name.startswith("wgmma") else 0
        assert fences == want, (name, "async proxy fences", fences)
        if name == "async_ext_example":
            lines = [l.strip() for l in src.splitlines()]
            for want_line in EXT_LINES:
                assert want_line in lines, (name, "missing line", want_line)
        if name in ACC_LINES:
            lines = [l.strip() for l in src.splitlines()]
            for want_line in ACC_LINES[name]:
                assert want_line in lines, (name, "missing line", want_line)
        first, second = tmp / f"{name}.1.mlir", tmp / f"{name}.2.mlir"
        for inp, outp in ((mlir, first), (first, second)):
            r = subprocess.run(["mlir-opt", "--verify-each", "--mlir-print-op-generic",
                                str(inp), "-o", str(outp)], capture_output=True, text=True)
            if r.returncode != 0:
                print(f"FAIL {name}: mlir-opt rejected {inp.name}\n{r.stderr}")
                return 1
        if first.read_bytes() != second.read_bytes():
            print(f"FAIL {name}: generic form does not round-trip")
            return 1
        print(f"OK {name}: {len(src.splitlines())} lines, {got_roles} role conditionals, "
              f"{got_tma} TMA loads with box bytes; mlir-opt verify + round trip")
    print(f"{len(KERNELS)} printed async kernels accepted by mlir-opt")
    return 0

if __name__ == "__main__":
    sys.exit(main(pathlib.Path(sys.argv[1])))
