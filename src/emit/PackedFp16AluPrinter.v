(** * Architecture-Gated Packed [f16x2] / [bf16x2] SIMD ALU Printer (sm_80 & sm_90a)

    Emits inline PTX for packed 32-bit [f16x2] and [bf16x2] SIMD ALU operations
    ([add.rn], [sub.rn], [mul.rn], [fma.rn], [max], [min], [tanh.approx]),
    strictly gated by [PtxPackedFp16Alu.ptx_packed_fp16_arch_okb]:
    - On [sm_80]: all 7 [f16x2] ops and [bf16x2] [fma]/[max]/[min] are admitted;
      [add.rn.bf16x2], [sub.rn.bf16x2], [mul.rn.bf16x2], and [tanh.approx.bf16x2]
      are refused ([None]).
    - On [sm_90a]: all 14 [f16x2] and [bf16x2] operations are admitted.

    Soundness against two independent scalar operations is certified in
    [Kcert.Core.PackedFp16AluEmission] via
    [PackedFp16AluTheory.packed_fp16_alu_two_scalar_refines]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.target Require Import PtxPackedFp16Alu.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.

Definition parse_packed_fp16_fmt (s : string) : option packed_fp16_fmt :=
  if String.eqb s "f16x2" || String.eqb s "f16" then Some PackedF16
  else if String.eqb s "bf16x2" || String.eqb s "bf16" then Some PackedBF16
  else None.

Definition parse_packed_fp16_op (s : string) : option packed_fp16_op :=
  if String.eqb s "add" || String.eqb s "add.rn" then Some PackedAdd
  else if String.eqb s "sub" || String.eqb s "sub.rn" then Some PackedSub
  else if String.eqb s "mul" || String.eqb s "mul.rn" then Some PackedMul
  else if String.eqb s "fma" || String.eqb s "fma.rn" then Some PackedFma
  else if String.eqb s "max" then Some PackedMax
  else if String.eqb s "min" then Some PackedMin
  else if String.eqb s "tanh" || String.eqb s "tanh.approx" || String.eqb s "tanh_approx" then Some PackedTanhApprox
  else None.

Definition parse_packed_fp16_strings (strs : list string)
    : option (packed_fp16_fmt * packed_fp16_op) :=
  match strs with
  | [fs; os] =>
      match parse_packed_fp16_fmt fs, parse_packed_fp16_op os with
      | Some fmt, Some op => Some (fmt, op)
      | _, _ => None
      end
  | _ => None
  end.

Definition print_packed_fp16_alu_asm (arch : string) (fmt : packed_fp16_fmt)
    (op : packed_fp16_op) (dst a b c : string) : option string :=
  if negb (ptx_packed_fp16_arch_okb arch fmt op) then None
  else
    let mnem := ptx_packed_fp16_mnemonic fmt op in
    match op with
    | PackedTanhApprox =>
        Some (dst ++ " = llvm.inline_asm """ ++ mnem ++ " $0, $1;"", ""=r,r"" " ++
              a ++ " : (i32) -> i32")
    | PackedFma =>
        Some (dst ++ " = llvm.inline_asm """ ++ mnem ++ " $0, $1, $2, $3;"", ""=r,r,r,r"" " ++
              a ++ ", " ++ b ++ ", " ++ c ++ " : (i32, i32, i32) -> i32")
    | PackedAdd | PackedSub | PackedMul | PackedMax | PackedMin =>
        Some (dst ++ " = llvm.inline_asm """ ++ mnem ++ " $0, $1, $2;"", ""=r,r,r"" " ++
              a ++ ", " ++ b ++ " : (i32, i32) -> i32")
    end.

Definition packed_fp16_params_okb (arch entry : string) (fmt : packed_fp16_fmt)
    (op : packed_fp16_op) (n_pairs block : nat) : bool :=
  ptx_packed_fp16_arch_okb arch fmt op &&
  normalized_symbol entry &&
  Nat.ltb 0 n_pairs &&
  Nat.ltb 0 block &&
  Nat.leb block 1024.

(** Prints a complete GPU MLIR module executing a packed [f16x2]/[bf16x2] SIMD
    ALU kernel over [n_pairs] packed 32-bit half2/bf16x2 words. *)
Definition print_packed_fp16_alu_kernel (arch entry : string)
    (fmt : packed_fp16_fmt) (op : packed_fp16_op) (n_pairs block : nat)
    : option string :=
  if negb (packed_fp16_params_okb arch entry fmt op n_pairs block) then None
  else
    let n_s := normalized_natural n_pairs in
    let b_s := normalized_natural block in
    let ty := "memref<" ++ n_s ++ "xi32>" in
    let idx_prefix :=
      "      %bid = gpu.block_id x" ++ normalized_newline ++
      "      %bdim = gpu.block_dim x" ++ normalized_newline ++
      "      %tid = gpu.thread_id x" ++ normalized_newline ++
      "      %base = arith.muli %bid, %bdim : index" ++ normalized_newline ++
      "      %gid = arith.addi %base, %tid : index" ++ normalized_newline ++
      "      %cN = arith.constant " ++ n_s ++ " : index" ++ normalized_newline ++
      "      %inb = arith.cmpi ult, %gid, %cN : index" ++ normalized_newline in
    match print_packed_fp16_alu_asm arch fmt op "%vd" "%va" "%vb" "%vc" with
    | None => None
    | Some asm_line =>
        match op with
        | PackedTanhApprox =>
            Some (
              "module attributes {gpu.container_module} {" ++ normalized_newline ++
              "  gpu.module @device {" ++ normalized_newline ++
              "    gpu.func @" ++ entry ++ "(%a: " ++ ty ++ ", %d: " ++ ty ++
              ") kernel attributes {known_block_size = array<i32: " ++ b_s ++ ", 1, 1>} {" ++ normalized_newline ++
              idx_prefix ++
              "      scf.if %inb {" ++ normalized_newline ++
              "        %va = memref.load %a[%gid] : " ++ ty ++ normalized_newline ++
              "        " ++ asm_line ++ normalized_newline ++
              "        memref.store %vd, %d[%gid] : " ++ ty ++ normalized_newline ++
              "      }" ++ normalized_newline ++
              "      gpu.return" ++ normalized_newline ++
              "    }" ++ normalized_newline ++
              "  }" ++ normalized_newline ++
              "}" ++ normalized_newline)
        | PackedFma =>
            Some (
              "module attributes {gpu.container_module} {" ++ normalized_newline ++
              "  gpu.module @device {" ++ normalized_newline ++
              "    gpu.func @" ++ entry ++ "(%a: " ++ ty ++ ", %b: " ++ ty ++ ", %c: " ++ ty ++ ", %d: " ++ ty ++
              ") kernel attributes {known_block_size = array<i32: " ++ b_s ++ ", 1, 1>} {" ++ normalized_newline ++
              idx_prefix ++
              "      scf.if %inb {" ++ normalized_newline ++
              "        %va = memref.load %a[%gid] : " ++ ty ++ normalized_newline ++
              "        %vb = memref.load %b[%gid] : " ++ ty ++ normalized_newline ++
              "        %vc = memref.load %c[%gid] : " ++ ty ++ normalized_newline ++
              "        " ++ asm_line ++ normalized_newline ++
              "        memref.store %vd, %d[%gid] : " ++ ty ++ normalized_newline ++
              "      }" ++ normalized_newline ++
              "      gpu.return" ++ normalized_newline ++
              "    }" ++ normalized_newline ++
              "  }" ++ normalized_newline ++
              "}" ++ normalized_newline)
        | PackedAdd | PackedSub | PackedMul | PackedMax | PackedMin =>
            Some (
              "module attributes {gpu.container_module} {" ++ normalized_newline ++
              "  gpu.module @device {" ++ normalized_newline ++
              "    gpu.func @" ++ entry ++ "(%a: " ++ ty ++ ", %b: " ++ ty ++ ", %d: " ++ ty ++
              ") kernel attributes {known_block_size = array<i32: " ++ b_s ++ ", 1, 1>} {" ++ normalized_newline ++
              idx_prefix ++
              "      scf.if %inb {" ++ normalized_newline ++
              "        %va = memref.load %a[%gid] : " ++ ty ++ normalized_newline ++
              "        %vb = memref.load %b[%gid] : " ++ ty ++ normalized_newline ++
              "        " ++ asm_line ++ normalized_newline ++
              "        memref.store %vd, %d[%gid] : " ++ ty ++ normalized_newline ++
              "      }" ++ normalized_newline ++
              "      gpu.return" ++ normalized_newline ++
              "    }" ++ normalized_newline ++
              "  }" ++ normalized_newline ++
              "}" ++ normalized_newline)
        end
    end.
