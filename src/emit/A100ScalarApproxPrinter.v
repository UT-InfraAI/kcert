(** * A100 (sm_80) Scalar Approximate PTX/MLIR Printer
    Emits verified inline PTX scalar approximations gated strictly to [sm_80]
    (matching the A100 hardware approximation contracts in [a100_v0]):
    - [rsqrt.approx.f32] ([Kcert.Spec.profiles.a100_v0.Rsqrt])
    - [tanh.approx.f32]  ([Kcert.Spec.profiles.a100_v0.Tanh])
    - [div.approx.f32]   (non-FTZ 2-ULP positive-denominator quotient)
    - [sin.approx.f32]   ([Kcert.Spec.profiles.a100_v0.Trig])
    - [cos.approx.f32]   ([Kcert.Spec.profiles.a100_v0.Trig])

    All emitted MLIR modules lower through [mlir-opt] -> [ptxas -O3 --fmad=false]
    with zero [(C7515)] warnings. *)
From Stdlib Require Import Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.profiles.a100_v0 Require Import Rsqrt Tanh Trig.
From Kcert.Emit Require Import NormalizedPrinter.
Open Scope string_scope.

Inductive a100_approx_op : Type :=
| A100ApproxRsqrt
| A100ApproxTanh
| A100ApproxDiv
| A100ApproxSin
| A100ApproxCos.

Definition a100_approx_op_mnemonic (op : a100_approx_op) : string :=
  match op with
  | A100ApproxRsqrt => a100_rsqrt_fp32_instruction
  | A100ApproxTanh  => a100_tanh_fp32_instruction
  | A100ApproxDiv   => "div.approx.f32"
  | A100ApproxSin   => a100_sin_fp32_instruction
  | A100ApproxCos   => a100_cos_fp32_instruction
  end.

Definition a100_approx_op_profile (op : a100_approx_op) : string :=
  match op with
  | A100ApproxRsqrt => a100_rsqrt_fp32_profile
  | A100ApproxTanh  => a100_tanh_fp32_profile
  | A100ApproxDiv   => "a100-div-fp32/v1"
  | A100ApproxSin   => a100_sin_fp32_profile
  | A100ApproxCos   => a100_cos_fp32_profile
  end.

Definition a100_approx_op_arity (op : a100_approx_op) : nat :=
  match op with
  | A100ApproxDiv => 2%nat
  | _ => 1%nat
  end.

Definition parse_a100_approx_op (s : string) : option a100_approx_op :=
  if String.eqb s "rsqrt" || String.eqb s "rsqrt.approx.f32" then Some A100ApproxRsqrt
  else if String.eqb s "tanh" || String.eqb s "tanh.approx.f32" then Some A100ApproxTanh
  else if String.eqb s "div" || String.eqb s "div.approx.f32" then Some A100ApproxDiv
  else if String.eqb s "sin" || String.eqb s "sin.approx.f32" then Some A100ApproxSin
  else if String.eqb s "cos" || String.eqb s "cos.approx.f32" then Some A100ApproxCos
  else None.

Definition a100_approx_arch_okb (arch : string) : bool :=
  String.eqb arch "sm_80".

Definition a100_approx_params_okb (arch entry : string) (n block : nat) : bool :=
  a100_approx_arch_okb arch &&
  normalized_symbol entry &&
  Nat.ltb 0 n &&
  Nat.ltb 0 block &&
  Nat.leb block 1024.

(** Inline PTX instruction text matching [NvvmOps.NvvmHwRsqrtApprox] /
    [NvvmOps.NvvmHwTanhApprox] syntax. *)
Definition print_a100_approx_unary_asm (op : a100_approx_op) (dst src : string)
    : option string :=
  match op with
  | A100ApproxDiv => None
  | _ =>
      Some (dst ++ " = llvm.inline_asm """ ++ a100_approx_op_mnemonic op ++
            " $0, $1;"", ""=f,f"" " ++ src ++ " : (f32) -> f32")
  end.

Definition print_a100_approx_binary_asm (dst lhs rhs : string) : string :=
  dst ++ " = llvm.inline_asm ""div.approx.f32 $0, $1, $2;"", ""=f,f,f"" " ++
  lhs ++ ", " ++ rhs ++ " : (f32, f32) -> f32".

Definition a100_approx_line (s : string) : string :=
  "      " ++ s ++ normalized_newline.

Definition print_a100_scalar_approx_kernel (arch entry : string)
    (op : a100_approx_op) (n block : nat) : option string :=
  if negb (a100_approx_params_okb arch entry n block) then None
  else
    let n_s := normalized_natural n in
    let b_s := normalized_natural block in
    let ty := "memref<" ++ n_s ++ "xf32>" in
    let idx_prefix :=
      a100_approx_line "%bid = gpu.block_id x" ++
      a100_approx_line "%bdim = gpu.block_dim x" ++
      a100_approx_line "%tid = gpu.thread_id x" ++
      a100_approx_line "%base = arith.muli %bid, %bdim : index" ++
      a100_approx_line "%gid = arith.addi %base, %tid : index" ++
      a100_approx_line ("%cN = arith.constant " ++ n_s ++ " : index") ++
      a100_approx_line "%inb = arith.cmpi ult, %gid, %cN : index" in
    match op with
    | A100ApproxDiv =>
        let body :=
          idx_prefix ++
          a100_approx_line "scf.if %inb {" ++
          "        %va = memref.load %a[%gid] : " ++ ty ++ normalized_newline ++
          "        %vb = memref.load %b[%gid] : " ++ ty ++ normalized_newline ++
          "        " ++ print_a100_approx_binary_asm "%vy" "%va" "%vb" ++ normalized_newline ++
          "        memref.store %vy, %y[%gid] : " ++ ty ++ normalized_newline ++
          a100_approx_line "}" ++
          a100_approx_line "gpu.return" in
        Some (
          "module attributes {gpu.container_module} {" ++ normalized_newline ++
          "  gpu.module @device {" ++ normalized_newline ++
          "    gpu.func @" ++ entry ++ "(%a: " ++ ty ++ ", %b: " ++ ty ++ ", %y: " ++ ty ++
          ") kernel attributes {known_block_size = array<i32: " ++ b_s ++ ", 1, 1>} {" ++ normalized_newline ++
          body ++
          "    }" ++ normalized_newline ++
          "  }" ++ normalized_newline ++
          "}" ++ normalized_newline)
    | _ =>
        match print_a100_approx_unary_asm op "%vy" "%vx" with
        | None => None
        | Some asm_line =>
            let body :=
              idx_prefix ++
              a100_approx_line "scf.if %inb {" ++
              "        %vx = memref.load %x[%gid] : " ++ ty ++ normalized_newline ++
              "        " ++ asm_line ++ normalized_newline ++
              "        memref.store %vy, %y[%gid] : " ++ ty ++ normalized_newline ++
              a100_approx_line "}" ++
              a100_approx_line "gpu.return" in
            Some (
              "module attributes {gpu.container_module} {" ++ normalized_newline ++
              "  gpu.module @device {" ++ normalized_newline ++
              "    gpu.func @" ++ entry ++ "(%x: " ++ ty ++ ", %y: " ++ ty ++
              ") kernel attributes {known_block_size = array<i32: " ++ b_s ++ ", 1, 1>} {" ++ normalized_newline ++
              body ++
              "    }" ++ normalized_newline ++
              "  }" ++ normalized_newline ++
              "}" ++ normalized_newline)
        end
    end.
