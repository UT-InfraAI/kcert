(** Checked decoded source shape for a K=16 BF16 contraction tile. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeTypes StructuredIR
  FloatingBits FloatingCompute FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import ByteEncoding Memref.
From Kcert.Spec.target Require Import Baseline Capabilities.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.integer Require Import SubgroupNativeOrigin.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Inductive bfloat_dot_schedule := BFloatMma | BFloatLinear | BFloatTree.

Definition bfloat_dot_pass_name schedule :=
  match schedule with
  | BFloatMma => "contraction.bf16_mma_gemm"
  | BFloatLinear => "parallel-bf16-dot"
  | BFloatTree => "parallel-bf16-dot-tree"
  end.

Definition bfloat_dot_target target : option Z :=
  if target_capableb capability_bf16_wgmma target then Some 64
  else if target_capableb capability_bf16_mma_m16n8k16 target then Some 16
  else None.

Definition bfloat_dot_view format width extent ty :=
  match ty with
  | FloatingMemrefType actual _ =>
      floating_format_eqb format actual &&
      match iteration_view_shape ty with
      | Some (actual_width, actual_extent) =>
          storage_eqb width actual_width && Z.eqb extent actual_extent
      | None => false end
  | _ => false
  end.

Definition bfloat_dot_bodyb syntax a b a_base b_base :=
  match wf_arguments syntax, wf_yields syntax, wf_body syntax with
  | [carry], [yielded], [ScalarInstruction ai _ _; ScalarInstruction bi _ _;
      LoadInstruction av _ _; LoadInstruction bv _ _;
      FloatingInstruction x _ _; FloatingInstruction y _ _;
      FloatingInstruction product _ _; FloatingInstruction next _ _] =>
      let index := wf_induction syntax in
      let widen := FloatConvert BFloat16 Binary32 NearestEven false in
      Nat.eqb yielded next &&
      tc_instructions_equalb (map tc_erase (wf_body syntax))
        [ScalarInstruction ai (tc_index_op Add) [a_base; index];
         ScalarInstruction bi (tc_index_op Add) [b_base; index];
         LoadInstruction av a [ai]; LoadInstruction bv b [bi];
         FloatingInstruction x widen [av]; FloatingInstruction y widen [bv];
         FloatingInstruction product (FloatBinary Binary32 NearestEven ComputeMultiply) [x; y];
         FloatingInstruction next (FloatBinary Binary32 NearestEven ComputeAdd) [carry; product]]
  | _, _, _ => false
  end.

Definition bfloat_dot_formb rows columns origin :=
  match subgroup_origin_index origin, subgroup_origin_parameters origin,
        wf_describe (subgroup_origin_body origin) with
  | Index64, [(a, a_type); (b, b_type); (out, out_type); (bound, ScalarType Index)], Some syntax =>
    match wf_row_prefix syntax, wf_column_prefix syntax, wf_tail syntax,
          wf_initial syntax, wf_results syntax, wf_types syntax with
    | [ScalarInstruction a_base _ _; ScalarInstruction out_base _ _],
      [ScalarInstruction b_base _ _], [ScalarInstruction oi _ _],
      [seed], [result], [FloatingType Binary32] =>
      let root := wf_root syntax in
      let k := wf_count syntax in
      let n := wf_columns syntax in
      bfloat_dot_view BFloat16 Store16 (rows * 16) a_type &&
      bfloat_dot_view BFloat16 Store16 (columns * 16) b_type &&
      bfloat_dot_view Binary32 Store32 (rows * columns) out_type &&
      Nat.eqb (wf_rows syntax) bound &&
      Nat.eqb (wf_view syntax) out && Nat.eqb (wf_value syntax) result &&
      Nat.eqb (wf_index syntax) oi &&
      tc_root_constantsb root &&
      tc_constant_is root (wf_zero syntax) Index 0 &&
      tc_constant_is root (wf_one syntax) Index 1 &&
      tc_constant_is root k Index 16 && tc_constant_is root n Index columns &&
      tc_root_float_zero root seed &&
      tc_instructions_equalb (map tc_erase (wf_row_prefix syntax))
        [ScalarInstruction a_base (tc_index_op Mul) [wf_row syntax; k];
         ScalarInstruction out_base (tc_index_op Mul) [wf_row syntax; n]] &&
      tc_instructions_equalb (map tc_erase (wf_column_prefix syntax))
        [ScalarInstruction b_base (tc_index_op Mul) [wf_column syntax; k]] &&
      tc_instructions_equalb (map tc_erase (wf_tail syntax))
        [ScalarInstruction oi (tc_index_op Add) [out_base; wf_column syntax]] &&
      bfloat_dot_bodyb syntax a b a_base b_base
    | _, _, _, _, _, _ => false end
  | _, _, _ => false end.

Definition bfloat_dot_columns schedule rows origin : option Z :=
  if bfloat_dot_formb rows 8 origin then Some 8
  else match schedule with
  | BFloatMma => None
  | _ => if bfloat_dot_formb rows 1 origin then Some 1 else None
  end.

Definition bfloat_dot_threads rows :=
  if Z.eqb rows 64 then 128 else 32.

