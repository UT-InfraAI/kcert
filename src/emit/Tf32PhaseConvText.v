(** * Non-synchronizing scalar epilogue text helpers for TF32 phase convolution. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingCompute FloatingOps FloatingConversions FloatingMode StructuredIR.
From Kcert.Spec.machine Require Import Tf32PhaseConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.plans Require Import Tf32ConvPlan Tf32PhaseConvPlan.
From Kcert.Emit Require Import FloatingLiteral NormalizedPrinter Tf32ConvPlan.
Import ListNotations.
Open Scope string_scope.

Definition tqe_predicate_text predicate := match predicate with
  | FloatAlwaysFalse=>"false" | FloatOrderedEqual=>"oeq" | FloatOrderedGreater=>"ogt"
  | FloatOrderedGreaterEqual=>"oge" | FloatOrderedLess=>"olt" | FloatOrderedLessEqual=>"ole"
  | FloatOrderedNotEqual=>"one" | FloatOrdered=>"ord" | FloatUnorderedEqual=>"ueq"
  | FloatUnorderedGreater=>"ugt" | FloatUnorderedGreaterEqual=>"uge" | FloatUnorderedLess=>"ult"
  | FloatUnorderedLessEqual=>"ule" | FloatUnorderedNotEqual=>"une" | FloatUnordered=>"uno"
  | FloatAlwaysTrue=>"true" end.
Definition tqe_binary_text operation := match operation with
  | ComputeAdd=>"arith.addf " | ComputeSubtract=>"arith.subf "
  | ComputeMultiply=>"arith.mulf " | ComputeDivide=>"arith.divf " end.

Definition tqe_view_type plan view :=
  match find (fun entry=>Nat.eqb (fst entry) view) (tqep_views plan) with
  | Some (_,extent)=>Some ("memref<" ++ normalized_decimal extent ++ "xf32>")
  | None=>None end.

Definition tqe_line text := "      " ++ text ++ normalized_newline.
Definition tqe_tq_name text := "%ktq_" ++ text.
Section Store.
Variable plan:tqe_print_plan.
Variables tag value row pos gi ok:string.
Let phase:=tqep_phase plan.
Let outputs:=tqe_output_indices (tqep_epilogue plan).
Definition tqe_value_name id := tqe_tq_name (tag ++ "e" ++ tc_nat id).
Definition tqe_channel_name := tqe_tq_name (tag ++ "ech").
Definition tqe_safe_name kind := tqe_tq_name (tag ++ "s" ++ kind).
Definition tqe_safe_lines :=
  tqe_line (tqe_safe_name "z" ++ " = arith.constant 0 : index") ++
  tqe_line (tqe_safe_name "pos" ++ " = arith.select " ++ ok ++ ", " ++ pos ++ ", " ++ tqe_safe_name "z" ++ " : index") ++
  tqe_line (tqe_safe_name "row" ++ " = arith.select " ++ ok ++ ", " ++ row ++ ", " ++ tqe_safe_name "z" ++ " : index") ++
  tqe_line (tqe_safe_name "gi" ++ " = arith.select " ++ ok ++ ", " ++ gi ++ ", " ++ tqe_safe_name "z" ++ " : index").
Definition tqe_name id :=
  if Nat.eqb id (tqep_dot plan) then value
  else if Nat.eqb id (tqep_column plan) then tqe_safe_name "pos"
  else if Nat.eqb id (tqep_row plan) then tqe_safe_name "row"
  else if Nat.eqb id (tqep_channel plan) then tqe_channel_name
  else if tc_wf_inb id outputs then tqe_safe_name "gi"
  else tqe_value_name id.
Definition tqe_print_instruction (instruction:structured_instruction) : option string :=
  let name:=tqe_name in
  match instruction with
  | FloatingInstruction id (FloatBinary Binary32 NearestEven operation) [a;b]=>
    Some (tqe_line (name id ++ " = " ++ tqe_binary_text operation ++ name a ++ ", " ++ name b ++ " : f32"))
  | FloatingInstruction id (FloatFMA Binary32 NearestEven) [a;b;c]=>
    Some (tqe_line (name id ++ " = math.fma " ++ name a ++ ", " ++ name b ++ ", " ++ name c ++ " : f32"))
  | FloatingInstruction id (FloatCompare Binary32 predicate) [a;b]=>
    Some (tqe_line (name id ++ " = arith.cmpf " ++ tqe_predicate_text predicate ++ ", " ++ name a ++ ", " ++ name b ++ " : f32"))
  | FloatingInstruction id (FloatSelect Binary32) [k;a;b]=>
    Some (tqe_line (name id ++ " = arith.select " ++ name k ++ ", " ++ name a ++ ", " ++ name b ++ " : f32"))
  | LoadInstruction id view [position]=>match tqe_view_type plan view with
    | Some ty=>Some (tqe_line (name id ++ " = memref.load " ++ normalized_ssa view ++ "[" ++ name position ++ "] : " ++ ty))
    | None=>None end
  | ScalarInstruction _ _ _=>Some ""
  | _=>None end.
Definition tqe_literals := nodup Nat.eq_dec (filter (ep_literalb (tqep_root plan))
  (flat_map (fun instruction=>match instruction with FloatingInstruction _ _ operands=>operands | _=>[] end)
    (tqep_epilogue plan))).
Definition tqe_literal_lines : option string :=
  match normalized_options (map (fun id=>match ep_root_literal (tqep_root plan) id with
    | Some word=>match floating_literal_text Binary32 word with
      | Some text=>Some (tqe_line (tqe_value_name id ++ " = arith.constant " ++ text ++ " : f32"))
      | None=>None end
    | None=>None end) tqe_literals) with
  | Some lines=>Some (String.concat "" lines)
  | None=>None end.
Definition tqe_prepare_text : option string :=
  match tqe_literal_lines,normalized_options (map tqe_print_instruction (tqep_epilogue plan)) with
  | Some literals,Some lines=>
    Some (tqe_line (tqe_channel_name ++ "_oc = arith.constant " ++ tc_nat (tq_out_channels (tqp_shape phase)) ++ " : index") ++
      tqe_line (tqe_channel_name ++ " = arith.remui " ++ row ++ ", " ++ tqe_channel_name ++ "_oc : index") ++
      tqe_safe_lines ++ literals ++ String.concat "" lines)
  | _,_=>None end.
End Store.

Definition tqe_printableb plan :=
  match tqe_prepare_text plan "x" "%v" "%r" "%p" "%g" "%k",ep_tail_value (tqep_epilogue plan) with
  | Some _,Some _=>true | _,_=>false end.

