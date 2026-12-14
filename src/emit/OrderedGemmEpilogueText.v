(** * Non-synchronizing scalar epilogue text helpers for ordered GEMM. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingCompute FloatingOps FloatingConversions FloatingMode StructuredIR.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmEpilogueTemplate.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.plans Require Import OrderedTileGemmPlan OrderedGemmEpiloguePlan.
From Kcert.Emit Require Import SoftwareEpiloguePrinter FloatingLiteral NormalizedPrinter OrderedTileText.
Import ListNotations.
Open Scope string_scope.
Local Infix "+++" := (@app string) (right associativity, at level 60).

Definition ge_predicate_text predicate := match predicate with
  | FloatAlwaysFalse=>"false" | FloatOrderedEqual=>"oeq" | FloatOrderedGreater=>"ogt"
  | FloatOrderedGreaterEqual=>"oge" | FloatOrderedLess=>"olt" | FloatOrderedLessEqual=>"ole"
  | FloatOrderedNotEqual=>"one" | FloatOrdered=>"ord" | FloatUnorderedEqual=>"ueq"
  | FloatUnorderedGreater=>"ugt" | FloatUnorderedGreaterEqual=>"uge" | FloatUnorderedLess=>"ult"
  | FloatUnorderedLessEqual=>"ule" | FloatUnorderedNotEqual=>"une" | FloatUnordered=>"uno"
  | FloatAlwaysTrue=>"true" end.
Definition ge_binary_text operation := match operation with
  | ComputeAdd=>"arith.addf " | ComputeSubtract=>"arith.subf "
  | ComputeMultiply=>"arith.mulf " | ComputeDivide=>"arith.divf " end.

Definition ge_literal_name id := "%kge_l" ++ gt_dec id.
Definition ge_output_name i j := "%kge" ++ gt_dec i ++ "_" ++ gt_dec j.
Definition ge_view_type plan view :=
  match find (fun entry=>Nat.eqb (fst entry) view) (gep_views plan) with
  | Some (_,extent)=>Some ("memref<" ++ normalized_decimal extent ++ "xf32>")
  | None=>None end.

(** The names one output gives the values its epilogue reads. *)
Definition ge_name plan i j acc index (outputs:list nat) id :=
  if Nat.eqb id (gep_dot plan) then acc
  else if Nat.eqb id (gep_column plan) then
    gt_name ("sc" ++ gt_dec i ++ "_" ++ gt_dec j) ++ "_c"
  else if Nat.eqb id (gep_row plan) then gt_name ("sr" ++ gt_dec i) ++ "_r"
  else if tc_wf_inb id outputs then index
  else if ge_literalb (gep_root plan) id then ge_literal_name id
  else ge_output_name i j ++ "_v" ++ gt_dec id.

(** One epilogue instruction; an output index prints nothing (it is the
    store's own index). *)
Definition ge_print_instruction_with (name view_name:nat->string) (view_type:nat->option string)
    (instruction:structured_instruction) : option gt_text :=
  match instruction with
  | FloatingInstruction id (FloatBinary Binary32 NearestEven operation) [a;b]=>
    Some (gt_line (name id ++ " = " ++ ge_binary_text operation ++ name a ++ ", " ++ name b ++ " : f32"))
  | FloatingInstruction id (FloatFMA Binary32 NearestEven) [a;b;c]=>
    Some (gt_line (name id ++ " = math.fma " ++ name a ++ ", " ++ name b ++ ", " ++ name c ++ " : f32"))
  | FloatingInstruction id (FloatCompare Binary32 predicate) [a;b]=>
    Some (gt_line (name id ++ " = arith.cmpf " ++ ge_predicate_text predicate ++ ", " ++ name a ++ ", " ++ name b ++ " : f32"))
  | FloatingInstruction id (FloatSelect Binary32) [k;a;b]=>
    Some (gt_line (name id ++ " = arith.select " ++ name k ++ ", " ++ name a ++ ", " ++ name b ++ " : f32"))
  | FloatingInstruction id (FloatSoftwareUnary algorithm) [a]=>
    option_map (fun text=>[text]) (tre_software_text algorithm (name id) (name a))
  | LoadInstruction id view [position]=>match view_type view with
    | Some ty=>Some (gt_line (name id ++ " = memref.load " ++ view_name view ++ "[" ++ name position ++ "] : " ++ ty))
    | None=>None end
  | ScalarInstruction _ _ _=>Some []
  | _=>None end.
Definition ge_print_instruction plan i j acc index outputs :=
  ge_print_instruction_with (ge_name plan i j acc index outputs) normalized_ssa (ge_view_type plan).

(** The output indices of the epilogue. *)
Definition ge_prepare_publication plan i j acc index : option (gt_text*string) :=
  let outputs:=ge_output_indices (gep_epilogue plan) in
  match normalized_options (map (ge_print_instruction plan i j acc index outputs) (gep_epilogue plan)),
    ge_tail_value (gep_epilogue plan) with
  | Some lines,Some value=>Some (List.concat lines,ge_name plan i j acc index outputs value)
  | _,_=>None end.
Definition ge_publish plan i j acc index : gt_text :=
  let gemm:=gep_gemm plan in
  match ge_prepare_publication plan i j acc index with
  | Some (lines,value)=>lines +++
    gt_line ("memref.store " ++ value ++ ", " ++ gt_vc gemm ++ "[" ++ index ++ "] : " ++ gt_c_type gemm)
  | None=>[] end.

(** Every epilogue instruction prints, and so does every root literal it reads. *)
Definition ge_epilogue_printableb plan :=
  let outputs:=ge_output_indices (gep_epilogue plan) in
  match normalized_options (map (ge_print_instruction plan 0 0 "%acc" "%index" outputs) (gep_epilogue plan)),
    ge_tail_value (gep_epilogue plan) with
  | Some _,Some _=>true | _,_=>false end.
Definition ge_literal_lines_for root body : option gt_text :=
  match normalized_options (map (fun id=>match ge_root_literal root id with
    | Some word=>match floating_literal_text Binary32 word with
      | Some text=>Some (gt_line (ge_literal_name id ++ " = arith.constant " ++ text ++ " : f32"))
      | None=>None end
    | None=>None end) (ge_epilogue_literals_in root body)) with
  | Some lines=>Some (List.concat lines)
  | None=>None end.
Definition ge_literal_lines plan := ge_literal_lines_for (gep_root plan) (gep_epilogue plan).

