From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding NormalizedTypes NormalizedPrimitive NormalizedStructured.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite.
From Kcert.Forms.loop_unroll_hint Require Import Rewrite.
From Kcert.Forms.loop_output_fold Require Import Rewrite.
From Kcert.Forms.loop_output_fold_tiled Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Definition hint_loop := {|primitive_name:="scf.for";
  primitive_operands:=[(1%nat,NormalizedIndex);(2%nat,NormalizedIndex);(3%nat,NormalizedIndex)];
  primitive_results:=[];primitive_attributes:=[];primitive_region_count:=1;primitive_static_site:=0%N|}.
Definition hint_env (value:nat) := match value with
  | 1%nat | 2%nat | 3%nat => Some (ScalarType Index) | _ => None end.
Definition hint_body := NormalizedRegion
  {|normalized_block_count:=1;normalized_block_arguments:=[(4%nat,NormalizedIndex)];normalized_region_attributes:=[]|}
  (NormalizedEnd {|primitive_name:="scf.yield";primitive_operands:=[];primitive_results:=[];
    primitive_attributes:=[];primitive_region_count:=0;primitive_static_site:=1%N|}).
Example hint_zero_refused : loop_unroll_count_validb 0=false.
Proof. reflexivity. Qed.

Example output_hint_void_loop_accepted :
  output_fold_void_loopb 1 3 (unroll_hint_operation 2 hint_loop) hint_body=true.
Proof. reflexivity. Qed.
Example output_hint_mapping_retained :
  match normalized_rewrite_loop_header (unroll_hint_operation 4 hint_loop) 10 11 with
  | Some mapped=>primitive_attributes mapped=[("loop_annotation",LoopUnrollCount 4)]
  | None=>False end.
Proof. reflexivity. Qed.
Example output_hint_invalid_count_refused :
  output_fold_void_loopb 1 3 (unroll_hint_operation 65 hint_loop) hint_body=false.
Proof. reflexivity. Qed.
Example output_hint_duplicate_refused :
  structured_attributes_validb "scf.for"
    [("loop_annotation",LoopUnrollCount 2);("loop_annotation",LoopUnrollCount 4)]=false.
Proof. reflexivity. Qed.
Example hint_upper_refused : loop_unroll_count_validb 65=false.
Proof. reflexivity. Qed.
Example hint_lower_accepted : loop_unroll_count_validb 2=true.
Proof. reflexivity. Qed.
Example hint_upper_accepted : loop_unroll_count_validb 64=true.
Proof. reflexivity. Qed.
Example hint_if_refused : structured_attributes_validb "scf.if" [("loop_annotation",LoopUnrollCount 16)]=false.
Proof. reflexivity. Qed.
Example hint_wrong_key_refused : structured_attributes_validb "scf.for" [("anything",LoopUnrollCount 16)]=false.
Proof. reflexivity. Qed.
Example hint_discardable_prefix_refused : structured_attributes_validb "scf.for" [("llvm.loop_annotation",LoopUnrollCount 16)]=false.
Proof. reflexivity. Qed.
Example hint_duplicate_refused : structured_attributes_validb "scf.for"
  [("loop_annotation",LoopUnrollCount 16);("loop_annotation",LoopUnrollCount 16)]=false.
Proof. reflexivity. Qed.
Example hint_loop_decode_same :
  decode_normalized_instruction Index64 hint_env (NormalizedForInstruction (unroll_hint_operation 16 hint_loop) hint_body)=
  decode_normalized_instruction Index64 hint_env (NormalizedForInstruction hint_loop hint_body).
Proof. apply unroll_hint_instruction_identical;reflexivity. Qed.
Example hint_retains_body : unroll_hint_instruction 16 [] (NormalizedForInstruction hint_loop hint_body)=
  Some (NormalizedForInstruction (unroll_hint_operation 16 hint_loop) hint_body).
Proof. reflexivity. Qed.

Example tiled_output_hint_accepted :
  tiled_output_fold_void_loopb 1 3 (unroll_hint_operation 4 hint_loop) hint_body=true.
Proof. reflexivity. Qed.
Example tiled_output_hint_invalid_count_refused :
  tiled_output_fold_void_loopb 1 3 (unroll_hint_operation 65 hint_loop) hint_body=false.
Proof. reflexivity. Qed.
Example tiled_output_hint_same_schema : forall lower step operation region,
  tiled_output_fold_void_loopb lower step operation region=output_fold_void_loopb lower step operation region.
Proof. reflexivity. Qed.
