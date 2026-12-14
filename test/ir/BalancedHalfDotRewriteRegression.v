(** The normalized generator decodes to the program used by the execution law. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR StaticTypes NormalizedTypes NormalizedPrimitive NormalizedStructured.
From Kcert.Domains.halfdot Require Import BalancedHalfDotRewrite.
From Kcert.Analyses Require Import halfdot.ParallelHalfDotRewrite.
From Kcert.Domains.halfdot Require Import PublishedReductionTree PublishedReductionFastExecution.
Import ListNotations.
Open Scope Z_scope.
Open Scope string_scope.
Definition decoded_tree lanes fresh :=match tree_normalized_fast_region 20 lanes fresh with
 |Some region=>match decode_normalized_region Index64
 (fun id=>if Nat.eqb id 20 then decode_normalized_type Index64(pd_partial_type lanes)else None)
 YieldTerminator[FloatingType Binary16]region with
 |Some decoded=>Some(decoded_body decoded)|None=>None end|None=>None end.
Definition expected_tree lanes fresh:=match compile_published_tree 20 fresh(Z.to_nat lanes)with
 |Some program=>Some(published_tree_fast_region program 51)|None=>None end.
Example four_lane_normalized_program_decodes_to_proved_runtime_program:
 decoded_tree 4 100=expected_tree 4 100.
Proof. vm_compute;reflexivity. Qed.
Example odd_lane_normalized_program_decodes_to_proved_runtime_program:
 decoded_tree 3 100=expected_tree 3 100.
Proof. vm_compute;reflexivity. Qed.
Example single_lane_normalized_program_decodes_to_proved_runtime_program:
 decoded_tree 1 100=expected_tree 1 100.
Proof. vm_compute;reflexivity. Qed.
Example empty_normalized_tree_is_refused:tree_normalized_fast_region 20 0 100=None.
Proof. vm_compute;reflexivity. Qed.
Example colliding_view_and_fresh_identity_fails_decode:decoded_tree 4 20=None.
Proof. vm_compute;reflexivity. Qed.
Example memory_writes_are_not_generated_as_tree_instructions:
 tree_normalized_instruction 4(StoreInstruction 2 20[3%nat])=None.
Proof. reflexivity. Qed.
Definition rewrite_test_yes:=pd_region[](pd_yield 1[]).
Definition rewrite_test_no:=pd_region[](pd_yield 2[]).
Definition rewrite_test_new:=pd_region[](pd_yield 3[]).
Definition rewrite_test_header:=pd_primitive 10 "scf.if"[(45%nat,NormalizedInteger 1 Signless)][][]2.
Example selected_branch_keeps_header_and_original_fallback:
 tree_replace_instruction 45 rewrite_test_new(NormalizedIfInstruction rewrite_test_header rewrite_test_yes rewrite_test_no)=
 NormalizedIfInstruction rewrite_test_header rewrite_test_new rewrite_test_no.
Proof. vm_compute;reflexivity. Qed.
Example other_condition_keeps_both_original_regions:
 tree_replace_instruction 46 rewrite_test_new(NormalizedIfInstruction rewrite_test_header rewrite_test_yes rewrite_test_no)=
 NormalizedIfInstruction rewrite_test_header rewrite_test_yes rewrite_test_no.
Proof. vm_compute;reflexivity. Qed.
