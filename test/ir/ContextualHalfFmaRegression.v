(** Source facts admit exact FMA through guards and refuse missing local evidence. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingOps FloatingCompute StructuredIR.
From Kcert.Spec.machine Require Import PhaseAdmission Progress.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotFmaExecution rewrite.PureRewriteSyntax rewrite.PureRewriteCollective contextual.ContextualRewriteAdmission rewrite.RewriteFactFlow rewrite.RewriteFactCollective base.FloatingDefinitionFacts.
From Kcert.Domains.halfdot Require Import ContextualHalfFma.
Import ListNotations.
Open Scope nat_scope.
Definition tail:half_dot_tail:={|half_dot_carry:=0;half_dot_left:=1;half_dot_right:=2;half_dot_left_extended:=3;
 half_dot_right_extended:=4;half_dot_product:=5;half_dot_next:=6;half_dot_multiply_operands:=[3;4];half_dot_add_operands:=[0;5]|}.
Definition ending:=RegionEnd YieldExit[6].
Definition guarded:=fold_right RegionDo(RegionDo(half_fma_source tail)ending)
 (half_dot_fma_common tail++[FloatingInstruction 8(FloatConstant Binary32 0%Z)[]]).
Section Tests.
Variable laws:forall iw,half_dot_fma_operation_law iw.
Definition check:=selected_half_fma_flow_check tail ending laws.
Example executed_definitions_allow_intervening_instruction:check guarded=true.
Proof. vm_compute;reflexivity. Qed.
Example absent_product_is_refused:check(RegionDo(half_fma_source tail)ending)=false.
Proof. vm_compute;reflexivity. Qed.
Example wrong_product_operation_is_refused:check(fold_right RegionDo(RegionDo(half_fma_source tail)ending)
 [FloatingInstruction 3 FloatExtend[1];FloatingInstruction 4 FloatExtend[2];
 FloatingInstruction 5(FloatBinary Binary32 NearestEven ComputeAdd)[3;4]])=false.
Proof. vm_compute;reflexivity. Qed.
Example another_scope_cannot_supply_definitions:check(fold_right RegionDo
 (RegionDo(ForInstruction 10 11 12 13[][ ][][ ](RegionDo(half_fma_source tail)ending))(RegionEnd ReturnExit[]))
 (half_dot_fma_common tail))=false.
Proof. vm_compute;reflexivity. Qed.
Example loop_with_two_carried_values_is_supported:check
 (RegionDo(ForInstruction 10 11 12 13[0;7][14;15][16;17][]guarded)(RegionEnd ReturnExit[]))=true.
Proof. vm_compute;reflexivity. Qed.
Example each_branch_checks_its_own_facts:check
 (RegionDo(IfInstruction 10[6][]guarded guarded)(RegionEnd ReturnExit[]))=true.
Proof. vm_compute;reflexivity. Qed.
Example incomplete_other_branch_is_refused:check
 (RegionDo(IfInstruction 10[6][]guarded(RegionDo(half_fma_source tail)ending))(RegionEnd ReturnExit[]))=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_add_changes_and_product_remains:
 pure_region(selected_half_fma_map tail ending)guarded=
 fold_right RegionDo(RegionDo(half_dot_fma_last tail)ending)
 (half_dot_fma_common tail++[FloatingInstruction 8(FloatConstant Binary32 0%Z)[]]).
Proof. vm_compute;reflexivity. Qed.
Example discovered_site_handles_guarded_body:
 find_contextual_half_fma[]0 guarded=Some(tail,ending,4).
Proof. vm_compute;reflexivity. Qed.
Example malformed_fact_request_cannot_claim_half_product:
 find_contextual_half_fma[]0(RegionDo(half_fma_source tail)ending)=None.
Proof. vm_compute;reflexivity. Qed.
Example complete_phase_transport_from_local_evidence:forall initial,
 rewrite_state_flow(fun iw=>selected_half_fma_system iw tail ending(laws iw))initial->
 phase_source_certificate initial->phase_source_certificate(pure_state(selected_half_fma_map tail ending)initial).
Proof. intros initial Flow Certificate;exact(contextual_phase_certificate(selected_half_fma_map tail ending)initial
 (rewrite_reachable_head_laws(fun iw=>selected_half_fma_system iw tail ending(laws iw))initial Flow)Certificate). Qed.
End Tests.
