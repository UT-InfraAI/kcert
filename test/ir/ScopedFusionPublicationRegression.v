(** The actual fused loop and two actual stores reach the original cut. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import execution.ScopedRegionApplication base.BoundedEnvironment prefix.PrefixExecution.
From Kcert.Test.ir Require Import ReadonlyFusionRegression ScopedReadonlyLoopFusionRegression.
From Kcert.Analyses Require Import execution.StructuredInstructionChain publication.ScopedFusionPublication.
Import ListNotations.
Open Scope Z_scope.
Module F:=ReadonlyFusionRegression.
Module S:=ScopedReadonlyLoopFusionRegression.
Definition publication_parent:runtime_environment:=fun id=>
 if Nat.eqb id 109 then Some(ScalarBinding(Bits(Integer W32)31))
 else if Nat.eqb id 108 then Some(ScalarBinding(Bits(Integer W32)28))else S.scoped_parent id.
Definition successful_memory(result:execution_outcome byte_memory):byte_memory:=match result with Returned memory=>memory|_=>F.fusion_memory end.
Definition first_published:=successful_memory(F.fusion_publish 0(F.fusion_seed 28)F.fusion_memory).
Definition both_published:=successful_memory(F.fusion_publish 1(F.fusion_seed 31)first_published).
Definition first_publication_body:=RegionDo(StoreInstruction 1 60[2]%nat)(RegionEnd YieldExit[]).
Definition second_publication_body:=RegionDo(StoreInstruction 1 60[4]%nat)(RegionEnd YieldExit[]).
Definition first_publication:=scoped_region_application 100[60]%nat S.scoped_types[108]%nat[][]first_publication_body[].
Definition second_publication:=scoped_region_application 100[60]%nat S.scoped_types[109]%nat[][]second_publication_body[].
Definition publication_source_local value:runtime_environment:=fun id=>
 if Nat.eqb id 60 then Some(ScalarBinding(Bits(Integer W32)value))else S.scoped_root id.
Definition fused_phase:=private_void_scope 100
 (RegionDo S.scoped_loop(RegionDo first_publication(RegionDo second_publication(RegionEnd YieldExit[])))).

Example effectful_publication_scope_plan_passes:scoped_publication_checksb 100[60]%nat S.scoped_types first_publication_body=true.
Proof. vm_compute;reflexivity. Qed.
Example duplicate_publication_aliases_are_refused:
 scoped_publication_checksb 100[60;60]%nat(S.scoped_types++S.scoped_types)first_publication_body=false.
Proof. vm_compute;reflexivity. Qed.
Example publication_captured_names_must_be_source_names:
 scoped_publication_checksb 100[100]%nat S.scoped_types first_publication_body=false.
Proof. vm_compute;reflexivity. Qed.
Example publication_arity_mismatch_is_refused:
 scoped_publication_checksb 100[]S.scoped_types first_publication_body=false.
Proof. vm_compute;reflexivity. Qed.

Lemma actual_joint_has_expected_outer_environment:
 eval_instruction_in_context Index64 F.fusion_config F.fusion_context 33
 (eval_region_in_context 33 Index64 F.fusion_config F.fusion_context)S.scoped_loop S.scoped_parent F.fusion_memory=
 Returned(publication_parent,F.fusion_memory).
Proof.
 destruct S.shared_instruction_theorem_constructs_the_actual_loop as[after[Bind Execute]].
 assert(Expected:bind_runtime_values S.scoped_parent[108;109]%nat(F.fusion_seed 28++F.fusion_seed 31)=Returned publication_parent).
 { vm_compute;reflexivity. }
 rewrite Expected in Bind;injection Bind as Equal;subst;exact Execute.
Qed.

Lemma first_publication_replays_the_original_store:
 eval_instruction_in_context Index64 F.fusion_config F.fusion_context 33
 (eval_region_in_context 33 Index64 F.fusion_config F.fusion_context)first_publication publication_parent F.fusion_memory=
 Returned(publication_parent,first_published).
Proof.
 unfold first_publication.
 eapply checked_scoped_publication_actual with(fuel:=32%nat)(bound:=100%nat)
 (source_parent:=S.scoped_root)(source_local:=publication_source_local 28)(values:=F.fusion_seed 28).
 - vm_compute;reflexivity.
 - reflexivity.
 - intros id Below;unfold publication_parent,S.scoped_parent;
   destruct(Nat.eqb id 109)eqn:A;[apply Nat.eqb_eq in A;lia|];
   destruct(Nat.eqb id 108)eqn:B;[apply Nat.eqb_eq in B;lia|];
   destruct(Nat.eqb id 100)eqn:C;[apply Nat.eqb_eq in C;lia|reflexivity].
 - vm_compute;reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - vm_compute;reflexivity.
Qed.

Lemma second_publication_replays_the_original_store:
 eval_instruction_in_context Index64 F.fusion_config F.fusion_context 33
 (eval_region_in_context 33 Index64 F.fusion_config F.fusion_context)second_publication publication_parent first_published=
 Returned(publication_parent,both_published).
Proof.
 unfold second_publication.
 eapply checked_scoped_publication_actual with(fuel:=32%nat)(bound:=100%nat)
 (source_parent:=S.scoped_root)(source_local:=publication_source_local 31)(values:=F.fusion_seed 31).
 - vm_compute;reflexivity.
 - reflexivity.
 - intros id Below;unfold publication_parent,S.scoped_parent;
   destruct(Nat.eqb id 109)eqn:A;[apply Nat.eqb_eq in A;lia|];
   destruct(Nat.eqb id 108)eqn:B;[apply Nat.eqb_eq in B;lia|];
   destruct(Nat.eqb id 100)eqn:C;[apply Nat.eqb_eq in C;lia|reflexivity].
 - vm_compute;reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - vm_compute;reflexivity.
Qed.

Example full_fused_phase_has_exact_effects_and_restores_parent:
 eval_instruction_in_context Index64 F.fusion_config F.fusion_context 36
 (eval_region_in_context 36 Index64 F.fusion_config F.fusion_context)fused_phase S.scoped_parent F.fusion_memory=
 Returned(S.scoped_parent,both_published).
Proof.
 unfold fused_phase;eapply private_fused_phase_actual with(fuel:=32%nat)(local:=publication_parent)(published:=first_published).
 - reflexivity.
 - reflexivity.
 - exact actual_joint_has_expected_outer_environment.
 - exact first_publication_replays_the_original_store.
 - exact second_publication_replays_the_original_store.
Qed.

Example full_fused_phase_reaches_the_original_continuation:forall following rest,
 thread_execution Index64 F.fusion_config F.fusion_context
 (ThreadRunning ReturnExit[](RegionDo fused_phase following)S.scoped_parent rest)F.fusion_memory
 (ThreadRunning ReturnExit[]following S.scoped_parent rest)both_published.
Proof.
 intros;unfold fused_phase;eapply private_fused_phase_reaches_original_cut with(fuel:=32%nat)(local:=publication_parent)(published:=first_published).
 - reflexivity.
 - reflexivity.
 - exact actual_joint_has_expected_outer_environment.
 - exact first_publication_replays_the_original_store.
 - exact second_publication_replays_the_original_store.
Qed.

Example full_fused_phase_stores_the_source_pair:
 bind_execution(F.fusion_publish 0(F.fusion_seed 28)F.fusion_memory)(fun memory=>
 bind_execution(F.fusion_publish 1(F.fusion_seed 31)memory)(fun final=>Returned final))=Returned both_published.
Proof. vm_compute;reflexivity. Qed.
Example one_instruction_zero_fuel_has_no_completion:
 eval_instruction_prefix 0 Index64 F.fusion_config F.fusion_context[first_publication]publication_parent F.fusion_memory=Exhausted.
Proof. reflexivity. Qed.
