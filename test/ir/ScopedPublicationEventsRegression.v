(** Generated publication scopes execute the source stores with exact byte events. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace.
From Kcert.Analyses Require Import prefix.InferredPrefixTrail base.BoundedEnvironment scheduling.ThreadFragmentContext scheduling.WorkgroupMemoryContext scheduling.WorkgroupScopedThread.
From Kcert.Test.ir Require Import ReadonlyFusionRegression ScopedReadonlyLoopFusionRegression ScopedFusionPublicationRegression PendingWriteFrameRegression
 InferredPrefixCursorRegression InferredReadWriteFramesRegression.
From Kcert.Analyses Require Import scheduling.ScopedObservedPaths publication.ScopedPublicationEvents.
Import ListNotations.
Open Scope Z_scope.
Module F:=ReadonlyFusionRegression.
Module S:=ScopedReadonlyLoopFusionRegression.
Module U:=ScopedFusionPublicationRegression.
Module W:=PendingWriteFrameRegression.
Module C:=InferredPrefixCursorRegression.
Module I:=InferredReadWriteFramesRegression.
Lemma publication_source_memory_has_no_private_domain:memory_nonprivate_domains F.fusion_memory.
Proof.
 intros[|[|id]]allocation Known;cbn[F.fusion_memory]in Known;try discriminate;injection Known as <-;exact I.
Qed.
Lemma source_publication_parent_agrees_below_the_identity_bound:
 environments_agree_below 100 S.scoped_root U.publication_parent.
Proof.
 intros id Below;unfold U.publication_parent,S.scoped_parent;
 destruct(Nat.eqb id 109)eqn:A;[apply Nat.eqb_eq in A;lia|];
 destruct(Nat.eqb id 108)eqn:B;[apply Nat.eqb_eq in B;lia|];
 destruct(Nat.eqb id 100)eqn:C0;[apply Nat.eqb_eq in C0;lia|reflexivity].
Qed.
Lemma first_source_publication_has_its_exact_observed_store:
 observed_thread_path Index64 F.fusion_config F.fusion_context
 (ThreadRunning YieldExit[]U.first_publication_body(U.publication_source_local 28)FinishThread)F.fusion_memory
 ThreadFinished U.first_published[W.left_event].
Proof.
 eapply ObservedThreadStep with(observation:=Some W.left_event)(events:=[])
 (next:=ThreadRunning YieldExit[](RegionEnd YieldExit[])(U.publication_source_local 28)FinishThread)(after:=U.first_published).
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - eapply ObservedThreadStep with(observation:=None)(events:=[]);[reflexivity|reflexivity|constructor].
Qed.
Example checked_scope_keeps_the_actual_source_publication_event:forall following rest,
 observed_thread_path Index64 F.fusion_config F.fusion_context
 (ThreadRunning ReturnExit[](RegionDo U.first_publication following)U.publication_parent rest)F.fusion_memory
 (ThreadRunning ReturnExit[]following U.publication_parent rest)U.first_published[W.left_event].
Proof.
 intros following rest;unfold U.first_publication.
 eapply checked_scoped_publication_events with(bound:=100%nat)(source_parent:=S.scoped_root)
 (source_local:=U.publication_source_local 28)(values:=F.fusion_seed 28).
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - reflexivity.
 - reflexivity.
 - exact publication_source_memory_has_no_private_domain.
 - exact source_publication_parent_agrees_below_the_identity_bound.
 - vm_compute;reflexivity.
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - exact first_source_publication_has_its_exact_observed_store.
Qed.
Example source_event_keeps_its_value_address_and_bytes:
 event_value W.left_event=Bits(Integer W32)28/\event_offset W.left_event=0/\event_bytes W.left_event=[28;0;0;0].
Proof. repeat split;reflexivity. Qed.
Example wrapping_the_publication_adds_no_write_to_the_trail:
 write_trail[W.left_event]=[W.left_event].
Proof. reflexivity. Qed.
Example generated_wrapper_retains_its_own_scope:forall frame,exists local,
 observed_thread_path Index64 F.fusion_config F.fusion_context
 (fragment_control frame(ThreadRunning YieldExit[]U.first_publication_body(U.publication_source_local 28)FinishThread))F.fusion_memory
 (fragment_control frame(ThreadRunning YieldExit[](RegionEnd YieldExit[])local FinishThread))U.first_published[W.left_event].
Proof.
 intro frame;destruct(observed_void_completion_cut YieldExit Index64 F.fusion_config F.fusion_context _ _ _ _
  first_source_publication_has_its_exact_observed_store ltac:(repeat split;reflexivity)ltac:(discriminate))as[local Cut].
 exists local;eapply observed_path_fragment;[exact Cut|discriminate].
Qed.

Definition wrong_publication_parent:runtime_environment:=fun id=>if Nat.eqb id 108 then Some(ScalarBinding(Bits(Integer W32)31))else U.publication_parent id.
Example a_wrong_carried_value_fails_the_actual_operand_premise:
 lookup_bindings wrong_publication_parent[108]%nat<>Returned(F.fusion_seed 28).
Proof. vm_compute;discriminate. Qed.
Definition nested_other_parent:runtime_environment:=fun id=>if Nat.eqb id 2000 then Some(ScalarBinding(Bits(Integer W32)17))else C.cursor_origin id.
Example nested_scoped_execution_keeps_the_complete_access_trail:exists events terminal,
 observed_thread_path Index64 F.fusion_config F.fusion_context C.cursor_start I.io_owned_memory C.cursor_end C.cursor_finish_memory events/\
 observed_thread_path Index64 F.fusion_config F.fusion_context(ThreadRunning YieldExit[]C.cursor_root nested_other_parent FinishThread)
 I.io_owned_memory terminal C.cursor_finish_memory events.
Proof.
 destruct(complete_prefix_has_observed_path _ _ _ _ _ _ _ C.cursor_actual_prefix)as[events Path].
 assert(Domains:memory_nonprivate_domains I.io_owned_memory).
 { intros[|[|[|id]]]allocation Known;cbn[I.io_owned_memory I.io_memory F.fusion_memory]in Known;try discriminate;
   injection Known as <-;exact I. }
 assert(Related:workgroup_scoped_controls 1000(seq 0 1000)C.cursor_start
  (ThreadRunning YieldExit[]C.cursor_root nested_other_parent FinishThread)).
 { constructor;[apply workgroup_scoped_check_sound;vm_compute;reflexivity| |constructor].
   intros id Member;apply in_seq in Member;unfold nested_other_parent;destruct(Nat.eqb id 2000)eqn:Equal;
   [apply Nat.eqb_eq in Equal;lia|reflexivity]. }
 destruct(scoped_observed_path_transport 1000(seq 0 1000)Index64 F.fusion_config F.fusion_context _ _ _ _ _
  Path eq_refl _ Domains Related)as[terminal[Run Rest]].
 exists events,terminal;split;assumption.
Qed.
