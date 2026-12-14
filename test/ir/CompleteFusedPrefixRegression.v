(** Full fused prefixes, generated setup scopes, and the unselected branch. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia Strings.String.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace AddressBinding OperationalMemory.
From Kcert.Analyses Require Import prefix.InferredPrefixTrail readonly.ReadonlyRegion scheduling.WorkgroupMemoryContext execution.StructuredInstructionChain execution.ScopedRegionApplication prefix.PendingPrefixInitialization scheduling.ScopedObservedPaths.
From Kcert.Test.ir Require Import ReadonlyFusionRegression ScopedReadonlyLoopFusionRegression ScopedFusionPublicationRegression
 ScopedPublicationEventsRegression PendingWriteFrameRegression.
From Kcert.Analyses Require Import readonly.ReadonlyObservedPaths scheduling.GuardedObservedPaths prefix.CompleteFusedPrefix.
Import ListNotations.
Open Scope Z_scope.
Module F:=ReadonlyFusionRegression.
Module S:=ScopedReadonlyLoopFusionRegression.
Module U:=ScopedFusionPublicationRegression.
Module P:=ScopedPublicationEventsRegression.
Module W:=PendingWriteFrameRegression.
Definition second_event:byte_access_event:={|
 event_owner:=F.fusion_owner;event_allocation:=1%nat;event_domain:=WorkgroupDomain 0;
 event_base:=0;event_offset:=4;event_width:=Store32;event_mode:=WriteAccess;
 event_value:=Bits(Integer W32)31;event_bytes:=[31;0;0;0]|}.
Lemma second_source_publication_path:
 observed_thread_path Index64 F.fusion_config F.fusion_context
 (ThreadRunning YieldExit[]U.second_publication_body(U.publication_source_local 31)FinishThread)U.first_published
 ThreadFinished U.both_published[second_event].
Proof.
 eapply ObservedThreadStep with(observation:=Some second_event)(events:=[])
 (next:=ThreadRunning YieldExit[](RegionEnd YieldExit[])(U.publication_source_local 31)FinishThread)(after:=U.both_published).
 - vm_compute;reflexivity.
 - vm_compute;reflexivity.
 - eapply ObservedThreadStep with(observation:=None)(events:=[]);[reflexivity|reflexivity|constructor].
Qed.
Lemma both_publications_have_checked_source_plans:
 source_publication_sequence 100 100 Index64 F.fusion_config F.fusion_context U.publication_parent
 [U.first_publication;U.second_publication]F.fusion_memory U.both_published[[W.left_event];[second_event]].
Proof.
 econstructor.
 - eapply SourcePublicationPlan with(source_parent:=S.scoped_root)(source_local:=U.publication_source_local 28)(values:=F.fusion_seed 28).
   + vm_compute;reflexivity.
   + vm_compute;reflexivity.
   + reflexivity.
   + exact P.publication_source_memory_has_no_private_domain.
   + exact P.source_publication_parent_agrees_below_the_identity_bound.
   + vm_compute;reflexivity.
   + reflexivity.
   + reflexivity.
   + reflexivity.
   + exact P.first_source_publication_has_its_exact_observed_store.
 - econstructor;[|constructor].
   eapply SourcePublicationPlan with(source_parent:=S.scoped_root)(source_local:=U.publication_source_local 31)(values:=F.fusion_seed 31).
   + vm_compute;reflexivity.
   + vm_compute;reflexivity.
   + reflexivity.
   + eapply headers_preserve_nonprivate_domains;
     [eapply reference_trace_headers_equal;eapply observed_thread_path_reference;exact P.first_source_publication_has_its_exact_observed_store|
     exact P.publication_source_memory_has_no_private_domain].
   + exact P.source_publication_parent_agrees_below_the_identity_bound.
   + vm_compute;reflexivity.
   + reflexivity.
   + reflexivity.
   + reflexivity.
   + exact second_source_publication_path.
Qed.

Definition fast_body:=RegionDo S.scoped_loop(RegionDo U.first_publication(RegionDo U.second_publication(RegionEnd YieldExit[]))).
Definition unsupported_body:=RegionDo(UnsupportedInstruction "unselected alternative")(RegionEnd YieldExit[]).
Definition setup_scope:=private_void_scope 100(RegionDo(ScalarInstruction 200
 {|scalar_instruction:=Constant 9;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}[])(RegionEnd YieldExit[])).
Definition guarded_prefix:=private_void_scope 100
 (RegionDo setup_scope(RegionDo(IfInstruction 100[][]fast_body unsupported_body)(RegionEnd YieldExit[]))).

Example structured_setup_is_readonly_but_not_a_scalar_prefix:
 readonly_instructionb setup_scope=true/\PurePrefix.pure_prefix_instruction setup_scope=false.
Proof. split;reflexivity. Qed.
Example full_fused_prefix_has_exact_source_stores:exists events,
 write_trail events=[W.left_event;second_event]/\
 observed_thread_path Index64 F.fusion_config F.fusion_context(ThreadRunning YieldExit[]fast_body S.scoped_parent FinishThread)
 F.fusion_memory ThreadFinished U.both_published events.
Proof.
 eapply completed_fused_prefix_events with(fuel:=33%nat)(bound:=100%nat)(condition:=100%nat)(local:=U.publication_parent)
 (publications:=[U.first_publication;U.second_publication])(trails:=[[W.left_event];[second_event]]).
 - reflexivity.
 - vm_compute;reflexivity.
 - exact U.actual_joint_has_expected_outer_environment.
 - exact both_publications_have_checked_source_plans.
Qed.
Example full_guarded_prefix_restores_the_parent_and_keeps_source_stores:exists events,
 write_trail events=[W.left_event;second_event]/\forall following rest,
 observed_thread_path Index64 F.fusion_config F.fusion_context
 (ThreadRunning ReturnExit[](RegionDo guarded_prefix following)S.scoped_parent rest)F.fusion_memory
 (ThreadRunning ReturnExit[]following S.scoped_parent rest)U.both_published events.
Proof.
 destruct(completed_guarded_fused_prefix_events 3 33 100 100 100 Index64 F.fusion_config F.fusion_context
  [setup_scope]S.scoped_loop[U.first_publication;U.second_publication]unsupported_body S.scoped_parent S.scoped_parent
  U.publication_parent F.fusion_memory U.both_published[[W.left_event];[second_event]])as[events[Writes Path]].
 - reflexivity.
 - reflexivity.
 - vm_compute;reflexivity.
 - eapply CompletedChainStep with(local:=S.scoped_parent)(state:=F.fusion_memory);[vm_compute;reflexivity|constructor].
 - reflexivity.
 - vm_compute;reflexivity.
 - exact U.actual_joint_has_expected_outer_environment.
 - exact both_publications_have_checked_source_plans.
 - exists events;split;[exact Writes|intros;apply Path].
Qed.
Example private_setup_does_not_export_its_temporary_binding:
 S.scoped_parent 200%nat=None.
Proof. reflexivity. Qed.
Example actual_readonly_loop_has_no_publications:exists events,write_trail events=[]/\forall expected types following rest,
 observed_thread_path Index64 F.fusion_config F.fusion_context
 (ThreadRunning expected types(RegionDo S.scoped_loop following)S.scoped_parent rest)F.fusion_memory
 (ThreadRunning expected types following U.publication_parent rest)F.fusion_memory events.
Proof.
 eapply completed_readonly_instruction_events;[reflexivity|vm_compute;reflexivity|exact U.actual_joint_has_expected_outer_environment].
Qed.
Example a_publication_store_is_refused_as_a_readonly_loop:
 readonly_instructionb(StoreInstruction 1 60[2]%nat)=false.
Proof. reflexivity. Qed.
Definition false_parent:runtime_environment:=fun id=>if Nat.eqb id 201 then Some(ScalarBinding(Bits(Integer W1)0))else S.scoped_parent id.
Example false_guard_runs_the_fallback_even_with_an_unsupported_fast_branch:exists events,
 write_trail events=[]/\forall expected types following rest,
 observed_thread_path Index64 F.fusion_config F.fusion_context
 (ThreadRunning expected types(RegionDo(private_void_scope 100
  (RegionDo(IfInstruction 201[][]unsupported_body(RegionEnd YieldExit[]))(RegionEnd YieldExit[])))following)false_parent rest)
 F.fusion_memory(ThreadRunning expected types following false_parent rest)F.fusion_memory events.
Proof.
 eapply completed_guarded_fallback_events with(fuel:=0%nat)(setup:=[])(prepared:=false_parent)(events:=[]).
 - reflexivity.
 - reflexivity.
 - reflexivity.
 - constructor.
 - reflexivity.
 - reflexivity.
 - eapply ObservedThreadStep with(observation:=None)(events:=[]);[reflexivity|reflexivity|constructor].
Qed.
Example an_empty_publication_sequence_has_no_pending_stores:
 source_publication_sequence 100 100 Index64 F.fusion_config F.fusion_context S.scoped_parent[]F.fusion_memory F.fusion_memory[].
Proof. constructor. Qed.
