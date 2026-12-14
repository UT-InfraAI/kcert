(** Every actual post-release step retains its typed role and event ownership. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding RuntimeStructured SequenceAdmission ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadRank Trace AccessEvents.
From Kcert.Analyses Require Import contextual.ContextualAdmission contextual.ContextualValueControlAdmission execution.StructuredControlFrame admission.PrimitivePrefixAdmissionControl.
From Kcert.Test.ir Require Import AWQPostEntry.
From Kcert.Test.ir Require Import AWQSourceScope.
From Kcert.Analyses Require Import prefix.PurePrefixControlHistory.
From Kcert.Analyses Require Import execution.PostBranchControl.
From Kcert.Test.ir Require Import AWQPostControl.
Import ListNotations.
Theorem actual_awq_post_control_progress :forall cfg limits physical release P initial control memory,
 launch_context_scope awq_parallel_shape(PhysicalContext limits physical)->check_execution_context Index64(PhysicalContext limits physical)=Returned tt ->
 environment_frame_property P ->memory_initialized_extension release memory ->
 awq_post_release_control cfg limits physical release P initial control ->control<>ThreadFinished ->
 exists active final,step_thread Index64 cfg(PhysicalContext limits physical)control memory=Returned(active,final) /\
 awq_post_release_control cfg limits physical release P initial active /\memory_initialized_extension release final.
Proof.
 intros cfg limits physical release P initial control memory Scope Context Stable Initialized Cap Unfinished.
 destruct Cap as[[Guard Frame]|Branch].
 - destruct(actual_pure_prefix_history_boundary_cases _ _ _ _ _ _(proj2 Guard))as[[env Ready]|NotReady].
   + subst control;destruct(actual_awq_postguard_boundary_step _ _ _ _ _ _ _ _ Scope Context Stable Initialized Guard Frame)as[active[Step Next]].
     exists active,memory;split;[exact Step|];split;[right;exact Next|exact Initialized].
   + destruct(checked_pure_prefix_progress _ _ _ _ _ _ _ _ _ _ _ Scope Context Initialized Guard NotReady)as[active[Step Next]].
     exists active,memory;split;[exact Step|];split;[left;split;assumption|exact Initialized].
 - destruct(owned_post_branch_progress _ _ _ _ _ _ _ _ _ _ Scope Context(awq_post_frame_stable _ _ _ Stable)Branch Initialized Unfinished)
   as(active&final&Step&Next&Extension);exists active,final;split;[exact Step|];split;[right;exact Next|exact Extension].
Qed.
Theorem actual_awq_post_control_step_preserves :forall cfg limits physical release P initial control memory active final,
 launch_context_scope awq_parallel_shape(PhysicalContext limits physical)->check_execution_context Index64(PhysicalContext limits physical)=Returned tt ->
 environment_frame_property P ->memory_initialized_extension release memory ->
 awq_post_release_control cfg limits physical release P initial control ->
 step_thread Index64 cfg(PhysicalContext limits physical)control memory=Returned(active,final)->
 awq_post_release_control cfg limits physical release P initial active /\memory_initialized_extension release final.
Proof.
 intros cfg limits physical release P initial control memory active final Scope Context Stable Initialized Cap Step.
 assert(Unfinished:control<>ThreadFinished).
 { intros Equal;subst;unfold step_thread in Step;rewrite Context in Step;discriminate. }
 destruct(actual_awq_post_control_progress _ _ _ _ _ _ _ _ Scope Context Stable Initialized Cap Unfinished)
 as(next&memory'&Actual&Next&Extension);rewrite Step in Actual;inversion Actual;subst;auto.
Qed.
Theorem actual_awq_post_control_positive :forall cfg limits physical release P initial control,
 awq_post_release_control cfg limits physical release P initial control ->control_positive control.
Proof.
 intros cfg limits physical release P initial control Cap;destruct Cap as[[Guard Frame]|Branch].
 - eapply readonly_primitive_prefix_control_positive;exact(proj1 Guard).
 - destruct Branch; eapply contextual_value_control_positive;eassumption.
Qed.
Theorem actual_awq_post_guards_have_no_memory_event :forall cfg limits physical release initial control memory,
 checked_pure_prefix_control Index64(launch_context_scope awq_parallel_shape)cfg(PhysicalContext limits physical)release
 awq_postguard_facts awq_postguard_prefix awq_post_guard_boundary initial control ->
 thread_access Index64 cfg(PhysicalContext limits physical)control memory=Returned None.
Proof.
 intros cfg limits physical release initial control memory Guard.
 destruct(actual_pure_prefix_history_boundary_cases _ _ _ _ _ _(proj2 Guard))as[[env Ready]|NotReady].
 - subst control;reflexivity.
 - eapply actual_pure_prefix_history_nonboundary_is_silent;[exact(proj2 Guard)|exact NotReady].
Qed.
Theorem actual_awq_post_event_source_role :forall cfg limits physical release P initial control memory event,
 awq_post_release_control cfg limits physical release P initial control ->
 thread_access Index64 cfg(PhysicalContext limits physical)control memory=Returned(Some event)->
 context_thread(event_owner event)=0%N /\exists expected types following env rest,
 awq_post_frame P limits physical env /\
 ((exists result view indices,control=ThreadRunning expected types(RegionDo(LoadInstruction result view indices)following)env rest /\
   (In view awq_source_input_views \/view=60%nat \/view=61%nat))\/
  (exists value indices,control=ThreadRunning expected types(RegionDo(StoreInstruction 4 value indices)following)env rest)).
Proof.
 intros cfg limits physical release P initial control memory event Cap Access.
 destruct Cap as[[Guard Frame]|Branch].
 - rewrite(actual_awq_post_guards_have_no_memory_event _ _ _ _ _ _ _ Guard)in Access;discriminate.
 - destruct(owned_post_branch_memory_event_source _ _ _ _ _ _ _ _ _ _ _ actual_awq_post_idle_root_is_memory_free Branch Access)
   as[Owner(expected&types&instruction&following&env&rest&Control&Member&Frame&Role)].
   split;[exact Owner|];exists expected,types,following,env,rest;split;[exact Frame|].
   destruct Role as[(result&view&indices&Load)|(view&value&indices&Store)];subst instruction.
   + left;exists result,view,indices;split;[exact Control|eapply actual_awq_postload_is_input_or_owned_scratch;exact Member].
   + pose proof(actual_awq_poststore_is_original_output _ _ _ Member)as View;subst view.
     right;exists value,indices;exact Control.
Qed.
