(** The scoped control relation works in both directions. This is needed when
    an arbitrary candidate step must be replayed by the admitted source. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixReadSetTransport coalesce.CoalescedControlTransport scheduling.WorkgroupMemoryContext scheduling.WorkgroupScopedThread.
Import ListNotations.

Theorem workgroup_scoped_regions_symmetric : forall bound observations first second,
 workgroup_scoped_regions bound observations first second ->
 workgroup_scoped_regions bound observations second first.
Proof. intros bound observations first second[<- Facts];split;[reflexivity|exact Facts]. Qed.

Theorem workgroup_scoped_parent_symmetric : forall bound observations first second,
 coalesced_resume_related observations(workgroup_scoped_regions bound observations)first second ->
 coalesced_resume_related observations(workgroup_scoped_regions bound observations)second first.
Proof.
 intros bound observations first second[Exit Types Results Observed Regions Agree].
 constructor;try symmetry;try assumption.
 - rewrite <-Results;exact Observed.
 - apply workgroup_scoped_regions_symmetric;exact Regions.
 - intros id Member;symmetry;apply Agree;exact Member.
Qed.

Theorem workgroup_scoped_continuation_symmetric : forall bound observations first second,
 coalesced_continuation_related observations(workgroup_scoped_regions bound observations)first second ->
 coalesced_continuation_related observations(workgroup_scoped_regions bound observations)second first.
Proof.
 intros bound observations first second Related;induction Related.
 - constructor.
 - constructor;[apply workgroup_scoped_parent_symmetric;exact H|exact IHRelated].
 - apply CoalescedLoop;try symmetry;try assumption.
   + apply workgroup_scoped_parent_symmetric;exact H.
   + apply workgroup_scoped_regions_symmetric;exact H3.
   + rewrite <-H0,<-H1;exact H7.
Qed.

Theorem workgroup_scoped_controls_symmetric : forall bound observations first second,
 workgroup_scoped_controls bound observations first second ->workgroup_scoped_controls bound observations second first.
Proof.
 intros bound observations first second Related;destruct Related.
 - constructor.
 - constructor;[apply workgroup_scoped_regions_symmetric;exact H| |].
   + intros id Member;symmetry;apply H0;exact Member.
   + apply workgroup_scoped_continuation_symmetric;exact H1.
Qed.

Theorem workgroup_scoped_step_back : forall bound observations iw cfg first_context second_context
 first second memory active final,
 check_execution_context iw first_context=Returned tt ->check_execution_context iw second_context=Returned tt ->
 context_block(execution_access_context first_context)=context_block(execution_access_context second_context) ->
 memory_nonprivate_domains memory ->workgroup_scoped_controls bound observations first second ->
 step_thread iw cfg second_context second memory=Returned(active,final) ->
 exists before,step_thread iw cfg first_context first memory=Returned(before,final) /\
 workgroup_scoped_controls bound observations before active /\memory_nonprivate_domains final.
Proof.
 intros bound observations iw cfg first_context second_context first second memory active final First Second Block Domains Related Step.
 destruct(workgroup_scoped_step bound observations iw cfg second_context first_context second first memory active final
 Second First(eq_sym Block)Domains(workgroup_scoped_controls_symmetric _ _ _ _ Related)Step)
 as[before[Before[Coupled Safe]]].
 exists before;split;[exact Before|];split;[apply workgroup_scoped_controls_symmetric;exact Coupled|exact Safe].
Qed.

Theorem workgroup_scoped_enabled_equivalent : forall bound observations iw cfg first_context second_context first second memory,
 check_execution_context iw first_context=Returned tt ->check_execution_context iw second_context=Returned tt ->
 context_block(execution_access_context first_context)=context_block(execution_access_context second_context) ->
 memory_nonprivate_domains memory ->workgroup_scoped_controls bound observations first second ->
 ((exists active final,step_thread iw cfg first_context first memory=Returned(active,final)) <->
  (exists active final,step_thread iw cfg second_context second memory=Returned(active,final))).
Proof.
 intros bound observations iw cfg first_context second_context first second memory First Second Block Domains Related.
 split;intros[active[final Step]].
 - destruct(workgroup_scoped_step _ _ _ _ _ _ _ _ _ _ _ First Second Block Domains Related Step)as[after[After Rest]].
   exists after,final;exact After.
 - destruct(workgroup_scoped_step_back _ _ _ _ _ _ _ _ _ _ _ First Second Block Domains Related Step)as[before[Before Rest]].
   exists before,final;exact Before.
Qed.
