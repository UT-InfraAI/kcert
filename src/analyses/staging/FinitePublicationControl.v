(** Finite actual scoped publications. Completion comes from contextual
    admission; this controller retains the active slot and boundary actions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Trace AccessEvents.
From Kcert.Analyses Require Import execution.ScopedRegionApplication staging.ScopedVoidEntry.
From Kcert.Analyses.staging Require Import PublicationBoundary.
Import ListNotations.
Record finite_publication_slot:={
 publication_arguments:list nat;publication_types:list runtime_type;
 publication_operands:list nat;publication_body:structured_region
}.
Definition finite_publication_instruction condition slot:=
 scoped_region_application condition(publication_arguments slot)(publication_types slot)(publication_operands slot)
  [][](publication_body slot)[].
Definition finite_publication_tail condition slots:=
 fold_right RegionDo(RegionEnd ReturnExit[])(map(finite_publication_instruction condition)slots).
Definition finite_publication_outer condition root remaining:=
 scoped_void_parent ReturnExit[](finite_publication_tail condition remaining)root.
Definition finite_publication_alias_parent slot root:region_resume:=
 {|resume_exit:=YieldExit;resume_types:=[];resume_results:=publication_arguments slot;
 resume_region:=publication_body slot;resume_environment:=root|}.
Definition finite_publication_ready condition root remaining:=
 ThreadRunning ReturnExit[](finite_publication_tail condition remaining)root FinishThread.
Definition finite_publication_outer_control condition root slot remaining:=
 ThreadRunning YieldExit[]
  (RegionDo(scoped_value_alias condition(publication_arguments slot)(publication_types slot)(publication_operands slot))(publication_body slot))root
  (ResumeBranch(finite_publication_outer condition root remaining)FinishThread).
Definition finite_publication_alias_control condition root slot remaining:=
 ThreadRunning YieldExit(publication_types slot)(RegionEnd YieldExit(publication_operands slot))root
  (ResumeBranch(finite_publication_alias_parent slot root)(ResumeBranch(finite_publication_outer condition root remaining)FinishThread)).
Definition finite_publication_body_control condition root slot remaining captured:=
 ThreadRunning YieldExit[](publication_body slot)captured(ResumeBranch(finite_publication_outer condition root remaining)FinishThread).
Definition publication_slots_suffix(remaining all:list finite_publication_slot):=exists before,all=before++remaining.

Section Controller.
Context(iw:index_width)(cfg:byte_memory_config)(context:thread_execution_context)(condition:nat)(root:runtime_environment).
Variable body_invariant:finite_publication_slot->list finite_publication_slot->thread_control->Prop.
Inductive finite_publication_control(all:list finite_publication_slot):thread_control->Prop:=
 | FinitePublicationReady:forall remaining,publication_slots_suffix remaining all->
   finite_publication_control all(finite_publication_ready condition root remaining)
 | FinitePublicationOuter:forall slot remaining,publication_slots_suffix(slot::remaining)all->
   finite_publication_control all(finite_publication_outer_control condition root slot remaining)
 | FinitePublicationAlias:forall slot remaining,publication_slots_suffix(slot::remaining)all->
   finite_publication_control all(finite_publication_alias_control condition root slot remaining)
 | FinitePublicationBody:forall slot remaining control,publication_slots_suffix(slot::remaining)all->
   body_invariant slot remaining control->finite_publication_control all control
 | FinitePublicationFinished:finite_publication_control all ThreadFinished.

Theorem finite_publication_access_origin : forall all control memory event,
 finite_publication_control all control->thread_access iw cfg context control memory=Returned(Some event)->
 exists slot remaining,In slot all/\body_invariant slot remaining control.
Proof.
 intros all control memory event Control Access.
 destruct Control as[remaining Suffix|slot remaining Suffix|slot remaining Suffix|slot remaining current Suffix Body|].
 - unfold finite_publication_ready,finite_publication_tail in Access;destruct remaining;
   cbn[fold_right map finite_publication_instruction scoped_region_application thread_access]in Access;discriminate.
 - unfold finite_publication_outer_control in Access;cbn[thread_access scoped_value_alias]in Access;discriminate.
 - unfold finite_publication_alias_control in Access;discriminate.
 - exists slot,remaining;split;[|exact Body].
   destruct Suffix as[before Equal];subst all;apply in_or_app;right;cbn;auto.
 - discriminate.
Qed.

Lemma publication_slots_tail : forall slot remaining all,
 publication_slots_suffix(slot::remaining)all->publication_slots_suffix remaining all.
Proof.
 intros slot remaining all [prefix Equal]. exists (prefix++[slot]).
 rewrite Equal,<-app_assoc;reflexivity.
Qed.

Variable checked_slots:list finite_publication_slot.
Hypothesis ContextValid:check_execution_context iw context=Returned tt.
Hypothesis ConditionTrue:lookup_scalar root condition=Returned(Bits(Integer W1)1%Z).
Hypothesis BodyEntry:forall slot remaining values captured,
 publication_slots_suffix(slot::remaining)checked_slots->
 lookup_bindings root(publication_operands slot)=Returned values->
 runtime_arguments_check iw(publication_types slot)values=true->
 bind_runtime_values root(publication_arguments slot)values=Returned captured->
 body_invariant slot remaining(finite_publication_body_control condition root slot remaining captured).
Hypothesis BodyStep:forall slot remaining current memory next final,
 publication_slots_suffix(slot::remaining)checked_slots->
 body_invariant slot remaining current->
 step_thread iw cfg context current memory=Returned(next,final)->
 body_invariant slot remaining next\/
 (next=finite_publication_ready condition root remaining/\final=memory).

Theorem finite_publication_control_step : forall current memory next final,
 finite_publication_control checked_slots current->
 step_thread iw cfg context current memory=Returned(next,final)->
 finite_publication_control checked_slots next.
Proof.
 intros current memory next final Control Step.
 destruct Control as[remaining Suffix|slot remaining Suffix|slot remaining Suffix|slot remaining current Suffix Body|].
 - destruct remaining as[|slot remaining].
   + unfold finite_publication_ready,finite_publication_tail,step_thread in Step.
     rewrite ContextValid in Step;cbn[fold_right map bind_execution exit_eqb lookup_bindings
       runtime_arguments_check resume_continuation]in Step.
     injection Step as <- <-;constructor.
   + unfold finite_publication_ready,finite_publication_tail in Step.
     cbn[fold_right map finite_publication_instruction]in Step.
     unfold finite_publication_instruction,scoped_region_application,step_thread in Step;rewrite ContextValid in Step;
     cbn[bind_execution]in Step; rewrite ConditionTrue in Step;cbn[bind_execution]in Step.
     unfold begin_branch in Step;rewrite scoped_true_scalar_check in Step;cbn in Step.
     injection Step as <- <-;apply FinitePublicationOuter;exact Suffix.
 - unfold finite_publication_outer_control,step_thread,scoped_value_alias in Step.
   rewrite ContextValid in Step;cbn[bind_execution]in Step; rewrite ConditionTrue in Step;cbn[bind_execution]in Step.
   unfold begin_branch in Step;rewrite scoped_true_scalar_check in Step;cbn in Step.
   injection Step as <- <-;apply FinitePublicationAlias;exact Suffix.
 - unfold finite_publication_alias_control,step_thread in Step;rewrite ContextValid in Step.
   cbn[bind_execution exit_eqb]in Step.
   destruct(lookup_bindings root(publication_operands slot))as[values|reason| |reason|reason]eqn:Values;
     cbn[bind_execution]in Step;try discriminate.
   destruct(runtime_arguments_check iw(publication_types slot)values)eqn:Typed;[|discriminate].
   unfold resume_continuation,resume_parent,finite_publication_alias_parent in Step;
     cbn[resume_environment resume_results resume_exit resume_types resume_region]in Step.
   destruct(bind_runtime_values root(publication_arguments slot)values)as[captured|reason| |reason|reason]eqn:Captured;
     cbn[bind_execution]in Step;try discriminate.
   injection Step as <- <-;eapply FinitePublicationBody;[exact Suffix|].
   eapply BodyEntry;eassumption.
 - destruct(BodyStep slot remaining current memory next final Suffix Body Step)as[Continue|[Boundary Same]].
   + eapply FinitePublicationBody;eassumption.
   + rewrite Boundary;apply FinitePublicationReady;eapply publication_slots_tail;exact Suffix.
 - unfold step_thread in Step;rewrite ContextValid in Step;discriminate.
Qed.

Theorem finite_publication_execution_preserves : forall current memory next final,
 finite_publication_control checked_slots current->
 thread_execution iw cfg context current memory next final->
 finite_publication_control checked_slots next.
Proof.
 intros current memory next final Control Execute;revert Control.
 induction Execute;intros Control;[exact Control|].
 apply IHExecute;eapply finite_publication_control_step;eassumption.
Qed.
End Controller.

