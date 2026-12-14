(** Structured control retains source carried values under an observation relation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ThreadStep.
From Kcert.Analyses Require Import readonly.ReadonlyPrefixReadSetTransport.
From Kcert.Analyses Require Import coalesce.CoalescedObservationBindings.
Import ListNotations.
Section Control.
Variable observations:list nat.
Variable regions:structured_region->structured_region->Prop.
Record coalesced_resume_related(first second:region_resume):Prop:={
 coalesced_resume_exit:resume_exit first=resume_exit second;
 coalesced_resume_types:resume_types first=resume_types second;
 coalesced_resume_results:resume_results first=resume_results second;
 coalesced_resume_observed:forall id,In id(resume_results first)->In id observations;
 coalesced_resume_region:regions(resume_region first)(resume_region second);
 coalesced_resume_environment:environments_agree_on observations(resume_environment first)(resume_environment second)
}.
Inductive coalesced_continuation_related:thread_continuation->thread_continuation->Prop:=
 |CoalescedFinish:coalesced_continuation_related FinishThread FinishThread
 |CoalescedBranch:forall first second rest next,
 coalesced_resume_related first second->coalesced_continuation_related rest next->
 coalesced_continuation_related(ResumeBranch first rest)(ResumeBranch second next)
 |CoalescedLoop:forall first second rest next,
 coalesced_resume_related(loop_parent first)(loop_parent second)->
 loop_induction first=loop_induction second->loop_arguments first=loop_arguments second->
 loop_types first=loop_types second->regions(loop_region first)(loop_region second)->
 loop_next_index first=loop_next_index second->loop_upper first=loop_upper second->loop_step first=loop_step second->
 (forall id,In id(loop_induction first::loop_arguments first)->In id observations)->
 coalesced_continuation_related rest next->
 coalesced_continuation_related(ResumeLoop first rest)(ResumeLoop second next).
Inductive coalesced_control_related:thread_control->thread_control->Prop:=
 |CoalescedFinished:coalesced_control_related ThreadFinished ThreadFinished
 |CoalescedRunning:forall expected types first second env actual rest next,
 regions first second->environments_agree_on observations env actual->coalesced_continuation_related rest next->
 coalesced_control_related(ThreadRunning expected types first env rest)(ThreadRunning expected types second actual next).
Theorem coalesced_resume_parent_transport:forall first second rest next values final,
 coalesced_resume_related first second->coalesced_continuation_related rest next->
 resume_parent first rest values=Returned final->exists after,
 resume_parent second next values=Returned after /\coalesced_control_related final after.
Proof.
 intros first second rest next values final[Exit Types Results Observed Regions Agree]Rest Resume.
 unfold resume_parent in Resume|-*.
 destruct(bind_runtime_values(resume_environment first)(resume_results first)values)as[local|reason| |reason|reason]eqn:Bind;
 cbn[bind_execution]in Resume;try discriminate;inversion Resume;subst final.
 destruct(coalesced_bind_runtime_values_transport _ _ _ _ _ _ Observed Agree Bind)as[actual[Actual Related]].
 rewrite <-Results,Actual;cbn[bind_execution];eexists;split;[reflexivity|].
 rewrite <-Exit,<-Types;constructor;assumption.
Qed.
Theorem coalesced_enter_loop_transport:forall iw first second induction arguments types body changed index upper stride values rest next final,
 coalesced_resume_related first second->regions body changed->
 (forall id,In id(induction::arguments)->In id observations)->coalesced_continuation_related rest next->
 enter_loop iw first induction arguments types body index upper stride values rest=Returned final->
 exists after,enter_loop iw second induction arguments types changed index upper stride values next=Returned after /\
 coalesced_control_related final after.
Proof.
 intros iw first second induction arguments types body changed index upper stride values rest next final Parent Regions Observed Rest Enter.
 unfold enter_loop in Enter|-*;destruct(runtime_arguments_check iw types values);[|discriminate].
 destruct(index<?upper)%Z.
 - destruct(signed_index_rangeb iw(index+stride));[|discriminate].
   destruct(bind_runtime_values(resume_environment first)(induction::arguments)(ScalarBinding(make_bits iw Index index)::values))
   as[local|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Enter;try discriminate;inversion Enter;subst final.
   destruct(coalesced_bind_runtime_values_transport _ _ _ _ _ _ Observed(coalesced_resume_environment _ _ Parent)Bind)
   as[actual[Actual Related]].
   rewrite Actual;cbn[bind_execution];eexists;split;[reflexivity|].
   constructor;[exact Regions|exact Related|].
   apply CoalescedLoop;cbn;try reflexivity;assumption.
 - eapply coalesced_resume_parent_transport;eassumption.
Qed.
Theorem coalesced_resume_continuation_transport:forall iw first second values final,
 coalesced_continuation_related first second->resume_continuation iw first values=Returned final->
 exists after,resume_continuation iw second values=Returned after /\coalesced_control_related final after.
Proof.
 intros iw first second values final Related Resume;destruct Related;cbn[resume_continuation]in Resume|-*.
 - destruct values;[inversion Resume;subst final;exists ThreadFinished;split;constructor|discriminate].
 - eapply coalesced_resume_parent_transport;eassumption.
 - rewrite <-H0,<-H1,<-H2,<-H4,<-H5,<-H6.
   eapply coalesced_enter_loop_transport;eassumption.
Qed.
Theorem coalesced_begin_loop_transport:forall iw first second induction arguments types body changed lower upper stride values rest next final,
 coalesced_resume_related first second->regions body changed->
 (forall id,In id(induction::arguments)->In id observations)->coalesced_continuation_related rest next->
 begin_loop iw first induction arguments types body lower upper stride values rest=Returned final->
 exists after,begin_loop iw second induction arguments types changed lower upper stride values next=Returned after /\
 coalesced_control_related final after.
Proof.
 intros iw first second induction arguments types body changed lower upper stride values rest next final Parent Regions Observed Rest Begin.
 unfold begin_loop in Begin|-*;rewrite <-(coalesced_resume_results _ _ Parent).
 destruct(_&&_);[|discriminate];destruct(_&&_);[|discriminate].
 destruct lower,upper,stride;try discriminate;destruct(0<?signed_bits iw Index bits1)%Z;[|discriminate].
 eapply coalesced_enter_loop_transport;eassumption.
Qed.
Theorem coalesced_begin_branch_transport:forall iw first second types yes changed_yes no changed_no condition env actual rest next final,
 coalesced_resume_related first second->regions yes changed_yes->regions no changed_no->
 environments_agree_on observations env actual->coalesced_continuation_related rest next->
 begin_branch iw first types yes no condition env rest=Returned final->
 exists after,begin_branch iw second types changed_yes changed_no condition actual next=Returned after /\
 coalesced_control_related final after.
Proof.
 intros iw first second types yes changed_yes no changed_no condition env actual rest next final Parent Yes No Agree Rest Begin.
 unfold begin_branch in Begin|-*;destruct(scalar_arguments_check iw[Integer W1][condition]);[|discriminate].
 destruct condition;[|discriminate];inversion Begin;subst final;eexists;split;[reflexivity|].
 constructor;[destruct(bits=?0)%Z;assumption|exact Agree|constructor;assumption].
Qed.
End Control.
