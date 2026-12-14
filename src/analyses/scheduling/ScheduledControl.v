(** Structured control correspondence for adjacent instruction scheduling. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeTypes RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ThreadStep LaunchContext ByteMemory.
From Kcert.Analyses Require Import base.EnvironmentAgreement readonly.ReadonlyScheduling prefix.PurePrefix.
Import ListNotations.
Definition silent_crossing_check first second:=pure_prefix_instruction first&&readonly_independence_check first second.
Inductive scheduled_regions:structured_region->structured_region->Prop:=
 |ScheduleEnd:forall kind ids,scheduled_regions(RegionEnd kind ids)(RegionEnd kind ids)
 |ScheduleDo:forall first second following next,scheduled_instructions first second->scheduled_regions following next->
  scheduled_regions(RegionDo first following)(RegionDo second next)
 |ScheduleSwap:forall first second following next,silent_crossing_check first second=true->scheduled_regions following next->
  scheduled_regions(RegionDo first(RegionDo second following))(RegionDo second(RegionDo first next))
with scheduled_instructions:structured_instruction->structured_instruction->Prop:=
 |SchedulePrimitive:forall instruction,primitive_instruction instruction=true->scheduled_instructions instruction instruction
 |ScheduleIf:forall condition results types yes no changed_yes changed_no,
  scheduled_regions yes changed_yes->scheduled_regions no changed_no->
  scheduled_instructions(IfInstruction condition results types yes no)(IfInstruction condition results types changed_yes changed_no)
 |ScheduleFor:forall lower upper step induction arguments initial results types body changed,
  scheduled_regions body changed->scheduled_instructions(ForInstruction lower upper step induction arguments initial results types body)
   (ForInstruction lower upper step induction arguments initial results types changed).
Inductive scheduled_parents:region_resume->region_resume->Prop:=
 |ScheduleParent:forall expected types results first second env other,
  scheduled_regions first second->environments_agree env other->
  scheduled_parents{|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=first;resume_environment:=env|}
   {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=second;resume_environment:=other|}.
Inductive scheduled_loops:loop_resume->loop_resume->Prop:=
 |ScheduleLoop:forall first second induction arguments types body changed index upper step,
  scheduled_parents first second->scheduled_regions body changed->
  scheduled_loops{|loop_parent:=first;loop_induction:=induction;loop_arguments:=arguments;loop_types:=types;
   loop_region:=body;loop_next_index:=index;loop_upper:=upper;loop_step:=step|}
  {|loop_parent:=second;loop_induction:=induction;loop_arguments:=arguments;loop_types:=types;
   loop_region:=changed;loop_next_index:=index;loop_upper:=upper;loop_step:=step|}.
Inductive scheduled_continuations:thread_continuation->thread_continuation->Prop:=
 |ScheduleFinish:scheduled_continuations FinishThread FinishThread
 |ScheduleBranchResume:forall first second rest next,scheduled_parents first second->scheduled_continuations rest next->
  scheduled_continuations(ResumeBranch first rest)(ResumeBranch second next)
 |ScheduleLoopResume:forall first second rest next,scheduled_loops first second->scheduled_continuations rest next->
  scheduled_continuations(ResumeLoop first rest)(ResumeLoop second next).
Inductive scheduled_ready:thread_control->thread_control->Prop:=
 |ScheduleFinished:scheduled_ready ThreadFinished ThreadFinished
 |ScheduleRunning:forall expected types body changed env other rest next,
  scheduled_regions body changed->environments_agree env other->scheduled_continuations rest next->
  scheduled_ready(ThreadRunning expected types body env rest)(ThreadRunning expected types changed other next).
Lemma scheduled_regions_refl:forall body,scheduled_regions body body.
Proof.
 fix IH 1;intros[kind ids|instruction following];[constructor|].
 apply ScheduleDo;[|apply IH];destruct instruction;try(apply SchedulePrimitive;reflexivity).
 - apply ScheduleIf;apply IH.
 - apply ScheduleFor;apply IH.
Qed.
Lemma scheduled_parent_resume:forall first second rest next values after,
 scheduled_parents first second->scheduled_continuations rest next->resume_parent first rest values=Returned after->
 exists changed,resume_parent second next values=Returned changed/\scheduled_ready after changed.
Proof.
 intros first second rest next values after Parents Continuations Resume.
 inversion Parents;subst;unfold resume_parent in Resume|-*;cbn[resume_environment resume_results resume_region resume_exit resume_types]in *.
 destruct(bind_runtime_values env results values)as[local|r| |r|r]eqn:Bind;cbn[bind_execution]in Resume;try discriminate.
 inversion Resume;subst;destruct(agree_bind_runtime_values _ _ _ _ _ H0 Bind)as[other_local[Other Agree]].
 rewrite Other;exists(ThreadRunning expected types second0 other_local next);split;[reflexivity|constructor;assumption].
Qed.
Lemma scheduled_enter_loop:forall iw first second induction arguments types body changed index upper step values rest next after,
 scheduled_parents first second->scheduled_regions body changed->scheduled_continuations rest next->
 enter_loop iw first induction arguments types body index upper step values rest=Returned after->
 exists final,enter_loop iw second induction arguments types changed index upper step values next=Returned final/\scheduled_ready after final.
Proof.
 intros iw first second induction arguments types body changed index upper step values rest next after Parents Bodies Rest Enter.
 inversion Parents;subst;unfold enter_loop in Enter|-*.
 destruct(runtime_arguments_check _ _ _);[|discriminate];destruct(index<?upper)%Z.
 - destruct(signed_index_rangeb _ _);[|discriminate];cbn[resume_environment]in Enter|-*.
   destruct(bind_runtime_values env _ _)as[local|r| |r|r]eqn:Bind;cbn[bind_execution]in Enter;try discriminate;inversion Enter;subst.
   destruct(agree_bind_runtime_values _ _ _ _ _ H0 Bind)as[other_local[Other Agree]].
   rewrite Other;cbn[bind_execution];eexists;split;[reflexivity|constructor;[exact Bodies|exact Agree|]].
   constructor;[constructor;assumption|exact Rest].
 - eapply scheduled_parent_resume;eassumption.
Qed.
Lemma scheduled_resume_continuation:forall iw first second values after,
 scheduled_continuations first second->resume_continuation iw first values=Returned after->
 exists changed,resume_continuation iw second values=Returned changed/\scheduled_ready after changed.
Proof.
 intros iw first second values after Rest Resume;inversion Rest;subst;cbn[resume_continuation]in Resume|-*.
 - destruct values;[inversion Resume;subst;exists ThreadFinished;split;[reflexivity|constructor]|discriminate].
 - eapply scheduled_parent_resume;eassumption.
 - inversion H;subst;cbn[loop_parent loop_induction loop_arguments loop_types loop_region loop_next_index loop_upper loop_step]in *.
   eapply scheduled_enter_loop;eassumption.
Qed.
Lemma scheduled_begin_branch:forall iw first second types yes no changed_yes changed_no value env other rest next after,
 scheduled_parents first second->scheduled_regions yes changed_yes->scheduled_regions no changed_no->
 environments_agree env other->scheduled_continuations rest next->
 begin_branch iw first types yes no value env rest=Returned after->
 exists final,begin_branch iw second types changed_yes changed_no value other next=Returned final/\scheduled_ready after final.
Proof.
 intros iw first second types yes no changed_yes changed_no value env other rest next after Parents Yes No Agree Rest Begin.
 unfold begin_branch in Begin|-*;destruct(scalar_arguments_check _ _ _);[|discriminate];destruct value;[|discriminate].
 inversion Begin;subst;eexists;split;[reflexivity|constructor;[destruct(bits=?0)%Z;assumption|exact Agree|constructor;assumption]].
Qed.
Lemma scheduled_begin_loop:forall iw first second induction arguments types body changed lo hi delta values rest next after,
 scheduled_parents first second->scheduled_regions body changed->scheduled_continuations rest next->
 begin_loop iw first induction arguments types body lo hi delta values rest=Returned after->
 exists final,begin_loop iw second induction arguments types changed lo hi delta values next=Returned final/\scheduled_ready after final.
Proof.
 intros iw first second induction arguments types body changed lo hi delta values rest next after Parents Bodies Rest Begin.
 inversion Parents;subst.
 unfold begin_loop in Begin|-*;destruct(_&&_);[|discriminate];destruct(_&&_);[|discriminate].
 destruct lo,hi,delta;try discriminate;destruct(0<?signed_bits iw Index bits1)%Z;[|discriminate].
 eapply scheduled_enter_loop;eassumption.
Qed.
Lemma scheduled_instructions_refl:forall instruction,scheduled_instructions instruction instruction.
Proof. intros instruction;destruct instruction;try(apply SchedulePrimitive;reflexivity);
 [apply ScheduleIf;apply scheduled_regions_refl|apply ScheduleFor;apply scheduled_regions_refl]. Qed.
