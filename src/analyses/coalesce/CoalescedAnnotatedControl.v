(** Scoped translated continuations retain the exact region-rewrite counters. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedStructured coalesce.CoalescedRewriteProperties coalesce.CoalescedRewriteInversion coalesce.CoalescedIRRewrite coalesce.CoalescedObservationBindings.
From Kcert.Analyses Require Import coalesce.CoalescedEnvironmentRelation.
Import ListNotations.
Section Translation.
Variable groups:Z.
Variable original:launch_shape.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Let observations:=coalesced_observation_ids roots setup.
Let environments:=coalesced_environment_relation groups physical setup roots source_entry parent_entry.
Definition coalesced_region_translation fresh first second:=exists last,
 coalesced_rewrite_region groups original roots setup fresh first=Some(second,last) /\bounded_structured_region setup first.
Record coalesced_parent_translation parent_fresh tail_fresh(first second:region_resume):Prop:={
 cpt_exit:resume_exit first=resume_exit second;
 cpt_types:resume_types first=resume_types second;
 cpt_results:resume_results first=resume_results second;
 cpt_observed:forall id,In id(resume_results first)->In id observations;
 cpt_later:(parent_fresh<=tail_fresh)%nat;
 cpt_region:coalesced_region_translation tail_fresh(resume_region first)(resume_region second);
 cpt_environment:environments parent_fresh(resume_environment first)(resume_environment second)
}.
Inductive coalesced_translated_continuations:thread_continuation->thread_continuation->Prop:=
 |CoalescedTranslatedFinish:coalesced_translated_continuations FinishThread FinishThread
 |CoalescedTranslatedBranch:forall parent_fresh tail_fresh first second rest next,
 coalesced_parent_translation parent_fresh tail_fresh first second->coalesced_translated_continuations rest next->
 coalesced_translated_continuations(ResumeBranch first rest)(ResumeBranch second next)
 |CoalescedTranslatedLoop:forall body_fresh tail_fresh first second rest next,
 coalesced_parent_translation body_fresh tail_fresh(loop_parent first)(loop_parent second)->
 loop_induction first=loop_induction second->loop_arguments first=loop_arguments second->loop_types first=loop_types second->
 coalesced_region_translation body_fresh(loop_region first)(loop_region second)->
 loop_next_index first=loop_next_index second->loop_upper first=loop_upper second->loop_step first=loop_step second->
 (forall id,In id(loop_induction first::loop_arguments first)->In id observations)->
 coalesced_translated_continuations rest next->
 coalesced_translated_continuations(ResumeLoop first rest)(ResumeLoop second next).
Inductive coalesced_ready_controls:thread_control->thread_control->Prop:=
 |CoalescedReadyFinished:coalesced_ready_controls ThreadFinished ThreadFinished
 |CoalescedReadyRunning:forall fresh expected types first second env actual rest next,
 coalesced_region_translation fresh first second->environments fresh env actual->coalesced_translated_continuations rest next->
 coalesced_ready_controls(ThreadRunning expected types first env rest)(ThreadRunning expected types second actual next).
Theorem coalesced_translated_resume_parent:forall parent_fresh tail_fresh first second rest next values final,
 coalesced_parent_translation parent_fresh tail_fresh first second->coalesced_translated_continuations rest next->
 resume_parent first rest values=Returned final->exists after,
 resume_parent second next values=Returned after /\coalesced_ready_controls final after.
Proof.
 intros parent_fresh tail_fresh first second rest next values final[Exit Types Results Observed Later Regions Environments]Rest Resume.
 unfold resume_parent in Resume|-*.
 destruct(bind_runtime_values(resume_environment first)(resume_results first)values)as[local|reason| |reason|reason]eqn:Bind;
 cbn[bind_execution]in Resume;try discriminate;inversion Resume;subst final.
 assert(AtTail:environments tail_fresh(resume_environment first)(resume_environment second)).
 { eapply coalesced_environment_weaken;[exact Later|exact Environments]. }
 destruct(coalesced_environment_values_bind _ _ _ _ _ _ _ _ _ _ _ _ AtTail Observed Bind)
 as[actual[Actual Related]].
 rewrite <-Results,Actual;cbn[bind_execution];eexists;split;[reflexivity|].
 rewrite <-Exit,<-Types;eapply CoalescedReadyRunning;[exact Regions|exact Related|exact Rest].
Qed.
Theorem coalesced_translated_enter_loop:forall body_fresh tail_fresh iw first second induction arguments types body changed index upper stride values rest next final,
 coalesced_parent_translation body_fresh tail_fresh first second->coalesced_region_translation body_fresh body changed->
 (forall id,In id(induction::arguments)->In id observations)->coalesced_translated_continuations rest next->
 enter_loop iw first induction arguments types body index upper stride values rest=Returned final->exists after,
 enter_loop iw second induction arguments types changed index upper stride values next=Returned after /\coalesced_ready_controls final after.
Proof.
 intros body_fresh tail_fresh iw first second induction arguments types body changed index upper stride values rest next final
 Parent Regions Observed Rest Enter.
 unfold enter_loop in Enter|-*;destruct(runtime_arguments_check iw types values);[|discriminate].
 destruct(index<?upper)%Z.
 - destruct(signed_index_rangeb iw(index+stride));[|discriminate].
   destruct(bind_runtime_values(resume_environment first)(induction::arguments)(ScalarBinding(make_bits iw Index index)::values))
   as[local|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Enter;try discriminate;inversion Enter;subst final.
   destruct(coalesced_environment_values_bind _ _ _ _ _ _ _ _ _ _ _ _ (cpt_environment _ _ _ _ Parent)Observed Bind)
   as[actual[Actual Related]].
   rewrite Actual;cbn[bind_execution];eexists;split;[reflexivity|].
   eapply CoalescedReadyRunning;[exact Regions|exact Related|].
   eapply CoalescedTranslatedLoop;cbn;try reflexivity;[exact Parent|exact Regions|exact Observed|exact Rest].
 - eapply coalesced_translated_resume_parent;eassumption.
Qed.
Theorem coalesced_translated_resume_continuation:forall iw first second values final,
 coalesced_translated_continuations first second->resume_continuation iw first values=Returned final->
 exists after,resume_continuation iw second values=Returned after /\coalesced_ready_controls final after.
Proof.
 intros iw first second values final Related Resume;destruct Related;cbn[resume_continuation]in Resume|-*.
 - destruct values;[inversion Resume;subst final;exists ThreadFinished;split;constructor|discriminate].
 - eapply coalesced_translated_resume_parent;eassumption.
 - rewrite <-H0,<-H1,<-H2,<-H4,<-H5,<-H6;eapply coalesced_translated_enter_loop;eassumption.
Qed.
Theorem coalesced_translated_begin_loop:forall body_fresh tail_fresh iw first second induction arguments types body changed lower upper stride values rest next final,
 coalesced_parent_translation body_fresh tail_fresh first second->coalesced_region_translation body_fresh body changed->
 (forall id,In id(induction::arguments)->In id observations)->coalesced_translated_continuations rest next->
 begin_loop iw first induction arguments types body lower upper stride values rest=Returned final->exists after,
 begin_loop iw second induction arguments types changed lower upper stride values next=Returned after /\coalesced_ready_controls final after.
Proof.
 intros body_fresh tail_fresh iw first second induction arguments types body changed lower upper stride values rest next final
 Parent Regions Observed Rest Begin.
 unfold begin_loop in Begin|-*;rewrite <-(cpt_results _ _ _ _ Parent).
 destruct(_&&_);[|discriminate];destruct(_&&_);[|discriminate].
 destruct lower,upper,stride;try discriminate;destruct(0<?signed_bits iw Index bits1)%Z;[|discriminate].
 eapply coalesced_translated_enter_loop;eassumption.
Qed.
Theorem coalesced_translated_begin_branch:forall branch_fresh tail_fresh no_fresh iw first second types yes changed_yes no changed_no condition env actual rest next final,
 coalesced_parent_translation branch_fresh tail_fresh first second->
 coalesced_region_translation branch_fresh yes changed_yes->coalesced_region_translation no_fresh no changed_no->
 (branch_fresh<=no_fresh)%nat->environments branch_fresh env actual->coalesced_translated_continuations rest next->
 begin_branch iw first types yes no condition env rest=Returned final->exists after,
 begin_branch iw second types changed_yes changed_no condition actual next=Returned after /\coalesced_ready_controls final after.
Proof.
 intros branch_fresh tail_fresh no_fresh iw first second types yes changed_yes no changed_no condition env actual rest next final
 Parent Yes No Later Environments Rest Begin.
 unfold begin_branch in Begin|-*;destruct(scalar_arguments_check iw[Integer W1][condition]);[|discriminate].
 destruct condition;[|discriminate];inversion Begin;subst final;eexists;split;[reflexivity|].
 destruct(bits=?0)%Z.
 - eapply CoalescedReadyRunning;[exact No| |eapply CoalescedTranslatedBranch;eassumption].
   eapply coalesced_environment_weaken;eassumption.
 - eapply CoalescedReadyRunning;[exact Yes|exact Environments|eapply CoalescedTranslatedBranch;eassumption].
Qed.
Theorem coalesced_translated_region_end:forall fresh iw cfg old_context new_context expected types kind values changed
 first second rest next old_memory new_memory active final_memory,
 coalesced_region_translation fresh(RegionEnd kind values)changed->environments fresh first second->
 coalesced_translated_continuations rest next->
 check_execution_context iw old_context=Returned tt->check_execution_context iw new_context=Returned tt->
 step_thread iw cfg old_context(ThreadRunning expected types(RegionEnd kind values)first rest)old_memory=Returned(active,final_memory)->
 exists after,step_thread iw cfg new_context(ThreadRunning expected types changed second next)new_memory=Returned(after,new_memory) /\
 coalesced_ready_controls active after /\final_memory=old_memory.
Proof.
 intros fresh iw cfg old_context new_context expected types kind values changed first second rest next old_memory new_memory active final_memory
 [last[Rewrite Bounded]][Below Agree SourceRoots ParentRoots Setup Scope Generated]Rest Old New Step.
 destruct(coalesced_rewrite_end_shape _ _ _ _ _ _ _ _ _ Rewrite)as[Safe[Changed Last]];subst changed.
 change(identities_below setup values)in Bounded.
 pose proof(coalesced_scalar_ids_observed roots setup values Bounded Safe)as Values.
 unfold step_thread in Step|-*;rewrite Old in Step;rewrite New;cbn[bind_execution]in Step|-*.
 rewrite <-(coalesced_lookup_bindings_transport _ _ _ _ Values Agree).
 destruct(exit_eqb kind expected);[|discriminate].
 destruct(lookup_bindings first values)as[returned|reason| |reason|reason]eqn:Lookup;cbn[bind_execution]in Step|-*;try discriminate.
 destruct(runtime_arguments_check iw types returned);[|discriminate].
 destruct(resume_continuation iw rest returned)as[resumed|reason| |reason|reason]eqn:Resume;cbn[bind_execution]in Step;try discriminate.
 inversion Step;subst active final_memory.
 destruct(coalesced_translated_resume_continuation _ _ _ _ _ Rest Resume)as[after[After Related]].
 exists after;rewrite After;cbn[bind_execution];auto.
Qed.
Lemma coalesced_if_original_bounds:forall condition results types yes no,
 bounded_structured_instruction setup(IfInstruction condition results types yes no)->
 identities_below setup(condition::results) /\bounded_structured_region setup yes /\bounded_structured_region setup no.
Proof.
 intros condition results types yes no Bounded;unfold bounded_structured_instruction,identities_below in Bounded;
 cbn[structured_instruction_identities]in Bounded.
 inversion Bounded as[|head tail Condition Rest];subst head tail.
 apply Forall_app in Rest as[Results Branches];apply Forall_app in Branches as[Yes No].
 split;[constructor;assumption|];split;assumption.
Qed.
Theorem coalesced_translated_if_step:forall fresh iw cfg old_context new_context expected types condition results branch_types yes no following changed
 first second rest next old_memory new_memory active final_memory,
 coalesced_region_translation fresh(RegionDo(IfInstruction condition results branch_types yes no)following)changed->
 environments fresh first second->coalesced_translated_continuations rest next->
 check_execution_context iw old_context=Returned tt->check_execution_context iw new_context=Returned tt->
 step_thread iw cfg old_context(ThreadRunning expected types(RegionDo(IfInstruction condition results branch_types yes no)following)first rest)old_memory=
 Returned(active,final_memory)->exists after,
 step_thread iw cfg new_context(ThreadRunning expected types changed second next)new_memory=Returned(after,new_memory) /\
 coalesced_ready_controls active after /\final_memory=old_memory.
Proof.
 intros fresh iw cfg old_context new_context expected types condition results branch_types yes no following changed first second rest next old_memory new_memory active final_memory
 [last[Rewrite Bounded]]Environments Rest Old New Step.
 destruct(coalesced_rewrite_do_shape _ _ _ _ _ _ _ _ _ Rewrite)as[items[tail_fresh[tail[Head[Tail Changed]]]]].
 destruct(coalesced_rewrite_if_shape _ _ _ _ _ _ _ _ _ _ _ _ Head)
 as[Safe[changed_yes[no_fresh[changed_no[Yes[No Items]]]]]];subst items changed.
 apply bounded_structured_do in Bounded as[Header Following].
 destruct(coalesced_if_original_bounds _ _ _ _ _ Header)as[Ids[YesBound NoBound]].
 pose proof(coalesced_scalar_ids_observed roots setup(condition::results)Ids Safe)as Observed.
 pose proof(proj2 coalesced_rewrite_structural_properties _ _ _ _ _ _ _ _ Head)as[TailLater TailProperties].
 pose proof(proj1 coalesced_rewrite_structural_properties _ _ _ _ _ _ _ _ Yes)as[NoLater NoProperties].
 assert(Agree:lookup_scalar first condition=lookup_scalar second condition).
 { unfold lookup_scalar;rewrite(cer_observations _ _ _ _ _ _ _ _ _ Environments condition(Observed condition(or_introl eq_refl)));reflexivity. }
 unfold step_thread in Step|-*;rewrite Old in Step;rewrite New;cbn[bind_execution coalesced_ir_instructions fold_right]in Step|-*.
 rewrite <-Agree.
 destruct(lookup_scalar first condition)as[value|reason| |reason|reason];cbn[bind_execution]in Step|-*;try discriminate.
 destruct(begin_branch iw
 {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=following;resume_environment:=first|}
 branch_types yes no value first rest)as[resumed|reason| |reason|reason]eqn:Branch;cbn[bind_execution]in Step;try discriminate.
 inversion Step;subst active final_memory.
 assert(Parent:coalesced_parent_translation fresh tail_fresh
 {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=following;resume_environment:=first|}
 {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=tail;resume_environment:=second|}).
 { constructor;cbn;try reflexivity.
   - intros id Member;apply Observed;now right.
   - exact TailLater.
   - exists last;auto.
   - exact Environments. }
 assert(Left:coalesced_region_translation fresh yes changed_yes)by(exists no_fresh;auto).
 assert(Right:coalesced_region_translation no_fresh no changed_no)by(exists tail_fresh;auto).
 destruct(coalesced_translated_begin_branch _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Parent Left Right NoLater Environments Rest Branch)
 as[after[After Related]].
 exists after;rewrite After;cbn[bind_execution];auto.
Qed.
Lemma coalesced_for_original_bounds:forall lower upper step induction arguments initial results types body,
 bounded_structured_instruction setup(ForInstruction lower upper step induction arguments initial results types body)->
 identities_below setup([lower;upper;step;induction]++arguments++initial++results) /\bounded_structured_region setup body.
Proof.
 intros lower upper step induction arguments initial results types body Bounded.
 assert(Ids:structured_instruction_identities(ForInstruction lower upper step induction arguments initial results types body)=
 ([lower;upper;step;induction]++arguments++initial++results)++structured_region_identities body).
 { cbn[structured_instruction_identities];repeat rewrite app_assoc;reflexivity. }
 unfold bounded_structured_instruction,identities_below in Bounded;rewrite Ids in Bounded;apply Forall_app in Bounded;exact Bounded.
Qed.
Theorem coalesced_translated_for_step:forall fresh iw cfg old_context new_context expected types lower upper step induction arguments initial results carried_types body following changed
 first second rest next old_memory new_memory active final_memory,
 coalesced_region_translation fresh(RegionDo(ForInstruction lower upper step induction arguments initial results carried_types body)following)changed->
 environments fresh first second->coalesced_translated_continuations rest next->
 check_execution_context iw old_context=Returned tt->check_execution_context iw new_context=Returned tt->
 step_thread iw cfg old_context(ThreadRunning expected types
 (RegionDo(ForInstruction lower upper step induction arguments initial results carried_types body)following)first rest)old_memory=
 Returned(active,final_memory)->exists after,
 step_thread iw cfg new_context(ThreadRunning expected types changed second next)new_memory=Returned(after,new_memory) /\
 coalesced_ready_controls active after /\final_memory=old_memory.
Proof.
 intros fresh iw cfg old_context new_context expected types lower upper step induction arguments initial results carried_types body following changed
 first second rest next old_memory new_memory active final_memory[finish[Rewrite Bounded]]Environments Rest Old New Step.
 destruct(coalesced_rewrite_do_shape _ _ _ _ _ _ _ _ _ Rewrite)as[items[tail_fresh[tail[Head[Tail Changed]]]]].
 destruct(coalesced_rewrite_for_shape groups original roots setup fresh lower upper step induction arguments initial results carried_types body items tail_fresh Head)as[Safe[changed_body[Body Items]]];subst items changed.
 apply bounded_structured_do in Bounded as[Header Following].
 destruct(coalesced_for_original_bounds _ _ _ _ _ _ _ _ _ Header)as[Ids BodyBound].
 pose proof(coalesced_scalar_ids_observed roots setup([lower;upper;step;induction]++arguments++initial++results)Ids Safe)as Observed.
 pose proof(proj2 coalesced_rewrite_structural_properties _ _ _ _ _ _ _ _ Head)as[TailLater TailProperties].
 pose proof(cer_observations _ _ _ _ _ _ _ _ _ Environments)as Agree.
 assert(Lower:lookup_scalar first lower=lookup_scalar second lower).
 { unfold lookup_scalar;rewrite(Agree lower ltac:(apply Observed;apply in_or_app;left;cbn;auto));reflexivity. }
 assert(Upper:lookup_scalar first upper=lookup_scalar second upper).
 { unfold lookup_scalar;rewrite(Agree upper ltac:(apply Observed;apply in_or_app;left;cbn;auto));reflexivity. }
 assert(Stride:lookup_scalar first step=lookup_scalar second step).
 { unfold lookup_scalar;rewrite(Agree step ltac:(apply Observed;apply in_or_app;left;cbn;auto));reflexivity. }
 assert(Initial:lookup_bindings first initial=lookup_bindings second initial).
 { apply coalesced_lookup_bindings_transport with(observations:=observations);[|exact Agree].
   intros id Member;apply Observed;apply in_or_app;right;apply in_or_app;right;apply in_or_app;left;exact Member. }
 assert(Arguments:forall id,In id(induction::arguments)->In id observations).
 { intros id[Same|Member].
   - subst id;apply Observed;apply in_or_app;left;cbn;auto.
   - apply Observed;apply in_or_app;right;apply in_or_app;left;exact Member. }
 unfold step_thread in Step|-*;rewrite Old in Step;rewrite New;cbn[bind_execution coalesced_ir_instructions fold_right]in Step|-*.
 rewrite <-Lower,<-Upper,<-Stride,<-Initial.
 destruct(lookup_scalar first lower)as[lo|reason| |reason|reason];cbn[bind_execution]in Step|-*;try discriminate.
 destruct(lookup_scalar first upper)as[hi|reason| |reason|reason];cbn[bind_execution]in Step|-*;try discriminate.
 destruct(lookup_scalar first step)as[delta|reason| |reason|reason];cbn[bind_execution]in Step|-*;try discriminate.
 destruct(lookup_bindings first initial)as[values|reason| |reason|reason];cbn[bind_execution]in Step|-*;try discriminate.
 destruct(begin_loop iw
 {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=following;resume_environment:=first|}
 induction arguments carried_types body lo hi delta values rest)as[resumed|reason| |reason|reason]eqn:Loop;
 cbn[bind_execution]in Step;try discriminate;inversion Step;subst active final_memory.
 assert(Parent:coalesced_parent_translation fresh tail_fresh
 {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=following;resume_environment:=first|}
 {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=tail;resume_environment:=second|}).
 { constructor;cbn;try reflexivity.
   - intros id Member;apply Observed;apply in_or_app;right;apply in_or_app;right;apply in_or_app;right;exact Member.
   - exact TailLater.
   - exists finish;auto.
   - exact Environments. }
 assert(TranslatedBody:coalesced_region_translation fresh body changed_body)by(exists tail_fresh;auto).
 destruct(coalesced_translated_begin_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Parent TranslatedBody Arguments Rest Loop)
 as[after[After Related]].
 exists after;rewrite After;cbn[bind_execution];auto.
Qed.
End Translation.
