(** Resumable source bodies retain control, exact values, and bytes when their
    physical thread changes within one workgroup. Saved branches and loops
    retain only checked source SSA observations. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Trace AccessEvents.
From Kcert.Analyses Require Import execution.BoundedStructured rewrite.BodyCorrespondence execution.StructuredBodyCorrespondence scheduling.ScopedIdentityAgreement scheduling.ScopedIdentityExecution readonly.ReadonlyPrefixReadSetTransport coalesce.CoalescedControlTransport scheduling.WorkgroupMemoryContext scheduling.WorkgroupEventTransport scheduling.WorkgroupScopedPrimitive.
Import ListNotations.

Definition workgroup_scoped_regions bound observations first second:=
 first=second /\bounded_structured_regionb bound first=true /\
 scoped_structured_region(fun id=>In id observations)first.
Definition workgroup_scoped_controls bound observations:=
 coalesced_control_related observations(workgroup_scoped_regions bound observations).
Definition workgroup_scoped_checkb bound observations region:=
 bounded_structured_regionb bound region&&
 forallb(fun id=>existsb(Nat.eqb id)observations)(structured_region_identities region).
Theorem workgroup_scoped_check_sound : forall bound observations region,
 workgroup_scoped_checkb bound observations region=true ->workgroup_scoped_regions bound observations region region.
Proof.
 intros bound observations region Checked;unfold workgroup_scoped_checkb in Checked.
 apply Bool.andb_true_iff in Checked as[Bounded Included];split;[reflexivity|];split;[exact Bounded|].
 apply Forall_forall;intros id Member;apply forallb_forall with(x:=id)in Included;[|exact Member].
 apply existsb_exists in Included as[other[Present Equal]];apply Nat.eqb_eq in Equal;subst;exact Present.
Qed.
Lemma bounded_primitive_identity_list : forall bound instruction,
 primitive_instruction instruction=true ->bounded_structured_instructionb bound instruction=true ->
 exists identities,elementwise_instruction_ids instruction=Some identities.
Proof.
 intros bound instruction Primitive Checked;destruct instruction;
 cbn[primitive_instruction]in Primitive;cbn[bounded_structured_instructionb bounded_elementwise_instructionb elementwise_instruction_ids]in Checked;
 try discriminate;try(eexists;reflexivity).
Qed.

Theorem workgroup_scoped_step : forall bound observations iw cfg first_context second_context
 first second memory active final,
 check_execution_context iw first_context=Returned tt ->check_execution_context iw second_context=Returned tt ->
 context_block(execution_access_context first_context)=context_block(execution_access_context second_context) ->
 memory_nonprivate_domains memory ->workgroup_scoped_controls bound observations first second ->
 step_thread iw cfg first_context first memory=Returned(active,final) ->
 exists after,step_thread iw cfg second_context second memory=Returned(after,final) /\
 workgroup_scoped_controls bound observations active after /\memory_nonprivate_domains final.
Proof.
 intros bound observations iw cfg first_context second_context first second memory active final First Second Block Domains Related Step.
 destruct Related as[|expected types body changed env actual rest next[Equal[Bounded Scoped]]Agree Rest].
 - unfold step_thread in Step;rewrite First in Step;discriminate.
 - subst changed;destruct body as[kind ids|instruction following].
   + change(identities_in_scope(fun id=>In id observations)ids)in Scoped.
     unfold step_thread in Step|-*;rewrite First in Step;rewrite Second;cbn[bind_execution]in Step|-*.
     rewrite<-(scoped_lookup_bindings _ _ _ _ Agree Scoped).
     destruct(exit_eqb kind expected);[|discriminate].
     destruct(lookup_bindings env ids)as[values|reason| |reason|reason];cbn[bind_execution]in Step|-*;try discriminate.
     destruct(runtime_arguments_check iw types values);[|discriminate].
     destruct(resume_continuation iw rest values)as[resumed|reason| |reason|reason]eqn:Resume;cbn[bind_execution]in Step;try discriminate.
     injection Step as <- <-.
     destruct(coalesced_resume_continuation_transport observations(workgroup_scoped_regions bound observations)
     iw rest next values resumed Rest Resume)as[after[After Coupled]].
     exists after;rewrite After;cbn[bind_execution];auto.
   + destruct(bounded_structured_region_head _ _ _ Bounded)as[Head Tail].
     apply scoped_structured_do in Scoped as[InstructionScoped FollowingScoped].
     assert(Following:workgroup_scoped_regions bound observations following following)by(repeat split;assumption||reflexivity).
     destruct(primitive_instruction instruction)eqn:Primitive.
     * destruct(bounded_primitive_identity_list _ _ Primitive Head)as[identities Supported].
       rewrite(step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Primitive First)in Step.
       destruct(eval_instruction_in_context iw cfg first_context 0 no_nested_runner instruction env memory)
       as[[local written]|reason| |reason|reason]eqn:Run;cbn[bind_execution]in Step;try discriminate.
       injection Step as <- <-.
       destruct(workgroup_scoped_primitive_transport(fun id=>In id observations)iw cfg first_context second_context instruction identities
       env actual memory local written Supported InstructionScoped First Second Block Domains Agree Run)
       as[after[After[Coupled Safe]]].
       exists(ThreadRunning expected types following after next);split.
       -- rewrite(step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Primitive Second),After;reflexivity.
       -- split;[constructor;assumption|exact Safe].
     * destruct instruction as [result operation operands|result view indices|view value indices|result view dimension|result source ty|result source offsets sizes steps ty|result operation operands|operation operands|condition results branch_types yes no|lower upper step induction arguments initial results carried_types body|result operation operands|name];cbn[primitive_instruction]in Primitive;try discriminate.
       -- cbn[bounded_structured_instructionb]in Head;repeat rewrite Bool.andb_true_iff in Head.
          destruct Head as[[Ids Yes]No].
          unfold scoped_structured_instruction,identities_in_scope in InstructionScoped;
          cbn[structured_instruction_identities]in InstructionScoped.
          inversion InstructionScoped as[|head tail Condition Included];subst.
          apply Forall_app in Included as[Results Included];apply Forall_app in Included as[YesScope NoScope].
          assert(Parent:coalesced_resume_related observations(workgroup_scoped_regions bound observations)
          {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=following;resume_environment:=env|}
          {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=following;resume_environment:=actual|}).
          { constructor;try reflexivity;[|exact Following|exact Agree].
            intros id Member;exact(proj1(Forall_forall _ _)Results id Member). }
          assert(YesRelated:workgroup_scoped_regions bound observations yes yes)by(repeat split;assumption||reflexivity).
          assert(NoRelated:workgroup_scoped_regions bound observations no no)by(repeat split;assumption||reflexivity).
          unfold step_thread in Step|-*;rewrite First in Step;rewrite Second;cbn[bind_execution]in Step|-*.
          rewrite<-(scoped_lookup_scalar _ _ _ _ Agree Condition).
          destruct(lookup_scalar env condition)as[value|reason| |reason|reason];cbn[bind_execution]in Step|-*;try discriminate.
          destruct(begin_branch _ _ _ _ _ _ _ _)as[resumed|reason| |reason|reason]eqn:Branch;cbn[bind_execution]in Step;try discriminate.
          injection Step as <- <-.
          destruct(coalesced_begin_branch_transport observations(workgroup_scoped_regions bound observations)iw _ _ branch_types
          yes yes no no value env actual rest next resumed Parent YesRelated NoRelated Agree Rest Branch)as[after[After Coupled]].
          exists after;rewrite After;cbn[bind_execution];auto.
       -- cbn[bounded_structured_instructionb]in Head;apply Bool.andb_true_iff in Head as[Ids Body].
          unfold scoped_structured_instruction,identities_in_scope in InstructionScoped;
          cbn[structured_instruction_identities]in InstructionScoped.
          inversion InstructionScoped as[|h t Lower Included];subst.
          inversion Included as[|h t Upper Included2];subst.
          inversion Included2 as[|h t Stride Included3];subst.
          inversion Included3 as[|h t Induction Included4];subst.
          apply Forall_app in Included4 as[Arguments Included5].
          apply Forall_app in Included5 as[Initial Included6].
          apply Forall_app in Included6 as[Results BodyScope].
          assert(Parent:coalesced_resume_related observations(workgroup_scoped_regions bound observations)
          {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=following;resume_environment:=env|}
          {|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=following;resume_environment:=actual|}).
          { constructor;try reflexivity;[|exact Following|exact Agree].
            intros id Member;exact(proj1(Forall_forall _ _)Results id Member). }
          assert(BodyRelated:workgroup_scoped_regions bound observations body body)by(repeat split;assumption||reflexivity).
          assert(Binders:forall id,In id(induction::arguments)->In id observations).
          { intros id[<-|Member];[exact Induction|exact(proj1(Forall_forall _ _)Arguments id Member)]. }
          unfold step_thread in Step|-*;rewrite First in Step;rewrite Second;cbn[bind_execution]in Step|-*.
          rewrite<-(scoped_lookup_scalar _ _ _ _ Agree Lower),<-(scoped_lookup_scalar _ _ _ _ Agree Upper),
          <-(scoped_lookup_scalar _ _ _ _ Agree Stride),<-(scoped_lookup_bindings _ _ _ _ Agree Initial).
          destruct(lookup_scalar env lower)as[lo|reason| |reason|reason];cbn[bind_execution]in Step|-*;try discriminate.
          destruct(lookup_scalar env upper)as[hi|reason| |reason|reason];cbn[bind_execution]in Step|-*;try discriminate.
          destruct(lookup_scalar env step)as[delta|reason| |reason|reason];cbn[bind_execution]in Step|-*;try discriminate.
          destruct(lookup_bindings env initial)as[values|reason| |reason|reason];cbn[bind_execution]in Step|-*;try discriminate.
          destruct(begin_loop _ _ _ _ _ _ _ _ _ _ _)as[resumed|reason| |reason|reason]eqn:Loop;cbn[bind_execution]in Step;try discriminate.
          injection Step as <- <-.
          destruct(coalesced_begin_loop_transport observations(workgroup_scoped_regions bound observations)iw _ _ induction arguments carried_types
          body body lo hi delta values rest next resumed Parent BodyRelated Binders Rest Loop)as[after[After Coupled]].
          exists after;rewrite After;cbn[bind_execution];auto.
Qed.

Theorem workgroup_scoped_access : forall bound observations iw cfg first_context second_context first second memory observation,
 memory_nonprivate_domains memory ->
 context_block(execution_access_context first_context)=context_block(execution_access_context second_context) ->
 workgroup_scoped_controls bound observations first second ->
 thread_access iw cfg first_context first memory=Returned observation ->
 thread_access iw cfg second_context second memory=
 Returned(option_map(event_with_owner(execution_access_context second_context))observation).
Proof.
 intros bound observations iw cfg first_context second_context first second memory observation Domains Block Related Access.
 destruct Related as[|expected types body changed env actual rest next[Equal[Bounded Scoped]]Agree Rest].
 - injection Access as <-;reflexivity.
 - subst changed;destruct body as[kind ids|instruction following].
   + injection Access as <-;reflexivity.
   + apply scoped_structured_do in Scoped as[InstructionScoped FollowingScoped].
     destruct instruction;cbn[thread_access]in Access;try(injection Access as <-;reflexivity).
     all:eapply workgroup_scoped_primitive_access with(rest:=rest)(next:=next);
     [reflexivity|exact InstructionScoped|exact Domains|exact Block|exact Agree|exact Access].
Qed.

Theorem workgroup_scoped_execution : forall bound observations iw cfg first_context second_context first memory active final,
 thread_execution iw cfg first_context first memory active final ->
 check_execution_context iw first_context=Returned tt ->check_execution_context iw second_context=Returned tt ->
 context_block(execution_access_context first_context)=context_block(execution_access_context second_context) ->
 forall second,memory_nonprivate_domains memory ->workgroup_scoped_controls bound observations first second ->
 exists after,thread_execution iw cfg second_context second memory after final /\
 workgroup_scoped_controls bound observations active after /\memory_nonprivate_domains final.
Proof.
 intros bound observations iw cfg first_context second_context first memory active final Execute First Second Block.
 induction Execute;intros actual Domains Related.
 - exists actual;split;[constructor|];auto.
 - destruct(workgroup_scoped_step _ _ _ _ _ _ _ _ _ _ _ First Second Block Domains Related H)
   as[mapped[Step[Coupled Safe]]].
   destruct(IHExecute mapped Safe Coupled)as[after[Run[Finished Final]]].
   exists after;split;[eapply thread_execution_step;[exact Step|exact Run]|];auto.
Qed.

Theorem workgroup_scoped_run_steps : forall steps bound observations iw cfg first_context second_context first second memory active final,
 check_execution_context iw first_context=Returned tt ->check_execution_context iw second_context=Returned tt ->
 context_block(execution_access_context first_context)=context_block(execution_access_context second_context) ->
 memory_nonprivate_domains memory ->workgroup_scoped_controls bound observations first second ->
 run_thread_steps steps iw cfg first_context first memory=Returned(active,final) ->
 exists after,run_thread_steps steps iw cfg second_context second memory=Returned(after,final) /\
 workgroup_scoped_controls bound observations active after /\memory_nonprivate_domains final.
Proof.
 induction steps as[|steps IH];intros bound observations iw cfg first_context second_context first second memory active final
 First Second Block Domains Related Run;cbn[run_thread_steps]in Run|-*.
 - injection Run as <- <-;exists second;split;[reflexivity|];auto.
 - destruct(step_thread iw cfg first_context first memory)as[[middle written]|reason| |reason|reason]eqn:Step;
   cbn[bind_execution]in Run;try discriminate.
   destruct(workgroup_scoped_step _ _ _ _ _ _ _ _ _ _ _ First Second Block Domains Related Step)
   as[mapped[Mapped[Coupled Safe]]].
   rewrite Mapped;cbn[bind_execution].
   exact(IH bound observations iw cfg first_context second_context middle mapped written active final
   First Second Block Safe Coupled Run).
Qed.

Theorem workgroup_scoped_finished_equivalent : forall bound observations first second,
 workgroup_scoped_controls bound observations first second ->(first=ThreadFinished<->second=ThreadFinished).
Proof. intros bound observations first second Related;destruct Related;split;intro;reflexivity||discriminate. Qed.
