(** A root region property survives nested resumable control.
    The property only needs closure under removal of its first instruction. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
Import ListNotations.

Fixpoint root_continuation_property(P:region_exit->list runtime_type->structured_region->Prop)rest:Prop:=
 match rest with
 |FinishThread=>True
 |ResumeBranch parent FinishThread=>P(resume_exit parent)(resume_types parent)(resume_region parent)
 |ResumeBranch _ next=>root_continuation_property P next
 |ResumeLoop frame FinishThread=>P(resume_exit(loop_parent frame))(resume_types(loop_parent frame))(resume_region(loop_parent frame))
 |ResumeLoop _ next=>root_continuation_property P next
 end.
Definition root_control_property P control:Prop:=match control with
 |ThreadFinished=>True
 |ThreadRunning expected types body _ FinishThread=>P expected types body
 |ThreadRunning _ _ _ _ rest=>root_continuation_property P rest end.
Definition root_property_tail_closed(P:region_exit->list runtime_type->structured_region->Prop):Prop:=
 forall expected types instruction following,P expected types(RegionDo instruction following)->P expected types following.

Lemma root_property_parent:forall P parent rest values active,
 root_control_property P(ThreadRunning(resume_exit parent)(resume_types parent)(resume_region parent)(resume_environment parent)rest)->
 resume_parent parent rest values=Returned active->root_control_property P active.
Proof.
 intros P parent rest values active Frame Resume;unfold resume_parent in Resume.
 destruct(bind_runtime_values _ _ _)as[local|reason| |reason|reason];cbn[bind_execution]in Resume;try discriminate;
 injection Resume as <-;destruct rest;exact Frame.
Qed.
Lemma root_property_enter_loop:forall P iw parent induction arguments types body index upper stride values rest active,
 root_control_property P(ThreadRunning(resume_exit parent)(resume_types parent)(resume_region parent)(resume_environment parent)rest)->
 enter_loop iw parent induction arguments types body index upper stride values rest=Returned active->root_control_property P active.
Proof.
 intros P iw parent induction arguments types body index upper stride values rest active Frame Enter.
 unfold enter_loop in Enter;destruct(runtime_arguments_check _ _ _);[|discriminate].
 destruct(index<?upper)%Z;[|eapply root_property_parent;eassumption].
 destruct(signed_index_rangeb _ _);[|discriminate].
 destruct(bind_runtime_values _ _ _)as[local|reason| |reason|reason];cbn[bind_execution]in Enter;try discriminate;
 injection Enter as <-;destruct rest;exact Frame.
Qed.
Lemma root_property_resume:forall P iw rest values active,
 root_continuation_property P rest->resume_continuation iw rest values=Returned active->root_control_property P active.
Proof.
 intros P iw rest values active Frame Resume;destruct rest as[|parent rest|frame rest].
 - destruct values;cbn[resume_continuation]in Resume;[|discriminate];injection Resume as <-;exact I.
 - eapply root_property_parent;[|exact Resume];destruct rest;exact Frame.
 - eapply root_property_enter_loop;[|exact Resume];destruct rest;exact Frame.
Qed.
Lemma root_property_begin_loop:forall P iw parent induction arguments types body lower upper stride values rest active,
 root_control_property P(ThreadRunning(resume_exit parent)(resume_types parent)(resume_region parent)(resume_environment parent)rest)->
 begin_loop iw parent induction arguments types body lower upper stride values rest=Returned active->root_control_property P active.
Proof.
 intros P iw parent induction arguments types body lower upper stride values rest active Frame Begin.
 unfold begin_loop in Begin;destruct(_&&_);[|discriminate];destruct(_&&_);[|discriminate].
 destruct lower,upper,stride;try discriminate;destruct(0<?signed_bits iw Index bits1)%Z;[|discriminate].
 eapply root_property_enter_loop;eassumption.
Qed.
Lemma root_property_begin_branch:forall P iw parent types yes no condition env rest active,
 root_control_property P(ThreadRunning(resume_exit parent)(resume_types parent)(resume_region parent)(resume_environment parent)rest)->
 begin_branch iw parent types yes no condition env rest=Returned active->root_control_property P active.
Proof.
 intros P iw parent types yes no condition env rest active Frame Begin.
 unfold begin_branch in Begin;destruct(scalar_arguments_check _ _ _);[|discriminate].
 destruct condition;[|discriminate];injection Begin as <-;destruct rest;exact Frame.
Qed.
Theorem root_control_property_step:forall P iw cfg context control memory active final,
 root_property_tail_closed P->root_control_property P control->
 step_thread iw cfg context control memory=Returned(active,final)->root_control_property P active.
Proof.
 intros P iw cfg context control memory active final Closed Frame Step.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason]eqn:Context.
 2-5:unfold step_thread in Step;rewrite Context in Step;discriminate.
 destruct control as[expected types body env rest|];[|eapply finished_thread_no_transition in Step;contradiction].
 destruct body as[kind ids|instruction following].
 - unfold step_thread in Step;rewrite Context in Step;cbn[bind_execution]in Step.
   destruct(exit_eqb _ _);[|discriminate];destruct(lookup_bindings _ _)as[values|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
   destruct(runtime_arguments_check _ _ _);[|discriminate].
   destruct(resume_continuation _ _ _)as[next|reason| |reason|reason]eqn:Resume;cbn[bind_execution]in Step;try discriminate;injection Step as <- <-.
   eapply root_property_resume;[|exact Resume];destruct rest;cbn[root_continuation_property];exact I||exact Frame.
 - assert(Following:root_control_property P(ThreadRunning expected types following env rest)).
   { destruct rest;cbn[root_control_property]in Frame|-*;[eapply Closed;exact Frame|exact Frame|exact Frame]. }
   destruct(primitive_instruction instruction)eqn:Primitive.
   + rewrite(step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Primitive Context)in Step.
     destruct(eval_instruction_in_context _ _ _ _ _ _ _ _)as[[local written]|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate;
     injection Step as <- <-;destruct rest;exact Following.
   + destruct instruction;cbn[primitive_instruction]in Primitive;try discriminate;
     unfold step_thread in Step;rewrite Context in Step;cbn[bind_execution]in Step.
     * destruct(lookup_scalar _ _)as[value|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
       destruct(begin_branch _ _ _ _ _ _ _ _)as[next|reason| |reason|reason]eqn:Branch;cbn[bind_execution]in Step;try discriminate;
       injection Step as <- <-;eapply root_property_begin_branch;[|exact Branch];exact Following.
     * destruct(lookup_scalar _ _)as[lo|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
       destruct(lookup_scalar _ _)as[hi|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
       destruct(lookup_scalar _ _)as[delta|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
       destruct(lookup_bindings _ _)as[values|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
       destruct(begin_loop _ _ _ _ _ _ _ _ _ _ _)as[next|reason| |reason|reason]eqn:Loop;cbn[bind_execution]in Step;try discriminate;
       injection Step as <- <-;eapply root_property_begin_loop;[|exact Loop];exact Following.
Qed.
Theorem root_control_property_execution:forall P iw cfg context control memory active final,
 root_property_tail_closed P->root_control_property P control->
 thread_execution iw cfg context control memory active final->root_control_property P active.
Proof.
 intros P iw cfg context control memory active final Closed Frame Run;induction Run;[exact Frame|].
 apply IHRun;eapply root_control_property_step;eassumption.
Qed.
