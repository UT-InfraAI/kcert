(** Root bindings outside the root result set survive actual nested steps.
    Nested regions may bind the same identities in their local scopes. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR StaticStructured.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import scheduling.ScopedIdentityAgreement readonly.ReadonlyPrefixReadSetTransport execution.RuntimeResultReadFrames.
Import ListNotations.

Fixpoint root_region_result_ids body := match body with
 |RegionEnd _ _ => []
 |RegionDo instruction following => instruction_result_ids instruction ++ root_region_result_ids following
 end.
Definition root_results_disjoint (observed:nat->Prop) ids :=
 forall id, observed id -> ~ In id ids.

Inductive root_environment_control (observed:nat->Prop) (setup:runtime_environment):thread_control->Prop :=
 |RootEnvironmentFinished:root_environment_control observed setup ThreadFinished
 |RootEnvironmentTop:forall expected types body env,
   root_results_disjoint observed(root_region_result_ids body) ->
   environments_agree_in_scope observed env setup ->
   root_environment_control observed setup(ThreadRunning expected types body env FinishThread)
 |RootEnvironmentNested:forall expected types body env rest,
   root_environment_continuation observed setup rest ->
   root_environment_control observed setup(ThreadRunning expected types body env rest)
with root_environment_continuation (observed:nat->Prop) (setup:runtime_environment):thread_continuation->Prop :=
 |RootEnvironmentBranch:forall parent rest,
   root_environment_parent observed setup parent rest ->
   root_environment_continuation observed setup(ResumeBranch parent rest)
 |RootEnvironmentLoop:forall frame rest,
   root_environment_parent observed setup(loop_parent frame)rest ->
   root_environment_continuation observed setup(ResumeLoop frame rest)
with root_environment_parent (observed:nat->Prop) (setup:runtime_environment):region_resume->thread_continuation->Prop :=
 |RootEnvironmentRootParent:forall parent,
   root_results_disjoint observed(resume_results parent ++ root_region_result_ids(resume_region parent)) ->
   environments_agree_in_scope observed(resume_environment parent)setup ->
   root_environment_parent observed setup parent FinishThread
 |RootEnvironmentLocalParent:forall parent rest,
   root_environment_continuation observed setup rest ->
   root_environment_parent observed setup parent rest.

Lemma root_results_disjoint_app:forall observed first second,
 root_results_disjoint observed(first++second) ->
 root_results_disjoint observed first /\ root_results_disjoint observed second.
Proof.
 intros observed first second Disjoint;split;intros id Member Inside;apply(Disjoint id Member);
 apply in_or_app;auto.
Qed.

Theorem root_environment_resume_parent:forall observed setup parent rest values active,
 root_environment_parent observed setup parent rest ->
 resume_parent parent rest values=Returned active ->root_environment_control observed setup active.
Proof.
 intros observed setup parent rest values active Frame Resume;unfold resume_parent in Resume.
 destruct(bind_runtime_values(resume_environment parent)(resume_results parent)values)
 as[local|reason| |reason|reason]eqn:Bind;cbn[bind_execution]in Resume;try discriminate.
 inversion Resume;subst;destruct Frame as[parent Disjoint Agree|parent rest Continuation].
 - destruct(root_results_disjoint_app _ _ _ Disjoint)as[Results Following].
   apply RootEnvironmentTop;[exact Following|].
   intros id Member;rewrite(bind_runtime_values_outside_ids _ _ _ _ Bind id(Results id Member));apply Agree;exact Member.
 - apply RootEnvironmentNested;exact Continuation.
Qed.

Theorem root_environment_enter_loop:forall observed setup iw parent induction arguments types body index upper stride values rest active,
 root_environment_parent observed setup parent rest ->
 enter_loop iw parent induction arguments types body index upper stride values rest=Returned active ->
 root_environment_control observed setup active.
Proof.
 intros observed setup iw parent induction arguments types body index upper stride values rest active Frame Enter.
 unfold enter_loop in Enter;destruct(runtime_arguments_check _ _ _);[|discriminate].
 destruct(index<?upper)%Z;[|eapply root_environment_resume_parent;eassumption].
 destruct(signed_index_rangeb _ _);[|discriminate].
 destruct(bind_runtime_values _ _ _)as[local|reason| |reason|reason];cbn[bind_execution]in Enter;try discriminate.
 inversion Enter;subst;apply RootEnvironmentNested;apply RootEnvironmentLoop;exact Frame.
Qed.

Theorem root_environment_resume_continuation:forall observed setup iw rest values active,
 (rest=FinishThread \/ root_environment_continuation observed setup rest) ->
 resume_continuation iw rest values=Returned active ->root_environment_control observed setup active.
Proof.
 intros observed setup iw rest values active[Root|Frame]Resume.
 - subst rest;destruct values;cbn[resume_continuation]in Resume;[inversion Resume;constructor|discriminate].
 - destruct Frame as[parent rest Frame|frame rest Frame];cbn[resume_continuation]in Resume.
   + eapply root_environment_resume_parent;eassumption.
   + eapply root_environment_enter_loop;eassumption.
Qed.

Theorem root_environment_begin_loop:forall observed setup iw parent induction arguments types body lower upper stride values rest active,
 root_environment_parent observed setup parent rest ->
 begin_loop iw parent induction arguments types body lower upper stride values rest=Returned active ->
 root_environment_control observed setup active.
Proof.
 intros observed setup iw parent induction arguments types body lower upper stride values rest active Frame Begin.
 unfold begin_loop in Begin;destruct(_&&_);[|discriminate];destruct(_&&_);[|discriminate].
 destruct lower,upper,stride;try discriminate;destruct(0<?signed_bits iw Index bits1)%Z;[|discriminate].
 eapply root_environment_enter_loop;eassumption.
Qed.

Theorem root_environment_begin_branch:forall observed setup iw parent types yes no condition env rest active,
 root_environment_parent observed setup parent rest ->
 begin_branch iw parent types yes no condition env rest=Returned active ->root_environment_control observed setup active.
Proof.
 intros observed setup iw parent types yes no condition env rest active Frame Begin.
 unfold begin_branch in Begin;destruct(scalar_arguments_check _ _ _);[|discriminate].
 destruct condition;[|discriminate];inversion Begin;subst.
 apply RootEnvironmentNested;apply RootEnvironmentBranch;exact Frame.
Qed.

Lemma root_environment_instruction_parent:forall observed setup expected types instruction following env rest,
 root_environment_control observed setup(ThreadRunning expected types(RegionDo instruction following)env rest) ->
 root_environment_parent observed setup
 {|resume_exit:=expected;resume_types:=types;resume_results:=instruction_result_ids instruction;
 resume_region:=following;resume_environment:=env|}rest.
Proof.
 intros observed setup expected types instruction following env rest Frame;inversion Frame;subst.
 - apply RootEnvironmentRootParent;assumption.
 - apply RootEnvironmentLocalParent;assumption.
Qed.

Lemma root_environment_instruction_next:forall observed setup iw cfg context fuel run expected types instruction following env rest memory local final,
 root_environment_control observed setup(ThreadRunning expected types(RegionDo instruction following)env rest) ->
 eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned(local,final) ->
 root_environment_control observed setup(ThreadRunning expected types following local rest).
Proof.
 intros observed setup iw cfg context fuel run expected types instruction following env rest memory local final Frame Execute.
 inversion Frame;subst.
 - match goal with D:root_results_disjoint _ _ |- _=>destruct(root_results_disjoint_app _ _ _ D)as[Results Following]end.
   apply RootEnvironmentTop;[exact Following|].
   intros id Member;rewrite(actual_instruction_outside_results _ _ _ _ _ _ _ _ _ _ Execute id(Results id Member));auto.
 - apply RootEnvironmentNested;assumption.
Qed.

Theorem root_environment_step:forall observed setup iw cfg context control memory active final,
 root_environment_control observed setup control ->step_thread iw cfg context control memory=Returned(active,final) ->
 root_environment_control observed setup active.
Proof.
 intros observed setup iw cfg context control memory active final Frame Step.
 destruct control as[expected types region env rest|].
 2:unfold step_thread in Step;destruct(check_execution_context _ _)as[[]|reason| |reason|reason];discriminate.
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason]eqn:Context.
 2-5:unfold step_thread in Step;rewrite Context in Step;discriminate.
 destruct region as[kind ids|instruction following].
 - unfold step_thread in Step;rewrite Context in Step;cbn[bind_execution]in Step.
   destruct(exit_eqb _ _);[|discriminate].
   destruct(lookup_bindings _ _)as[values|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
   destruct(runtime_arguments_check _ _ _);[|discriminate].
   destruct(resume_continuation _ _ _)as[next|reason| |reason|reason]eqn:Resume;cbn[bind_execution]in Step;try discriminate.
   inversion Step;subst;eapply root_environment_resume_continuation;[|exact Resume].
   inversion Frame;subst;auto.
 - destruct(primitive_instruction instruction)eqn:Primitive.
   + rewrite(step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Primitive Context)in Step.
     destruct(eval_instruction_in_context _ _ _ _ _ _ _ _)as[[local written]|reason| |reason|reason]eqn:Execute;
     cbn[bind_execution]in Step;try discriminate;inversion Step;subst.
     eapply root_environment_instruction_next;eassumption.
   + pose proof(root_environment_instruction_parent _ _ _ _ _ _ _ _ Frame)as Parent.
     destruct instruction;cbn[primitive_instruction]in Primitive;try discriminate;
     unfold step_thread in Step;rewrite Context in Step;cbn[bind_execution]in Step.
     * destruct(lookup_scalar _ _)as[value|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
       destruct(begin_branch _ _ _ _ _ _ _ _)as[next|reason| |reason|reason]eqn:Branch;cbn[bind_execution]in Step;try discriminate.
       inversion Step;subst;eapply root_environment_begin_branch;[exact Parent|exact Branch].
     * destruct(lookup_scalar _ _)as[lo|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
       destruct(lookup_scalar _ _)as[hi|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
       destruct(lookup_scalar _ _)as[stride|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
       destruct(lookup_bindings _ _)as[values|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
       destruct(begin_loop _ _ _ _ _ _ _ _ _ _ _)as[next|reason| |reason|reason]eqn:Loop;cbn[bind_execution]in Step;try discriminate.
       inversion Step;subst;eapply root_environment_begin_loop;[exact Parent|exact Loop].
Qed.

Theorem root_environment_at_boundary:forall observed setup expected types body env,
 root_environment_control observed setup(ThreadRunning expected types body env FinishThread) ->
 environments_agree_in_scope observed env setup.
Proof.
 intros observed setup expected types body env Frame;inversion Frame;subst;[assumption|].
 match goal with C:root_environment_continuation _ _ FinishThread |- _=>inversion C end.
Qed.

Theorem root_result_ids_prefix:forall instructions kind values,
 root_region_result_ids(fold_right RegionDo(RegionEnd kind values)instructions)=runtime_prefix_result_ids instructions.
Proof. induction instructions;intros;cbn[root_region_result_ids runtime_prefix_result_ids flat_map fold_right];[reflexivity|rewrite IHinstructions;reflexivity]. Qed.

Theorem root_environment_run_steps:forall count observed setup iw cfg context control memory active final,
 root_environment_control observed setup control ->
 run_thread_steps count iw cfg context control memory=Returned(active,final) ->
 root_environment_control observed setup active.
Proof.
 induction count as[|count IH];intros observed setup iw cfg context control memory active final Frame Run.
 - inversion Run;subst;exact Frame.
 - cbn[run_thread_steps]in Run.
   destruct(step_thread iw cfg context control memory)as[[next written]|reason| |reason|reason]eqn:Step;
   cbn[bind_execution]in Run;try discriminate.
   eapply IH;[eapply root_environment_step;eassumption|exact Run].
Qed.
