(** * Source membership before a distinguished suffix.
    A terminal loop's saved suffix belongs to the next phase. This scope tracks
    only the current operand body and nested continuations until that boundary. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import execution.StructuredControlFrame admission.OwnedBlockLocalAdmission.
Import ListNotations.
Open Scope Z_scope.
Inductive source_suffix_continuation root ids following rootenv:thread_continuation->Prop :=
| SourceSuffixTerminal:source_suffix_continuation root ids following rootenv(ResumeBranch(phase_local_parent ids following rootenv)FinishThread)
| SourceSuffixTerminalLoop:forall frame,
 loop_parent frame=phase_local_parent ids following rootenv ->structured_region_part(loop_region frame)root ->
 source_suffix_continuation root ids following rootenv(ResumeLoop frame FinishThread)
| SourceSuffixBranch:forall parent rest,structured_region_part(resume_region parent)root ->
 source_suffix_continuation root ids following rootenv rest ->source_suffix_continuation root ids following rootenv(ResumeBranch parent rest)
| SourceSuffixLoop:forall frame rest,structured_region_part(loop_region frame)root ->
 structured_region_part(resume_region(loop_parent frame))root ->source_suffix_continuation root ids following rootenv rest ->
 source_suffix_continuation root ids following rootenv(ResumeLoop frame rest).
Inductive source_suffix_control root ids following rootenv:thread_control->Prop :=
| SourceSuffixReady:forall env,source_suffix_control root ids following rootenv(ThreadRunning ReturnExit[]following env FinishThread)
| SourceSuffixRunning:forall expected types region env rest,structured_region_part region root ->
 source_suffix_continuation root ids following rootenv rest ->source_suffix_control root ids following rootenv(ThreadRunning expected types region env rest).
Lemma source_suffix_resume_parent :forall root ids following rootenv parent rest values active,
 structured_region_part(resume_region parent)root ->source_suffix_continuation root ids following rootenv rest ->
 resume_parent parent rest values=Returned active ->source_suffix_control root ids following rootenv active.
Proof.
 intros root ids following rootenv parent rest values active Region Rest Execute;unfold resume_parent in Execute.
 destruct(bind_runtime_values(resume_environment parent)(resume_results parent)values)as[local|reason| |reason|reason];
 cbn[bind_execution]in Execute;try discriminate;inversion Execute;subst;constructor;assumption.
Qed.
Lemma source_suffix_enter_loop :forall root ids following rootenv iw parent induction arguments types body index upper stride values rest active,
 structured_region_part body root ->structured_region_part(resume_region parent)root ->source_suffix_continuation root ids following rootenv rest ->
 enter_loop iw parent induction arguments types body index upper stride values rest=Returned active ->source_suffix_control root ids following rootenv active.
Proof.
 intros root ids following rootenv iw parent induction arguments types body index upper stride values rest active Body Next Rest Execute.
 unfold enter_loop in Execute;destruct(runtime_arguments_check iw types values);[|discriminate];destruct(index<?upper).
 - destruct(signed_index_rangeb iw(index+stride));[|discriminate].
   destruct(bind_runtime_values(resume_environment parent)(induction::arguments)(ScalarBinding(make_bits iw Index index)::values))
   as[local|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
   inversion Execute;subst;constructor;[exact Body|constructor;cbn;assumption].
 - eapply source_suffix_resume_parent;eassumption.
Qed.
Lemma source_suffix_enter_terminal_loop :forall root ids following rootenv iw induction arguments types body index upper stride values active,
 structured_region_part body root ->enter_loop iw(phase_local_parent ids following rootenv)induction arguments types body index upper stride values FinishThread=Returned active ->
 source_suffix_control root ids following rootenv active.
Proof.
 intros root ids following rootenv iw induction arguments types body index upper stride values active Body Execute.
 unfold enter_loop in Execute;destruct(runtime_arguments_check iw types values);[|discriminate];destruct(index<?upper).
 - destruct(signed_index_rangeb iw(index+stride));[|discriminate].
   destruct(bind_runtime_values rootenv(induction::arguments)(ScalarBinding(make_bits iw Index index)::values))as[local|reason| |reason|reason]eqn:Bindings.
   all:cbn[phase_local_parent resume_environment]in Execute;rewrite Bindings in Execute;cbn[bind_execution]in Execute;try discriminate.
   inversion Execute;subst;constructor;[exact Body|constructor;[reflexivity|exact Body]].
 - unfold resume_parent in Execute;cbn[phase_local_parent resume_environment resume_results]in Execute.
   destruct(bind_runtime_values rootenv ids values)as[local|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
   inversion Execute;subst;constructor.
Qed.
Lemma source_suffix_resume_continuation :forall root ids following rootenv iw rest values active,
 source_suffix_continuation root ids following rootenv rest ->resume_continuation iw rest values=Returned active ->source_suffix_control root ids following rootenv active.
Proof.
 intros root ids following rootenv iw rest values active Rest Execute;destruct Rest as[|frame Parent Body|parent rest Region Rest|frame rest Body Region Rest].
 - cbn[resume_continuation]in Execute;unfold resume_parent in Execute;cbn[phase_local_parent resume_environment resume_results]in Execute.
   destruct(bind_runtime_values rootenv ids values)as[local|reason| |reason|reason];cbn[bind_execution]in Execute;try discriminate.
   inversion Execute;subst;constructor.
 - cbn[resume_continuation]in Execute;rewrite Parent in Execute;eapply source_suffix_enter_terminal_loop;eassumption.
 - cbn[resume_continuation]in Execute;eapply source_suffix_resume_parent;eassumption.
 - cbn[resume_continuation]in Execute;eapply source_suffix_enter_loop with(parent:=loop_parent frame)(body:=loop_region frame);eassumption.
Qed.
Lemma source_suffix_begin_loop :forall root ids following rootenv iw parent induction arguments types body lower upper stride values rest active,
 structured_region_part body root ->structured_region_part(resume_region parent)root ->source_suffix_continuation root ids following rootenv rest ->
 begin_loop iw parent induction arguments types body lower upper stride values rest=Returned active ->source_suffix_control root ids following rootenv active.
Proof.
 intros root ids following rootenv iw parent induction arguments types body lower upper stride values rest active Body Next Rest Execute;unfold begin_loop in Execute.
 destruct(Nat.eqb(length arguments)(length types)&&Nat.eqb(length(resume_results parent))(length types));[|discriminate].
 destruct(scalar_arguments_check iw[Index;Index;Index][lower;upper;stride]&&runtime_arguments_check iw types values);[|discriminate].
 destruct lower,upper,stride;try discriminate;destruct(0<?signed_bits iw Index bits1);[|discriminate].
 eapply source_suffix_enter_loop with(parent:=parent)(body:=body);eassumption.
Qed.
Lemma source_suffix_begin_terminal_loop :forall root ids following rootenv iw induction arguments types body lower upper stride values active,
 structured_region_part body root ->begin_loop iw(phase_local_parent ids following rootenv)induction arguments types body lower upper stride values FinishThread=Returned active ->
 source_suffix_control root ids following rootenv active.
Proof.
 intros root ids following rootenv iw induction arguments types body lower upper stride values active Body Execute;unfold begin_loop in Execute.
 destruct(Nat.eqb(length arguments)(length types)&&Nat.eqb(length(resume_results(phase_local_parent ids following rootenv)))(length types));[|discriminate].
 destruct(scalar_arguments_check iw[Index;Index;Index][lower;upper;stride]&&runtime_arguments_check iw types values);[|discriminate].
 destruct lower,upper,stride;try discriminate;destruct(0<?signed_bits iw Index bits1);[|discriminate].
 eapply source_suffix_enter_terminal_loop;eassumption.
Qed.
Lemma source_suffix_begin_branch :forall root ids following rootenv iw parent types yes no condition env rest active,
 structured_region_part yes root ->structured_region_part no root ->structured_region_part(resume_region parent)root ->source_suffix_continuation root ids following rootenv rest ->
 begin_branch iw parent types yes no condition env rest=Returned active ->source_suffix_control root ids following rootenv active.
Proof.
 intros root ids following rootenv iw parent types yes no condition env rest active Yes No Next Rest Execute;unfold begin_branch in Execute.
 destruct(scalar_arguments_check iw[Integer W1][condition]);[|discriminate];destruct condition;[|discriminate];inversion Execute;subst.
 constructor;[destruct(bits=?0);assumption|constructor;assumption].
Qed.
Theorem actual_source_suffix_scope_step :forall root ids following rootenv iw cfg context control memory active final,
 check_execution_context iw context=Returned tt ->source_suffix_control root ids following rootenv control ->
 (forall env,control<>ThreadRunning ReturnExit[]following env FinishThread) ->
 step_thread iw cfg context control memory=Returned(active,final) ->source_suffix_control root ids following rootenv active.
Proof.
 intros root ids following rootenv iw cfg context control memory active final Context Scope NotReady Step.
 destruct Scope as[env|expected types region env rest Region Rest];[exfalso;apply(NotReady env);reflexivity|].
 destruct region as[kind operands|instruction next].
 - unfold step_thread in Step;rewrite Context in Step;cbn[bind_execution]in Step.
   destruct(exit_eqb kind expected);[|discriminate];destruct(lookup_bindings env operands)as[values|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
   destruct(runtime_arguments_check iw types values);[|discriminate].
   destruct(resume_continuation iw rest values)as[resumed|reason| |reason|reason]eqn:Resume;cbn[bind_execution]in Step;try discriminate.
   inversion Step;subst;eapply source_suffix_resume_continuation;eassumption.
 - pose proof(structured_region_part_next _ _ _ Region)as Next.
   destruct(primitive_instruction instruction)eqn:Primitive.
   + rewrite(step_thread_primitive_correspondence iw cfg context expected types instruction next env rest memory 0 no_nested_runner Primitive Context)in Step.
     destruct(eval_instruction_in_context _ _ _ _ _ _ _ _)as[[local written]|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
     inversion Step;subst;constructor;assumption.
   + destruct instruction;cbn[primitive_instruction]in Primitive;try discriminate;
     unfold step_thread in Step;rewrite Context in Step;cbn[bind_execution]in Step.
     * destruct(lookup_scalar env condition)as[value|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
       destruct(begin_branch _ _ _ _ _ _ _ _)as[resumed|reason| |reason|reason]eqn:Branch;cbn[bind_execution]in Step;try discriminate.
       inversion Step;subst;destruct(structured_region_part_branches _ _ _ _ _ _ _ Region)as[Yes No].
       eapply source_suffix_begin_branch with(parent:={|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=next;resume_environment:=env|});[exact Yes|exact No|exact Next|exact Rest|exact Branch].
     * destruct(lookup_scalar env lower)as[lo|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
       destruct(lookup_scalar env upper)as[hi|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
       destruct(lookup_scalar env step)as[stride|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
       destruct(lookup_bindings env initial)as[values|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
       destruct(begin_loop _ _ _ _ _ _ _ _ _ _ _)as[resumed|reason| |reason|reason]eqn:Loop;cbn[bind_execution]in Step;try discriminate.
       inversion Step;subst;eapply source_suffix_begin_loop with(parent:={|resume_exit:=expected;resume_types:=types;resume_results:=results;resume_region:=next;resume_environment:=env|});
       [eapply structured_region_part_loop;exact Region|exact Next|exact Rest|exact Loop].
Qed.
Theorem actual_terminal_for_source_scope :forall root iw cfg context lower upper stride induction arguments initial results types body following env memory active final,
 check_execution_context iw context=Returned tt ->structured_region_part body root ->
 step_thread iw cfg context(ThreadRunning ReturnExit[](RegionDo(ForInstruction lower upper stride induction arguments initial results types body)following)env FinishThread)memory=Returned(active,final) ->
 source_suffix_control root results following env active.
Proof.
 intros root iw cfg context lower upper stride induction arguments initial results types body following env memory active final Context Body Step.
 unfold step_thread in Step;rewrite Context in Step;cbn[bind_execution]in Step.
 destruct(lookup_scalar env lower)as[lo|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
 destruct(lookup_scalar env upper)as[hi|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
 destruct(lookup_scalar env stride)as[delta|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
 destruct(lookup_bindings env initial)as[values|reason| |reason|reason];cbn[bind_execution]in Step;try discriminate.
 destruct(begin_loop _ _ _ _ _ _ _ _ _ _ _)as[resumed|reason| |reason|reason]eqn:Loop;cbn[bind_execution]in Step;try discriminate.
 inversion Step;subst;eapply source_suffix_begin_terminal_loop;[exact Body|exact Loop].
Qed.
