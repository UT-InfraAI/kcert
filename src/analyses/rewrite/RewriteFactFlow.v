(** Local facts derive transformation premises from actual execution.
    Structured scope boundaries start with the empty fact set. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import rewrite.PureRewriteSyntax rewrite.PureRewriteThread.
Import ListNotations.
Record rewrite_fact_system(rule:pure_rewrite_map)iw:={
 rewrite_facts:Type;
 rewrite_models:rewrite_facts->runtime_environment->Prop;
 rewrite_empty:rewrite_facts;
 rewrite_empty_models:forall env,rewrite_models rewrite_empty env;
 rewrite_update:rewrite_facts->structured_instruction->rewrite_facts;
 rewrite_update_sound:forall facts instruction cfg context fuel run env memory local final,
  primitive_instruction instruction=true->rewrite_models facts env->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned(local,final)->
  rewrite_models(rewrite_update facts instruction)local;
 rewrite_barrier_update:forall facts operation operands,rewrite_update facts(BarrierInstruction operation operands)=facts;
 rewrite_local_check:rewrite_facts->structured_instruction->structured_region->bool;
 rewrite_local_sound:forall facts instruction following cfg context env memory,
  rewrite_local_check facts instruction following=true->rewrite_models facts env->primitive_instruction instruction=true->
  eval_instruction_in_context iw cfg context 0 no_nested_runner(pure_instruction rule following instruction)env memory=
  eval_instruction_in_context iw cfg context 0 no_nested_runner instruction env memory
}.
Section Flow.
Context {rule iw}(system:rewrite_fact_system rule iw).
Fixpoint rewrite_flow_check facts region:=match region with
 |RegionEnd _ _=>true
 |RegionDo(IfInstruction _ _ _ yes no)next=>rewrite_flow_check(rewrite_empty _ _ system)yes&&
  rewrite_flow_check(rewrite_empty _ _ system)no&&rewrite_flow_check(rewrite_empty _ _ system)next
 |RegionDo(ForInstruction _ _ _ _ _ _ _ _ body)next=>rewrite_flow_check(rewrite_empty _ _ system)body&&
  rewrite_flow_check(rewrite_empty _ _ system)next
 |RegionDo instruction next=>rewrite_local_check _ _ system facts instruction next&&
  rewrite_flow_check(rewrite_update _ _ system facts instruction)next end.
Definition rewrite_resume_flow parent:=rewrite_flow_check(rewrite_empty _ _ system)(resume_region parent)=true.
Fixpoint rewrite_continuation_flow continuation:Prop:=match continuation with
 |FinishThread=>True
 |ResumeBranch parent rest=>rewrite_resume_flow parent/\rewrite_continuation_flow rest
 |ResumeLoop loop rest=>rewrite_resume_flow(loop_parent loop)/\
  rewrite_flow_check(rewrite_empty _ _ system)(loop_region loop)=true/\rewrite_continuation_flow rest end.
Definition rewrite_control_flow control:Prop:=match control with
 |ThreadFinished=>True
 |ThreadRunning _ _ region env continuation=>exists facts,
  rewrite_flow_check facts region=true/\rewrite_models _ _ system facts env/\rewrite_continuation_flow continuation end.
Lemma rewrite_initial_flow:forall body env,rewrite_flow_check(rewrite_empty _ _ system)body=true->
 rewrite_control_flow(initial_thread_control body env).
Proof. intros;exists(rewrite_empty _ _ system);split;[exact H|];split;[apply rewrite_empty_models|exact I]. Qed.
Lemma rewrite_resume_parent_flow:forall parent continuation values next,
 rewrite_resume_flow parent->rewrite_continuation_flow continuation->resume_parent parent continuation values=Returned next->
 rewrite_control_flow next.
Proof.
 intros parent continuation values next Checked Rest Resume;unfold resume_parent in Resume.
 destruct(bind_runtime_values _ _ _)as[env|r| |r|r];cbn[bind_execution]in Resume;try discriminate;inversion Resume;subst.
 exists(rewrite_empty _ _ system);split;[exact Checked|];split;[apply rewrite_empty_models|exact Rest].
Qed.
Lemma rewrite_enter_loop_flow:forall parent induction arguments types body index upper stride values continuation next,
 rewrite_resume_flow parent->rewrite_flow_check(rewrite_empty _ _ system)body=true->rewrite_continuation_flow continuation->
 enter_loop iw parent induction arguments types body index upper stride values continuation=Returned next->rewrite_control_flow next.
Proof.
 intros parent induction arguments types body index upper stride values continuation next Parent Body Rest Enter.
 unfold enter_loop in Enter;destruct(runtime_arguments_check _ _ _);[|discriminate];destruct(index<?upper)%Z.
 - destruct(signed_index_rangeb _ _);[|discriminate];destruct(bind_runtime_values _ _ _)as[env|r| |r|r];
   cbn[bind_execution]in Enter;try discriminate;inversion Enter;subst.
   exists(rewrite_empty _ _ system);split;[exact Body|];split;[apply rewrite_empty_models|];cbn;auto.
 - eapply rewrite_resume_parent_flow;eassumption.
Qed.
Lemma rewrite_resume_continuation_flow:forall continuation values next,
 rewrite_continuation_flow continuation->resume_continuation iw continuation values=Returned next->rewrite_control_flow next.
Proof.
 intros [] values next Flow Resume;cbn[resume_continuation]in Resume.
 - destruct values;[inversion Resume;exact I|discriminate].
 - destruct Flow as[Parent Rest];eapply rewrite_resume_parent_flow;eassumption.
 - destruct Flow as[Parent[Body Rest]];eapply rewrite_enter_loop_flow;eassumption.
Qed.
Lemma rewrite_begin_branch_flow:forall parent types yes no condition env continuation next,
 rewrite_resume_flow parent->rewrite_flow_check(rewrite_empty _ _ system)yes=true->
 rewrite_flow_check(rewrite_empty _ _ system)no=true->rewrite_continuation_flow continuation->
 begin_branch iw parent types yes no condition env continuation=Returned next->rewrite_control_flow next.
Proof.
 intros parent types yes no condition env continuation next Parent Yes No Rest Begin;unfold begin_branch in Begin.
 destruct(scalar_arguments_check _ _ _);[|discriminate];destruct condition;[|discriminate];inversion Begin;subst.
 exists(rewrite_empty _ _ system);split;[destruct(bits=?0)%Z;assumption|];split;[apply rewrite_empty_models|];cbn;auto.
Qed.
Lemma rewrite_begin_loop_flow:forall parent induction arguments types body lower upper stride values continuation next,
 rewrite_resume_flow parent->rewrite_flow_check(rewrite_empty _ _ system)body=true->rewrite_continuation_flow continuation->
 begin_loop iw parent induction arguments types body lower upper stride values continuation=Returned next->rewrite_control_flow next.
Proof.
 intros parent induction arguments types body lower upper stride values continuation next Parent Body Rest Begin;unfold begin_loop in Begin.
 destruct(_&&_);[|discriminate];destruct(_&&_);[|discriminate];destruct lower,upper,stride;try discriminate;
 destruct(0<?signed_bits iw Index bits1)%Z;[eapply rewrite_enter_loop_flow;eassumption|discriminate].
Qed.
Theorem rewrite_flow_step:forall cfg context control memory next final,
 rewrite_control_flow control->step_thread iw cfg context control memory=Returned(next,final)->rewrite_control_flow next.
Proof.
 intros cfg context[expected types region env continuation|]memory next final Flow Step.
 2:{unfold step_thread in Step;destruct(check_execution_context _ _)as[[]|r| |r|r];discriminate. }
 destruct Flow as[facts[Checked[Models Rest]]].
 destruct(check_execution_context iw context)as[[]|r| |r|r]eqn:Context.
 2-5:unfold step_thread in Step;rewrite Context in Step;discriminate.
 destruct region as[kind ids|instruction following].
 - unfold step_thread in Step;rewrite Context in Step;cbn[bind_execution]in Step;destruct(exit_eqb _ _);[|discriminate];
   destruct(lookup_bindings _ _)as[values|r| |r|r];cbn[bind_execution]in Step;try discriminate;
   destruct(runtime_arguments_check _ _ _);[|discriminate];destruct(resume_continuation _ _ _)as[active|r| |r|r]eqn:Resume;
   cbn[bind_execution]in Step;try discriminate;inversion Step;subst;eapply rewrite_resume_continuation_flow;eassumption.
 - destruct(primitive_instruction instruction)eqn:Primitive.
   + assert(Local:rewrite_local_check _ _ system facts instruction following=true/\rewrite_flow_check(rewrite_update _ _ system facts instruction)following=true).
     {destruct instruction;cbn[primitive_instruction]in Primitive;try discriminate;apply andb_true_iff;exact Checked. }
     destruct Local as[Local Following].
     rewrite(step_thread_primitive_correspondence _ _ _ _ _ _ _ _ _ _ 0 no_nested_runner Primitive Context)in Step.
     destruct(eval_instruction_in_context _ _ _ _ _ _ _ _)as[[actual after]|r| |r|r]eqn:Execute;
     cbn[bind_execution]in Step;try discriminate;inversion Step;subst.
     exists(rewrite_update _ _ system facts instruction);split;[exact Following|];split;[eapply rewrite_update_sound;eassumption|exact Rest].
   + destruct instruction;cbn[primitive_instruction]in Primitive;try discriminate.
     * cbn[rewrite_flow_check]in Checked;repeat rewrite andb_true_iff in Checked;destruct Checked as[[Yes No]Following].
       unfold step_thread in Step;rewrite Context in Step;cbn[bind_execution]in Step;destruct(lookup_scalar _ _)as[condition_value|r| |r|r];
       cbn[bind_execution]in Step;try discriminate;destruct(begin_branch _ _ _ _ _ _ _ _)as[active|r| |r|r]eqn:Begin;
       cbn[bind_execution]in Step;try discriminate;inversion Step;subst;eapply rewrite_begin_branch_flow in Begin;[exact Begin|exact Following|exact Yes|exact No|exact Rest].
     * cbn[rewrite_flow_check]in Checked;apply andb_true_iff in Checked as[Body Following].
       unfold step_thread in Step;rewrite Context in Step;cbn[bind_execution]in Step;destruct(lookup_scalar _ _)as[lo|r| |r|r];
       cbn[bind_execution]in Step;try discriminate;destruct(lookup_scalar _ _)as[hi|r| |r|r];cbn[bind_execution]in Step;try discriminate;
       destruct(lookup_scalar _ _)as[stride|r| |r|r];cbn[bind_execution]in Step;try discriminate;
       destruct(lookup_bindings _ _)as[values|r| |r|r];cbn[bind_execution]in Step;try discriminate;
       destruct(begin_loop _ _ _ _ _ _ _ _ _ _ _)as[active|r| |r|r]eqn:Begin;
       cbn[bind_execution]in Step;try discriminate;inversion Step;subst;eapply rewrite_begin_loop_flow in Begin;[exact Begin|exact Following|exact Body|exact Rest].
Qed.
Theorem rewrite_flow_head_law:forall cfg context control memory,
 rewrite_control_flow control->pure_head_law rule iw cfg context control memory.
Proof.
 intros cfg context[expected types[kind values|instruction next]env continuation|]memory Flow;try exact I.
 destruct Flow as[facts[Checked[Models Rest]]];intros Primitive.
 assert(Local:rewrite_local_check _ _ system facts instruction next=true).
 {destruct instruction;cbn[primitive_instruction]in Primitive;try discriminate;apply andb_true_iff in Checked;exact(proj1 Checked). }
 eapply rewrite_local_sound;eassumption.
Qed.
End Flow.
