(** * Checked primitive setup makes progress before an owned phase boundary.
    Certificates for each remaining instruction are retained after every actual
    thread step. The following region can contain a separately proved barrier. *)
From Stdlib Require Import Lists.List NArith.NArith Bool.Bool Arith.Arith ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar SequenceAdmission StructuredIR RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext ThreadStep ThreadCorrespondence ThreadRank.
From Kcert.Analyses Require Import contextual.ContextualAdmission readonly.ReadonlyRegion execution.StructuredControlFrame.
Import ListNotations.
Inductive contextual_readonly_primitive_prefix iw scope:admission_facts->list structured_instruction->admission_facts->Type :=
| ReadonlyPrimitivePrefixEnd:forall facts,contextual_readonly_primitive_prefix iw scope facts[]facts
| ReadonlyPrimitivePrefixStep:forall facts instruction instructions final,
    forall checked:contextual_instruction_admission iw scope facts instruction,
    primitive_instruction instruction=true ->readonly_primitiveb instruction=true ->
    contextual_readonly_primitive_prefix iw scope(contextual_instruction_next _ _ _ _ checked)instructions final ->
    contextual_readonly_primitive_prefix iw scope facts(instruction::instructions)final.
Record checked_readonly_primitive_prefix iw scope facts instructions:={
  readonly_primitive_final_facts:admission_facts;
  readonly_primitive_prefix_tree:contextual_readonly_primitive_prefix iw scope facts instructions readonly_primitive_final_facts;
}.
Fixpoint certify_readonly_primitive_prefix iw scope
 (checker:forall facts instruction,option(contextual_instruction_admission iw scope facts instruction))
 facts instructions:option(checked_readonly_primitive_prefix iw scope facts instructions).
Proof.
 destruct instructions as[|instruction instructions].
 - exact(Some{|readonly_primitive_final_facts:=facts;readonly_primitive_prefix_tree:=ReadonlyPrimitivePrefixEnd iw scope facts|}).
 - destruct(primitive_instruction instruction)eqn:Primitive;[|exact None].
   destruct(readonly_primitiveb instruction)eqn:Readonly;[|exact None].
   destruct(checker facts instruction)as[checked|];[|exact None].
   destruct(certify_readonly_primitive_prefix iw scope checker(contextual_instruction_next _ _ _ _ checked)instructions)as[rest|];[|exact None].
   exact(Some{|readonly_primitive_final_facts:=readonly_primitive_final_facts _ _ _ _ rest;
     readonly_primitive_prefix_tree:=ReadonlyPrimitivePrefixStep iw scope facts instruction instructions
       (readonly_primitive_final_facts _ _ _ _ rest)checked Primitive Readonly(readonly_primitive_prefix_tree _ _ _ _ rest)|}).
Defined.
Inductive readonly_primitive_prefix_control iw scope cfg context base final_facts following:thread_control->Prop :=
| ReadonlyPrimitivePrefixControl:forall facts instructions env,
    contextual_readonly_primitive_prefix iw scope facts instructions final_facts ->
    admission_environment_models iw cfg(execution_access_context context)base facts env ->
    readonly_primitive_prefix_control iw scope cfg context base final_facts following
      (ThreadRunning ReturnExit[](fold_right RegionDo following instructions)env FinishThread).
Theorem checked_primitive_prefix_initial :forall iw scope cfg context base facts instructions
  (checked:checked_readonly_primitive_prefix iw scope facts instructions)env following,
  admission_environment_models iw cfg(execution_access_context context)base facts env ->
  readonly_primitive_prefix_control iw scope cfg context base(readonly_primitive_final_facts _ _ _ _ checked)following
    (ThreadRunning ReturnExit[](fold_right RegionDo following instructions)env FinishThread).
Proof. intros;econstructor;[exact(readonly_primitive_prefix_tree _ _ _ _ checked)|exact H]. Qed.
Theorem readonly_primitive_prefix_progress :forall iw scope cfg context base final_facts following control memory,
  scope context ->check_execution_context iw context=Returned tt ->memory_initialized_extension base memory ->
  readonly_primitive_prefix_control iw scope cfg context base final_facts following control ->
  (forall env,control<>ThreadRunning ReturnExit[]following env FinishThread) ->
  exists active,step_thread iw cfg context control memory=Returned(active,memory) /\
    readonly_primitive_prefix_control iw scope cfg context base final_facts following active.
Proof.
 intros iw scope cfg context base final_facts following control memory Scope Context Initialized Cap NotReady.
 destruct Cap as[facts instructions env Tree Models];destruct Tree.
 - exfalso;apply(NotReady env);reflexivity.
 - destruct(contextual_instruction_total _ _ _ _ checked cfg context base env memory
   (N.to_nat(contextual_instruction_budget _ _ _ _ checked))Scope Context Models Initialized(Nat.le_refl _))
   as[local[written[Execute[NextMemory Memory]]]].
   assert(Equal:written=memory)by(eapply readonly_primitive_memory;[exact e0|exact Execute]);subst written.
   exists(ThreadRunning ReturnExit[](fold_right RegionDo following instructions)local FinishThread);split.
   + cbn [fold_right];rewrite(step_thread_primitive_correspondence iw cfg context ReturnExit[] instruction
       (fold_right RegionDo following instructions)env FinishThread memory
       (N.to_nat(contextual_instruction_budget _ _ _ _ checked))
       (eval_region_in_context(N.to_nat(contextual_instruction_budget _ _ _ _ checked))iw cfg context)e Context),Execute;reflexivity.
   + econstructor;[exact Tree|exact NextMemory].
Qed.
Theorem readonly_primitive_prefix_progress_preserves :forall iw scope cfg context base final_facts following control memory active final,
  scope context ->check_execution_context iw context=Returned tt ->memory_initialized_extension base memory ->
  readonly_primitive_prefix_control iw scope cfg context base final_facts following control ->
  (forall env,control<>ThreadRunning ReturnExit[]following env FinishThread) ->
  step_thread iw cfg context control memory=Returned(active,final) ->final=memory /\
  readonly_primitive_prefix_control iw scope cfg context base final_facts following active.
Proof.
 intros iw scope cfg context base final_facts following control memory active final Scope Context Initialized Cap NotReady Step.
 destruct(readonly_primitive_prefix_progress _ _ _ _ _ _ _ _ _ Scope Context Initialized Cap NotReady)as[next[Actual Next]].
 rewrite Step in Actual;inversion Actual;subst;auto.
Qed.
Lemma instruction_weight_is_positive :forall iw instruction,(0<instruction_weight iw instruction)%Z.
Proof.
 intros iw instruction;destruct instruction;cbn[instruction_weight];try lia.
 - pose proof(region_weight_positive iw yes);pose proof(region_weight_positive iw no);pose proof(Z.le_max_l(region_weight iw yes)(region_weight iw no));lia.
 - pose proof(index_span_positive iw);pose proof(region_weight_positive iw body);nia.
Qed.
Lemma prefixed_region_weight_monotone :forall iw instructions following,
 (region_weight iw following<=region_weight iw(fold_right RegionDo following instructions))%Z.
Proof. intros iw instructions;induction instructions;intros following;cbn[fold_right region_weight];[lia|pose proof(IHinstructions following);pose proof(instruction_weight_is_positive iw a);lia]. Qed.
Lemma nonempty_region_prefix_not_self :forall following instruction instructions,
 following<>fold_right RegionDo following(instruction::instructions).
Proof.
 intros following instruction instructions Equal;pose proof(f_equal(region_weight Index64)Equal)as Weight;cbn[fold_right region_weight]in Weight.
 pose proof(prefixed_region_weight_monotone Index64 instructions following);pose proof(instruction_weight_is_positive Index64 instruction);lia.
Qed.
Theorem readonly_primitive_prefix_boundary :forall iw scope cfg context base final_facts following env,
  readonly_primitive_prefix_control iw scope cfg context base final_facts following
    (ThreadRunning ReturnExit[]following env FinishThread) ->
  admission_environment_models iw cfg(execution_access_context context)base final_facts env.
Proof.
 intros iw scope cfg context base final_facts following env Cap;inversion Cap;subst.
 destruct instructions as[|instruction instructions].
 - inversion H1;subst;exact H2.
 - exfalso;apply(nonempty_region_prefix_not_self following instruction instructions);congruence.
Qed.
Theorem readonly_primitive_prefix_control_positive :forall iw scope cfg context base final_facts following control,
  readonly_primitive_prefix_control iw scope cfg context base final_facts following control ->
  control_positive control.
Proof.
 intros iw scope cfg context base final_facts following control Cap;destruct Cap;destruct instructions;cbn[fold_right control_positive];exact I.
Qed.
