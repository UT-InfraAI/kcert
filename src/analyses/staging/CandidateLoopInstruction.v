(** Construct the real common-loop instruction and its result environment from
    the already-derived ordinary SSA runtime. Fresh results follow from actual
    generated IDs and complete caller/prefix facts. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext FiniteMemory KernelArguments ThreadStep ThreadCorrespondence.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import contextual.ContextualAdmission prefix.PurePrefix mapping.SerialRectangularForm execution.ScopedPairedRegion execution.TerminalValueLoopExecution execution.ScopedReadonlyLoopFusion
 staging.DenseOutputSource staging.RegisterProductRegion staging.ScopedMemberProduct.
From Kcert.Analyses.staging Require Import DenseMemberRuntime CanonicalRegisterProduct CanonicalProductCompletion.
Import ListNotations.

Lemma repeated_operand_readback : forall count environment id seed,
 lookup_bindings environment[id]=Returned[seed]->
 lookup_bindings environment(repeat id count)=Returned(repeat seed count).
Proof.
 induction count as[|count IH];intros environment id seed Seed;[reflexivity|].
 cbn[lookup_bindings]in Seed;destruct(environment id)as[binding|]eqn:Binding;cbn[bind_execution]in Seed;try discriminate.
 injection Seed as Equal;subst binding;cbn[repeat lookup_bindings];rewrite Binding;cbn[bind_execution];rewrite(IH environment id seed ltac:(cbn[lookup_bindings];rewrite Binding;reflexivity));reflexivity.
Qed.

Theorem runtime_constructs_for_instruction : forall fuel iw cfg context lower upper stride induction arguments initial results types body
 environment memory outputs final lower_bits upper_bits stride_bits values,
 check_execution_context iw context=Returned tt->
 environment lower=Some(ScalarBinding(Bits Index lower_bits))->
 environment upper=Some(ScalarBinding(Bits Index upper_bits))->
 environment stride=Some(ScalarBinding(Bits Index stride_bits))->
 lookup_bindings environment initial=Returned values->
 length arguments=length types->length results=length types->
 NoDup results->(forall id,In id results->environment id=None)->
 eval_runtime_for fuel iw types(ordinary_terminal_loop_body fuel iw cfg context environment induction arguments types body)
  (Bits Index lower_bits)(Bits Index upper_bits)(Bits Index stride_bits)values memory=Returned(outputs,final)->
 exists local,eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
  (ForInstruction lower upper stride induction arguments initial results types body)environment memory=Returned(local,final)/\
 bind_runtime_values environment results outputs=Returned local.
Proof.
 intros fuel iw cfg context lower upper stride induction arguments initial results types body environment memory outputs final
 lower_bits upper_bits stride_bits values Context Lower Upper Stride Initial Arguments Results Unique Fresh Runtime.
 assert(Length:length results=length outputs)by(rewrite Results;eapply runtime_arguments_length;eapply eval_runtime_for_result_typed;exact Runtime).
 destruct(runtime_fresh_results_complete results environment outputs Unique Fresh Length)as[local Bind].
 exists local;split;[|exact Bind].
 unfold eval_instruction_in_context;rewrite Context;cbn[bind_execution].
 unfold lookup_scalar;rewrite Lower;cbn[bind_execution];rewrite Upper;cbn[bind_execution];rewrite Stride;cbn[bind_execution].
 rewrite Initial;cbn[bind_execution];rewrite Arguments,Results,!Nat.eqb_refl;cbn[bind_execution].
 change(bind_execution(eval_runtime_for fuel iw types(ordinary_terminal_loop_body fuel iw cfg context environment induction arguments types body)
  (Bits Index lower_bits)(Bits Index upper_bits)(Bits Index stride_bits)values memory)
  (fun '(returned,written)=>bind_execution(bind_runtime_values environment results returned)(fun after=>Returned(after,written)))=Returned(local,final)).
 rewrite Runtime;cbn[bind_execution];rewrite Bind;reflexivity.
Qed.

Definition common_product_loop base geometry description:=
 let inner:=dense_output_inner description in let members:=seq 0(product_member_count geometry)in
 ForInstruction(dense_inner_lower inner)(dense_inner_upper inner)(dense_inner_step inner)(product_common_induction base geometry)
  (map(product_carry_argument base geometry)members)(repeat(dense_inner_initial inner)(product_member_count geometry))
  (map(product_final_result base geometry)members)(repeat(FloatingType Binary32)(product_member_count geometry))
  (scoped_product_region(base+2)%nat(product_member_applications base geometry description)).
Lemma canonical_final_ids_unique : forall base geometry,
 NoDup(map(product_final_result base geometry)(seq 0(product_member_count geometry))).
Proof.
 intros;apply injective_nat_map_nodup;[intros;unfold product_final_result in H;lia|apply seq_NoDup].
Qed.

Theorem actual_common_runtime_constructs_instruction : forall base geometry description fuel iw cfg context environment memory outputs
 lower upper stride seed,
 check_execution_context iw context=Returned tt->
 environment(dense_inner_lower(dense_output_inner description))=Some(ScalarBinding(Bits Index lower))->
 environment(dense_inner_upper(dense_output_inner description))=Some(ScalarBinding(Bits Index upper))->
 environment(dense_inner_step(dense_output_inner description))=Some(ScalarBinding(Bits Index stride))->
 lookup_bindings environment[dense_inner_initial(dense_output_inner description)]=Returned[seed]->
 (forall id,(product_source_bound base geometry<=id)%nat->environment id=None)->
 eval_runtime_for fuel iw(repeat(FloatingType Binary32)(product_member_count geometry))
  (ordinary_terminal_loop_body fuel iw cfg context environment(product_common_induction base geometry)
   (map(product_carry_argument base geometry)(seq 0(product_member_count geometry)))
   (repeat(FloatingType Binary32)(product_member_count geometry))
   (scoped_product_region(base+2)%nat(product_member_applications base geometry description)))
  (Bits Index lower)(Bits Index upper)(Bits Index stride)(repeat seed(product_member_count geometry))memory=Returned(outputs,memory)->
 exists local,eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
  (common_product_loop base geometry description)environment memory=Returned(local,memory)/\
 bind_runtime_values environment(map(product_final_result base geometry)(seq 0(product_member_count geometry)))outputs=Returned local.
Proof.
 intros base geometry description fuel iw cfg context environment memory outputs lower upper stride seed Context Lower Upper Stride Seed Absent Runtime.
 unfold common_product_loop.
 eapply runtime_constructs_for_instruction;[exact Context|exact Lower|exact Upper|exact Stride|
 apply repeated_operand_readback;exact Seed|rewrite length_map,length_seq,repeat_length;reflexivity|
 rewrite length_map,length_seq,repeat_length;reflexivity|apply canonical_final_ids_unique| |exact Runtime].
 intros id Member;apply in_map_iff in Member as[index[<- Member]].
 apply Absent;unfold product_final_result;lia.
Qed.


Theorem every_caller_constructs_actual_common_instruction : forall iw cfg shape schema parameters base geometry description
 (checked:checked_canonical_product_ssa iw cfg shape schema parameters base geometry description)context values entries arguments,
 input_contract_valid iw cfg(map snd parameters)schema values entries->attach_arguments parameters values=Returned arguments->
 launch_context_scope shape context->check_execution_context iw context=Returned tt->
 (0<product_member_count geometry)%nat->
 exists environment fuel outputs local,
 eval_pure_prefix iw context(rectangular_prefix(dense_output_grid description)++product_generated_prefix base geometry description)
  (argument_environment arguments)=Returned environment/\
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
  (common_product_loop base geometry description)environment(listed_memory entries)=Returned(local,listed_memory entries)/\
 bind_runtime_values environment(map(product_final_result base geometry)(seq 0(product_member_count geometry)))outputs=Returned local.
Proof.
 intros iw cfg shape schema parameters base geometry description checked context values entries arguments Caller Arguments Scope Context Nonempty.
 destruct(every_caller_constructs_actual_common_ssa _ _ _ _ _ _ _ _ checked _ _ _ _ Caller Arguments Scope Context Nonempty)
  as[environment[fuel[lower[upper[stride[seed[outputs[Prefix[Absent[Lower[Upper[Stride[Seed Runtime]]]]]]]]]]]]].
 destruct(actual_common_runtime_constructs_instruction base geometry description fuel iw cfg context environment(listed_memory entries)outputs
  lower upper stride seed Context Lower Upper Stride Seed Absent Runtime)as[local[Execute Bind]].
 exists environment,fuel,outputs,local;auto.
Qed.

Theorem every_caller_constructs_common_thread_prefix : forall iw cfg shape schema parameters base geometry description
 (checked:checked_canonical_product_ssa iw cfg shape schema parameters base geometry description)context values entries arguments,
 input_contract_valid iw cfg(map snd parameters)schema values entries->attach_arguments parameters values=Returned arguments->
 launch_context_scope shape context->check_execution_context iw context=Returned tt->
 (0<product_member_count geometry)%nat->
 exists environment outputs local,
 eval_pure_prefix iw context(rectangular_prefix(dense_output_grid description)++product_generated_prefix base geometry description)
  (argument_environment arguments)=Returned environment/\
 bind_runtime_values environment(map(product_final_result base geometry)(seq 0(product_member_count geometry)))outputs=Returned local/\
 forall expected types following continuation,
 thread_execution iw cfg context
  (ThreadRunning expected types(RegionDo(common_product_loop base geometry description)following)environment continuation)(listed_memory entries)
  (ThreadRunning expected types following local continuation)(listed_memory entries).
Proof.
 intros iw cfg shape schema parameters base geometry description checked context values entries arguments Caller Arguments Scope Context Nonempty.
 destruct(every_caller_constructs_actual_common_instruction _ _ _ _ _ _ _ _ checked _ _ _ _ Caller Arguments Scope Context Nonempty)
  as[environment[fuel[outputs[local[Prefix[Execute Bind]]]]]].
 exists environment,outputs,local;split;[exact Prefix|];split;[exact Bind|].
 intros expected types following continuation;unfold common_product_loop in Execute|-*.
 eapply actual_terminal_loop_evaluation_has_thread_prefix;[exact Context|exact Execute].
Qed.
