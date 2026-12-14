(** Checked source/caller facts construct the actual common-K SSA runtime for
    every admitted caller, including inactive private outputs and empty K. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext FiniteMemory KernelArguments MemoryTotality.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import staging.ReadonlyRegisterProduct base.BoundedBindingDomain staging.ScopedMemberProduct contextual.ContextualAdmission contextual.ContextualPurePrefixFacts
 prefix.PurePrefix mapping.SerialRectangularForm staging.DenseRootExecution staging.DenseMemberAdmission
 staging.DenseMemberCallback staging.DenseOutputSource staging.RegisterProductRegion staging.ScopedRegisterProduct
 readonly.ReadonlyPairedCarriedLoops execution.TerminalValueLoopExecution.
From Kcert.Analyses.staging Require Import DenseMemberRuntime CanonicalRegisterProduct CanonicalProductCompletion CandidateLoopInstruction.
From Kcert.Analyses.staging Require Import GeneralizedPrivateRuntime.
Import ListNotations.

Theorem every_caller_constructs_paired_private_common_ssa : forall iw cfg shape schema parameters base geometry description
 (checked:checked_canonical_product_ssa iw cfg shape schema parameters base geometry description)context values entries arguments memory,
 input_contract_valid iw cfg(map snd parameters)schema values entries->attach_arguments parameters values=Returned arguments->
 launch_context_scope shape context->check_execution_context iw context=Returned tt->
 (0<product_member_count geometry)%nat->memory_initialized_extension(listed_memory entries)memory->
 exists environment private_fuel fuel lower upper stride seed outputs,
 eval_pure_prefix iw context(rectangular_prefix(dense_output_grid description)++product_generated_prefix base geometry description)
  (argument_environment arguments)=Returned environment/\
 environment_absent_above(product_source_bound base geometry)environment/\
 environment(dense_inner_lower(dense_output_inner description))=Some(ScalarBinding(Bits Index lower))/\
 environment(dense_inner_upper(dense_output_inner description))=Some(ScalarBinding(Bits Index upper))/\
 environment(dense_inner_step(dense_output_inner description))=Some(ScalarBinding(Bits Index stride))/\
 lookup_bindings environment[dense_inner_initial(dense_output_inner description)]=Returned[seed]/\
 (2<=private_fuel)%nat/\
 Forall2(register_member_run private_fuel iw(FloatingType Binary32)(Bits Index lower)(Bits Index upper)(Bits Index stride)memory)
  (dense_private_runtime_members(seq 0(product_member_count geometry))base geometry description seed private_fuel iw cfg context environment)outputs/\
 eval_runtime_for fuel iw(repeat(FloatingType Binary32)(product_member_count geometry))
  (ordinary_terminal_loop_body fuel iw cfg context environment(product_common_induction base geometry)
   (map(product_carry_argument base geometry)(seq 0(product_member_count geometry)))
   (repeat(FloatingType Binary32)(product_member_count geometry))
   (scoped_product_region(base+2)%nat(product_member_applications base geometry description)))
  (Bits Index lower)(Bits Index upper)(Bits Index stride)(repeat seed(product_member_count geometry))memory
  =Returned(outputs,memory).
Proof.
 intros iw cfg shape schema parameters base geometry description checked context values entries arguments memory Caller Arguments Scope Context Nonempty Extension.
 set(admitted:=canonical_dense_members _ _ _ _ _ _ _ _ checked).
 destruct(every_caller_constructs_private_runtime_in_initialized_memory _ _ _ _ _ _ _ _ admitted _ _ _ _ memory Caller Arguments Scope Context Nonempty Extension)
  as[environment[fuel[lower[upper[stride[seed[outputs[Prefix[Lower[Upper[Stride[Seed[Ready[Runs Runtime]]]]]]]]]]]]]].
 destruct(product_prefix_executes_for_every_caller _ _ _ _ _ _ _ _(dense_members_prefix _ _ _ _ _ _ _ _ admitted)
  _ _ _ _ Caller Arguments Scope Context)as[root[other[other_upper[other_seed[Root[Generated[Models Remaining]]]]]]].
 assert(Combined:eval_pure_prefix iw context(rectangular_prefix(dense_output_grid description)++product_generated_prefix base geometry description)
  (argument_environment arguments)=Returned other).
 { rewrite pure_prefix_append,Root;cbn[bind_execution];exact Generated. }
 rewrite Prefix in Combined;injection Combined as <-.
 assert(Absent:environment_absent_above(product_source_bound base geometry)environment).
 { eapply admission_fact_ids_bound_absent;[exact(proj1(canonical_prefix_facts_shape _ _ _(canonical_prefix_shape _ _ _ _ _ _ _ _ checked)))|exact Models]. }
 assert(Condition:lookup_scalar environment(base+2)%nat=Returned(Bits(Integer W1)1%Z)).
 { eapply canonical_prefix_flag_lookup;[exact(canonical_prefix_shape _ _ _ _ _ _ _ _ checked)|exact Models]. }
 assert(Bounded:Forall(source_register_member_bounded(product_source_bound base geometry))
  (map(dense_product_source_member base geometry description seed)(seq 0(product_member_count geometry)))).
 { apply Forall_forall;intros member Member;apply in_map_iff in Member as[index[<- Member]].
   apply canonical_private_member_shapeb_sound.
   pose proof(canonical_member_shapes _ _ _ _ _ _ _ _ checked)as Shapes.
   apply forallb_forall with(x:=index)in Shapes;assumption. }
 assert(Readonly:Forall(fun member=>readonly_carried_body(register_member_body member))
  (dense_private_runtime_members(seq 0(product_member_count geometry))base geometry description seed fuel iw cfg context environment)).
 { apply Forall_forall;intros member Member;apply in_map_iff in Member as[index[<- Member]].
   apply source_register_callback_readonly;cbn[dense_product_source_member source_register_region].
   eapply checked_private_member_callback_readonly;[exact(dense_members_admitted _ _ _ _ _ _ _ _ admitted)|exact Member]. }
 exists environment,fuel,(product_member_count geometry+S fuel)%nat,lower,upper,stride,seed,outputs.
 split;[exact Prefix|];split;[exact Absent|];split;[exact Lower|];split;[exact Upper|];split;[exact Stride|];split;[exact Seed|];split;[exact Ready|];split;[exact Runs|].
 eapply canonical_product_constructs_actual_common_loop with(source_fuel:=fuel)(source_loop_fuel:=fuel);[exact Context|exact Bounded|exact Readonly|exact Absent|exact Condition|lia|lia|exact Runtime].
Qed.

From Kcert.Analyses Require Import execution.StructuredFuelTransport.
Theorem completed_identical_instructions_have_identical_results : forall first_fuel second_fuel iw cfg context instruction environment memory first first_memory second second_memory,
 eval_instruction_in_context iw cfg context first_fuel(eval_region_in_context first_fuel iw cfg context)instruction environment memory=Returned(first,first_memory)->
 eval_instruction_in_context iw cfg context second_fuel(eval_region_in_context second_fuel iw cfg context)instruction environment memory=Returned(second,second_memory)->
 first=second/\first_memory=second_memory.
Proof.
 intros first_fuel second_fuel iw cfg context instruction environment memory first first_memory second second_memory First Second.
 pose proof(instruction_budget_transport iw cfg context first_fuel(Nat.max first_fuel second_fuel)
  (eval_region_in_context first_fuel iw cfg context)(eval_region_in_context(Nat.max first_fuel second_fuel)iw cfg context)
  instruction environment memory first first_memory(Nat.le_max_l _ _)
  ltac:(intros expected types body local current outputs final Run;eapply structured_region_budget_transport;[apply Nat.le_max_l|exact Run])First)as FirstLarge.
 pose proof(instruction_budget_transport iw cfg context second_fuel(Nat.max first_fuel second_fuel)
  (eval_region_in_context second_fuel iw cfg context)(eval_region_in_context(Nat.max first_fuel second_fuel)iw cfg context)
  instruction environment memory second second_memory(Nat.le_max_r _ _)
  ltac:(intros expected types body local current outputs final Run;eapply structured_region_budget_transport;[apply Nat.le_max_r|exact Run])Second)as SecondLarge.
 rewrite FirstLarge in SecondLarge;injection SecondLarge as <- <-;split;reflexivity.
Qed.

Theorem every_completed_common_has_actual_private_runs : forall iw cfg shape schema parameters base geometry description
 (checked:checked_canonical_product_ssa iw cfg shape schema parameters base geometry description)context values entries arguments memory
 environment target_fuel common final,
 input_contract_valid iw cfg(map snd parameters)schema values entries->attach_arguments parameters values=Returned arguments->
 launch_context_scope shape context->check_execution_context iw context=Returned tt->(0<product_member_count geometry)%nat->memory_initialized_extension(listed_memory entries)memory->
 eval_pure_prefix iw context(rectangular_prefix(dense_output_grid description)++product_generated_prefix base geometry description)
  (argument_environment arguments)=Returned environment->
 eval_instruction_in_context iw cfg context target_fuel(eval_region_in_context target_fuel iw cfg context)
  (common_product_loop base geometry description)environment memory=Returned(common,final)->
 final=memory/\exists private_fuel lower upper stride seed outputs,
 environment(dense_inner_lower(dense_output_inner description))=Some(ScalarBinding(Bits Index lower))/\
 environment(dense_inner_upper(dense_output_inner description))=Some(ScalarBinding(Bits Index upper))/\
 environment(dense_inner_step(dense_output_inner description))=Some(ScalarBinding(Bits Index stride))/\
 lookup_bindings environment[dense_inner_initial(dense_output_inner description)]=Returned[seed]/\
 (2<=private_fuel)%nat/\
 Forall2(register_member_run private_fuel iw(FloatingType Binary32)(Bits Index lower)(Bits Index upper)(Bits Index stride)memory)
  (dense_private_runtime_members(seq 0(product_member_count geometry))base geometry description seed private_fuel iw cfg context environment)outputs/\
 bind_runtime_values environment(map(product_final_result base geometry)(seq 0(product_member_count geometry)))outputs=Returned common.
Proof.
 intros iw cfg shape schema parameters base geometry description checked context values entries arguments memory environment target_fuel common final
 Caller Arguments Scope Context Nonempty Extension Prefix Execute.
 destruct(every_caller_constructs_paired_private_common_ssa _ _ _ _ _ _ _ _ checked _ _ _ _ memory Caller Arguments Scope Context Nonempty Extension)
  as[generated[private_fuel[common_fuel[lower[upper[stride[seed[outputs[Generated[Absent[Lower[Upper[Stride[Seed[Fuel[Runs Runtime]]]]]]]]]]]]]]]].
 rewrite Prefix in Generated;injection Generated as <-.
 destruct(actual_common_runtime_constructs_instruction base geometry description common_fuel iw cfg context environment memory outputs
  lower upper stride seed Context Lower Upper Stride Seed Absent Runtime)as[local[Constructed Bind]].
 destruct(completed_identical_instructions_have_identical_results common_fuel target_fuel iw cfg context _ environment memory
  local memory common final Constructed Execute)as[-> <-].
 split;[reflexivity|];exists private_fuel,lower,upper,stride,seed,outputs.
 split;[exact Lower|];split;[exact Upper|];split;[exact Stride|];split;[exact Seed|];split;[exact Fuel|];split;[exact Runs|exact Bind].
Qed.
