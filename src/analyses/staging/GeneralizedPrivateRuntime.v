(** Actual ordinary private-loop completion constructs the ordered product
    runtime. No preselected output or finite caller result is a premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext FiniteMemory KernelArguments MemoryTotality.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import admission.LoopAdmission contextual.ContextualAdmission prefix.PurePrefix mapping.SerialRectangularForm staging.DenseRootExecution execution.TerminalValueLoopExecution readonly.ReadonlyPairedCarriedLoops readonly.ReadonlyValueRegion readonly.ReadonlyRegion readonly.ReadonlyTerminalLoopSafety
 staging.DenseMemberAdmission staging.DenseMemberRuntime staging.DenseMemberCallback staging.DenseOutputSource staging.RegisterProductRegion
 staging.ScopedRegisterProduct staging.ReadonlyRegisterProduct.
Import ListNotations.

Theorem every_caller_constructs_private_runtime_in_initialized_memory : forall iw cfg shape schema parameters base geometry description
 (checked:checked_dense_member_execution iw cfg shape schema parameters base geometry description)context values entries arguments memory,
 input_contract_valid iw cfg(map snd parameters)schema values entries->attach_arguments parameters values=Returned arguments->
 launch_context_scope shape context->check_execution_context iw context=Returned tt->
 (0<product_member_count geometry)%nat->memory_initialized_extension(listed_memory entries)memory->
 exists environment fuel lower upper stride seed outputs,
 eval_pure_prefix iw context(rectangular_prefix(dense_output_grid description)++product_generated_prefix base geometry description)
  (argument_environment arguments)=Returned environment/\
 environment(dense_inner_lower(dense_output_inner description))=Some(ScalarBinding(Bits Index lower))/\
 environment(dense_inner_upper(dense_output_inner description))=Some(ScalarBinding(Bits Index upper))/\
 environment(dense_inner_step(dense_output_inner description))=Some(ScalarBinding(Bits Index stride))/\
 lookup_bindings environment[dense_inner_initial(dense_output_inner description)]=Returned[seed]/\
 (2<=fuel)%nat/\
 Forall2(register_member_run fuel iw(FloatingType Binary32)(Bits Index lower)(Bits Index upper)(Bits Index stride)memory)
  (dense_private_runtime_members(seq 0(product_member_count geometry))base geometry description seed fuel iw cfg context environment)outputs/\
 eval_runtime_for fuel iw(repeat(FloatingType Binary32)(product_member_count geometry))
  (register_product_body iw(FloatingType Binary32)
   (dense_private_runtime_members(seq 0(product_member_count geometry))base geometry description seed fuel iw cfg context environment))
  (Bits Index lower)(Bits Index upper)(Bits Index stride)(repeat seed(product_member_count geometry))memory
  =Returned(outputs,memory).
Proof.
 intros iw cfg shape schema parameters base geometry description checked context values entries arguments memory Caller Arguments Scope Context Nonempty Extension.
 destruct(product_prefix_executes_for_every_caller _ _ _ _ _ _ _ _(dense_members_prefix _ _ _ _ _ _ _ _ checked)
  _ _ _ _ Caller Arguments Scope Context)as[root[environment[upper[seed[Prefix[Generated[Models[Frame[Lower[Upper[Stride[Seed Typed]]]]]]]]]]]].
 assert(PrefixCombined:eval_pure_prefix iw context(rectangular_prefix(dense_output_grid description)++product_generated_prefix base geometry description)
  (argument_environment arguments)=Returned environment).
 { rewrite pure_prefix_append,Prefix;cbn[bind_execution];exact Generated. }
 set(fuel:=S(S(private_members_budget _ _ _ _ _ _ _(dense_members_admitted _ _ _ _ _ _ _ _ checked)))).
 assert(Complete:forall member,(member<product_member_count geometry)%nat->exists local,
  eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
   (private_member_loop base geometry description member)environment memory=Returned(local,memory)).
 { intros member Member;eapply(every_checked_private_member_completes _ _ _ _ _ _ _
    (dense_members_admitted _ _ _ _ _ _ _ _ checked)member cfg context(listed_memory entries)environment memory fuel).
   - apply in_seq;lia.
   - exact Scope.
   - exact Context.
   - exact Models.
   - exact Extension.
   - unfold fuel;lia. }
 set(lower:=geometry_lower(dense_root_geometry _ _ _ _ _ _(product_prefix_root _ _ _ _ _ _ _ _
  (dense_members_prefix _ _ _ _ _ _ _ _ checked)))).
 set(stride:=geometry_step(dense_root_geometry _ _ _ _ _ _(product_prefix_root _ _ _ _ _ _ _ _
  (dense_members_prefix _ _ _ _ _ _ _ _ checked)))).
 destruct(completed_private_family_has_register_runs(seq 0(product_member_count geometry))base geometry description seed fuel iw cfg context
  environment memory lower upper stride Context Lower Upper Stride Seed
  ltac:(intros member Member;apply Complete;apply in_seq in Member;lia))as[outputs Runs].
 assert(Readonly:Forall(fun member=>readonly_carried_body(register_member_body member))
  (dense_private_runtime_members(seq 0(product_member_count geometry))base geometry description seed fuel iw cfg context environment)).
 { apply Forall_forall;intros member Member.
   apply in_map_iff in Member as[index[<- Member]].
   apply source_register_callback_readonly;cbn[dense_product_source_member source_register_region].
   eapply checked_private_member_callback_readonly;[exact(dense_members_admitted _ _ _ _ _ _ _ _ checked)|exact Member]. }
 assert(Count:length(dense_private_runtime_members(seq 0(product_member_count geometry))base geometry description seed fuel iw cfg context environment)=product_member_count geometry)
  by(unfold dense_private_runtime_members;rewrite length_map,length_seq;reflexivity).
 exists environment,fuel,lower,upper,stride,seed,outputs;split;[exact PrefixCombined|];
 split;[exact Lower|];split;[exact Upper|];split;[exact Stride|];split;[exact Seed|];split;[unfold fuel;lia|];split;[exact Runs|].
 pose proof(register_product_exact_ordered_evaluation
  (dense_private_runtime_members(seq 0(product_member_count geometry))base geometry description seed fuel iw cfg context environment)
  fuel iw(FloatingType Binary32)(Bits Index lower)(Bits Index upper)(Bits Index stride)memory outputs
  ltac:(intro Empty;rewrite Empty in Count;cbn in Count;lia)Readonly Runs)as Product.
 rewrite Count in Product.
 unfold dense_private_runtime_members in Product at 2.
 rewrite dense_runtime_member_seeds,length_seq in Product;exact Product.
Qed.
