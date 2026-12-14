(** Actual ordinary private-loop completion constructs the ordered product
    runtime. No preselected output or finite caller result is a premise. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext FiniteMemory KernelArguments MemoryTotality.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import admission.LoopAdmission contextual.ContextualAdmission prefix.PurePrefix mapping.SerialRectangularForm staging.DenseRootExecution execution.TerminalValueLoopExecution readonly.ReadonlyPairedCarriedLoops readonly.ReadonlyValueRegion readonly.ReadonlyRegion readonly.ReadonlyTerminalLoopSafety
 staging.DenseMemberAdmission staging.DenseMemberCallback staging.DenseOutputSource staging.RegisterProductRegion
 staging.ScopedRegisterProduct staging.ReadonlyRegisterProduct.
Import ListNotations.

Theorem completed_instruction_has_actual_runtime : forall fuel iw cfg context lower upper stride induction arguments initial results types body
 environment memory local final lower_bits upper_bits stride_bits values,
 check_execution_context iw context=Returned tt->
 environment lower=Some(ScalarBinding(Bits Index lower_bits))->
 environment upper=Some(ScalarBinding(Bits Index upper_bits))->
 environment stride=Some(ScalarBinding(Bits Index stride_bits))->
 lookup_bindings environment initial=Returned values->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
  (ForInstruction lower upper stride induction arguments initial results types body)environment memory=Returned(local,final)->
 exists returned,
 eval_runtime_for fuel iw types(ordinary_terminal_loop_body fuel iw cfg context environment induction arguments types body)
  (Bits Index lower_bits)(Bits Index upper_bits)(Bits Index stride_bits)values memory=Returned(returned,final)/\
 bind_runtime_values environment results returned=Returned local.
Proof.
 intros fuel iw cfg context lower upper stride induction arguments initial results types body environment memory local final
 lower_bits upper_bits stride_bits values Context Lower Upper Stride Initial Execute.
 unfold eval_instruction_in_context in Execute;rewrite Context in Execute;cbn[bind_execution]in Execute.
 unfold lookup_scalar in Execute;rewrite Lower in Execute;cbn[bind_execution]in Execute;rewrite Upper in Execute;
 cbn[bind_execution]in Execute;rewrite Stride in Execute;cbn[bind_execution]in Execute.
 rewrite Initial in Execute;cbn[bind_execution]in Execute.
 destruct(Nat.eqb(length arguments)(length types)&&Nat.eqb(length results)(length types));[|discriminate].
 unfold bind_instruction_results in Execute.
 change(bind_execution(eval_runtime_for fuel iw types(ordinary_terminal_loop_body fuel iw cfg context environment induction arguments types body)
  (Bits Index lower_bits)(Bits Index upper_bits)(Bits Index stride_bits)values memory)
  (fun '(returned,written)=>bind_execution(bind_runtime_values environment results returned)(fun after=>Returned(after,written)))=Returned(local,final))in Execute.
 destruct(eval_runtime_for fuel iw types(ordinary_terminal_loop_body fuel iw cfg context environment induction arguments types body)
  (Bits Index lower_bits)(Bits Index upper_bits)(Bits Index stride_bits)values memory)as[[returned written]|reason| |reason|reason]eqn:Run;
 cbn[bind_execution]in Execute;try discriminate.
 destruct(bind_runtime_values environment results returned)as[after|reason| |reason|reason]eqn:Bind;
 cbn[bind_execution]in Execute;try discriminate.
 injection Execute as <- <-;exists returned;split;[reflexivity|exact Bind].
Qed.

Definition dense_product_source_member base geometry description seed member:source_register_member:=
 {|source_register_induction:=dense_inner_induction(dense_output_inner description);
 source_register_argument:=product_private_input base geometry;
 source_register_region:=dense_member_callback description(product_member_controls base geometry member);
 source_register_seed:=seed;source_register_operand:=product_carry_argument base geometry member;
 source_register_result:=product_callback_result base geometry member|}.

Theorem completed_private_loop_has_register_run : forall base geometry description member seed fuel iw cfg context environment memory local
 lower upper stride,
 check_execution_context iw context=Returned tt->
 environment(dense_inner_lower(dense_output_inner description))=Some(ScalarBinding(Bits Index lower))->
 environment(dense_inner_upper(dense_output_inner description))=Some(ScalarBinding(Bits Index upper))->
 environment(dense_inner_step(dense_output_inner description))=Some(ScalarBinding(Bits Index stride))->
 lookup_bindings environment[dense_inner_initial(dense_output_inner description)]=Returned[seed]->
 eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
  (private_member_loop base geometry description member)environment memory=Returned(local,memory)->
 exists output,register_member_run fuel iw(FloatingType Binary32)(Bits Index lower)(Bits Index upper)(Bits Index stride)memory
  (source_register_runtime_member fuel iw cfg context environment(FloatingType Binary32)
   (dense_product_source_member base geometry description seed member))output.
Proof.
 intros base geometry description member seed fuel iw cfg context environment memory local lower upper stride
 Context Lower Upper Stride Seed Execute.
 unfold private_member_loop in Execute.
 destruct(completed_instruction_has_actual_runtime fuel iw cfg context _ _ _ _ _ _ _ _ _ environment memory local memory lower upper stride [seed]
  Context Lower Upper Stride Seed Execute)as[returned[Run Bind]].
 destruct(typed_single_register_value _ _ _ (eval_runtime_for_result_typed _ _ _ _ _ _ _ _ _ _ _ Run))as[output ->].
 exists output,memory;exact Run.
Qed.

Theorem completed_private_family_has_register_runs : forall members base geometry description seed fuel iw cfg context environment memory
 lower upper stride,
 check_execution_context iw context=Returned tt->
 environment(dense_inner_lower(dense_output_inner description))=Some(ScalarBinding(Bits Index lower))->
 environment(dense_inner_upper(dense_output_inner description))=Some(ScalarBinding(Bits Index upper))->
 environment(dense_inner_step(dense_output_inner description))=Some(ScalarBinding(Bits Index stride))->
 lookup_bindings environment[dense_inner_initial(dense_output_inner description)]=Returned[seed]->
 (forall member,In member members->exists local,
  eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
   (private_member_loop base geometry description member)environment memory=Returned(local,memory))->
 exists outputs,Forall2(register_member_run fuel iw(FloatingType Binary32)(Bits Index lower)(Bits Index upper)(Bits Index stride)memory)
  (map(fun member=>source_register_runtime_member fuel iw cfg context environment(FloatingType Binary32)
   (dense_product_source_member base geometry description seed member))members)outputs.
Proof.
 induction members as[|member members IH];intros base geometry description seed fuel iw cfg context environment memory lower upper stride
 Context Lower Upper Stride Seed Complete.
 - exists[];constructor.
 - destruct(Complete member ltac:(cbn;auto))as[local Execute].
   destruct(completed_private_loop_has_register_run base geometry description member seed fuel iw cfg context environment memory local lower upper stride
    Context Lower Upper Stride Seed Execute)as[output Run].
   destruct(IH base geometry description seed fuel iw cfg context environment memory lower upper stride
    Context Lower Upper Stride Seed ltac:(intros id Member;apply Complete;cbn;auto))as[outputs Runs].
   exists(output::outputs);constructor;assumption.
Qed.

Lemma checked_private_member_callback_readonly : forall iw shape facts base geometry description members
 (checked:admitted_private_members iw shape facts base geometry description members)member,
 In member members->readonly_regionb(dense_member_callback description(product_member_controls base geometry member))=true.
Proof.
 intros iw shape facts base geometry description members checked.
 induction checked as[|head members first rest IH];intros member Member;[contradiction|].
 cbn in Member;destruct Member as[<-|Member].
 - exact(readonly_value_effect _ _ _ _ _ _(terminal_loop_body_checked _ _ _ _ _ _ _ _ _ _ _ _ first)).
 - apply IH;exact Member.
Qed.

Lemma dense_runtime_member_seeds : forall members base geometry description seed fuel iw cfg context environment,
 map register_member_seed(map(fun member=>source_register_runtime_member fuel iw cfg context environment(FloatingType Binary32)
  (dense_product_source_member base geometry description seed member))members)=repeat seed(length members).
Proof. induction members;intros;cbn;[reflexivity|f_equal;apply IHmembers]. Qed.

Definition dense_private_runtime_members members base geometry description seed fuel iw cfg context environment:=
 map(fun member=>source_register_runtime_member fuel iw cfg context environment(FloatingType Binary32)
  (dense_product_source_member base geometry description seed member))members.

Theorem every_caller_constructs_ordered_private_runtime : forall iw cfg shape schema parameters base geometry description
 (checked:checked_dense_member_execution iw cfg shape schema parameters base geometry description)context values entries arguments,
 input_contract_valid iw cfg(map snd parameters)schema values entries->attach_arguments parameters values=Returned arguments->
 launch_context_scope shape context->check_execution_context iw context=Returned tt->
 (0<product_member_count geometry)%nat->
 exists environment fuel lower upper stride seed outputs,
 eval_pure_prefix iw context(rectangular_prefix(dense_output_grid description)++product_generated_prefix base geometry description)
  (argument_environment arguments)=Returned environment/\
 environment(dense_inner_lower(dense_output_inner description))=Some(ScalarBinding(Bits Index lower))/\
 environment(dense_inner_upper(dense_output_inner description))=Some(ScalarBinding(Bits Index upper))/\
 environment(dense_inner_step(dense_output_inner description))=Some(ScalarBinding(Bits Index stride))/\
 lookup_bindings environment[dense_inner_initial(dense_output_inner description)]=Returned[seed]/\
 (2<=fuel)%nat/\
 Forall2(register_member_run fuel iw(FloatingType Binary32)(Bits Index lower)(Bits Index upper)(Bits Index stride)(listed_memory entries))
  (dense_private_runtime_members(seq 0(product_member_count geometry))base geometry description seed fuel iw cfg context environment)outputs/\
 eval_runtime_for fuel iw(repeat(FloatingType Binary32)(product_member_count geometry))
  (register_product_body iw(FloatingType Binary32)
   (dense_private_runtime_members(seq 0(product_member_count geometry))base geometry description seed fuel iw cfg context environment))
  (Bits Index lower)(Bits Index upper)(Bits Index stride)(repeat seed(product_member_count geometry))(listed_memory entries)
  =Returned(outputs,listed_memory entries).
Proof.
 intros iw cfg shape schema parameters base geometry description checked context values entries arguments Caller Arguments Scope Context Nonempty.
 destruct(product_prefix_executes_for_every_caller _ _ _ _ _ _ _ _(dense_members_prefix _ _ _ _ _ _ _ _ checked)
  _ _ _ _ Caller Arguments Scope Context)as[root[environment[upper[seed[Prefix[Generated[Models[Frame[Lower[Upper[Stride[Seed Typed]]]]]]]]]]]].
 assert(PrefixCombined:eval_pure_prefix iw context(rectangular_prefix(dense_output_grid description)++product_generated_prefix base geometry description)
  (argument_environment arguments)=Returned environment).
 { rewrite pure_prefix_append,Prefix;cbn[bind_execution];exact Generated. }
 set(fuel:=S(S(private_members_budget _ _ _ _ _ _ _(dense_members_admitted _ _ _ _ _ _ _ _ checked)))).
 assert(Complete:forall member,(member<product_member_count geometry)%nat->exists local,
  eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)
   (private_member_loop base geometry description member)environment(listed_memory entries)=Returned(local,listed_memory entries)).
 { intros member Member;eapply(every_checked_private_member_completes _ _ _ _ _ _ _
    (dense_members_admitted _ _ _ _ _ _ _ _ checked)member cfg context(listed_memory entries)environment(listed_memory entries)fuel).
   - apply in_seq;lia.
   - exact Scope.
   - exact Context.
   - exact Models.
   - apply memory_initialized_extension_refl.
   - unfold fuel;lia. }
 set(lower:=geometry_lower(dense_root_geometry _ _ _ _ _ _(product_prefix_root _ _ _ _ _ _ _ _
  (dense_members_prefix _ _ _ _ _ _ _ _ checked)))).
 set(stride:=geometry_step(dense_root_geometry _ _ _ _ _ _(product_prefix_root _ _ _ _ _ _ _ _
  (dense_members_prefix _ _ _ _ _ _ _ _ checked)))).
 destruct(completed_private_family_has_register_runs(seq 0(product_member_count geometry))base geometry description seed fuel iw cfg context
  environment(listed_memory entries)lower upper stride Context Lower Upper Stride Seed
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
  fuel iw(FloatingType Binary32)(Bits Index lower)(Bits Index upper)(Bits Index stride)(listed_memory entries)outputs
  ltac:(intro Empty;rewrite Empty in Count;cbn in Count;lia)Readonly Runs)as Product.
 rewrite Count in Product.
 unfold dense_private_runtime_members in Product at 2.
 rewrite dense_runtime_member_seeds,length_seq in Product;exact Product.
Qed.
