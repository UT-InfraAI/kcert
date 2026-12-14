(** Immutable caller/root facts bind both value controls and readonly inputs.
    Empty output domains still receive unconditional typed K controls. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext FiniteMemory KernelArguments.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import contextual.ContextualAdmission execution.IterationControl execution.InferredReadWriteFrames execution.StructuredBindingFrame
 prefix.PurePrefix readonly.ReadonlyViewInference readonly.ReadonlyFixedViews mapping.SerialRectangularForm
 staging.DenseRootExecution staging.DenseMemberAdmission staging.DenseMemberRuntime staging.CanonicalProductCompletion
 staging.DenseOutputSource staging.RegisterProductRegion.
From Kcert.Analyses.staging Require Import ProductValueAdmission.
Import ListNotations.

Lemma returned_singleton_is_known_binding : forall environment id value,
 lookup_bindings environment[id]=Returned[value]->environment id=Some value.
Proof.
 intros environment id value Lookup;cbn[lookup_bindings]in Lookup.
 destruct(environment id)as[binding|]eqn:Known;cbn[bind_execution]in Lookup;try discriminate.
 injection Lookup as <-;reflexivity.
Qed.

Theorem checked_source_root_retains_product_controls : forall iw cfg shape schema parameters base geometry description
 (checked:checked_canonical_product_ssa iw cfg shape schema parameters base geometry description)context values entries arguments
 root environment lower upper stride seed,
 input_contract_valid iw cfg(map snd parameters)schema values entries->attach_arguments parameters values=Returned arguments->
 launch_context_scope shape context->check_execution_context iw context=Returned tt->
 eval_pure_prefix iw context(rectangular_prefix(dense_output_grid description))(argument_environment arguments)=Returned root->
 eval_pure_prefix iw context(product_generated_prefix base geometry description)root=Returned environment->
 environment(dense_inner_lower(dense_output_inner description))=Some(ScalarBinding(Bits Index lower))->
 environment(dense_inner_upper(dense_output_inner description))=Some(ScalarBinding(Bits Index upper))->
 environment(dense_inner_step(dense_output_inner description))=Some(ScalarBinding(Bits Index stride))->
 lookup_bindings environment[dense_inner_initial(dense_output_inner description)]=Returned[seed]->
 root(dense_inner_lower(dense_output_inner description))=Some(ScalarBinding(Bits Index lower))/\
 root(dense_inner_upper(dense_output_inner description))=Some(ScalarBinding(Bits Index upper))/\
 root(dense_inner_step(dense_output_inner description))=Some(ScalarBinding(Bits Index stride))/\
 lookup_bindings root[dense_inner_initial(dense_output_inner description)]=Returned[seed].
Proof.
 intros iw cfg shape schema parameters base geometry description checked context values entries arguments root environment lower upper stride seed
 Caller Arguments Scope Context Prefix Generated Lower Upper Stride Seed.
 set(root_checked:=product_prefix_root _ _ _ _ _ _ _ _(dense_members_prefix _ _ _ _ _ _ _ _
  (canonical_dense_members _ _ _ _ _ _ _ _ checked))).
 destruct(dense_root_controls_from_every_caller _ _ _ _ _ _ root_checked _ _ _ _ Caller Arguments Scope Context)
  as[actual[actual_upper[actual_seed[Actual[Models[ActualLower[ActualUpper[ActualStride[ActualSeed Remaining]]]]]]]]].
 rewrite Prefix in Actual;injection Actual as <-.
 pose proof(pure_prefix_preserves_existing _ _ _ _ _ Generated)as Frame.
 pose proof(Frame _ _ ActualLower)as SameLower;rewrite Lower in SameLower;injection SameLower as LowerEqual;subst lower.
 pose proof(Frame _ _ ActualUpper)as SameUpper;rewrite Upper in SameUpper;injection SameUpper as UpperEqual;subst upper.
 pose proof(Frame _ _ ActualStride)as SameStride;rewrite Stride in SameStride;injection SameStride as StrideEqual;subst stride.
 pose proof(returned_singleton_is_known_binding _ _ _ ActualSeed)as Initial.
 pose proof(Frame _ _ Initial)as SameInitial.
 pose proof(returned_singleton_is_known_binding _ _ _ Seed)as GivenInitial.
 rewrite GivenInitial in SameInitial;injection SameInitial as SeedEqual;subst seed.
 split;[exact ActualLower|];split;[exact ActualUpper|];split;[exact ActualStride|exact ActualSeed].
Qed.

Theorem checked_original_input_views_are_separate_from_stores : forall iw cfg shape schema parameters base geometry description
 (checked:checked_product_value_source iw cfg shape schema parameters base geometry description)context values entries arguments root,
 NoDup(map fst parameters)->input_contract_valid iw cfg(map snd parameters)schema values entries->attach_arguments parameters values=Returned arguments->
 eval_pure_prefix iw context(rectangular_prefix(dense_output_grid description))(argument_environment arguments)=Returned root->
 exists stored,
 lookup_runtime_view root(product_value_store_view description)=Returned stored/\
 fixed_views_store_separateb(product_value_read_views description)root stored=true/\
 forall id,In id(product_value_read_views description)->exists binding,root id=Some binding.
Proof.
 intros iw cfg shape schema parameters base geometry description checked context values entries arguments root Unique Caller Arguments Prefix.
 assert(Parameters:parameter_environment parameters values root).
 { eapply parameter_environment_preserved;[eapply pure_prefix_preserves_existing;exact Prefix|eapply attached_parameter_environment;[exact Unique|exact Arguments]]. }
 set(views:=product_value_read_views description++[product_value_store_view description]).
 assert(Direct:direct_read_view_parametersb parameters views=true)by exact(value_direct_parameters _ _ _ _ _ _ _ _ checked).
 destruct(checked_parameter_read_view iw cfg parameters schema values entries root views(product_value_store_view description)
  Caller Parameters Direct ltac:(unfold views;apply in_or_app;right;cbn;auto))as[stored[destination[Stored[Layout Valid]]]].
 exists stored;split.
 - unfold lookup_runtime_view;rewrite Stored;destruct stored;cbn[runtime_view_layout]in Layout;try discriminate;reflexivity.
 - split.
   + eapply checked_caller_store_separates_inferred_reads with(parameters:=parameters)(schema:=schema)(values:=values)(entries:=entries)
      (writes:=[product_value_store_view description])(write_env:=root)(write:=product_value_store_view description)(destination:=destination);
     try eassumption;[exact(value_caller_separation _ _ _ _ _ _ _ _ checked)|cbn;auto].
   + intros id Member.
     destruct(checked_parameter_read_view iw cfg parameters schema values entries root views id Caller Parameters Direct
      ltac:(unfold views;apply in_or_app;left;exact Member))as[binding[view[Known Remaining]]].
     exists binding;exact Known.
Qed.
