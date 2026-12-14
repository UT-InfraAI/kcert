(** * Unconditional dense K controls and seed from source/caller facts.
    These facts hold for empty outputs too: no executed inner source loop is
    used to justify the common K loop that a private product introduces. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission FloatingTransportTotality.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments LaunchContext.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import admission.ArgumentAdmission admission.LoopAdmission admission.AdmissionCertificate
 contextual.ContextualAdmission contextual.ContextualPurePrefixFacts prefix.PurePrefix
 mapping.SerialRectangularForm staging.DenseOutputSource.
Import ListNotations.
Open Scope Z_scope.
Definition derive_dense_root_geometry iw facts reduction:option loop_geometry:=
 match admission_lookup facts(dense_inner_lower reduction),admission_lookup facts(dense_inner_upper reduction),admission_lookup facts(dense_inner_step reduction)with
 |Some(AdmissionIndex lower _),Some(AdmissionIndex _ upper),Some(AdmissionIndex stride _)=>
  let geometry:={|geometry_lower:=lower;geometry_upper_bound:=upper-1;geometry_step:=stride|}in
  if check_loop_geometry iw facts(dense_inner_lower reduction)(dense_inner_upper reduction)(dense_inner_step reduction)geometry
   then Some geometry else None
 |_,_,_=>None end.
Lemma derive_dense_root_geometry_checked : forall iw facts reduction geometry,
 derive_dense_root_geometry iw facts reduction=Some geometry->
 check_loop_geometry iw facts(dense_inner_lower reduction)(dense_inner_upper reduction)(dense_inner_step reduction)geometry=true.
Proof.
 intros iw facts reduction geometry Derived;unfold derive_dense_root_geometry in Derived.
 destruct(admission_lookup facts(dense_inner_lower reduction))as[lower|];[|discriminate].
 destruct lower;try discriminate.
 destruct(admission_lookup facts(dense_inner_upper reduction))as[upper_fact|];[|discriminate].
 destruct upper_fact;try discriminate.
 destruct(admission_lookup facts(dense_inner_step reduction))as[stride_fact|];[|discriminate].
 destruct stride_fact;try discriminate.
 destruct(check_loop_geometry _ _ _ _ _ _)eqn:Checked;[|discriminate].
 injection Derived as <-;exact Checked.
Qed.
Record checked_dense_root_execution iw cfg shape schema parameters description := {
 dense_root_initial_facts:admission_facts;
 dense_root_parameter_facts:derive_parameter_facts iw cfg schema 0 parameters=Some dense_root_initial_facts;
 dense_root_prefix:checked_contextual_pure_prefix_facts iw(launch_context_scope shape)dense_root_initial_facts
  (rectangular_prefix(dense_output_grid description));
 dense_root_geometry:loop_geometry;
 dense_root_geometry_derived:derive_dense_root_geometry iw(contextual_pure_next_facts _ _ _ _ dense_root_prefix)
  (dense_output_inner description)=Some dense_root_geometry;
 dense_root_seed_checked:admission_runtime_operands_check(contextual_pure_next_facts _ _ _ _ dense_root_prefix)
  [dense_inner_initial(dense_output_inner description)][FloatingType Binary32]=true
}.
Definition certify_dense_root_execution iw cfg shape schema parameters description:
 option(checked_dense_root_execution iw cfg shape schema parameters description).
Proof.
 destruct(derive_parameter_facts iw cfg schema 0 parameters)as[facts|]eqn:Facts;[|exact None].
 destruct(certify_launch_pure_prefix iw shape facts(rectangular_prefix(dense_output_grid description)))as[prefix|];[|exact None].
 destruct(derive_dense_root_geometry iw(contextual_pure_next_facts _ _ _ _ prefix)(dense_output_inner description))as[geometry|]eqn:Geometry;[|exact None].
 destruct(admission_runtime_operands_check(contextual_pure_next_facts _ _ _ _ prefix)
  [dense_inner_initial(dense_output_inner description)][FloatingType Binary32])eqn:Seed;[|exact None].
 exact(Some{|dense_root_initial_facts:=facts;dense_root_parameter_facts:=Facts;dense_root_prefix:=prefix;
  dense_root_geometry:=geometry;dense_root_geometry_derived:=Geometry;dense_root_seed_checked:=Seed|}).
Defined.
Theorem dense_root_controls_from_every_caller : forall iw cfg shape schema parameters description
 (checked:checked_dense_root_execution iw cfg shape schema parameters description)context values entries arguments,
 input_contract_valid iw cfg(map snd parameters)schema values entries->attach_arguments parameters values=Returned arguments->
 launch_context_scope shape context->check_execution_context iw context=Returned tt->
 exists environment upper seed,
 eval_pure_prefix iw context(rectangular_prefix(dense_output_grid description))(argument_environment arguments)=Returned environment/\
 admission_environment_models iw cfg(execution_access_context context)(listed_memory entries)
  (contextual_pure_next_facts _ _ _ _(dense_root_prefix _ _ _ _ _ _ checked))environment/\
 environment(dense_inner_lower(dense_output_inner description))=
  Some(ScalarBinding(Bits Index(geometry_lower(dense_root_geometry _ _ _ _ _ _ checked))))/\
 environment(dense_inner_upper(dense_output_inner description))=Some(ScalarBinding(Bits Index upper))/\
 environment(dense_inner_step(dense_output_inner description))=
  Some(ScalarBinding(Bits Index(geometry_step(dense_root_geometry _ _ _ _ _ _ checked))))/\
 lookup_bindings environment[dense_inner_initial(dense_output_inner description)]=Returned[seed]/\
 runtime_arguments_check iw[FloatingType Binary32][seed]=true/\
 0<=geometry_lower(dense_root_geometry _ _ _ _ _ _ checked)<scalar_half iw Index/\
 0<=upper<=geometry_upper_bound(dense_root_geometry _ _ _ _ _ _ checked)/\
 0<geometry_step(dense_root_geometry _ _ _ _ _ _ checked)<scalar_half iw Index/\
 geometry_upper_bound(dense_root_geometry _ _ _ _ _ _ checked)+geometry_step(dense_root_geometry _ _ _ _ _ _ checked)<=scalar_half iw Index.
Proof.
 intros iw cfg shape schema parameters description checked context values entries arguments Caller Arguments Scope Context.
 destruct(contextual_pure_prefix_total _ _ _ _(dense_root_prefix _ _ _ _ _ _ checked)cfg context(listed_memory entries)
  (argument_environment arguments)Scope Context
  ltac:(eapply generated_argument_environment;[exact Caller|exact Arguments|exact(dense_root_parameter_facts _ _ _ _ _ _ checked)]))
  as[environment[Prefix Models]].
 destruct(checked_loop_geometry _ _ _ _ _ _ _ _ _ _
  (derive_dense_root_geometry_checked _ _ _ _(dense_root_geometry_derived _ _ _ _ _ _ checked))Models)
  as[upper[Lower[Upper[Stride[LowerBits[UpperBits[StepBits[LowerRange[UpperRange[StepRange Capacity]]]]]]]]]].
 destruct(admission_runtime_operands_sound _ _ _ _ _ _ _ _(dense_root_seed_checked _ _ _ _ _ _ checked)Models)as[seeds[Seeds Defined]].
 pose proof(defined_runtime_arguments_checked _ _ _ Defined)as Typed.
 pose proof(runtime_arguments_length _ _ _ Typed)as Length.
 destruct seeds as[|seed[|extra rest]];cbn[length]in Length;try lia.
 exists environment,upper,seed;repeat split;try assumption;lia.
Qed.
