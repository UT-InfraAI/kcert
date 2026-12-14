(** * Exact literal specialization of checked physical launch dimensions.
    The hardware launch binding supplies the value. No caller restriction or
    arithmetic relaxation is needed to replace the pure dimension query. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix mapping.RectangularPrefixBindings.
Import ListNotations.
Definition launch_index_constant value : scalar_operation :=
  {|scalar_instruction:=Constant value;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}.
Theorem pure_launch_index_constant_exact : forall iw context result value env,
  check_execution_context iw context=Returned tt -> value_well_formed iw (Bits Index value) ->
  eval_pure_instruction iw context (ScalarInstruction result (launch_index_constant value) []) env=
    bind_fresh env result (ScalarBinding (Bits Index value)).
Proof.
  intros iw context result value env Hcontext Hvalue.
  unfold eval_pure_instruction;rewrite Hcontext;cbn [bind_execution lookup_scalars].
  assert (Hop:validate_scalar_operation iw (launch_index_constant value)=true).
  { unfold validate_scalar_operation;cbn [launch_index_constant scalar_instruction scalar_operands scalar_result scalar_properties
      scalar_shape_check properties_check literal_check];apply (proj2 (value_wfb_spec _ _) Hvalue). }
  unfold eval_scalar;rewrite Hop;cbn [launch_index_constant validate_scalar_operation scalar_instruction scalar_result scalar_operands
    scalar_properties scalar_arguments_check eval_scalar_payload pack_scalar bind_execution].
  unfold make_bits;rewrite (normalize_bits_small _ _ _ Hvalue);reflexivity.
Qed.
Theorem checked_identity_literal_correspondence : forall iw limits context kind result literal env,
  check_execution_context iw (PhysicalContext limits context)=Returned tt ->
  gpu_identity_value context kind AxisX=literal ->
  value_well_formed iw (Bits Index literal) ->
  eval_pure_instruction iw (PhysicalContext limits context) (generated_identity_instruction kind result) env=
    eval_pure_instruction iw (PhysicalContext limits context) (ScalarInstruction result (launch_index_constant literal) []) env.
Proof.
  intros;rewrite (generated_identity_pure_exact _ _ _ _ _ _ H),
    (pure_launch_index_constant_exact _ _ _ _ _ H H1),H0;reflexivity.
Qed.
