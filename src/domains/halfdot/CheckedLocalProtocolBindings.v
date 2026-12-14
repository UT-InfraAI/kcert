(** Finite local syntax and actual pure setup supply the numerical seed,
    sticky flag, guard constants, physical lane, and hardware block stride. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome FloatingOps.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import prefix.PurePrefix execution.StructuredEquality halfdot.HalfDotForm halfdot.HalfDotSourceContextTrace halfdot.GuardedHalfDotSyntax halfdot.FP32LocalSyntax mapping.RectangularPrefixBindings correspondence.OwnedOriginalEntryAgreement.
From Kcert.Spec.numerics Require Import HalfDotRuntimeGuards.
From Kcert.Analyses.numerics Require Import GuardedHalfDotFold.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Analyses Require Import execution.ParallelCoordinateExecution.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation half_product_guard_negative_bits := (bounded_product_negative_bits product_cap).
Local Notation half_product_guard_positive_bits := (bounded_product_positive_bits product_cap).
Definition local_true_operation:scalar_operation:=
 {|scalar_instruction:=Constant 1;scalar_operands:=[];scalar_result:=Integer W1;scalar_properties:=[]|}.
Definition local_prefix_instruction_memberb prefix instruction:=existsb(fun actual=>
 if structured_instruction_eq_dec actual instruction then true else false)prefix.
Lemma local_prefix_instruction_memberb_spec:forall prefix instruction,
 local_prefix_instruction_memberb prefix instruction=true<->In instruction prefix.
Proof.
 intros prefix instruction;unfold local_prefix_instruction_memberb;rewrite existsb_exists;split.
 - intros[actual[Member Same]];destruct(structured_instruction_eq_dec actual instruction);[subst;exact Member|discriminate].
 - intros Member;exists instruction;split;[exact Member|destruct(structured_instruction_eq_dec instruction instruction);congruence].
Qed.
Record checked_local_source_protocol syntax induction form ids upper:={
 local_protocol_induction:protocol_induction_id syntax=induction;
 local_protocol_carry:protocol_partial_argument syntax=half_dot_carry(half_dot_suffix form);
 local_protocol_validity:protocol_validity_argument syntax=guarded_dot_valid_carry ids;
 local_protocol_upper:protocol_upper_id syntax=upper;
 local_protocol_body:protocol_local_body syntax=local_fp32_form_region form ids;
 local_protocol_seed:In(FloatingInstruction(protocol_partial_initial syntax)(FloatConstant Binary32 0)[])(protocol_setup syntax);
 local_protocol_true:In(ScalarInstruction(protocol_validity_initial syntax)local_true_operation[])(protocol_setup syntax);
 local_protocol_negative:In(FloatingInstruction(guarded_dot_negative_constant ids)(FloatConstant Binary32 half_product_guard_negative_bits)[])(protocol_setup syntax);
 local_protocol_positive:In(FloatingInstruction(guarded_dot_positive_constant ids)(FloatConstant Binary32 half_product_guard_positive_bits)[])(protocol_setup syntax);
 local_protocol_stride:In(parallel_axis_query GpuBlockDim AxisX(protocol_stride_id syntax))(protocol_setup syntax);
 local_protocol_lane:In(parallel_axis_query GpuThreadId AxisX(protocol_tid_id syntax))(protocol_setup syntax)
}.
Definition certify_local_source_protocol syntax induction form ids upper:option(checked_local_source_protocol syntax induction form ids upper).
Proof.
 destruct(Nat.eqb(protocol_induction_id syntax)induction)eqn:Induction;[|exact None].
 destruct(Nat.eqb(protocol_partial_argument syntax)(half_dot_carry(half_dot_suffix form)))eqn:Carry;[|exact None].
 destruct(Nat.eqb(protocol_validity_argument syntax)(guarded_dot_valid_carry ids))eqn:Validity;[|exact None].
 destruct(Nat.eqb(protocol_upper_id syntax)upper)eqn:Upper;[|exact None].
 destruct(structured_region_equalb(protocol_local_body syntax)(local_fp32_form_region form ids))eqn:Body;[|exact None].
 destruct(local_prefix_instruction_memberb(protocol_setup syntax)(FloatingInstruction(protocol_partial_initial syntax)(FloatConstant Binary32 0)[]))eqn:Seed;[|exact None].
 destruct(local_prefix_instruction_memberb(protocol_setup syntax)(ScalarInstruction(protocol_validity_initial syntax)local_true_operation[]))eqn:True;[|exact None].
 destruct(local_prefix_instruction_memberb(protocol_setup syntax)(FloatingInstruction(guarded_dot_negative_constant ids)(FloatConstant Binary32 half_product_guard_negative_bits)[]))eqn:Negative;[|exact None].
 destruct(local_prefix_instruction_memberb(protocol_setup syntax)(FloatingInstruction(guarded_dot_positive_constant ids)(FloatConstant Binary32 half_product_guard_positive_bits)[]))eqn:Positive;[|exact None].
 destruct(local_prefix_instruction_memberb(protocol_setup syntax)(parallel_axis_query GpuBlockDim AxisX(protocol_stride_id syntax)))eqn:Stride;[|exact None].
 destruct(local_prefix_instruction_memberb(protocol_setup syntax)(parallel_axis_query GpuThreadId AxisX(protocol_tid_id syntax)))eqn:Lane;[|exact None].
 exact(Some{|local_protocol_induction:=proj1(Nat.eqb_eq _ _)Induction;local_protocol_carry:=proj1(Nat.eqb_eq _ _)Carry;
 local_protocol_validity:=proj1(Nat.eqb_eq _ _)Validity;local_protocol_upper:=proj1(Nat.eqb_eq _ _)Upper;
 local_protocol_body:=proj1(structured_region_equalb_spec _ _)Body;
 local_protocol_seed:=proj1(local_prefix_instruction_memberb_spec _ _)Seed;local_protocol_true:=proj1(local_prefix_instruction_memberb_spec _ _)True;
 local_protocol_negative:=proj1(local_prefix_instruction_memberb_spec _ _)Negative;local_protocol_positive:=proj1(local_prefix_instruction_memberb_spec _ _)Positive;
 local_protocol_stride:=proj1(local_prefix_instruction_memberb_spec _ _)Stride;local_protocol_lane:=proj1(local_prefix_instruction_memberb_spec _ _)Lane|}).
Defined.
Theorem actual_pure_floating_constant_binding:forall prefix iw context first final id raw,
 In(FloatingInstruction id(FloatConstant Binary32 raw)[])prefix->
 eval_pure_prefix iw context prefix first=Returned final->final id=Some(FloatingBinding(FloatBits Binary32 raw)).
Proof.
 induction prefix as[|instruction following IH];intros iw context first final id raw Member Run;[contradiction|].
 cbn[eval_pure_prefix]in Run;destruct(eval_pure_instruction iw context instruction first)as[local|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
 destruct Member as[Same|Member];[subst instruction|eapply IH;eassumption].
 unfold eval_pure_instruction in Step;destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution lookup_bindings]in Step;try discriminate.
 unfold eval_floating in Step;cbn[floating_operation_check floating_operation_operands runtime_arguments_check]in Step.
 destruct(floating_raw_validb Binary32 raw)eqn:Valid;cbn[andb bind_execution eval_floating_payload runtime_binding_check floating_operation_result]in Step;try discriminate.
 cbn[floating_format_eqb floating_value_format floating_value_validb]in Step;rewrite Valid in Step;cbn[andb bind_execution]in Step.
 eapply pure_prefix_preserves_existing;[exact Run|eapply bind_fresh_lookup;exact Step].
Qed.
Theorem actual_pure_true_constant_binding:forall prefix iw context first final id,
 In(ScalarInstruction id local_true_operation[])prefix->eval_pure_prefix iw context prefix first=Returned final->
 final id=Some(ScalarBinding(Bits(Integer W1)1)).
Proof.
 induction prefix as[|instruction following IH];intros iw context first final id Member Run;[contradiction|].
 cbn[eval_pure_prefix]in Run;destruct(eval_pure_instruction iw context instruction first)as[local|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
 destruct Member as[Same|Member];[subst instruction|eapply IH;eassumption].
 unfold eval_pure_instruction in Step;destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution lookup_scalars]in Step;try discriminate.
 assert(Constant:eval_scalar iw local_true_operation[]=Returned(Bits(Integer W1)1))by(destruct iw;vm_compute;reflexivity).
 rewrite Constant in Step;cbn[bind_execution]in Step.
 eapply pure_prefix_preserves_existing;[exact Run|eapply bind_fresh_lookup;exact Step].
Qed.
Theorem actual_checked_local_setup_numeric_bindings:forall syntax induction form ids upper
 (checked:checked_local_source_protocol syntax induction form ids upper)iw limits physical first final,
 check_execution_context iw(PhysicalContext limits physical)=Returned tt->
 dim_y(launch_block(context_launch physical))=1->dim_z(launch_block(context_launch physical))=1->
 eval_pure_prefix iw(PhysicalContext limits physical)(protocol_setup syntax)first=Returned final->
 final(protocol_partial_initial syntax)=Some source_half_dot_zero/\
 final(protocol_validity_initial syntax)=Some(guarded_dot_flag_binding true)/\
 final(guarded_dot_negative_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_negative_bits))/\
 final(guarded_dot_positive_constant ids)=Some(FloatingBinding(FloatBits Binary32 half_product_guard_positive_bits))/\
 final(protocol_stride_id syntax)=Some(ScalarBinding(Bits Index(dim_x(launch_block(context_launch physical)))))/\
 final(protocol_tid_id syntax)=Some(ScalarBinding(Bits Index(Z.of_N(context_thread(physical_access_context physical))))).
Proof.
 intros syntax induction form ids upper checked iw limits physical first final Context Y Z History.
 split;[eapply actual_pure_floating_constant_binding;[exact(local_protocol_seed _ _ _ _ _ checked)|exact History]|].
 split;[eapply actual_pure_true_constant_binding;[exact(local_protocol_true _ _ _ _ _ checked)|exact History]|].
 split;[eapply actual_pure_floating_constant_binding;[exact(local_protocol_negative _ _ _ _ _ checked)|exact History]|].
 split;[eapply actual_pure_floating_constant_binding;[exact(local_protocol_positive _ _ _ _ _ checked)|exact History]|].
 split.
 - exact(pure_prefix_axis_binding _ _ _ _ _ _ GpuBlockDim AxisX _ Context(local_protocol_stride _ _ _ _ _ checked)History).
 - pose proof(pure_prefix_axis_binding _ _ _ _ _ _ GpuThreadId AxisX _ Context(local_protocol_lane _ _ _ _ _ checked)History)as Lane.
   destruct(check_physical_execution_context_sound _ _ _ Context)as[Width Valid].
   rewrite(one_dimensional_thread_identity _ _ Valid Y Z)in Lane;exact Lane.
Qed.

End CapacityProductCap.
