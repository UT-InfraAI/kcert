(** The local template keeps checked source SSA roles, the canonical shape
    queries, and the actual zero/true/cap literals used by the arithmetic proof. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding StructuredIR FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Spec.numerics Require Import HalfDotRuntimeGuards.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.FP32LocalSyntax halfdot.GuardedHalfDotSyntax execution.StructuredEquality execution.RuntimeResultReadFrames.
From Kcert.Domains.halfdot Require Import OriginalOperandLocalFactory.
From Kcert.Analyses Require Import execution.ParallelCoordinateExecution.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus.
From Kcert.Domains.halfdot Require Import OriginalParallelSyntax.
Import ListNotations.
Open Scope Z_scope.
From Kcert.Spec.numerics Require Import ParameterizedProductGuards.
Section CapacityProductCap.
Context {product_cap:half_product_cap}.
Local Notation half_product_guard_negative_bits := (bounded_product_negative_bits product_cap).
Local Notation half_product_guard_positive_bits := (bounded_product_positive_bits product_cap).
Definition parallel_true_instruction id:=ScalarInstruction id
 {|scalar_instruction:=Constant 1;scalar_operands:=[];scalar_result:=Integer W1;scalar_properties:=[]|}[].
Definition parallel_source_readset{source iw selector bound}(site:checked_nested_original_half_dot_site source iw selector bound):=
 original_operand_entry_ids(nested_dot_form _ _ _ _ site)++[nested_dot_upper _ _ _ _ site].
Record checked_parallel_local_template source iw selector bound(site:checked_nested_original_half_dot_site source iw selector bound)syntax extra lanes:={
 local_parallel_induction:protocol_induction_id syntax=nested_dot_induction _ _ _ _ site;
 local_parallel_partial_carry:protocol_partial_argument syntax=half_dot_carry(half_dot_suffix(nested_dot_form _ _ _ _ site));
 local_parallel_validity_carry:protocol_validity_argument syntax=guarded_dot_valid_carry(parallel_guard_ids syntax);
 local_parallel_upper:protocol_upper_id syntax=nested_dot_upper _ _ _ _ site;
 local_parallel_partial_seed:protocol_partial_initial syntax=nested_dot_seed _ _ _ _ site;
 local_parallel_body:protocol_local_body syntax=local_fp32_form_region(nested_dot_form _ _ _ _ site)(parallel_guard_ids syntax);
 local_parallel_zero:In(FloatingInstruction(protocol_partial_initial syntax)(FloatConstant Binary32 0)[])(protocol_setup syntax);
 local_parallel_true:In(parallel_true_instruction(protocol_validity_initial syntax))(protocol_setup syntax);
 local_parallel_negative:In(FloatingInstruction(guarded_dot_negative_constant(parallel_guard_ids syntax))
 (FloatConstant Binary32 half_product_guard_negative_bits)[])(protocol_setup syntax);
 local_parallel_positive:In(FloatingInstruction(guarded_dot_positive_constant(parallel_guard_ids syntax))
 (FloatConstant Binary32 half_product_guard_positive_bits)[])(protocol_setup syntax);
 local_parallel_stride_query:In(parallel_axis_query GpuBlockDim AxisX(protocol_stride_id syntax))(protocol_setup syntax);
 local_parallel_tid_query:In(parallel_axis_query GpuThreadId AxisX(protocol_tid_id syntax))(protocol_setup syntax);
 local_parallel_extra_readset:result_ids_disjointb(parallel_source_readset site)(runtime_prefix_result_ids extra)=true;
 local_parallel_lanes_range:0<lanes<scalar_half iw Index
}.
Lemma parallel_lanes_range_checked:forall iw lanes,
 (0<?lanes)&&(lanes<?scalar_half iw Index)=true->0<lanes<scalar_half iw Index.
Proof. intros;apply Bool.andb_true_iff in H as[Low High];apply Z.ltb_lt in Low,High;auto. Qed.
Definition certify_parallel_local_template source iw selector bound(site:checked_nested_original_half_dot_site source iw selector bound)syntax extra lanes:
 option(checked_parallel_local_template source iw selector bound site syntax extra lanes).
Proof.
 destruct(Nat.eq_dec(protocol_induction_id syntax)(nested_dot_induction _ _ _ _ site))as[Induction|Different];[|exact None].
 destruct(Nat.eq_dec(protocol_partial_argument syntax)(half_dot_carry(half_dot_suffix(nested_dot_form _ _ _ _ site))))as[Carry|Different];[|exact None].
 destruct(Nat.eq_dec(protocol_validity_argument syntax)(guarded_dot_valid_carry(parallel_guard_ids syntax)))as[Validity|Different];[|exact None].
 destruct(Nat.eq_dec(protocol_upper_id syntax)(nested_dot_upper _ _ _ _ site))as[Upper|Different];[|exact None].
 destruct(Nat.eq_dec(protocol_partial_initial syntax)(nested_dot_seed _ _ _ _ site))as[Seed|Different];[|exact None].
 destruct(structured_region_eq_dec(protocol_local_body syntax)(local_fp32_form_region(nested_dot_form _ _ _ _ site)(parallel_guard_ids syntax)))as[Body|Different];[|exact None].
 destruct(in_dec structured_instruction_eq_dec(FloatingInstruction(protocol_partial_initial syntax)(FloatConstant Binary32 0)[])(protocol_setup syntax))as[Zero|Missing];[|exact None].
 destruct(in_dec structured_instruction_eq_dec(parallel_true_instruction(protocol_validity_initial syntax))(protocol_setup syntax))as[True|Missing];[|exact None].
 destruct(in_dec structured_instruction_eq_dec(FloatingInstruction(guarded_dot_negative_constant(parallel_guard_ids syntax))
 (FloatConstant Binary32 half_product_guard_negative_bits)[])(protocol_setup syntax))as[Negative|Missing];[|exact None].
 destruct(in_dec structured_instruction_eq_dec(FloatingInstruction(guarded_dot_positive_constant(parallel_guard_ids syntax))
 (FloatConstant Binary32 half_product_guard_positive_bits)[])(protocol_setup syntax))as[Positive|Missing];[|exact None].
 destruct(in_dec structured_instruction_eq_dec(parallel_axis_query GpuBlockDim AxisX(protocol_stride_id syntax))(protocol_setup syntax))as[Stride|Missing];[|exact None].
 destruct(in_dec structured_instruction_eq_dec(parallel_axis_query GpuThreadId AxisX(protocol_tid_id syntax))(protocol_setup syntax))as[Tid|Missing];[|exact None].
 destruct(result_ids_disjointb(parallel_source_readset site)(runtime_prefix_result_ids extra))eqn:Readset;[|exact None].
 destruct((0<?lanes)&&(lanes<?scalar_half iw Index))eqn:Range;[|exact None].
 exact(Some{|local_parallel_induction:=Induction;local_parallel_partial_carry:=Carry;local_parallel_validity_carry:=Validity;
 local_parallel_upper:=Upper;local_parallel_partial_seed:=Seed;local_parallel_body:=Body;
 local_parallel_zero:=Zero;local_parallel_true:=True;local_parallel_negative:=Negative;local_parallel_positive:=Positive;
 local_parallel_stride_query:=Stride;local_parallel_tid_query:=Tid;local_parallel_extra_readset:=Readset;local_parallel_lanes_range:=parallel_lanes_range_checked iw lanes Range|}).
Defined.

End CapacityProductCap.
