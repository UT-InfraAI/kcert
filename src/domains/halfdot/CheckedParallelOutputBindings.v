(** Finite setup checks bind exact leader literals to actual SSA values. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding StructuredIR ExecutionOutcome FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix execution.IterationFootprints prefix.ConstantPrefixBindings.
From Kcert.Domains.halfdot Require Import CheckedLocalProtocolBindings CanonicalOutputSyntax.
From Kcert.Domains.halfdot Require Import LeaderDecodedLoop.
From Kcert.Analyses Require Import halfdot.LeaderFlags.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
Import ListNotations.
Open Scope Z_scope.
Definition parallel_output_one_operation:scalar_operation:=
 {|scalar_instruction:=Constant 1;scalar_operands:=[];scalar_result:=Integer W32;scalar_properties:=[]|}.
Record checked_parallel_output_bindings iw setup ids lanes:={
 output_binding_lower:prefix_has_index_constant setup(output_lower_id ids)0=true;
 output_binding_stride:prefix_has_index_constant setup(output_stride_id ids)1=true;
 output_binding_extent:prefix_has_index_constant setup(output_upper_id ids)lanes=true;
 output_binding_one:local_prefix_instruction_memberb setup(ScalarInstruction(output_one_word_id ids)parallel_output_one_operation[])=true;
 output_binding_zero:local_prefix_instruction_memberb setup(FloatingInstruction(output_zero_id ids)(Kcert.Spec.ir.FloatingOps.FloatConstant Binary32 0)[])=true;
 output_binding_range:0<=lanes<scalar_modulus iw Index
}.
Definition certify_parallel_output_bindings iw setup ids lanes:option(checked_parallel_output_bindings iw setup ids lanes).
Proof.
 destruct(prefix_has_index_constant setup(output_lower_id ids)0)eqn:Lower;[|exact None].
 destruct(prefix_has_index_constant setup(output_stride_id ids)1)eqn:Stride;[|exact None].
 destruct(prefix_has_index_constant setup(output_upper_id ids)lanes)eqn:Extent;[|exact None].
 destruct(local_prefix_instruction_memberb setup(ScalarInstruction(output_one_word_id ids)parallel_output_one_operation[]))eqn:One;[|exact None].
 destruct(local_prefix_instruction_memberb setup(FloatingInstruction(output_zero_id ids)(Kcert.Spec.ir.FloatingOps.FloatConstant Binary32 0)[]))eqn:Zero;[|exact None].
 destruct((0<=?lanes)&&(lanes<?scalar_modulus iw Index))eqn:Range;[|exact None].
 refine(Some{|output_binding_lower:=Lower;output_binding_stride:=Stride;output_binding_extent:=Extent;output_binding_one:=One;output_binding_zero:=Zero;output_binding_range:=_|}).
 apply andb_true_iff in Range as[Low High];apply Z.leb_le in Low;apply Z.ltb_lt in High;exact(conj Low High).
Defined.
Theorem actual_pure_scalar_literal_binding:forall prefix iw context first final id operation value,
 In(ScalarInstruction id operation[])prefix->eval_scalar iw operation[]=Returned value->
 eval_pure_prefix iw context prefix first=Returned final->final id=Some(ScalarBinding value).
Proof.
 induction prefix as[|instruction following IH];intros iw context first final id operation value Member Constant Run;[contradiction|].
 cbn[eval_pure_prefix]in Run;destruct(eval_pure_instruction iw context instruction first)as[local|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
 destruct Member as[Same|Member];[subst instruction|eapply IH;eassumption].
 unfold eval_pure_instruction in Step;destruct(check_execution_context iw context)as[[]|reason| |reason|reason];cbn[bind_execution lookup_scalars]in Step;try discriminate.
 rewrite Constant in Step;cbn[bind_execution]in Step.
 eapply pure_prefix_preserves_existing;[exact Run|eapply bind_fresh_lookup;exact Step].
Qed.
Theorem actual_checked_parallel_output_setup_literals:forall iw setup ids lanes(checked:checked_parallel_output_bindings iw setup ids lanes)context first final,
 eval_pure_prefix iw context setup first=Returned final->
 final(output_lower_id ids)=Some(ScalarBinding(Bits Index 0))/\
 final(output_stride_id ids)=Some(ScalarBinding(Bits Index 1))/\
 final(output_upper_id ids)=Some(ScalarBinding(Bits Index lanes))/\
 final(output_one_word_id ids)=Some(leader_flag_binding true)/\
 final(output_zero_id ids)=Some(FloatingBinding(Kcert.Spec.ir.FloatingValue.FloatBits Binary32 0)).
Proof.
 intros iw setup ids lanes checked context first final Run.
 pose proof(checked_prefix_constant_runtime _ _ _ _ _ _ _ (output_binding_lower _ _ _ _ checked)Run)as Lower.
 pose proof(checked_prefix_constant_runtime _ _ _ _ _ _ _ (output_binding_stride _ _ _ _ checked)Run)as Stride.
 pose proof(checked_prefix_constant_runtime _ _ _ _ _ _ _ (output_binding_extent _ _ _ _ checked)Run)as Extent.
 destruct(zero_unit_index_bits iw)as[Zero One];rewrite Zero in Lower;rewrite One in Stride.
 unfold make_bits in Extent;rewrite normalize_bits_small in Extent by exact(output_binding_range _ _ _ _ checked).
 split;[exact Lower|];split;[exact Stride|];split;[exact Extent|];split.
 - eapply actual_pure_scalar_literal_binding;[apply local_prefix_instruction_memberb_spec;exact(output_binding_one _ _ _ _ checked)|destruct iw;vm_compute;reflexivity|exact Run].
 - eapply actual_pure_floating_constant_binding;[apply local_prefix_instruction_memberb_spec;exact(output_binding_zero _ _ _ _ checked)|exact Run].
Qed.
