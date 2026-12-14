(** Rewrite GPU queries with exact scalar instructions in a virtual participant. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment memory.BoundedIndexArithmetic prefix.PurePrefix affine.LaunchDimensionConstants coalesce.CoalescedIndexArithmetic coalesce.CoalescedIdentityTransport coalesce.CoalescedDimensionTransport coarsen.CoarsenedLaunch coarsen.CoarsenedIndexArithmetic scheduling.ParticipantCoarseningCounts affine.UnsignedIntegerRanges.
Import ListNotations.
Open Scope Z_scope.
Definition coarsened_identity_instruction original virtual_id zero_id result operation:=
 match identity_axis operation,identity_kind operation with
 |AxisX,GpuThreadId=>ScalarInstruction result(unsigned_index_binary_operation Add)[virtual_id;zero_id]
 |AxisX,GpuBlockDim=>ScalarInstruction result(launch_index_constant(dim_x(launch_block original)))[]
 |_,_=>GpuIdentityInstruction result operation[]end.
Theorem coarsened_identity_instruction_exact:forall limits factor original physical member virtual_id zero_id result operation env,
 checked_coarsened_launch limits factor original->context_launch physical=coarsened_launch factor original->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt->0<=member<factor->
 identity_declaration_check operation=true->
 env virtual_id=Some(ScalarBinding(Bits Index(coarsened_virtual_thread factor(dim_x(context_thread_coordinates physical))member)))->
 env zero_id=Some(ScalarBinding(Bits Index 0))->
 eval_pure_instruction(launch_index_width limits)(PhysicalContext limits physical)
 (coarsened_identity_instruction original virtual_id zero_id result operation)env=
 bind_fresh env result(ScalarBinding(Bits Index
 (gpu_identity_value(coarsened_virtual_context factor original physical member)(identity_kind operation)(identity_axis operation)))).
Proof.
 intros limits factor original physical member virtual_id zero_id result operation env Checked Shape Context Member Declaration VirtualBinding ZeroBinding.
 pose proof(proj2(check_physical_execution_context_sound _ _ _ Context))as Physical.
 pose proof(coarsened_virtual_context_valid limits factor original physical member Checked Shape Physical Member)as VirtualContext.
 destruct(coarsened_launch_facts _ _ _ Checked)as[Limits[Old[Factor[Count[Y[Z New]]]]]].
 destruct(coarsened_physical_index_ranges _ _ _ _ _ Checked Shape Physical Member)as[FactorRange[Slot[Thread[Product VirtualRange]]]].
 unfold coarsened_identity_instruction.
 destruct(identity_axis operation)eqn:Axis;destruct(identity_kind operation)eqn:Kind.
 all:try solve[assert(AxisDifferent:identity_axis operation<>AxisX)by(rewrite Axis;discriminate);
 rewrite(coalesced_pure_identity_exact _ _ _ _ _ Context Declaration);
 rewrite<-(coarsened_unchanged_identity_value factor original physical member(identity_kind operation)(identity_axis operation)Shape Y Z
 (or_introl AxisDifferent)),Kind,Axis;reflexivity].
 - change(eval_pure_instruction(launch_index_width limits)(PhysicalContext limits physical)
   (ScalarInstruction result(unsigned_index_binary_operation Add)[virtual_id;zero_id])env=
   bind_fresh env result(ScalarBinding(Bits Index(coarsened_virtual_thread factor(dim_x(context_thread_coordinates physical))member)))).
   eapply coalesced_known_binary_pure;[exact Context|exact VirtualBinding|exact ZeroBinding|].
   replace(coarsened_virtual_thread factor(dim_x(context_thread_coordinates physical))member)with
   (unsigned_integer_binary_value Add(coarsened_virtual_thread factor(dim_x(context_thread_coordinates physical))member)0)at 2
    by(cbn[unsigned_integer_binary_value];lia).
   apply coalesced_index_binary_exact;cbn[unsigned_integer_binary_value];try tauto;try lia;
   intros[Impossible|Impossible];discriminate.
 - rewrite(coalesced_pure_identity_exact _ _ _ _ _ Context Declaration),Kind,Axis;reflexivity.
 - change(eval_pure_instruction(launch_index_width limits)(PhysicalContext limits physical)
   (ScalarInstruction result(launch_index_constant(dim_x(launch_block original)))[])env=
   bind_fresh env result(ScalarBinding(Bits Index(dim_x(launch_block original))))).
   apply pure_launch_index_constant_exact;[exact Context|].
   pose proof(gpu_identity_value_range limits(coarsened_virtual_context factor original physical member)GpuBlockDim AxisX VirtualContext)as Range.
   change(0<=dim_x(launch_block original)<scalar_half(launch_index_width limits)Index)in Range.
   unfold value_well_formed;pose proof(index_half_below_modulus(launch_index_width limits));lia.
 - rewrite(coalesced_pure_identity_exact _ _ _ _ _ Context Declaration),Kind,Axis.
   unfold gpu_identity_value;cbn[axis_component coarsened_virtual_context context_launch];rewrite Shape;reflexivity.

Qed.
Theorem coarsened_identity_environment_transport:forall limits factor original physical member bound virtual_id zero_id result operation first second local,
 checked_coarsened_launch limits factor original->context_launch physical=coarsened_launch factor original->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt->0<=member<factor->
 identity_declaration_check operation=true->(result<bound)%nat->environments_agree_below bound first second->
 second virtual_id=Some(ScalarBinding(Bits Index(coarsened_virtual_thread factor(dim_x(context_thread_coordinates physical))member)))->
 second zero_id=Some(ScalarBinding(Bits Index 0))->
 eval_pure_instruction(launch_index_width limits)(PhysicalContext limits(coarsened_virtual_context factor original physical member))
 (GpuIdentityInstruction result operation[])first=Returned local->exists after,
 eval_pure_instruction(launch_index_width limits)(PhysicalContext limits physical)
 (coarsened_identity_instruction original virtual_id zero_id result operation)second=Returned after/\environments_agree_below bound local after.
Proof.
 intros limits factor original physical member bound virtual_id zero_id result operation first second local
 Checked Shape Context Member Declaration Result Agree VirtualBinding ZeroBinding Source.
 pose proof(proj2(check_physical_execution_context_sound _ _ _ Context))as Physical.
 pose proof(coalesced_valid_context_checked _ _(coarsened_virtual_context_valid _ _ _ _ _ Checked Shape Physical Member))as VirtualContext.
 rewrite(coalesced_pure_identity_exact _ _ _ _ _ VirtualContext Declaration)in Source.
 destruct(bounded_bind_fresh _ _ _ _ _ _ Agree Result Source)as[after[Bind Frame]].
 exists after;split;[rewrite(coarsened_identity_instruction_exact _ _ _ _ _ _ _ _ _ _ Checked Shape Context Member Declaration VirtualBinding ZeroBinding);exact Bind|exact Frame].
Qed.
