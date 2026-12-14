(** Virtual launch dimensions and unchanged axes use existing pure instructions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import execution.IterationFootprints prefix.PurePrefix readonly.ReadonlyPrefixReadSetTransport memory.BoundedIndexArithmetic mapping.RectangularPrefixBindings affine.LaunchDimensionConstants coalesce.CoalescedLaunch coalesce.CoalescedIdentityTransport.
Import ListNotations.
Open Scope Z_scope.
Definition coalesced_dimension_literal original kind:=match kind with
 |GpuBlockDim=>dim_x(launch_block original)|GpuGridDim=>dim_x(launch_grid original)|_=>0 end.
Theorem coalesced_dimension_query_transport:forall limits groups original physical observations first second result kind local,
 checked_coalesced_launch limits groups original->context_launch physical=coalesced_launch groups original->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt->
 (kind=GpuBlockDim \/kind=GpuGridDim)->environments_agree_on observations first second->In result observations->
 eval_pure_instruction(launch_index_width limits)(PhysicalContext limits(coalesced_virtual_context groups original physical))
 (generated_identity_instruction kind result)first=Returned local->
 exists after,eval_pure_instruction(launch_index_width limits)(PhysicalContext limits physical)
 (ScalarInstruction result(launch_index_constant(coalesced_dimension_literal original kind))[])second=Returned after /\
 environments_agree_on observations local after.
Proof.
 intros limits groups original physical observations first second result kind local Checked Shape Context Dimension Agree Member Execute.
 pose proof(proj2(check_physical_execution_context_sound _ _ _ Context))as Physical.
 pose proof(coalesced_virtual_context_valid _ _ _ _ Checked Shape Physical)as VirtualValid.
 pose proof(coalesced_valid_context_checked _ _ VirtualValid)as Virtual.
 pose proof(gpu_identity_value_range limits(coalesced_virtual_context groups original physical)kind AxisX VirtualValid)as Range.
 assert(Value:gpu_identity_value(coalesced_virtual_context groups original physical)kind AxisX=coalesced_dimension_literal original kind).
 { destruct Dimension as[Block|Grid];subst kind;reflexivity. }
 rewrite Value in Range.
 assert(Wellformed:value_well_formed(launch_index_width limits)(Bits Index(coalesced_dimension_literal original kind))).
 { unfold value_well_formed;pose proof(index_half_below_modulus(launch_index_width limits));lia. }
 rewrite(generated_identity_pure_exact _ _ _ _ _ _ Virtual),Value in Execute.
 rewrite(pure_launch_index_constant_exact _ _ _ _ _ Context Wellformed).
 eapply coalesced_agree_bind_fresh;eassumption.
Qed.
Definition coalesced_unchanged_identity result kind axis:=
 GpuIdentityInstruction result{|identity_kind:=kind;identity_axis:=axis;
 identity_result:=Index;identity_operands:=[];identity_properties:=[]|}[].
Theorem coalesced_unchanged_axis_value:forall limits groups original physical kind axis,
 checked_coalesced_launch limits groups original->context_launch physical=coalesced_launch groups original->
 axis<>AxisX->gpu_identity_value(coalesced_virtual_context groups original physical)kind axis=
 gpu_identity_value physical kind axis.
Proof.
 intros limits groups original physical kind axis Checked Shape Different.
 destruct(coalesced_launch_facts _ _ _ Checked)as[_[_[_[_[Y[Z Rest]]]]]].
 unfold gpu_identity_value;destruct axis;[contradiction| |];destruct kind;
 cbn[axis_component coalesced_virtual_context context_thread_coordinates context_block_coordinates context_launch];try reflexivity;
 rewrite Shape;cbn[coalesced_launch launch_block launch_grid dim_y dim_z];assumption||reflexivity.
Qed.
Lemma coalesced_pure_identity_exact:forall limits physical operation result env,
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt->
 identity_declaration_check operation=true->
 eval_pure_instruction(launch_index_width limits)(PhysicalContext limits physical)
 (GpuIdentityInstruction result operation[])env=
 bind_fresh env result(ScalarBinding(Bits Index(gpu_identity_value physical(identity_kind operation)(identity_axis operation)))).
Proof.
 intros limits physical operation result env Context Declaration.
 assert(Width:index_width_eqb(launch_index_width limits)(launch_index_width limits)=true)
 by(apply index_width_eqb_spec;reflexivity).
 assert(Launch:check_launch_context limits physical=Returned tt).
 { cbn[check_execution_context]in Context;rewrite Width in Context;exact Context. }
 unfold eval_pure_instruction;rewrite Context;cbn[lookup_scalars bind_execution].
 unfold eval_gpu_identity;rewrite Declaration,Width;cbn[andb];rewrite Launch;reflexivity.
Qed.
Theorem coalesced_unchanged_query_transport:forall limits groups original physical observations first second result operation local,
 checked_coalesced_launch limits groups original->context_launch physical=coalesced_launch groups original->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt->
 identity_declaration_check operation=true->identity_axis operation<>AxisX->
 environments_agree_on observations first second->In result observations->
 eval_pure_instruction(launch_index_width limits)(PhysicalContext limits(coalesced_virtual_context groups original physical))
 (GpuIdentityInstruction result operation[])first=Returned local->
 exists after,eval_pure_instruction(launch_index_width limits)(PhysicalContext limits physical)
 (GpuIdentityInstruction result operation[])second=Returned after /\environments_agree_on observations local after.
Proof.
 intros limits groups original physical observations first second result operation local Checked Shape Context Declaration Axis Agree Member Execute.
 pose proof(proj2(check_physical_execution_context_sound _ _ _ Context))as Physical.
 pose proof(coalesced_valid_context_checked _ _(coalesced_virtual_context_valid _ _ _ _ Checked Shape Physical))as Virtual.
 rewrite(coalesced_pure_identity_exact _ _ _ _ _ Virtual Declaration),
 (coalesced_unchanged_axis_value _ _ _ _ _ _ Checked Shape Axis)in Execute.
 rewrite(coalesced_pure_identity_exact _ _ _ _ _ Context Declaration).
 eapply coalesced_agree_bind_fresh;eassumption.
Qed.
