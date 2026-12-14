(** Checked GPU query rewrites preserve the full scoped environment. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment base.BoundedBindingDomain prefix.PurePrefix prefix.PurePrefixCorrespondence readonly.ReadonlyPrefixReadSetTransport mapping.RectangularPrefixBindings memory.BoundedIndexArithmetic affine.LaunchDimensionConstants coalesce.CoalescedLaunch coalesce.CoalescedSetup coalesce.CoalescedIdentityTransport coalesce.CoalescedDimensionTransport coalesce.CoalescedEnvironmentRelation coalesce.CoalescedObservationBindings coalesce.CoalescedIRRewrite.
From Kcert.Analyses Require Import coalesce.CoalescedPureRelation.
Import ListNotations.
Section Queries.
Variable limits:launch_limits.
Variable groups:Z.
Variable original:launch_shape.
Variable physical:launch_context.
Variable setup:nat.
Variable roots:list nat.
Variable source_entry parent_entry:runtime_environment.
Let observations:=coalesced_observation_ids roots setup.
Let environments:=coalesced_environment_relation groups physical setup roots source_entry parent_entry.
Hypothesis Checked:checked_coalesced_launch limits groups original.
Hypothesis Shape:context_launch physical=coalesced_launch groups original.
Hypothesis Context:check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt.
Hypothesis Roots:identities_below setup roots.
Theorem coalesced_thread_query_environment:forall fresh first second result local,
 environments fresh first second->In result observations->
 eval_pure_instruction(launch_index_width limits)(PhysicalContext limits(coalesced_virtual_context groups original physical))
 (generated_identity_instruction GpuThreadId result)first=Returned local->exists after,
 eval_pure_prefix(launch_index_width limits)(PhysicalContext limits physical)
 [ScalarInstruction result(unsigned_index_binary_operation DivU)[(setup+1)%nat;setup]]second=Returned after /\environments fresh local after.
Proof.
 intros fresh first second result local Related Member Execute.
 destruct(coalesced_thread_query_transport _ _ _ _ _ _ _ _ _ _ Checked Shape Context
 (cer_setup _ _ _ _ _ _ _ _ _ Related)(cer_observations _ _ _ _ _ _ _ _ _ Related)Member Execute)as[after[Next Agree]].
 assert(Prefix:eval_pure_prefix(launch_index_width limits)(PhysicalContext limits physical)
 [ScalarInstruction result(unsigned_index_binary_operation DivU)[(setup+1)%nat;setup]]second=Returned after).
 { cbn[eval_pure_prefix];rewrite Next;reflexivity. }
 exists after;split;[exact Prefix|].
 eapply coalesced_pure_environment_reconstruction with(instruction:=generated_identity_instruction GpuThreadId result)(instructions:=[ScalarInstruction result(unsigned_index_binary_operation DivU)[(setup+1)%nat;setup]]);[exact Related|lia|exact Roots|exact Member|reflexivity| |reflexivity|exact Execute|exact Prefix|exact Agree].
 constructor;[exists result;split;[reflexivity|now left]|constructor].
Qed.
Theorem coalesced_block_query_environment:forall fresh first second result local,
 environments fresh first second->In result observations->
 eval_pure_instruction(launch_index_width limits)(PhysicalContext limits(coalesced_virtual_context groups original physical))
 (generated_identity_instruction GpuBlockId result)first=Returned local->exists after,
 eval_pure_prefix(launch_index_width limits)(PhysicalContext limits physical)
 [generated_identity_instruction GpuBlockId fresh;
 ScalarInstruction(fresh+1)%nat(unsigned_index_binary_operation Mul)[fresh;setup];
 ScalarInstruction result(unsigned_index_binary_operation Add)[(fresh+1)%nat;(setup+2)%nat]]second=Returned after /\
 environments(fresh+2)%nat local after.
Proof.
 intros fresh first second result local Related Member Execute.
 destruct(coalesced_block_query_transport limits groups original physical setup fresh observations first second result local Checked Shape Context
 (cer_setup_below _ _ _ _ _ _ _ _ _ Related)
 ltac:(intros id Present;apply coalesced_observation_ids_spec in Present;pose proof(cer_setup_below _ _ _ _ _ _ _ _ _ Related);lia)
 (cer_scope _ _ _ _ _ _ _ _ _ Related)(cer_setup _ _ _ _ _ _ _ _ _ Related)
 (cer_observations _ _ _ _ _ _ _ _ _ Related)Member Execute)as[after[Next[Agree Scope]]].
 exists after;split;[exact Next|].
 eapply coalesced_pure_environment_reconstruction with(instruction:=generated_identity_instruction GpuBlockId result)(instructions:=[generated_identity_instruction GpuBlockId fresh;ScalarInstruction(fresh+1)%nat(unsigned_index_binary_operation Mul)[fresh;setup];ScalarInstruction result(unsigned_index_binary_operation Add)[(fresh+1)%nat;(setup+2)%nat]]);[exact Related|lia|exact Roots|exact Member|reflexivity| |reflexivity|exact Execute|exact Next|exact Agree].
 repeat constructor.
 - exists fresh;split;[reflexivity|right;lia].
 - exists(fresh+1)%nat;split;[reflexivity|right;lia].
 - exists result;split;[reflexivity|now left].
Qed.
Theorem coalesced_dimension_query_environment:forall fresh first second result kind local,
 environments fresh first second->In result observations->(kind=GpuBlockDim \/kind=GpuGridDim)->
 eval_pure_instruction(launch_index_width limits)(PhysicalContext limits(coalesced_virtual_context groups original physical))
 (generated_identity_instruction kind result)first=Returned local->exists after,
 eval_pure_prefix(launch_index_width limits)(PhysicalContext limits physical)
 [ScalarInstruction result(launch_index_constant(coalesced_dimension_literal original kind))[]]second=Returned after /\environments fresh local after.
Proof.
 intros fresh first second result kind local Related Member Dimension Execute.
 destruct(coalesced_dimension_query_transport _ _ _ _ _ _ _ _ _ _ Checked Shape Context Dimension
 (cer_observations _ _ _ _ _ _ _ _ _ Related)Member Execute)as[after[Next Agree]].
 assert(Prefix:eval_pure_prefix(launch_index_width limits)(PhysicalContext limits physical)
 [ScalarInstruction result(launch_index_constant(coalesced_dimension_literal original kind))[]]second=Returned after).
 { cbn[eval_pure_prefix];rewrite Next;reflexivity. }
 exists after;split;[exact Prefix|].
 eapply coalesced_pure_environment_reconstruction with(instruction:=generated_identity_instruction kind result)(instructions:=[ScalarInstruction result(launch_index_constant(coalesced_dimension_literal original kind))[]]);[exact Related|lia|exact Roots|exact Member|reflexivity| |reflexivity|exact Execute|exact Prefix|exact Agree].
 constructor;[exists result;split;[reflexivity|now left]|constructor].
Qed.
Theorem coalesced_unchanged_query_environment:forall fresh first second result operation local,
 environments fresh first second->In result observations->identity_declaration_check operation=true->identity_axis operation<>AxisX->
 eval_pure_instruction(launch_index_width limits)(PhysicalContext limits(coalesced_virtual_context groups original physical))
 (GpuIdentityInstruction result operation[])first=Returned local->exists after,
 eval_pure_prefix(launch_index_width limits)(PhysicalContext limits physical)[GpuIdentityInstruction result operation[]]second=Returned after /\environments fresh local after.
Proof.
 intros fresh first second result operation local Related Member Declaration Axis Execute.
 destruct(coalesced_unchanged_query_transport _ _ _ _ _ _ _ _ _ _ Checked Shape Context Declaration Axis
 (cer_observations _ _ _ _ _ _ _ _ _ Related)Member Execute)as[after[Next Agree]].
 assert(Prefix:eval_pure_prefix(launch_index_width limits)(PhysicalContext limits physical)[GpuIdentityInstruction result operation[]]second=Returned after).
 { cbn[eval_pure_prefix];rewrite Next;reflexivity. }
 exists after;split;[exact Prefix|].
 eapply coalesced_pure_environment_reconstruction with(instruction:=GpuIdentityInstruction result operation[])(instructions:=[GpuIdentityInstruction result operation[]]);[exact Related|lia|exact Roots|exact Member|reflexivity| |reflexivity|exact Execute|exact Prefix|exact Agree].
 constructor;[exists result;split;[reflexivity|now left]|constructor].
Qed.
Theorem coalesced_checked_query_environment:forall fresh first second result operation operands local items next,
 environments fresh first second->In result observations->
 coalesced_rewrite_instruction groups original roots setup fresh(GpuIdentityInstruction result operation operands)=Some(items,next)->
 eval_pure_instruction(launch_index_width limits)(PhysicalContext limits(coalesced_virtual_context groups original physical))
 (GpuIdentityInstruction result operation operands)first=Returned local->exists after,
 eval_pure_prefix(launch_index_width limits)(PhysicalContext limits physical)items second=Returned after /\environments next local after.
Proof.
 intros fresh first second result[kind axis ty operand_types properties]operands local items next Related Member Rewrite Execute.
 destruct operands;cbn[coalesced_rewrite_instruction]in Rewrite;[|discriminate].
 destruct(identity_declaration_check _)eqn:Declaration;[|discriminate].
 destruct(coalesced_scalar_ids roots[result]);[|discriminate].
 unfold identity_declaration_check in Declaration;cbn in Declaration.
 destruct ty;[discriminate|];destruct operand_types;[|discriminate];destruct properties;[|discriminate].
 destruct axis.
 - destruct kind;inversion Rewrite;subst items next.
   + eapply coalesced_thread_query_environment;eassumption.
   + eapply coalesced_block_query_environment;eassumption.
   + eapply coalesced_dimension_query_environment with(kind:=GpuBlockDim);[exact Related|exact Member|now left|exact Execute].
   + eapply coalesced_dimension_query_environment with(kind:=GpuGridDim);[exact Related|exact Member|now right|exact Execute].
 - inversion Rewrite;subst items next;eapply coalesced_unchanged_query_environment;try eassumption;reflexivity||discriminate.
 - inversion Rewrite;subst items next;eapply coalesced_unchanged_query_environment;try eassumption;reflexivity||discriminate.
Qed.
End Queries.
