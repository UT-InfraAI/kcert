(** Exact source setup transport with finite identity and query checks. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.BodyCorrespondence prefix.PurePrefix prefix.PurePrefixFreshness prefix.PurePrefixCorrespondence coalesce.CoalescedIdentityTransport coarsen.CoarsenedLaunch coarsen.CoarsenedQueryTransport scheduling.ParticipantCoarseningCounts.
Import ListNotations.
Open Scope Z_scope.
Definition coarsened_prefix_instruction_checkb bound instruction:=match instruction with
 |GpuIdentityInstruction result operation []=>Nat.ltb result bound&&identity_declaration_check operation
 |_=>bounded_scalar_prefix_instructionb bound instruction end.
Definition coarsened_prefix_instruction original virtual_id zero_id instruction:=match instruction with
 |GpuIdentityInstruction result operation []=>coarsened_identity_instruction original virtual_id zero_id result operation
 |_=>instruction end.
Definition coarsened_rewrite_prefix original virtual_id zero_id prefix:=
 map(coarsened_prefix_instruction original virtual_id zero_id)prefix.
Lemma coarsened_prefix_result_bound:forall bound original virtual_id zero_id instruction,
 coarsened_prefix_instruction_checkb bound instruction=true->exists result,
 pure_instruction_result(coarsened_prefix_instruction original virtual_id zero_id instruction)=Some result/\(result<bound)%nat.
Proof.
 intros bound original virtual_id zero_id instruction Checked.
 destruct instruction;cbn[coarsened_prefix_instruction_checkb bounded_scalar_prefix_instructionb]in Checked;try discriminate.
 - cbn[bounded_elementwise_instructionb elementwise_instruction_ids forallb]in Checked;
   apply Bool.andb_true_iff in Checked as[Result Operands];apply Nat.ltb_lt in Result;exists result;auto.
 - destruct operands as[|operand rest];[|discriminate].
   apply Bool.andb_true_iff in Checked as[Result Declaration];apply Nat.ltb_lt in Result.
   exists result;split;[|exact Result];unfold coarsened_prefix_instruction,coarsened_identity_instruction;
   destruct(identity_axis operation);destruct(identity_kind operation);reflexivity.
 - apply Bool.andb_true_iff in Checked as[_ Checked].
   cbn[bounded_elementwise_instructionb elementwise_instruction_ids forallb]in Checked;
   apply Bool.andb_true_iff in Checked as[Result Operands];apply Nat.ltb_lt in Result;exists result;auto.
Qed.
Theorem coarsened_prefix_instruction_transport:forall limits factor original physical member bound virtual_id zero_id instruction first second local,
 checked_coarsened_launch limits factor original->context_launch physical=coarsened_launch factor original->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt->0<=member<factor->
 environments_agree_below bound first second->coarsened_prefix_instruction_checkb bound instruction=true->
 second virtual_id=Some(ScalarBinding(Bits Index(coarsened_virtual_thread factor(dim_x(context_thread_coordinates physical))member)))->
 second zero_id=Some(ScalarBinding(Bits Index 0))->
 eval_pure_instruction(launch_index_width limits)(PhysicalContext limits(coarsened_virtual_context factor original physical member))instruction first=Returned local->
 exists after,eval_pure_instruction(launch_index_width limits)(PhysicalContext limits physical)
 (coarsened_prefix_instruction original virtual_id zero_id instruction)second=Returned after/\environments_agree_below bound local after.
Proof.
 intros limits factor original physical member bound virtual_id zero_id instruction first second local
 Checked Shape Context Member Agree Supported VirtualBinding ZeroBinding Source.
 pose proof(proj2(check_physical_execution_context_sound _ _ _ Context))as Physical.
 pose proof(coalesced_valid_context_checked _ _(coarsened_virtual_context_valid _ _ _ _ _ Checked Shape Physical Member))as VirtualContext.
 destruct instruction;cbn[coarsened_prefix_instruction_checkb bounded_scalar_prefix_instructionb]in Supported;try discriminate.
 - eapply bounded_scalar_prefix_instruction_correspondence;[exact VirtualContext|exact Context|exact Agree|exact Supported|exact Source].
 - destruct operands as[|operand rest];[|discriminate].
   apply Bool.andb_true_iff in Supported as[Result Declaration];apply Nat.ltb_lt in Result.
   eapply coarsened_identity_environment_transport;try eassumption.
 - eapply bounded_scalar_prefix_instruction_correspondence;[exact VirtualContext|exact Context|exact Agree|exact Supported|exact Source].
Qed.
Theorem coarsened_prefix_transport:forall prefix limits factor original physical member bound virtual_id zero_id first second local,
 checked_coarsened_launch limits factor original->context_launch physical=coarsened_launch factor original->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt->0<=member<factor->
 (bound<=virtual_id)%nat->(bound<=zero_id)%nat->environments_agree_below bound first second->
 forallb(coarsened_prefix_instruction_checkb bound)prefix=true->
 second virtual_id=Some(ScalarBinding(Bits Index(coarsened_virtual_thread factor(dim_x(context_thread_coordinates physical))member)))->
 second zero_id=Some(ScalarBinding(Bits Index 0))->
 eval_pure_prefix(launch_index_width limits)(PhysicalContext limits(coarsened_virtual_context factor original physical member))prefix first=Returned local->
 exists after,eval_pure_prefix(launch_index_width limits)(PhysicalContext limits physical)
 (coarsened_rewrite_prefix original virtual_id zero_id prefix)second=Returned after/\environments_agree_below bound local after/\
 after virtual_id=second virtual_id/\after zero_id=second zero_id.
Proof.
 induction prefix as[|instruction following IH];intros limits factor original physical member bound virtual_id zero_id first second local
 Checked Shape Context Member VirtualFresh ZeroFresh Agree Supported VirtualBinding ZeroBinding Source.
 - cbn[eval_pure_prefix]in Source;injection Source as <-;exists second;repeat split;auto.
 - cbn[forallb]in Supported;apply Bool.andb_true_iff in Supported as[Head Tail].
   cbn[eval_pure_prefix]in Source.
   destruct(eval_pure_instruction _ _ _ first)as[middle|reason| |reason|reason]eqn:First;cbn[bind_execution]in Source;try discriminate.
   destruct(coarsened_prefix_instruction_transport _ _ _ _ _ _ _ _ _ _ _ _ Checked Shape Context Member Agree Head VirtualBinding ZeroBinding First)
   as[next[Next NextAgree]].
   destruct(coarsened_prefix_result_bound _ original virtual_id zero_id _ Head)as[result[Result Below]].
   assert(Frame:forall id,(bound<=id)%nat->next id=second id).
   { intros id Above;eapply pure_instruction_frames_identity;[rewrite Result;intro Equal;injection Equal as Equal;lia|exact Next]. }
   destruct(IH limits factor original physical member bound virtual_id zero_id middle next local Checked Shape Context Member
   VirtualFresh ZeroFresh NextAgree Tail ltac:(rewrite Frame by exact VirtualFresh;exact VirtualBinding)
   ltac:(rewrite Frame by exact ZeroFresh;exact ZeroBinding)Source)as[after[Following[AfterAgree[VirtualFrame ZeroFrame]]]].
   exists after;split.
   + cbn[coarsened_rewrite_prefix map eval_pure_prefix];rewrite Next;cbn[bind_execution];exact Following.
   + split;[exact AfterAgree|];split;[rewrite VirtualFrame;apply Frame;exact VirtualFresh|rewrite ZeroFrame;apply Frame;exact ZeroFresh].
Qed.
