(** Complete all generated calls of one phase from the corresponding source
    virtual segments. This is an interpreter law used by collective assembly. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment base.BoundedBindingDomain execution.StructuredBodyCorrespondence coarsen.CoarsenedLaunch coarsen.CoarsenedPrefixTransport coarsen.CoarsenedPhaseProgram coarsen.CoarsenedPhaseMemberExecution execution.GroupedExecutionFold scheduling.ParticipantCallSequence scheduling.WorkgroupMemoryContext.
From Kcert.Spec.machine Require Import ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import prefix.StructuredPrefixThreads.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition coarsened_virtual_segment_step fuel limits factor original physical cfg prefix body
 (source_parent:nat->runtime_environment)index memory:=
 bind_execution(eval_region_in_context fuel(launch_index_width limits)cfg
 (PhysicalContext limits(coarsened_virtual_context factor original physical(Z.of_nat index)))
 YieldExit[](fold_right RegionDo body prefix)(source_parent index)memory)
 (fun '(values,final)=>match values with []=>Returned final|_=>Unsupported "nonvoid virtual segment"end).

Theorem coarsened_phase_member_transport:forall source_fuel bound limits factor original physical source body cfg
 source_parent candidate_parent,
 checked_coarsened_launch limits factor original->context_launch physical=coarsened_launch factor original->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt->
 environment_absent_above(bound+1)%nat candidate_parent->
 (forall index,In index(seq 0(Z.to_nat factor))->
 environments_agree_below bound(source_parent index)candidate_parent)->
 lookup_scalar candidate_parent bound=Returned(Bits(Integer W1)1)->
 forallb(coarsened_prefix_instruction_checkb bound)(coarsened_phase_setup source)=true->
 bounded_structured_regionb bound body=true->
 forall index before after,In index(seq 0(Z.to_nat factor))->memory_nonprivate_domains before->
 coarsened_virtual_segment_step source_fuel limits factor original physical cfg
 (coarsened_phase_setup source)body source_parent index before=Returned after->
 exists fuel,eval_instruction_in_context(launch_index_width limits)cfg(PhysicalContext limits physical)fuel
 (eval_region_in_context fuel(launch_index_width limits)cfg(PhysicalContext limits physical))
 (coarsened_phase_member factor original bound(Z.of_nat index)(coarsened_phase_setup source)body)
 candidate_parent before=Returned(candidate_parent,after)/\memory_nonprivate_domains after.
Proof.
 intros source_fuel bound limits factor original physical source body cfg source_parent candidate_parent
 Checked Shape Context Absent Agree Truth Prefix Body.
 intros index before after Index Before Run.
 assert(Member:0<=Z.of_nat index<factor).
 { apply in_seq in Index;destruct Index as[Lower Upper].
   destruct(coarsened_launch_facts _ _ _ Checked)as[_[_[Factor _]]].
   rewrite Nat.add_0_l in Upper;apply Nat2Z.inj_lt in Upper;rewrite Z2Nat.id in Upper by lia;lia. }
 unfold coarsened_virtual_segment_step in Run.
 destruct(eval_region_in_context source_fuel(launch_index_width limits)cfg
 (PhysicalContext limits(coarsened_virtual_context factor original physical(Z.of_nat index)))
 YieldExit[](fold_right RegionDo body(coarsened_phase_setup source))(source_parent index)before)
 as[[values state]|reason| |reason|reason]eqn:Segment;cbn[bind_execution]in Run;try discriminate.
 destruct values;[|discriminate];injection Run as <-.
 eapply coarsened_phase_member_complete;
 [exact Checked|exact Shape|exact Context|exact Member|exact Absent|apply Agree;exact Index|
 exact Truth|exact Prefix|exact Body|exact Before|exact Segment].
Qed.

Theorem coarsened_phase_calls_complete:forall source_fuel bound limits factor original physical source body cfg
 source_parent candidate_parent memory final,
 checked_coarsened_launch limits factor original->context_launch physical=coarsened_launch factor original->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt->
 environment_absent_above(bound+1)%nat candidate_parent->
 (forall index,In index(seq 0(Z.to_nat factor))->
 environments_agree_below bound(source_parent index)candidate_parent)->
 lookup_scalar candidate_parent bound=Returned(Bits(Integer W1)1)->
 forallb(coarsened_prefix_instruction_checkb bound)(coarsened_phase_setup source)=true->
 bounded_structured_regionb bound body=true->memory_nonprivate_domains memory->
 execute_participant_range
 (coarsened_virtual_segment_step source_fuel limits factor original physical cfg(coarsened_phase_setup source)body source_parent)
 (Z.to_nat factor)0 memory=Returned final->
 exists fuel,eval_region_in_context fuel(launch_index_width limits)cfg(PhysicalContext limits physical)YieldExit[]
 (fold_right RegionDo(RegionEnd YieldExit[])(coarsened_phase_member_calls factor original bound source body))
 candidate_parent memory=Returned([],final)/\memory_nonprivate_domains final.
Proof.
 intros source_fuel bound limits factor original physical source body cfg source_parent candidate_parent memory final
 Checked Shape Context Absent Agree Truth Prefix Body Domains Source.
 unfold coarsened_phase_member_calls.
 eapply(mapped_participant_calls_complete(Z.to_nat factor)0(launch_index_width limits)cfg(PhysicalContext limits physical)
 (fun member=>coarsened_phase_member factor original bound(Z.of_nat member)(coarsened_phase_setup source)body)
 (coarsened_virtual_segment_step source_fuel limits factor original physical cfg(coarsened_phase_setup source)body source_parent)
 memory_nonprivate_domains candidate_parent memory final);[exact Context|exact Domains| |exact Source].
 intros index before after Index Before Run.
 eapply coarsened_phase_member_transport;
 [exact Checked|exact Shape|exact Context|exact Absent|exact Agree|exact Truth|exact Prefix|exact Body|exact Index|exact Before|exact Run].
Qed.

Theorem coarsened_phase_calls_thread_execution:forall source_fuel bound limits factor original physical source body cfg
 source_parent candidate_parent memory final expected types following continuation,
 checked_coarsened_launch limits factor original->context_launch physical=coarsened_launch factor original->
 check_execution_context(launch_index_width limits)(PhysicalContext limits physical)=Returned tt->
 environment_absent_above(bound+1)%nat candidate_parent->
 (forall index,In index(seq 0(Z.to_nat factor))->
 environments_agree_below bound(source_parent index)candidate_parent)->
 lookup_scalar candidate_parent bound=Returned(Bits(Integer W1)1)->
 forallb(coarsened_prefix_instruction_checkb bound)(coarsened_phase_setup source)=true->
 bounded_structured_regionb bound body=true->memory_nonprivate_domains memory->
 execute_participant_range
 (coarsened_virtual_segment_step source_fuel limits factor original physical cfg(coarsened_phase_setup source)body source_parent)
 (Z.to_nat factor)0 memory=Returned final->
 thread_execution(launch_index_width limits)cfg(PhysicalContext limits physical)
 (ThreadRunning expected types(fold_right RegionDo following(coarsened_phase_member_calls factor original bound source body))candidate_parent continuation)memory
 (ThreadRunning expected types following candidate_parent continuation)final/\memory_nonprivate_domains final.
Proof.
 intros source_fuel bound limits factor original physical source body cfg source_parent candidate_parent memory final expected types following continuation
 Checked Shape Context Absent Agree Truth Prefix Body Domains Source.
 unfold coarsened_phase_member_calls.
 eapply(mapped_participant_calls_thread_execution(Z.to_nat factor)0(launch_index_width limits)cfg(PhysicalContext limits physical)
 (fun member=>coarsened_phase_member factor original bound(Z.of_nat member)(coarsened_phase_setup source)body)
 (coarsened_virtual_segment_step source_fuel limits factor original physical cfg(coarsened_phase_setup source)body source_parent)
 memory_nonprivate_domains);[exact Context|exact Domains| |exact Source].
 intros index before after Index Before Run.
 eapply coarsened_phase_member_transport;
 [exact Checked|exact Shape|exact Context|exact Absent|exact Agree|exact Truth|exact Prefix|exact Body|exact Index|exact Before|exact Run].
Qed.
