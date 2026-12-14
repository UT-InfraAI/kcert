(** A checked post-barrier source scope permits replay from the setup bindings.
    Results that the earlier phase produced can remain in its suspended state. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import execution.BoundedStructured scheduling.ScopedIdentityAgreement execution.RuntimeResultReadFrames prefix.PrefixExecution correspondence.SourceContinuationRefocus execution.StructuredBodyCorrespondence coalesce.CoalescedControlTransport scheduling.WorkgroupScopedThread.
Import ListNotations.

Theorem source_continuation_refocus_scope : forall prefix prefix_fuel remaining iw cfg context prefix_memory published
 body setup after,
 continuation_independent_of_prefixb prefix body=true ->
 eval_instruction_prefix prefix_fuel iw cfg context prefix setup prefix_memory=Returned(remaining,(after,published)) ->
 environments_agree_in_scope(source_region_identity_scope body)after setup.
Proof.
 intros prefix prefix_fuel remaining iw cfg context prefix_memory published body setup after Independent Prefix id Member.
 eapply actual_prefix_outside_results;[exact Prefix|].
 eapply result_ids_disjointb_sound;[exact Independent|exact Member].
Qed.

Theorem source_continuation_refocus_controls : forall bound prefix prefix_fuel remaining iw cfg context prefix_memory published
 body setup after expected types rest next,
 bounded_structured_regionb bound body=true ->continuation_independent_of_prefixb prefix body=true ->
 eval_instruction_prefix prefix_fuel iw cfg context prefix setup prefix_memory=Returned(remaining,(after,published)) ->
 coalesced_continuation_related(structured_region_identities body)
 (workgroup_scoped_regions bound(structured_region_identities body))rest next ->
 workgroup_scoped_controls bound(structured_region_identities body)
 (ThreadRunning expected types body after rest)(ThreadRunning expected types body setup next).
Proof.
 intros bound prefix prefix_fuel remaining iw cfg context prefix_memory published body setup after expected types rest next
 Bounded Independent Prefix Rest.
 constructor;[|exact(source_continuation_refocus_scope _ _ _ _ _ _ _ _ _ _ _ Independent Prefix)|exact Rest].
 split;[reflexivity|];split;[exact Bounded|apply source_region_scoped_self].
Qed.
