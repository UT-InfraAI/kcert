(** Rebuild an original continuation from its retained setup environment.
    A finite source check excludes dependencies on earlier local results. *)
From Stdlib Require Import Lists.List Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import execution.BoundedStructured scheduling.ScopedIdentityAgreement scheduling.ScopedIdentityExecution execution.RuntimeResultReadFrames prefix.PrefixExecution.
Import ListNotations.
Definition source_region_identity_scope body id:=In id(structured_region_identities body).
Lemma source_region_scoped_self:forall body,scoped_structured_region(source_region_identity_scope body)body.
Proof.
 intros body;unfold scoped_structured_region,identities_in_scope,source_region_identity_scope.
 apply Forall_forall;auto.
Qed.
Definition continuation_independent_of_prefixb prefix body:=
 result_ids_disjointb(structured_region_identities body)(runtime_prefix_result_ids prefix).
Theorem source_continuation_refocus_complete:forall prefix prefix_fuel remaining body_fuel iw cfg context expected types body
 setup after memory published body_memory values final,
 continuation_independent_of_prefixb prefix body=true->
 eval_instruction_prefix prefix_fuel iw cfg context prefix setup memory=Returned(remaining,(after,published))->
 eval_region_in_context body_fuel iw cfg context expected types body after body_memory=Returned(values,final)->
 eval_region_in_context body_fuel iw cfg context expected types body setup body_memory=Returned(values,final).
Proof.
 intros prefix prefix_fuel remaining body_fuel iw cfg context expected types body setup after memory published body_memory values final
 Independent Prefix Body.
 eapply(scoped_region_complete body_fuel(source_region_identity_scope body));[apply source_region_scoped_self| |exact Body].
 intros id Member;eapply actual_prefix_outside_results;[exact Prefix|].
 eapply result_ids_disjointb_sound;[exact Independent|exact Member].
Qed.
Theorem source_continuation_refocus_equivalent:forall prefix prefix_fuel remaining body_fuel iw cfg context expected types body
 setup after memory published body_memory values final,
 continuation_independent_of_prefixb prefix body=true->
 eval_instruction_prefix prefix_fuel iw cfg context prefix setup memory=Returned(remaining,(after,published))->
 (eval_region_in_context body_fuel iw cfg context expected types body after body_memory=Returned(values,final)<->
 eval_region_in_context body_fuel iw cfg context expected types body setup body_memory=Returned(values,final)).
Proof.
 intros prefix prefix_fuel remaining body_fuel iw cfg context expected types body setup after memory published body_memory values final Independent Prefix.
 eapply scoped_region_completion_equivalent;[apply source_region_scoped_self|].
 intros id Member;eapply actual_prefix_outside_results;[exact Prefix|].
 eapply result_ids_disjointb_sound;[exact Independent|exact Member].
Qed.
