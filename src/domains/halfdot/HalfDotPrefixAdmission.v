(** Raw FP16 half-dot operands from compiled readonly prefix certificates.
    The generic prefix facts live in ReadonlyPrefixAdmissionFacts. *)
From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar StructuredIR RuntimeBinding RuntimeStructured ExecutionOutcome SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext OperationalReplay AddressBinding.
From Kcert.Analyses Require Import prefix.PrefixExecution admission.AdmissionCertificate readonly.ReadonlyPrefixReadSetTransport readonly.ReadonlyPrefixAdmissionFacts halfdot.HalfDotForm halfdot.GuardedHalfDotLoopCoupling.
Import ListNotations.

Theorem admitted_readonly_half_prefix_raw:forall iw facts form
 (checked:checked_readonly_prefix_facts iw facts(half_dot_prefix form))fuel cfg context base env memory,
 admission_lookup(readonly_prefix_next_facts _ _ _ checked)(half_dot_left(half_dot_suffix form))=Some(AdmissionFloating Binary16)->
 admission_lookup(readonly_prefix_next_facts _ _ _ checked)(half_dot_right(half_dot_suffix form))=Some(AdmissionFloating Binary16)->
 check_execution_context iw context=Returned tt ->
 admission_environment_models iw cfg(execution_access_context context)base facts env ->
 memory_initialized_extension base memory ->
 original_half_prefix_raw fuel iw cfg context form env memory.
Proof.
 intros iw facts form checked fuel cfg context base env memory LeftFact RightFact Context Model Memory remaining local Executed.
 destruct(readonly_prefix_admitted_after_success _ _ _ checked cfg context base env memory fuel remaining local memory
   Context Model Memory Executed)as[After Extension].
 pose proof(After(half_dot_left(half_dot_suffix form)))as Left;rewrite LeftFact in Left.
 pose proof(After(half_dot_right(half_dot_suffix form)))as Right;rewrite RightFact in Right.
 destruct Left as[left[Left[rawleft[LeftRaw LeftValid]]]],Right as[right[Right[rawright[RightRaw RightValid]]]].
 subst left right;exists rawleft,rawright;auto.
Qed.

(** Carry-independent raw operands can be recovered from an admitted reference
    state while the actual source carry has another value. Source admission is
    used on the reference state at a reached IV; a raw bit-pattern restriction
    on the actual carry is unnecessary. *)
Theorem admitted_reference_half_prefix_raw:forall iw facts form
 (checked:checked_readonly_prefix_facts iw facts(half_dot_prefix form))fuel cfg context base reference actual memory,
 readonly_prefix_checkb(half_dot_prefix form)=true ->
 readonly_prefix_results_absentb facts(half_dot_prefix form)=true ->
 admission_lookup(readonly_prefix_next_facts _ _ _ checked)(half_dot_left(half_dot_suffix form))=Some(AdmissionFloating Binary16)->
 admission_lookup(readonly_prefix_next_facts _ _ _ checked)(half_dot_right(half_dot_suffix form))=Some(AdmissionFloating Binary16)->
 check_execution_context iw context=Returned tt ->
 admission_environment_models iw cfg(execution_access_context context)base facts reference ->
 memory_initialized_extension base memory ->
 environments_agree_on(readonly_prefix_required_ids(half_dot_prefix form)
   [half_dot_left(half_dot_suffix form);half_dot_right(half_dot_suffix form)])actual reference ->
 original_half_prefix_raw fuel iw cfg context form actual memory.
Proof.
 intros iw facts form checked fuel cfg context base reference actual memory Supported Absent LeftFact RightFact Context Model Memory Agree
   remaining local Executed.
 assert(Fresh:prefix_results_fresh(half_dot_prefix form)reference).
 { eapply admitted_readonly_prefix_results_fresh;eassumption. }
 assert(Headers:memory_headers_equal memory memory).
 { intros id;destruct(memory id);reflexivity. }
 destruct(checked_readonly_prefix_readset_transport _ _ _ _ _ _ _ _ _ _ _ _ _ Supported Agree Fresh Headers
   (prefix_load_memory_agreement_refl _ _ _ _ _ _)Executed)as[Frame[after[Prefix Agreement]]].
 destruct(admitted_readonly_half_prefix_raw iw facts form checked fuel cfg context base reference memory
   LeftFact RightFact Context Model Memory remaining after Prefix)as[left[right[Left Right]]].
 exists left,right;split.
 - rewrite(Agreement(half_dot_left(half_dot_suffix form))ltac:(cbn;auto));exact Left.
 - rewrite(Agreement(half_dot_right(half_dot_suffix form))ltac:(cbn;auto));exact Right.
Qed.
