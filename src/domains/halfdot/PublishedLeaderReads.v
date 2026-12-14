(** Exact typed leader reads retain actual published partial bits and flags. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeMemory RuntimeTypes ExecutionOutcome FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AccessEvents.
From Kcert.Analyses Require Import publication.BlockWordPublication.
From Kcert.Analyses Require Import publication.OwnedPublishedWordArray.
From Kcert.Analyses Require Import halfdot.LeaderFlags.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition leader_flag_raw(flag:bool):Z := if flag then 1 else 0.
Definition leader_published_slot iw cfg memory partial_view flag_view index partial flag :=
 (exists raw,partial=FloatingBinding(FloatBits Binary32 raw) /\
 initialized_word cfg memory(view_allocation partial_view)(4*index)raw /\value_well_formed iw(Bits(Integer W32)raw)) /\
 initialized_word cfg memory(view_allocation flag_view)(4*index)(leader_flag_raw flag).
Theorem leader_flag_word_wellformed : forall iw flag,
 value_well_formed iw(Bits(Integer W32)(leader_flag_raw flag)).
Proof. intros [] [];apply value_wfb_spec;vm_compute;reflexivity. Qed.
Theorem leader_published_exact_pair_read : forall iw cfg owner memory partial_view flag_view extent index partial flag,
 dense_owned_word_access iw cfg owner memory partial_view extent ->
 dense_owned_word_access iw cfg owner memory flag_view extent ->0<=index<extent ->
 leader_published_slot iw cfg memory partial_view flag_view index partial flag ->
 exists partial_event flag_event,
 traced_runtime_memref_load iw cfg owner memory(FloatingMemrefBinding Binary32 partial_view)[Bits Index index]=Returned(partial,partial_event) /\
 traced_runtime_memref_load iw cfg owner memory(MemrefBinding flag_view)[Bits Index index]=Returned(leader_flag_binding flag,flag_event) /\
 event_owner partial_event=owner /\event_owner flag_event=owner /\
 event_allocation partial_event=view_allocation partial_view /\event_allocation flag_event=view_allocation flag_view /\
 event_width partial_event=Store32 /\event_width flag_event=Store32 /\event_offset partial_event=4*index /\event_offset flag_event=4*index.
Proof.
 intros iw cfg owner memory partial_view flag_view extent index partial flag PartialAccess FlagAccess Range[[raw[-> [PartialReady PartialValid]]]FlagReady].
 destruct(dense_owned_exact_fp32_published_read _ _ _ _ _ _ _ _ PartialAccess Range PartialReady PartialValid)
 as[partial_event[Partial[PO[PA[PW PF]]]]].
 destruct(dense_owned_exact_i32_published_read _ _ _ _ _ _ _ _ FlagAccess Range FlagReady(leader_flag_word_wellformed iw flag))
 as[flag_event[Flag[FO[FA[FW FF]]]]].
 exists partial_event,flag_event;repeat split;assumption.
Qed.

Definition published_leader_step iw cfg owner memory partial_view flag_view index initial valid :=
 bind_execution(traced_runtime_memref_load iw cfg owner memory(FloatingMemrefBinding Binary32 partial_view)[Bits Index index])
 (fun loaded=>bind_execution(traced_runtime_memref_load iw cfg owner memory(MemrefBinding flag_view)[Bits Index index])
 (fun flag=>match fst flag with
 |ScalarBinding flag_value=>bind_execution(eval_scalar iw leader_flag_and_operation[leader_flag_word valid;flag_value])
 (fun next_flag=>bind_execution(eval_floating iw(FloatBinary Binary32 NearestEven ComputeAdd)[initial;fst loaded])
 (fun next=>Returned([next;ScalarBinding next_flag],memory)))
 |_=>Unsupported "leader publication flag is not a scalar" end)).
Theorem actual_published_leader_step_exact : forall iw cfg owner memory partial_view flag_view extent index partial flag initial valid result,
 dense_owned_word_access iw cfg owner memory partial_view extent ->dense_owned_word_access iw cfg owner memory flag_view extent ->
 0<=index<extent ->leader_published_slot iw cfg memory partial_view flag_view index partial flag ->
 eval_floating iw(FloatBinary Binary32 NearestEven ComputeAdd)[initial;partial]=Returned result ->
 published_leader_step iw cfg owner memory partial_view flag_view index initial valid=
 Returned([result;leader_flag_binding(valid&&flag)],memory).
Proof.
 intros iw cfg owner memory partial_view flag_view extent index partial flag initial valid result PA FA Range Slot Add.
 destruct(leader_published_exact_pair_read _ _ _ _ _ _ _ _ _ _ PA FA Range Slot)as(pe&fe&Partial&Flag&Fields).
 unfold published_leader_step;rewrite Partial;cbn[bind_execution];rewrite Flag;cbn[bind_execution leader_flag_binding fst].
 rewrite leader_flag_and_exact;cbn[bind_execution];rewrite Add;reflexivity.
Qed.
Theorem actual_published_leader_step_invert : forall iw cfg owner memory partial_view flag_view extent index partial flag initial valid values final,
 dense_owned_word_access iw cfg owner memory partial_view extent ->dense_owned_word_access iw cfg owner memory flag_view extent ->
 0<=index<extent ->leader_published_slot iw cfg memory partial_view flag_view index partial flag ->
 published_leader_step iw cfg owner memory partial_view flag_view index initial valid=Returned(values,final) ->
 exists result,eval_floating iw(FloatBinary Binary32 NearestEven ComputeAdd)[initial;partial]=Returned result /\
 values=[result;leader_flag_binding(valid&&flag)] /\final=memory.
Proof.
 intros iw cfg owner memory partial_view flag_view extent index partial flag initial valid values final PA FA Range Slot Execute.
 destruct(leader_published_exact_pair_read _ _ _ _ _ _ _ _ _ _ PA FA Range Slot)as(pe&fe&Partial&Flag&Fields).
 unfold published_leader_step in Execute;rewrite Partial in Execute;cbn[bind_execution]in Execute;
 rewrite Flag in Execute;cbn[bind_execution leader_flag_binding fst]in Execute;
 rewrite leader_flag_and_exact in Execute;cbn[bind_execution]in Execute.
 destruct(eval_floating iw(FloatBinary Binary32 NearestEven ComputeAdd)[initial;partial])as[result|reason| |reason|reason]eqn:Add;
 cbn[bind_execution]in Execute;try discriminate;inversion Execute;exists result;auto.
Qed.
