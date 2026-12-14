(** * Small execution facts used by the row simulation.
    A completed FP32 store wrote one valid word at a resolved offset that is a
    multiple of four; completed instruction lists have fuel-independent
    results; single-instruction lists and empty yields unfold directly. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingBits RuntimeBinding RuntimeTypes RuntimeMemory ExecutionOutcome Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref TypedStorage TypedMemref TypedMemory AccessEvents LaunchContext.
From Kcert.Spec.problem Require Import FloatingObservation NumericalObservation.
From Kcert.Analyses.memory Require Import NumericalOutputStore.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Forms.reassociate_fma_carries Require Import ScopedPrefix MemoryTransport.
Import ListNotations.
Open Scope Z_scope.

Theorem fp32_store_effect : forall iw cfg ctx memory view args value final,
  eval_runtime_memref_store iw cfg ctx memory (FloatingMemrefBinding Binary32 view) args value=Returned final ->
  exists raw offset allocation,value=FloatingBinding (FloatBits Binary32 raw) /\ floating_raw_valid Binary32 raw /\
    resolve_memref_access iw view args=Returned offset /\ (exists k,offset=4*k) /\
    memory (view_allocation view)=Some allocation /\
    final=floating_write_memory (config_byte_order cfg) memory (view_allocation view) allocation offset Binary32 raw.
Proof.
  intros iw cfg ctx memory view args value final Store.
  pose proof Store as Original.
  unfold eval_runtime_memref_store,traced_runtime_memref_store in Store.
  destruct (runtime_view_check (FloatingMemrefBinding Binary32 view)) eqn:Check;[|discriminate].
  cbn [runtime_view_layout] in Store.
  destruct value as [scalar|view'|[actual raw|actual]|format' view'];cbn [runtime_store_value] in Store;try discriminate.
  destruct (floating_format_eqb actual Binary32 && floating_raw_validb actual raw) eqn:Valid;[|discriminate].
  apply Bool.andb_true_iff in Valid as [Format RawValid].
  apply floating_format_eqb_spec in Format; subst actual.
  apply floating_raw_validb_spec in RawValid.
  assert (Typed:typed_view_valid {|typed_view_kind:=FloatingStorage Binary32;typed_view_layout:=view|}).
  { apply typed_view_check_spec;exact Check. }
  rewrite runtime_floating_store_compatibility in Original by assumption.
  destruct (typed_memref_store_safe _ _ _ _ _ _ _ _ Original) as [_ [_ [_ [offset [Resolved _]]]]].
  cbn [typed_view_layout] in Resolved.
  rewrite <- runtime_floating_store_compatibility in Original by assumption.
  destruct (actual_floating_store_encoded _ _ _ _ _ _ _ _ _ _ Typed RawValid Resolved Original) as [allocation [Present Write]].
  exists raw,offset,allocation;split;[reflexivity|];split;[exact RawValid|];split;[exact Resolved|].
  split;[|split;[exact Present|exact Write]].
  unfold resolve_memref_access in Resolved.
  destruct (decode_indices iw args) as [indices|];[|discriminate].
  destruct (indices_check (view_extents view) indices);[|discriminate].
  destruct (nonnegative_indexb iw (view_offset view+dot_indices indices (view_strides view)));[|discriminate].
  injection Resolved as <-;unfold memref_byte_offset.
  unfold typed_view_valid in Typed;cbn in Typed;rewrite Typed;cbn.
  eexists;reflexivity.
Qed.

Lemma single_prefix_run : forall fuel iw cfg context instruction env memory rest local final,
  eval_instruction_prefix fuel iw cfg context [instruction] env memory=Returned (rest,(local,final)) ->
  exists inner,fuel=S inner /\ rest=inner /\
    eval_instruction_in_context iw cfg context inner (eval_region_in_context inner iw cfg context) instruction env memory=
      Returned (local,final).
Proof.
  intros fuel iw cfg context instruction env memory rest local final Run;cbn [eval_instruction_prefix] in Run.
  destruct (check_execution_context iw context) as [[]| | | |];cbn [bind_execution] in Run;try discriminate.
  destruct fuel as [|inner];[discriminate|].
  destruct (eval_instruction_in_context iw cfg context inner (eval_region_in_context inner iw cfg context) instruction env memory)
    as [[next state]| | | |] eqn:Step;cbn [bind_execution] in Run;try discriminate.
  cbn [eval_instruction_prefix] in Run;injection Run as <- <- <-;exists inner;auto.
Qed.

Lemma region_end_returned : forall fuel iw cfg context env memory values final,
  eval_region_in_context fuel iw cfg context YieldExit [] (RegionEnd YieldExit []) env memory=Returned (values,final) ->
  values=[] /\ final=memory.
Proof.
  intros fuel iw cfg context env memory values final Run;destruct fuel as [|fuel];cbn in Run;
    destruct (check_execution_context iw context) as [[]| | | |];cbn in Run;try discriminate;inversion Run;subst;split;reflexivity.
Qed.

Lemma prefix_deterministic : forall instructions first_fuel second_fuel iw cfg context env memory
    first_rest first_local first_final second_rest second_local second_final,
  eval_instruction_prefix first_fuel iw cfg context instructions env memory=Returned (first_rest,(first_local,first_final)) ->
  eval_instruction_prefix second_fuel iw cfg context instructions env memory=Returned (second_rest,(second_local,second_final)) ->
  first_local=second_local /\ first_final=second_final.
Proof.
  intros instructions first_fuel second_fuel iw cfg context env memory first_rest first_local first_final second_rest second_local second_final
    First Second.
  destruct (Nat.le_ge_cases first_fuel second_fuel) as [Less|Less].
  - rewrite (prefix_complete_more_fuel _ _ _ _ _ _ _ _ _ _ _ Less First) in Second;inversion Second;auto.
  - rewrite (prefix_complete_more_fuel _ _ _ _ _ _ _ _ _ _ _ Less Second) in First;inversion First;auto.
Qed.

Lemma numerical_observation_same_slots : forall order first second budget left right,
  (forall slot,In slot first <-> In slot second) ->
  numerical_memory_observation order first budget left right -> numerical_memory_observation order second budget left right.
Proof.
  intros order first second budget left right Same [Headers [Frame Observe]].
  split;[exact Headers|];split.
  - eapply memory_framing_slots_mono;[|exact Frame];intros slot Hin;apply Same;exact Hin.
  - intros slot Hin;apply Observe,Same,Hin.
Qed.

Lemma views_avoid_agree : forall excluded views first second,
  views_avoid excluded views first -> (forall id,In id views -> second id=first id) -> views_avoid excluded views second.
Proof.
  intros excluded views first second Avoid Agree id Inside.
  rewrite (Agree id Inside);exact (Avoid id Inside).
Qed.

Lemma memories_agree_except_sym : forall excluded first second,
  memories_agree_except excluded first second -> memories_agree_except excluded second first.
Proof. intros excluded first second Agree id Other;symmetry;apply Agree,Other. Qed.
Lemma memories_agree_except_trans : forall excluded first middle second,
  memories_agree_except excluded first middle -> memories_agree_except excluded middle second ->
  memories_agree_except excluded first second.
Proof. intros excluded first middle second A B id Other;rewrite (A id Other);apply B,Other. Qed.
Lemma floating_write_agrees : forall order memory id allocation offset format raw,
  memories_agree_except id memory (floating_write_memory order memory id allocation offset format raw).
Proof.
  intros order memory id allocation offset format raw other Other;unfold floating_write_memory.
  rewrite replace_allocation_other by exact Other;reflexivity.
Qed.
