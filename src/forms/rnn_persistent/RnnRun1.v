(** * More straight-line run facts over specified environments (milestone 7, sub-phases 1-2)

    [senv_ext]: two value functions that agree on [ids] give the same environment [senv _ env0 ids]
    (Leibniz, no extensionality), so the runs of the separate sub-phases, each stated with its own value
    function, compose on the environments they share. [eval_index_mul_wrap]: an [Index64] product wraps
    modulo [2^64]. [bword] is the raw word of a binding; loaded words and +0 are [wordb] of their raw word.
    [write_event_word]: a word write applied to a memory is [store_word]; [run_word_store_ev] is
    [RnnRun.run_word_store] with the memory written as [write_event]. [run_seq_writes]: a family of items
    that leave the environment unchanged and write memory, each from the memory the earlier items left. *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingOps ExecutionOutcome RuntimeTypes
  RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace AddressBinding.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps ViewAccess WordMemory.
From Kcert.Forms.row_scan_stage Require Import StagedControl.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnRun.
Import ListNotations.
Open Scope Z_scope.

Lemma senv_ext : forall (V W : nat -> runtime_binding) env0 ids, (forall x, In x ids -> V x = W x) ->
  senv V env0 ids = senv W env0 ids.
Proof.
  intros V W env0 ids; induction ids as [|x ids IH] using rev_ind; intros Same; [reflexivity|].
  rewrite !senv_snoc, IH by (intros y Inside; apply Same; apply in_or_app; left; exact Inside).
  rewrite (Same x) by (apply in_or_app; right; left; reflexivity); reflexivity.
Qed.

Lemma eval_index_mul_wrap : forall left right, 0 <= left < 2^64 -> 0 <= right < 2^64 ->
  eval_scalar Index64 (index_binary Mul) [Bits Index left; Bits Index right] = Returned (Bits Index ((left * right) mod 2^64)).
Proof.
  intros left right Left Right; unfold eval_scalar; cbn [validate_scalar_operation scalar_arguments_check index_binary
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index left), (value_wfb_index right) by (rewrite modulus_value; lia).
  cbn; unfold make_bits, normalize_bits; reflexivity.
Qed.

(** ** Raw words of bindings *)
Definition bword (b : runtime_binding) : Z :=
  match b with FloatingBinding (FloatBits Binary32 w) => w | _ => 0 end.

Lemma load_bword : forall cfg bytes, flat_load_binding Index64 cfg bytes = wordb (bword (flat_load_binding Index64 cfg bytes)) /\
  0 <= bword (flat_load_binding Index64 cfg bytes) < 2^32 /\
  floating_raw_valid Binary32 (bword (flat_load_binding Index64 cfg bytes)).
Proof.
  intros cfg bytes; split; [reflexivity|]; cbn [flat_load_binding bword]; change (storage_type Store32) with (Integer W32).
  pose proof (normalized_word_valid (decode_integer (config_byte_order cfg) bytes)) as Valid.
  split; [unfold floating_raw_validb in Valid; apply Bool.andb_true_iff in Valid as [A B];
    apply Z.leb_le in A; apply Z.ltb_lt in B; change (floating_capacity Binary32) with (2^32) in B; lia|].
  apply floating_raw_validb_spec; exact Valid.
Qed.
Lemma zero_bword : wordb 0 = wordb (bword (wordb 0)) /\ 0 <= bword (wordb 0) < 2^32 /\ floating_raw_valid Binary32 (bword (wordb 0)).
Proof. split; [reflexivity|]; split; [cbn; lia|apply floating_raw_validb_spec; reflexivity]. Qed.

(** A loaded word or +0. *)
Definition word_like cfg (b : runtime_binding) : Prop := (exists bytes, b = flat_load_binding Index64 cfg bytes) \/ b = wordb 0.
Lemma word_like_bword : forall cfg b, word_like cfg b -> b = wordb (bword b) /\ 0 <= bword b < 2^32 /\
  floating_raw_valid Binary32 (bword b).
Proof. intros cfg b [[bytes ->]| ->]; [apply load_bword|apply zero_bword]. Qed.

(** ** Word writes *)
Lemma write_event_word : forall memory owner id domain base position value bytes,
  write_event memory (word_event owner WriteAccess id domain base position value bytes) = store_word memory id position bytes.
Proof. reflexivity. Qed.

Lemma apply_writes_view : forall iw cfg owner mode memory events descriptor extent domain base,
  view_at iw cfg owner mode memory descriptor extent domain base ->
  view_at iw cfg owner mode (apply_writes memory events) descriptor extent domain base.
Proof. intros; eapply view_at_headers; [eassumption|apply apply_writes_headers]. Qed.

Lemma apply_writes_reads : forall memory events, Forall (fun e => event_mode e = ReadAccess) events ->
  apply_writes memory events = memory.
Proof.
  intros memory events; revert memory; induction events as [|e events IH]; intros memory Reads; [reflexivity|].
  inversion Reads as [|? ? Mode Rest]; subst; cbn [apply_writes fold_left]; unfold write_event at 2; rewrite Mode; apply IH; exact Rest.
Qed.

Section Store.
Variable V : nat -> runtime_binding.
Variable cfg : byte_memory_config.
Variable limits : launch_limits.
Variable launch : launch_context.
Local Notation context := (PhysicalContext limits launch).
Hypothesis checked : check_execution_context Index64 context = Returned tt.
Variable env0 : runtime_environment.
Local Notation E := (senv V env0).
Local Notation owner := (execution_access_context context).

Lemma run_word_store_ev : forall expected types memory ids view value index descriptor extent domain base position raw,
  view_at Index64 cfg owner WriteAccess memory descriptor extent domain base -> 0 <= position < extent -> 0 <= raw < 2^32 ->
  ~ In view ids -> env0 view = Some (FloatingMemrefBinding Binary32 descriptor) ->
  In index ids -> V index = idx position -> In value ids -> V value = wordb raw ->
  code_run Index64 cfg context expected types [StoreInstruction view value [index]] (E ids) memory
    [Some (word_event owner WriteAccess (view_allocation descriptor) domain base position (Bits (Integer W32) raw)
      (flat_store_bytes cfg raw))]
    (E ids) (apply_writes memory [word_event owner WriteAccess (view_allocation descriptor) domain base position
      (Bits (Integer W32) raw) (flat_store_bytes cfg raw)]).
Proof.
  intros; cbn [apply_writes fold_left]; rewrite write_event_word; eapply run_word_store; eassumption.
Qed.
End Store.

(** ** A family of memory-writing items *)
Lemma run_seq_writes : forall V iw cfg context expected types env0 (code : nat -> list structured_instruction)
    (ev : nat -> list byte_access_event) a n ids M,
  (forall x, (a <= x < a + n)%nat -> exists steps,
    code_run iw cfg context expected types (code x) (senv V env0 ids) (apply_writes M (flat_map ev (seq a (x - a)))) steps
      (senv V env0 ids) (apply_writes M (flat_map ev (seq a (x - a)) ++ ev x)) /\ run_events steps = ev x) ->
  exists steps, code_run iw cfg context expected types (flat_map code (seq a n)) (senv V env0 ids) M steps
    (senv V env0 ids) (apply_writes M (flat_map ev (seq a n))) /\ run_events steps = flat_map ev (seq a n).
Proof.
  intros V iw cfg context expected types env0 code ev a n ids M Each; induction n as [|n IH].
  - exists []; split; [apply code_run_nil|reflexivity].
  - destruct IH as [steps [Run Events]]; [intros x Range; apply Each; lia|].
    destruct (Each (a + n)%nat ltac:(lia)) as [more [Last LastEvents]].
    replace (a + n - a)%nat with n in Last by lia.
    exists (steps ++ more); rewrite seq_S, !flat_map_app; cbn [flat_map]; rewrite !app_nil_r.
    split; [|rewrite run_events_app, Events, LastEvents; reflexivity].
    exact (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Last).
Qed.

Lemma map_as_flat_map : forall (A B : Type) (f : A -> B) l, map f l = flat_map (fun x => [f x]) l.
Proof. intros A B f l; induction l as [|x l IH]; [reflexivity|cbn; rewrite IH; reflexivity]. Qed.
