(** * The staging copy loop of [loop.map_group_pipeline] as an exact thread segment (#1639, step 3b.2).
    One thread [t0] of a block runs
<<
    for e in [t0, hi) step T { g := base + e; v := z[g]; W[e] := v }
>>
    ([Candidate.sk_copy]). Each iteration [p] reads the staged word [z[b+p]] and writes it to [W[p]], with one
    exact read event and one exact write event. [copy_segment] gives the segment run, its events
    ([copy_events]) and its final memory ([copy_memory]: the words stored in iteration order). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue ExecutionOutcome RuntimeTypes
  RuntimeBinding Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun ScalarSteps ViewAccess WordMemory.
From Kcert.Forms.row_scan_stage Require Import StagedThread StagedScan.
Import ListNotations.
Open Scope Z_scope.

Definition copy_raw cfg (bytes:list Z) : Z :=
  normalize_bits Index64 (storage_type Store32) (decode_integer (config_byte_order cfg) bytes).

Lemma copy_raw_range : forall cfg bytes, 0 <= copy_raw cfg bytes < 2^32.
Proof.
  intros cfg bytes; unfold copy_raw, normalize_bits.
  change (scalar_modulus Index64 (storage_type Store32)) with (2^32); apply Z.mod_pos_bound; lia.
Qed.

Lemma copy_load_binding : forall cfg bytes,
  flat_load_binding Index64 cfg bytes = FloatingBinding (FloatBits Binary32 (copy_raw cfg bytes)).
Proof. reflexivity. Qed.

Definition copy_body (g v base e z W:nat) : structured_region :=
  RegionDo (ScalarInstruction g (index_binary Add) [base; e])
  (RegionDo (LoadInstruction v z [g])
  (RegionDo (StoreInstruction W v [e]) (RegionEnd YieldExit []))).

Definition copy_loop (t0 hi cT e g v base z W:nat) : structured_instruction :=
  ForInstruction t0 hi cT e [] [] [] [] (copy_body g v base e z W).

Section Copy.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis checked:check_execution_context Index64 context=Returned tt.
Local Notation owner:=(execution_access_context context).

Variables (idt idhi idT ide idg idv idbase idz idW:nat).
Variables (env:runtime_environment) (t0 hi T b:Z).
Variables (dz dW:memref_descriptor) (Ez SZ:Z) (zdom wdom:memory_domain) (zbase wbase:Z) (zw:Z -> list Z).
Hypothesis Et : env idt = Some (ScalarBinding (Bits Index t0)).
Hypothesis Ehi : env idhi = Some (ScalarBinding (Bits Index hi)).
Hypothesis ET : env idT = Some (ScalarBinding (Bits Index T)).
Hypothesis Ebase : env idbase = Some (ScalarBinding (Bits Index b)).
Hypothesis Ez_bind : env idz = Some (FloatingMemrefBinding Binary32 dz).
Hypothesis EW_bind : env idW = Some (FloatingMemrefBinding Binary32 dW).
Hypothesis Fe : env ide = None.
Hypothesis Fg : env idg = None.
Hypothesis Fv : env idv = None.
Hypothesis Dids : ide <> idg /\ ide <> idv /\ idg <> idv /\ idz <> idg /\ idz <> idv /\ idz <> ide /\
  idW <> idg /\ idW <> idv /\ idW <> ide /\ idbase <> ide /\ idbase <> idg /\ idbase <> idv.
Hypothesis Rt : 0 <= t0 < 2^62.
Hypothesis RT : 0 < T.
Hypothesis Rhi : 0 <= hi <= SZ.
Hypothesis Rb : 0 <= b.
Hypothesis Rz : b + SZ <= Ez.
Hypothesis Small : Ez + T < 2^62 /\ SZ + T < 2^62.
Hypothesis Apart : view_allocation dz <> view_allocation dW.

Definition copy_read p :=
  word_event owner ReadAccess (view_allocation dz) zdom zbase (b + p) (flat_load_value Index64 cfg (zw (b + p))) (zw (b + p)).
Definition copy_write p :=
  word_event owner WriteAccess (view_allocation dW) wdom wbase p (Bits (Integer W32) (copy_raw cfg (zw (b + p))))
    (flat_store_bytes cfg (copy_raw cfg (zw (b + p)))).

Fixpoint copy_events (k:nat) (p:Z) : list byte_access_event :=
  match k with
  | O => []
  | S k => if p <? hi then copy_read p :: copy_write p :: copy_events k (p + T) else []
  end.

Fixpoint copy_memory (k:nat) (m:byte_memory) (p:Z) : byte_memory :=
  match k with
  | O => m
  | S k => if p <? hi then copy_memory k (store_word m (view_allocation dW) p (flat_store_bytes cfg (copy_raw cfg (zw (b + p)))))
             (p + T) else m
  end.

Definition copy_ready (m:byte_memory) : Prop :=
  view_at Index64 cfg owner ReadAccess m dz Ez zdom zbase /\
  view_at Index64 cfg owner WriteAccess m dW SZ wdom wbase /\
  forall i, b <= i < b + hi -> word_at m (view_allocation dz) i (zw i).

Lemma copy_ready_store : forall m p bytes, length bytes = 4%nat -> copy_ready m ->
  copy_ready (store_word m (view_allocation dW) p bytes).
Proof.
  intros m p bytes L [Rz' [Rw Words]]; split; [|split].
  - exact (view_at_headers _ _ _ _ _ _ _ _ _ _ Rz' (store_word_headers _ _ _ _)).
  - exact (view_at_headers _ _ _ _ _ _ _ _ _ _ Rw (store_word_headers _ _ _ _)).
  - intros i Ri; apply word_at_store_other; [exact L|left; exact Apart|exact (Words i Ri)].
Qed.

Definition copy_local p := extend (extend (extend env ide (ScalarBinding (Bits Index p))) idg
  (ScalarBinding (Bits Index (b + p)))) idv (flat_load_binding Index64 cfg (zw (b + p))).

Lemma copy_iteration : forall m p, 0 <= p < hi -> copy_ready m ->
  segment_run Index64 cfg context YieldExit [] (copy_body idg idv idbase ide idz idW)
    (extend env ide (ScalarBinding (Bits Index p))) m [None; Some (copy_read p); Some (copy_write p)]
    (RegionEnd YieldExit []) (copy_local p)
    (store_word m (view_allocation dW) p (flat_store_bytes cfg (copy_raw cfg (zw (b + p))))).
Proof.
  intros m p Rp [Rz' [Rw Words]].
  destruct Dids as [D1 [D2 [D3 [D4 [D5 [D6 [D7 [D8 [D9 [D10 [D11 D12]]]]]]]]]]].
  change [None; Some (copy_read p); Some (copy_write p)] with ([None] ++ [Some (copy_read p)] ++ [Some (copy_write p)]).
  eapply segment_trans.
  { eapply (segment_scalar cfg context checked).
    - apply lookup_scalars_two; [rewrite extend_other by congruence; exact Ebase|apply extend_same].
    - assert (H64 : b + p < 2^64) by (clear - Rp Rb Rz Rhi Small RT; lia). apply eval_index_add; [exact Rb|exact (proj1 Rp)|exact H64].
    - apply bind_fresh_extend; rewrite extend_other by congruence; exact Fg. }
  eapply segment_trans.
  { unfold copy_read; eapply (segment_word_load cfg context checked).
    - exact Rz'.
    - clear - Rp Rb Rz Rhi; lia.
    - rewrite !extend_other by congruence; exact Ez_bind.
    - apply extend_same.
    - apply Words; clear - Rp; lia.
    - apply bind_fresh_extend; rewrite !extend_other by congruence; exact Fv. }
  unfold copy_write, copy_local; eapply (segment_word_store cfg context checked).
  - exact Rw.
  - clear - Rp Rhi; lia.
  - apply copy_raw_range.
  - rewrite !extend_other by congruence; exact EW_bind.
  - rewrite !extend_other by congruence; apply extend_same.
  - rewrite extend_same, copy_load_binding; reflexivity.
Qed.

Definition copy_parent rest : region_resume :=
  {| resume_exit := YieldExit; resume_types := []; resume_results := []; resume_region := rest; resume_environment := env |}.

Lemma copy_iterations : forall k m p, 0 <= p -> hi - p <= Z.of_nat k -> copy_ready m -> forall expected types rest,
  exists steps, loop_iterations Index64 cfg context
    {| resume_exit := expected; resume_types := types; resume_results := []; resume_region := rest; resume_environment := env |}
    ide [] [] (copy_body idg idv idbase ide idz idW) hi T p [] m steps [] (copy_memory k m p) /\
    run_events steps = copy_events k p /\ copy_ready (copy_memory k m p) /\ (length steps <= 4 * k)%nat.
Proof.
  induction k as [|k IH]; intros m p Rp Rk Ready expected types rest.
  - exists []; split; [apply LoopExit; [lia|reflexivity]|split; [reflexivity|split; [exact Ready|cbn; lia]]].
  - cbn [copy_events copy_memory].
    destruct (Z.ltb_spec p hi) as [Below|Above].
    2: { exists []; split; [apply LoopExit; [lia|reflexivity]|split; [reflexivity|split; [exact Ready|cbn; lia]]]. }
    set (m1 := store_word m (view_allocation dW) p (flat_store_bytes cfg (copy_raw cfg (zw (b + p))))).
    assert (Ready1 : copy_ready m1) by (apply copy_ready_store; [apply store_bytes_shape|exact Ready]).
    destruct (IH m1 (p + T) ltac:(lia) ltac:(lia) Ready1 expected types rest) as [steps [Loop [Events [Ready2 Len]]]].
    exists ([None; Some (copy_read p); Some (copy_write p)] ++ None :: steps).
    split; [|split; [|split; [exact Ready2|cbn [length app]; lia]]].
    + eapply LoopIteration with (yielded := []).
      * exact Below.
      * reflexivity.
      * apply signed_range_small; lia.
      * cbn [bind_runtime_values resume_environment].
        rewrite make_index_small by lia; rewrite bind_fresh_extend by exact Fe; reflexivity.
      * exact (copy_iteration m p ltac:(lia) Ready).
      * reflexivity.
      * reflexivity.
      * exact Loop.
    + rewrite run_events_app; cbn [run_events flat_map observation_list app]; fold (run_events steps); rewrite Events.
      reflexivity.
Qed.

(** The copy loop: [k] bounds the iteration count ([hi <= k]). *)
Theorem copy_segment : forall k m expected types rest, hi <= Z.of_nat k -> copy_ready m ->
  exists steps, segment_run Index64 cfg context expected types
    (RegionDo (copy_loop idt idhi idT ide idg idv idbase idz idW) rest) env m steps rest env (copy_memory k m t0) /\
    run_events steps = copy_events k t0 /\ copy_ready (copy_memory k m t0) /\ (length steps <= 4 * k + 1)%nat.
Proof.
  intros k m expected types rest Rk Ready.
  destruct (copy_iterations k m t0 (proj1 Rt) ltac:(lia) Ready expected types rest) as [steps [Loop [Events [Ready2 Len]]]].
  exists (None :: steps); split; [|split; [exact Events|split; [exact Ready2|cbn [length]; lia]]].
  unfold copy_loop; eapply segment_for with (lo := t0) (hi := hi) (delta := T) (values := []).
  - exact checked.
  - unfold lookup_scalar; rewrite Et; reflexivity.
  - unfold lookup_scalar; rewrite Ehi; reflexivity.
  - unfold lookup_scalar; rewrite ET; reflexivity.
  - reflexivity.
  - reflexivity.
  - cbn [scalar_arguments_check]; rewrite !value_wfb_index by (change (scalar_modulus Index64 Index) with (2^64); lia).
    reflexivity.
  - reflexivity.
  - rewrite signed_index_small by lia; lia.
  - rewrite !signed_index_small by lia; exact Loop.
  - reflexivity.
Qed.

(** ** The words of the copy. *)
Lemma copy_memory_headers : forall k m p, memory_headers_equal m (copy_memory k m p).
Proof.
  induction k as [|k IH]; intros m p; cbn [copy_memory]; [intros id; reflexivity|].
  destruct (p <? hi); [|intros id; reflexivity].
  intros id; rewrite (store_word_headers m (view_allocation dW) p (flat_store_bytes cfg (copy_raw cfg (zw (b + p)))) id); apply IH.
Qed.

Lemma copy_memory_other : forall k m p id, id <> view_allocation dW -> copy_memory k m p id = m id.
Proof.
  induction k as [|k IH]; intros m p id Ne; cbn [copy_memory]; [reflexivity|].
  destruct (p <? hi); [|reflexivity].
  rewrite IH by exact Ne; unfold store_word; destruct (m (view_allocation dW)); [|reflexivity].
  apply replace_allocation_other; exact Ne.
Qed.

(** A thread writes exactly the offsets [t0 + j*T < hi]; each holds the copied staged word. *)
Lemma copy_memory_word : forall k m p q, 0 <= p -> hi - p <= Z.of_nat k * T -> m (view_allocation dW) <> None ->
  p <= q < hi -> (q - p) mod T = 0 ->
  word_at (copy_memory k m p) (view_allocation dW) q (flat_store_bytes cfg (copy_raw cfg (zw (b + q)))).
Proof.
  induction k as [|k IH]; intros m p q Rp Rk Present Rq Mq; cbn [copy_memory]; [lia|].
  destruct (Z.ltb_spec p hi) as [Below|Above]; [|lia].
  set (m1 := store_word m (view_allocation dW) p (flat_store_bytes cfg (copy_raw cfg (zw (b + p))))).
  assert (Present1 : m1 (view_allocation dW) <> None).
  { unfold m1, store_word; destruct (m (view_allocation dW)) as [a|]; [|contradiction].
    rewrite replace_allocation_same; discriminate. }
  destruct (Z.eq_dec q p) as [->|Ne].
  - assert (Keep : forall k' m' p', p < p' -> m' (view_allocation dW) <> None ->
      word_at m' (view_allocation dW) p (flat_store_bytes cfg (copy_raw cfg (zw (b + p)))) ->
      word_at (copy_memory k' m' p') (view_allocation dW) p (flat_store_bytes cfg (copy_raw cfg (zw (b + p))))).
    { induction k' as [|k' IHk]; intros m' p' Lt P' W'; cbn [copy_memory]; [exact W'|].
      destruct (p' <? hi); [|exact W'].
      apply IHk; [lia| |].
      - unfold store_word; destruct (m' (view_allocation dW)); [rewrite replace_allocation_same; discriminate|contradiction].
      - apply word_at_store_other; [apply store_bytes_shape|right; lia|exact W']. }
    apply Keep; [lia|exact Present1|].
    apply word_at_store_same; [exact Present|apply store_bytes_shape|apply store_bytes_shape].
  - assert (Step : p + T <= q).
    { pose proof (Z.div_mod (q - p) T ltac:(lia)) as Dm; rewrite Mq, Z.add_0_r in Dm.
      assert (0 < (q - p) / T) by (clear - Rq Ne Dm RT; nia).
      clear - Dm H RT; nia. }
    apply IH; [lia| |exact Present1|lia|].
    + assert (Hk : hi - (p + T) <= Z.of_nat k * T) by (rewrite Nat2Z.inj_succ in Rk; lia); exact Hk.
    + replace (q - (p + T)) with ((q - p) + (-1) * T) by ring; rewrite Z.mod_add by lia; exact Mq.
Qed.

(** Offsets the thread does not own keep their bytes. *)
Lemma copy_memory_unowned : forall k m p q, 0 <= p -> (q < p \/ (q - p) mod T <> 0) ->
  forall a, m (view_allocation dW) = Some a -> exists a', copy_memory k m p (view_allocation dW) = Some a' /\
    read_bytes (allocation_cells a') (4 * q) 4 = read_bytes (allocation_cells a) (4 * q) 4.
Proof.
  induction k as [|k IH]; intros m p q Rp Off a Found; cbn [copy_memory]; [exists a; split; [exact Found|reflexivity]|].
  destruct (p <? hi); [|exists a; split; [exact Found|reflexivity]].
  set (bytes := flat_store_bytes cfg (copy_raw cfg (zw (b + p)))).
  assert (Found1 : store_word m (view_allocation dW) p bytes (view_allocation dW) =
    Some (with_cells a (write_bytes (allocation_cells a) (4 * p) bytes))).
  { unfold store_word; rewrite Found, replace_allocation_same; reflexivity. }
  destruct (IH _ (p + T) q ltac:(lia) ltac:(destruct Off as [Lt|Nm]; [left; lia|right;
      replace (q - (p + T)) with ((q - p) + (-1) * T) by ring; rewrite Z.mod_add by lia; exact Nm]) _ Found1)
    as [a' [Found' Read']].
  exists a'; split; [exact Found'|rewrite Read'; cbn [with_cells allocation_cells]].
  apply read_bytes_write_outside.
  assert (q <> p) by (destruct Off as [Lt|Nm]; [lia|intros ->; rewrite Z.sub_diag, Z.mod_0_l in Nm by lia; contradiction]).
  assert (Lb : length bytes = 4%nat) by apply store_bytes_shape; rewrite Lb.
  destruct (Z.lt_total q p) as [Lt|[Eq|Gt]]; [left; lia|contradiction|right; lia].
Qed.
End Copy.

(** The candidate's copy loop is [copy_loop] over the kernel layout identifiers. *)
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate.
From Kcert.Analyses.groupmap Require Import GroupRedirect.

Lemma sk_copy_loop : forall plan ez rest, gpp_entriesB plan = ez :: rest ->
  sk_copy plan = copy_loop (gk_tid (gpp_next plan)) (gk_zhi (gpp_next plan)) (gk_cT (gpp_next plan))
    (gk_e (gpp_next plan)) (gk_g (gpp_next plan)) (gk_v (gpp_next plan)) (ge_base ez) (gpp_z plan) (ge_wview ez).
Proof. intros plan ez rest E; unfold sk_copy; rewrite E; reflexivity. Qed.
