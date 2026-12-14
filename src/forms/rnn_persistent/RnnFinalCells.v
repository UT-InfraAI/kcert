(** * Words left by agreeing writers; events of the planned sequence; distinct allocations (assembly, LSTM)

    - [word_agreed]: a word is left in [apply_writes memory evs] when some write of [evs] covers each of its
      four cells and every write covering one of them stores exactly that word at that position. No
      uniqueness of the writer is needed (race freedom is the plan's business; here only the value matters).
    - [word_event_covers]: which word a word store covers.
    - [plan_sequence_member] / [member_plan_sequence]: the events of [plan_sequence] are those of the threads'
      planned block phases.
    - [alloc_distinct]: in a phase launch whose views sit at pairwise disjoint regions ([Apart] of
      [RnnFootPairs]) and are ready in the start memory ([rt_readyR]), two views of the launch share an
      allocation only if they are the same view, and (for shared views) of the same block. *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PhaseCertificate WordMemory WordCells ViewAccess.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnPhaseThread RnnFootPairs RnnPhasePlan.
Import ListNotations.
Open Scope Z_scope.

(** ** Agreeing writers *)
Lemma cells_agreed : forall l memory a off pos bs, memory a <> None -> l <> [] ->
  (forall e, In e l -> writes_cell e a off = true /\ event_offset e = 4 * pos /\ event_bytes e = bs) ->
  phase_cell (apply_writes memory l) a off = nth_error bs (Z.to_nat (off - 4 * pos)).
Proof.
  intros l memory a off pos bs Present; induction l as [|e l IH] using rev_ind; intros Ne All; [contradiction|].
  rewrite apply_writes_app; cbn [apply_writes fold_left]; rewrite write_event_cell.
  destruct (All e ltac:(apply in_or_app; right; left; reflexivity)) as [W [Off Bytes]]; rewrite W, Off, Bytes.
  destruct (apply_writes memory l a) eqn:F; [reflexivity|].
  exfalso; exact (apply_writes_present l memory a Present F).
Qed.

Theorem word_agreed : forall memory evs a pos bs, memory a <> None -> length bs = 4%nat -> Forall byte_valid bs ->
  (forall index, (index < 4)%nat -> exists e, In e evs /\ writes_cell e a (4 * pos + Z.of_nat index) = true) ->
  (forall e index, (index < 4)%nat -> In e evs -> writes_cell e a (4 * pos + Z.of_nat index) = true ->
     event_offset e = 4 * pos /\ event_bytes e = bs) ->
  word_at (apply_writes memory evs) a pos bs.
Proof.
  intros memory evs a pos bs Present Len Valid Some1 Agree.
  apply cells_word_at; split; [apply apply_writes_present, Present|split; [exact Len|split; [exact Valid|]]].
  intros index Below.
  rewrite (apply_writes_cell_filter evs memory memory a _ (conj (fun x => x) (fun x => x)) eq_refl).
  rewrite (cells_agreed _ memory a _ pos bs Present).
  - f_equal; lia.
  - destruct (Some1 index Below) as [e [In_e W]]; intros E.
    assert (C : In e (cell_writes a (4 * pos + Z.of_nat index) evs)) by (apply filter_In; split; assumption).
    rewrite E in C; destruct C.
  - intros e In_e; apply filter_In in In_e as [In_e W]; split; [exact W|exact (Agree e index Below In_e W)].
Qed.

Lemma word_event_covers : forall owner mode id domain base pos value bytes a off, length bytes = 4%nat ->
  writes_cell (word_event owner mode id domain base pos value bytes) a off = true ->
  mode = WriteAccess /\ id = a /\ 4 * pos <= off < 4 * pos + 4.
Proof.
  intros owner mode id domain base pos value bytes a off Len W.
  rewrite word_writes_cell in W by exact Len.
  rewrite !andb_true_iff, Nat.eqb_eq, Z.leb_le, Z.ltb_lt in W; destruct W as [[[Wm E] Lo] Hi].
  split; [destruct mode; [discriminate|reflexivity]|split; [exact E|lia]].
Qed.
Lemma word_pos : forall pos pos' index, (index < 4)%nat -> 4 * pos' <= 4 * pos + Z.of_nat index < 4 * pos' + 4 -> pos' = pos.
Proof. intros; lia. Qed.

(** ** Events of the planned sequence *)
Theorem plan_sequence_member : forall c0 plan e, In e (plan_sequence c0 plan) ->
  exists i th p, nth_error (collective_threads c0) i = Some th /\ (p <= plan_phases plan (block_of_thread th))%nat /\
    In e (run_events (plan_steps plan i p)).
Proof.
  intros c0 plan e Inside; unfold plan_sequence in Inside; apply in_flat_map in Inside as [p [_ Inside]].
  destruct (pool_events_member _ _ _ _ Inside) as [i [th [Found In_e]]]; cbn [Nat.add] in In_e.
  destruct (Nat.leb_spec p (plan_phases plan (block_of_thread th))) as [Le|]; [|destruct In_e].
  exists i, th, p; split; [exact Found|split; [exact Le|exact In_e]].
Qed.
Theorem member_plan_sequence : forall c0 plan i th p e, nth_error (collective_threads c0) i = Some th ->
  (p <= plan_phases plan (block_of_thread th))%nat -> In e (run_events (plan_steps plan i p)) -> In e (plan_sequence c0 plan).
Proof.
  intros c0 plan i th p e Found Le In_e; unfold plan_sequence; apply in_flat_map; exists p; split.
  - apply in_seq; pose proof (plan_bound_above (collective_threads c0) plan i th Found); lia.
  - apply (pool_events_in _ 0 _ i th _ Found); cbn [Nat.add]; destruct (Nat.leb_spec p (plan_phases plan (block_of_thread th)));
      [exact In_e|lia].
Qed.

(** ** Distinct allocations *)
Section Distinct.
Variables (dims : rnn_dims) (dirs G : nat) (settings : interleaving_settings) (M : byte_memory).
Variables (env : barrier_thread -> runtime_environment) (desc : barrier_thread -> nat -> memref_descriptor).
Variables (ext : nat -> Z) (dom : Z -> nat -> memory_domain) (base : Z -> nat -> Z) (valloc : Z -> nat -> nat).
Local Notation launch th := (thread_context (collective_thread th)).
Local Notation blk_of th := (gpu_identity_value (launch th) GpuBlockId AxisX).
Local Notation D := (z dirs).
Local Notation HU := (z (rd_hidden dims / rd_units dims)).
Hypothesis ExtPos : forall k, In k view_ids -> 0 < ext k.
Hypothesis Apart : forall b1 b2 k1 k2 p1 p2, 0 <= b1 < D * HU -> 0 <= b2 < D * HU -> In k1 view_ids -> In k2 view_ids ->
  0 <= p1 < ext k1 -> 0 <= p2 < ext k2 -> (k1 <> k2 \/ (In k1 shared_ids /\ b1 <> b2)) -> dom b1 k1 = dom b2 k2 ->
  base b1 k1 + 4 * p1 + 4 <= base b2 k2 + 4 * p2 \/ base b2 k2 + 4 * p2 + 4 <= base b1 k1 + 4 * p1.
Local Notation thr := (rnn_thread dims dirs G settings M env desc ext dom base valloc).

Lemma ready_place : forall th k, thr th -> In k view_ids -> exists a, M (view_allocation (desc th k)) = Some a /\
  allocation_domain a = dom (blk_of th) k /\ allocation_base a = base (blk_of th) k.
Proof.
  intros th k R Hk; destruct (rt_placement _ _ _ _ _ _ _ _ _ _ _ th R k Hk) as [a [Found [Dm [Bs _]]]].
  exists a; auto.
Qed.

Theorem alloc_distinct : forall th th' k k', thr th -> thr th' -> In k view_ids -> In k' view_ids ->
  view_allocation (desc th k) = view_allocation (desc th' k') -> k = k' /\ (~ In k shared_ids \/ blk_of th = blk_of th').
Proof.
  intros th th' k k' R R' Hk Hk' E.
  destruct (ready_place th k R Hk) as [a [Fa [Da Ba]]]; destruct (ready_place th' k' R' Hk') as [a' [Fa' [Da' Ba']]].
  rewrite E, Fa' in Fa; injection Fa as <-.
  pose proof (rt_blk _ _ _ _ _ _ _ _ _ _ _ th R) as B1; pose proof (rt_blk _ _ _ _ _ _ _ _ _ _ _ th' R') as B2.
  pose proof (ExtPos k Hk); pose proof (ExtPos k' Hk').
  destruct (Nat.eq_dec k k') as [<-|Ne].
  - split; [reflexivity|].
    destruct (in_dec Nat.eq_dec k shared_ids) as [Sh|NSh]; [right|left; exact NSh].
    destruct (Z.eq_dec (blk_of th) (blk_of th')) as [Eb|Nb]; [exact Eb|exfalso].
    pose proof (Apart _ _ k k 0 0 B1 B2 Hk Hk ltac:(lia) ltac:(lia) (or_intror (conj Sh Nb)) ltac:(congruence)); lia.
  - exfalso; pose proof (Apart _ _ k k' 0 0 B1 B2 Hk Hk' ltac:(lia) ltac:(lia) (or_introl Ne) ltac:(congruence)); lia.
Qed.
End Distinct.
