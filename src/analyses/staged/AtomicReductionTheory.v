(** * Derived theory for phase-separated atomic and commutative reductions
    Proves over [Kcert.Spec.machine.AtomicReduction]:
    1. Reflection lemmas for atomic operators and reduction regions.
    2. Bitwise-exact integer permutation invariance / arrival-order determinism
       ([atomic_int_reduction_perm_invariant]), exact signed non-overflow
       summation ([atomic_add_s32_exact_no_overflow]), and exact modular
       unsigned summation ([atomic_add_u32_exact_mod]).
    3. Single-step regular/atomic commutation ([regular_write_atomic_update_commute])
       and closing-fence phase-separation determinism
       ([phase_separated_reduction_deterministic]).

    Zero custom axioms: every theorem is [Closed under the global context]. *)

From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith
  Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory AtomicReduction.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Operator reflection and 32-bit integer reduction theory *)

Lemma atomic_op_eqb_spec : forall a b, atomic_op_eqb a b = true <-> a = b.
Proof.
  intros [] []; cbn; split; intro H; try reflexivity; discriminate.
Qed.

Lemma wrap_u32_range : forall x, 0 <= wrap_u32 x < u32_modulus.
Proof.
  intro x. unfold wrap_u32, u32_modulus. apply Z.mod_pos_bound. lia.
Qed.

Lemma wrap_u32_idemp : forall x, wrap_u32 (wrap_u32 x) = wrap_u32 x.
Proof.
  intro x. unfold wrap_u32. apply Z.mod_mod. unfold u32_modulus; lia.
Qed.

Lemma wrap_u32_small : forall x, 0 <= x < u32_modulus -> wrap_u32 x = x.
Proof.
  intros x H. unfold wrap_u32. apply Z.mod_small. exact H.
Qed.

Lemma to_s32_range : forall x, s32_in_range (to_s32 x).
Proof.
  intro x. unfold s32_in_range, to_s32.
  pose proof (wrap_u32_range x) as H.
  unfold u32_modulus, i32_half, i32_min, i32_max in *.
  destruct (Z.ltb_spec (wrap_u32 x) 2147483648); lia.
Qed.

Lemma to_s32_wrap_u32 : forall x, to_s32 (wrap_u32 x) = to_s32 x.
Proof.
  intro x. unfold to_s32. rewrite wrap_u32_idemp. reflexivity.
Qed.

Lemma to_s32_id : forall x, s32_in_range x -> to_s32 x = x.
Proof.
  intros x H. unfold s32_in_range, i32_min, i32_max in H.
  unfold to_s32, wrap_u32, u32_modulus, i32_half.
  destruct (Z_le_gt_dec 0 x) as [Hpos | Hneg].
  - rewrite Z.mod_small by lia.
    destruct (Z.ltb_spec x 2147483648); lia.
  - assert (Hmod : x mod 4294967296 = x + 4294967296).
    { replace x with ((x + 4294967296) + (-1) * 4294967296) at 1 by ring.
      rewrite Z.mod_add by lia.
      apply Z.mod_small. lia. }
    rewrite Hmod.
    destruct (Z.ltb_spec (x + 4294967296) 2147483648); lia.
Qed.

Lemma wrap_u32_to_s32 : forall x, wrap_u32 (to_s32 x) = wrap_u32 x.
Proof.
  intro x. unfold to_s32.
  destruct (Z.ltb_spec (wrap_u32 x) i32_half).
  - apply wrap_u32_idemp.
  - unfold wrap_u32.
    replace (x mod u32_modulus - u32_modulus)
      with (x mod u32_modulus + (-1) * u32_modulus) by ring.
    rewrite Z.mod_add by (unfold u32_modulus; lia).
    apply Z.mod_mod. unfold u32_modulus; lia.
Qed.

Lemma apply_atomic_int_op_range : forall op acc u,
  0 <= apply_atomic_int_op op acc u < u32_modulus.
Proof.
  intros op acc u. destruct op; cbn; try apply wrap_u32_range.
  - pose proof (wrap_u32_range acc). pose proof (wrap_u32_range u). lia.
  - pose proof (wrap_u32_range acc). pose proof (wrap_u32_range u). lia.
Qed.

Lemma apply_atomic_int_op_right_comm : forall op acc u1 u2,
  atomic_op_is_int_commutative op = true ->
  apply_atomic_int_op op (apply_atomic_int_op op acc u1) u2 =
  apply_atomic_int_op op (apply_atomic_int_op op acc u2) u1.
Proof.
  intros op acc u1 u2 Hc.
  destruct op; try discriminate; cbn.
  - unfold wrap_u32.
    rewrite !Z.add_mod_idemp_l by (unfold u32_modulus; lia).
    f_equal. ring.
  - rewrite !to_s32_wrap_u32.
    rewrite (to_s32_id (Z.min (to_s32 acc) (to_s32 u1))),
            (to_s32_id (Z.min (to_s32 acc) (to_s32 u2))).
    + f_equal. lia.
    + pose proof (to_s32_range acc). pose proof (to_s32_range u2).
      unfold s32_in_range in *; lia.
    + pose proof (to_s32_range acc). pose proof (to_s32_range u1).
      unfold s32_in_range in *; lia.
  - rewrite !to_s32_wrap_u32.
    rewrite (to_s32_id (Z.max (to_s32 acc) (to_s32 u1))),
            (to_s32_id (Z.max (to_s32 acc) (to_s32 u2))).
    + f_equal. lia.
    + pose proof (to_s32_range acc). pose proof (to_s32_range u2).
      unfold s32_in_range in *; lia.
    + pose proof (to_s32_range acc). pose proof (to_s32_range u1).
      unfold s32_in_range in *; lia.
  - unfold wrap_u32.
    rewrite !Z.add_mod_idemp_l by (unfold u32_modulus; lia).
    f_equal. ring.
  - rewrite (wrap_u32_small (Z.min (wrap_u32 acc) (wrap_u32 u1))),
            (wrap_u32_small (Z.min (wrap_u32 acc) (wrap_u32 u2))).
    + lia.
    + pose proof (wrap_u32_range acc). pose proof (wrap_u32_range u2). lia.
    + pose proof (wrap_u32_range acc). pose proof (wrap_u32_range u1). lia.
  - rewrite (wrap_u32_small (Z.max (wrap_u32 acc) (wrap_u32 u1))),
            (wrap_u32_small (Z.max (wrap_u32 acc) (wrap_u32 u2))).
    + lia.
    + pose proof (wrap_u32_range acc). pose proof (wrap_u32_range u2). lia.
    + pose proof (wrap_u32_range acc). pose proof (wrap_u32_range u1). lia.
Qed.

(** Bitwise-exact permutation invariance / arrival-order determinism for all
    6 integer atomic reduction operators ([add/min/max] on [s32/u32]). *)
Theorem atomic_int_reduction_perm_invariant : forall op init l1 l2,
  atomic_op_is_int_commutative op = true ->
  Permutation l1 l2 ->
  fold_atomic_int op init l1 = fold_atomic_int op init l2.
Proof.
  intros op init l1 l2 Hc Hperm.
  unfold fold_atomic_int.
  generalize (wrap_u32 init) as acc.
  induction Hperm; intro acc; cbn.
  - reflexivity.
  - apply IHHperm.
  - rewrite apply_atomic_int_op_right_comm by exact Hc. reflexivity.
  - etransitivity; [apply IHHperm1 | apply IHHperm2].
Qed.

Lemma sum_Z_perm : forall l1 l2, Permutation l1 l2 -> sum_Z l1 = sum_Z l2.
Proof.
  intros l1 l2 Hperm. unfold sum_Z. induction Hperm; cbn; lia.
Qed.

Lemma sum_abs_Z_perm : forall l1 l2, Permutation l1 l2 -> sum_abs_Z l1 = sum_abs_Z l2.
Proof.
  intros l1 l2 Hperm. unfold sum_abs_Z. induction Hperm; cbn; lia.
Qed.

Lemma sum_Z_le_sum_abs_Z : forall xs, Z.abs (sum_Z xs) <= sum_abs_Z xs.
Proof.
  unfold sum_Z, sum_abs_Z.
  induction xs as [|x xs IH]; cbn; [lia|].
  pose proof (Z.abs_triangle x (fold_right Z.add 0 xs)). lia.
Qed.

Lemma fold_atomic_add_mod : forall op init us,
  (op = AtomAddI32 \/ op = AtomAddU32) ->
  fold_left (apply_atomic_int_op op) us (wrap_u32 init) =
  wrap_u32 (init + sum_Z us).
Proof.
  intros op init us Hop.
  unfold sum_Z. revert init.
  induction us as [|u rest IH]; intro init; cbn.
  - replace (init + 0) with init by ring. reflexivity.
  - assert (Hstep : apply_atomic_int_op op (wrap_u32 init) u = wrap_u32 (init + u)).
    { destruct Hop as [-> | ->]; cbn; unfold wrap_u32;
        rewrite Z.add_mod_idemp_l by (unfold u32_modulus; lia); reflexivity. }
    rewrite Hstep, IH. f_equal. ring.
Qed.

(** Exact signed 32-bit addition under checked signed non-overflow bound:
    for ANY arrival permutation [vs] of [us], if [|init| + sum |u_i| <= 2^31 - 1],
    the two's-complement result equals the exact mathematical integer sum
    [init + sum_Z us] with zero wraparound. *)
Theorem atomic_add_s32_exact_no_overflow : forall init us vs,
  Permutation us vs ->
  Z.abs init + sum_abs_Z us <= i32_max ->
  to_s32 (fold_atomic_int AtomAddI32 init vs) = init + sum_Z us.
Proof.
  intros init us vs Hperm Hbound.
  unfold fold_atomic_int.
  rewrite fold_atomic_add_mod by (left; reflexivity).
  rewrite <- (sum_Z_perm us vs Hperm).
  rewrite to_s32_wrap_u32.
  apply to_s32_id.
  unfold s32_in_range, i32_min, i32_max in *.
  pose proof (sum_Z_le_sum_abs_Z us).
  pose proof (Z.abs_triangle init (sum_Z us)).
  lia.
Qed.

(** Exact modular unsigned 32-bit addition across any arrival permutation. *)
Theorem atomic_add_u32_exact_mod : forall init us vs,
  Permutation us vs ->
  fold_atomic_int AtomAddU32 init vs = wrap_u32 (init + sum_Z us).
Proof.
  intros init us vs Hperm.
  unfold fold_atomic_int.
  rewrite fold_atomic_add_mod by (right; reflexivity).
  rewrite (sum_Z_perm us vs Hperm). reflexivity.
Qed.

(** ** 2. Reduction region reflection and phase-separated epoch soundness *)

Lemma range_overlapsb_spec : forall off1 len1 off2 len2,
  range_overlapsb off1 len1 off2 len2 = true <-> range_overlaps off1 len1 off2 len2.
Proof.
  intros. unfold range_overlapsb, range_overlaps.
  rewrite !Bool.andb_true_iff, !Z.ltb_lt. tauto.
Qed.

Lemma addr_overlaps_regionb_spec : forall alloc off size r,
  addr_overlaps_regionb alloc off size r = true <-> addr_overlaps_region alloc off size r.
Proof.
  intros. unfold addr_overlaps_regionb, addr_overlaps_region.
  rewrite Bool.andb_true_iff, Nat.eqb_eq, range_overlapsb_spec. tauto.
Qed.

Lemma reduction_region_disjointb_spec : forall alloc off size active,
  reduction_region_disjointb alloc off size active = true <->
  reduction_region_disjoint alloc off size active.
Proof.
  intros alloc off size active.
  unfold reduction_region_disjointb, reduction_region_disjoint.
  rewrite forallb_forall, Forall_forall.
  split; intros H r Hin.
  - specialize (H r Hin). rewrite Bool.negb_true_iff in H.
    intro Hov. apply addr_overlaps_regionb_spec in Hov. congruence.
  - specialize (H r Hin). rewrite Bool.negb_true_iff.
    destruct (addr_overlaps_regionb alloc off size r) eqn:E; [|reflexivity].
    apply addr_overlaps_regionb_spec in E. contradiction.
Qed.

Lemma word_in_regionb_spec : forall alloc off r,
  word_in_regionb alloc off r = true <-> word_in_region alloc off r.
Proof.
  intros. unfold word_in_regionb, word_in_region.
  rewrite !Bool.andb_true_iff, Nat.eqb_eq, !Z.leb_le, Z.eqb_eq. tauto.
Qed.

Lemma word_in_region_overlaps : forall alloc off r,
  word_in_region alloc off r -> addr_overlaps_region alloc off 4 r.
Proof.
  intros alloc off r [Ha [Hlo [Hhi _]]].
  split; [exact Ha|]. unfold range_overlaps. lia.
Qed.

Lemma regular_write_not_in_region : forall active alloc off r,
  reduction_region_disjoint alloc off 4 active ->
  In r active ->
  ~ word_in_region alloc off r.
Proof.
  intros active alloc off r Hdisj Hin Hword.
  unfold reduction_region_disjoint in Hdisj.
  rewrite Forall_forall in Hdisj.
  apply (Hdisj r Hin).
  apply word_in_region_overlaps. exact Hword.
Qed.

Definition active_trace_wf (active : list reduction_region) (evs : list epoch_event) : Prop :=
  Forall (active_event_wf active) evs.

Fixpoint regular_writes_at (alloc : nat) (off : Z) (evs : list epoch_event) : list Z :=
  match evs with
  | [] => []
  | EvRegularWrite _ a o v :: rest =>
      if Nat.eqb a alloc && Z.eqb o off
      then v :: regular_writes_at alloc off rest
      else regular_writes_at alloc off rest
  | _ :: rest => regular_writes_at alloc off rest
  end.

Fixpoint atomic_updates_at (alloc : nat) (off : Z) (evs : list epoch_event) : list Z :=
  match evs with
  | [] => []
  | EvAtomicUpdate _ a o _ v :: rest =>
      if Nat.eqb a alloc && Z.eqb o off
      then v :: atomic_updates_at alloc off rest
      else atomic_updates_at alloc off rest
  | _ :: rest => atomic_updates_at alloc off rest
  end.

(** Exact characterization of memory after an active epoch for any location
    INSIDE an active reduction region [r]: regular writes never touch it, so
    its final word is solely the fold of atomic updates targeting it. *)
Lemma run_epoch_in_reduction_region : forall active evs st r alloc off,
  regions_pairwise_disjoint active ->
  active_trace_wf active evs ->
  In r active ->
  word_in_region alloc off r ->
  res_mem (run_epoch_events evs st) alloc off =
  fold_left (apply_atomic_int_op (rr_op r)) (atomic_updates_at alloc off evs)
    (res_mem st alloc off).
Proof.
  intros active evs.
  induction evs as [|ev rest IH]; intros st r alloc off Hpw Hwf Hin Hword; cbn.
  - reflexivity.
  - inversion Hwf as [|? ? Hev Hrest]; subst.
    destruct ev as [ctx a o | ctx a o v | ctx a o op v |].
    + cbn. apply (IH st r alloc off Hpw Hrest Hin Hword).
    + cbn.
      destruct Hev as [_ Hdisj].
      erewrite (IH _ r alloc off Hpw Hrest Hin Hword).
      cbn. unfold word_mem_write.
      destruct (Nat.eqb alloc a && Z.eqb off o) eqn:E.
      * apply Bool.andb_true_iff in E as [Ea Eo].
        apply Nat.eqb_eq in Ea. apply Z.eqb_eq in Eo. subst.
        exfalso. exact (regular_write_not_in_region active a o r Hdisj Hin Hword).
      * reflexivity.
    + cbn.
      destruct Hev as [r' [Hin' [Hword' [_ [Hop _]]]]].
      destruct (Nat.eqb a alloc && Z.eqb o off) eqn:E.
      * apply Bool.andb_true_iff in E as [Ea Eo].
        apply Nat.eqb_eq in Ea. apply Z.eqb_eq in Eo. subst.
        assert (Hr : r' = r) by (eapply Hpw; eauto).
        subst r'.
        erewrite (IH _ r alloc off Hpw Hrest Hin Hword).
        cbn. unfold word_mem_atomic.
        rewrite Nat.eqb_refl, Z.eqb_refl. reflexivity.
      * erewrite (IH _ r alloc off Hpw Hrest Hin Hword).
        cbn. unfold word_mem_atomic.
        assert (E' : (Nat.eqb alloc a && Z.eqb off o)%bool = false).
        { rewrite Nat.eqb_sym, Z.eqb_sym. exact E. }
        rewrite E'. reflexivity.
    + inversion Hev.
Qed.

(** Exact characterization of memory after an active epoch for any location
    OUTSIDE all active reduction regions: atomic updates never touch it, so
    its final word depends solely on the regular writes targeting it. *)
Lemma run_epoch_outside_reduction_regions : forall active evs st alloc off,
  active_trace_wf active evs ->
  (forall r, In r active -> ~ word_in_region alloc off r) ->
  res_mem (run_epoch_events evs st) alloc off =
  fold_left (fun _ v => wrap_u32 v) (regular_writes_at alloc off evs)
    (res_mem st alloc off).
Proof.
  intros active evs.
  induction evs as [|ev rest IH]; intros st alloc off Hwf Hout; cbn.
  - reflexivity.
  - inversion Hwf as [|? ? Hev Hrest]; subst.
    destruct ev as [ctx a o | ctx a o v | ctx a o op v |].
    + cbn. apply (IH st alloc off Hrest Hout).
    + cbn.
      destruct (Nat.eqb a alloc && Z.eqb o off) eqn:E.
      * apply Bool.andb_true_iff in E as [Ea Eo].
        apply Nat.eqb_eq in Ea. apply Z.eqb_eq in Eo. subst.
        erewrite (IH _ alloc off Hrest Hout).
        cbn. unfold word_mem_write. rewrite Nat.eqb_refl, Z.eqb_refl. reflexivity.
      * erewrite (IH _ alloc off Hrest Hout).
        cbn. unfold word_mem_write.
        assert (E' : (Nat.eqb alloc a && Z.eqb off o)%bool = false).
        { rewrite Nat.eqb_sym, Z.eqb_sym. exact E. }
        rewrite E'. reflexivity.
    + cbn.
      destruct Hev as [r' [Hin' [Hword' _]]].
      erewrite (IH _ alloc off Hrest Hout).
      cbn. unfold word_mem_atomic.
      destruct (Nat.eqb alloc a && Z.eqb off o) eqn:E.
      * apply Bool.andb_true_iff in E as [Ea Eo].
        apply Nat.eqb_eq in Ea. apply Z.eqb_eq in Eo. subst.
        exfalso. exact (Hout r' Hin' Hword').
      * reflexivity.
    + inversion Hev.
Qed.

(** Commutation of a single regular write (disjoint from active regions) and
    a single atomic update (inside an active region). *)
Theorem regular_write_atomic_update_commute : forall active st ctx1 a1 o1 v1 ctx2 a2 o2 op v2,
  res_active st = active ->
  reduction_region_disjoint a1 o1 4 active ->
  (exists r, In r active /\ word_in_region a2 o2 r) ->
  forall a o,
    res_mem (step_epoch_event (EvRegularWrite ctx1 a1 o1 v1)
               (step_epoch_event (EvAtomicUpdate ctx2 a2 o2 op v2) st)) a o =
    res_mem (step_epoch_event (EvAtomicUpdate ctx2 a2 o2 op v2)
               (step_epoch_event (EvRegularWrite ctx1 a1 o1 v1) st)) a o.
Proof.
  intros active st ctx1 a1 o1 v1 ctx2 a2 o2 op v2 _ Hdisj [r [Hin Hword]] a o.
  cbn. unfold word_mem_write, word_mem_atomic.
  destruct (Nat.eqb a a1 && Z.eqb o o1) eqn:E1;
    destruct (Nat.eqb a a2 && Z.eqb o o2) eqn:E2; try reflexivity.
  apply Bool.andb_true_iff in E1 as [Ea1 Eo1].
  apply Bool.andb_true_iff in E2 as [Ea2 Eo2].
  apply Nat.eqb_eq in Ea1. apply Z.eqb_eq in Eo1.
  apply Nat.eqb_eq in Ea2. apply Z.eqb_eq in Eo2.
  subst. exfalso.
  exact (regular_write_not_in_region active a2 o2 r Hdisj Hin Hword).
Qed.

(** Phase-separation soundness:
    Under pairwise disjoint active reduction regions (whose initial words are
    valid 32-bit words), ANY two valid interleaved schedules [tr1], [tr2]
    followed by a closing fence [EvFenceRelease] that have:
    - the same sequence of regular writes at every non-reduction location, and
    - any arrival permutation of atomic updates at every reduction location,
    produce the EXACT SAME closed post-fence memory state at EVERY location. *)
Theorem phase_separated_reduction_deterministic :
  forall (m0 : word_memory) (active : list reduction_region)
         (tr1 tr2 : list epoch_event),
    (forall a o, 0 <= m0 a o < u32_modulus) ->
    regions_pairwise_disjoint active ->
    Forall (fun r => atomic_op_is_int_commutative (rr_op r) = true) active ->
    active_trace_wf active tr1 ->
    active_trace_wf active tr2 ->
    (forall a o, regular_writes_at a o tr1 = regular_writes_at a o tr2) ->
    (forall a o, Permutation (atomic_updates_at a o tr1) (atomic_updates_at a o tr2)) ->
    let st0 := {| res_mem := m0; res_active := active; res_closed := false |} in
    let f1 := run_epoch_events (tr1 ++ [EvFenceRelease]) st0 in
    let f2 := run_epoch_events (tr2 ++ [EvFenceRelease]) st0 in
    res_closed f1 = true /\
    res_closed f2 = true /\
    res_active f1 = [] /\
    res_active f2 = [] /\
    (forall a o, res_mem f1 a o = res_mem f2 a o).
Proof.
  intros m0 active tr1 tr2 Hm0 Hpw Hcomm Hwf1 Hwf2 Hreg Hperm st0 f1 f2.
  assert (Happ : forall evs ev s,
    run_epoch_events (evs ++ [ev]) s = step_epoch_event ev (run_epoch_events evs s)).
  { induction evs as [|e rest IH]; intros ev s; cbn; [reflexivity | apply IH]. }
  subst f1 f2.
  rewrite !Happ.
  repeat split; try reflexivity.
  intros a o. cbn.
  destruct (existsb (word_in_regionb a o) active) eqn:Hex.
  - apply existsb_exists in Hex as [r [Hin Hwordb]].
    apply word_in_regionb_spec in Hwordb.
    erewrite (run_epoch_in_reduction_region active tr1 st0 r a o Hpw Hwf1 Hin Hwordb).
    erewrite (run_epoch_in_reduction_region active tr2 st0 r a o Hpw Hwf2 Hin Hwordb).
    cbn.
    rewrite Forall_forall in Hcomm.
    specialize (Hcomm r Hin).
    pose proof (atomic_int_reduction_perm_invariant (rr_op r) (m0 a o)
                  (atomic_updates_at a o tr1) (atomic_updates_at a o tr2)
                  Hcomm (Hperm a o)) as Hinv.
    unfold fold_atomic_int in Hinv.
    rewrite wrap_u32_small in Hinv by (apply Hm0).
    exact Hinv.
  - assert (Hout : forall r, In r active -> ~ word_in_region a o r).
    { intros r Hin Hword.
      apply word_in_regionb_spec in Hword.
      assert (Htrue : existsb (word_in_regionb a o) active = true).
      { apply existsb_exists. exists r. split; assumption. }
      congruence. }
    erewrite (run_epoch_outside_reduction_regions active tr1 st0 a o Hwf1 Hout).
    erewrite (run_epoch_outside_reduction_regions active tr2 st0 a o Hwf2 Hout).
    cbn. rewrite Hreg. reflexivity.
Qed.
