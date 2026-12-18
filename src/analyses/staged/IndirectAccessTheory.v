(** * Derived theory for bounds-checked indirect accesses and varlen loop bounds

    Proves over [Kcert.Spec.ir.IndirectAccess] and
    [Kcert.Analyses.staged.AtomicReductionTheory]:
    1. Indirect gather race-freedom and schedule permutation determinism
       ([indirect_gather_race_free], [indirect_gather_perm_deterministic]).
    2. Injective plain scatter race-freedom and schedule permutation determinism
       ([indirect_injective_scatter_race_free],
        [indirect_injective_scatter_perm_deterministic]).
    3. Arbitrary colliding non-injective atomic scatter-add determinism
       ([indirect_scatter_add_deterministic]) and exact non-overflow s32 sum
       ([indirect_scatter_add_s32_exact_no_overflow]), composing directly with
       [AtomicReductionTheory.atomic_int_reduction_perm_invariant].
    4. Variable-length [cu_seqlens] segment well-formedness, pairwise
       disjointness, and exact unique partitioning of [[0, total_tokens)]
       ([varlen_segments_wf], [varlen_segments_disjoint],
        [varlen_segments_partition]).

    Zero custom axioms: every theorem is [Closed under the global context]. *)
From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith
  Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.machine Require Import AtomicReduction.
From Kcert.Spec.ir Require Import IndirectAccess.
From Kcert.Analyses.staged Require Import AtomicReductionTheory.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Indirect gather race-freedom and permutation determinism *)

Theorem indirect_gather_race_free : forall g i j a b,
  ig_src_alloc g <> ig_out_alloc g ->
  indices_in_bounds (ig_count g) (ig_extent g) (ig_indices g) ->
  (i < ig_count g)%nat ->
  (j < ig_count g)%nat ->
  In a (gather_task_accesses g i) ->
  In b (gather_task_accesses g j) ->
  (ia_kind a = IaRead -> 0 <= ia_index a < ig_extent g) /\
  ~ indirect_access_conflicts a b.
Proof.
  intros g i j a b Hsep Hbnd Hi Hj Ha Hb.
  cbn [gather_task_accesses In] in Ha, Hb.
  split.
  - intro Hrd. destruct Ha as [<- | [<- | []]]; cbn in *; [apply Hbnd; exact Hi | discriminate].
  - intros (Htask & Halloc & Hidx & Hwr).
    destruct Ha as [<- | [<- | []]]; destruct Hb as [<- | [<- | []]]; cbn in *.
    + destruct Hwr; discriminate.
    + exact (Hsep Halloc).
    + exact (Hsep (eq_sym Halloc)).
    + apply Htask. lia.
Qed.

Lemma step_gather_comm : forall g m i j,
  ig_src_alloc g <> ig_out_alloc g ->
  i <> j ->
  forall a o,
    step_gather g (step_gather g m i) j a o =
    step_gather g (step_gather g m j) i a o.
Proof.
  intros g m i j Hsep Hneq a o.
  unfold step_gather, word_mem_write.
  assert (Hsrc : (Nat.eqb (ig_src_alloc g) (ig_out_alloc g) = false)).
  { apply Nat.eqb_neq; exact Hsep. }
  rewrite Hsrc; cbn [andb].
  destruct (Nat.eqb a (ig_out_alloc g)) eqn:Ea; cbn [andb]; [|reflexivity].
  destruct (Z.eqb_spec o (4 * Z.of_nat j)) as [Ej | Ej];
    destruct (Z.eqb_spec o (4 * Z.of_nat i)) as [Ei | Ei]; try reflexivity.
  lia.
Qed.

Lemma run_gather_ext : forall g ord m1 m2,
  (forall a o, m1 a o = m2 a o) ->
  forall a o, run_gather g ord m1 a o = run_gather g ord m2 a o.
Proof.
  intros g ord. induction ord as [|i rest IH]; intros m1 m2 Heq a o; cbn; [apply Heq|].
  apply IH. intros a' o'. unfold step_gather, word_mem_write.
  rewrite (Heq (ig_src_alloc g) (4 * ig_indices g i)), (Heq a' o'). reflexivity.
Qed.

Theorem indirect_gather_perm_deterministic : forall g ord1 ord2 m0,
  ig_src_alloc g <> ig_out_alloc g ->
  NoDup ord1 ->
  Permutation ord1 ord2 ->
  forall a o, run_gather g ord1 m0 a o = run_gather g ord2 m0 a o.
Proof.
  intros g ord1 ord2 m0 Hsep Hnd Hperm.
  revert m0 Hnd.
  induction Hperm as [| x l1 l2 _ IH | x y l | l1 l2 l3 H1 IH1 H2 IH2]; intros m0 Hnd a o; cbn.
  - reflexivity.
  - inversion Hnd as [|? ? _ Hnd']; subst.
    apply IH; exact Hnd'.
  - inversion Hnd as [|? ? Hnx Hnd1]; subst.
    assert (Hxy : y <> x) by (intro Heq; subst; apply Hnx; left; reflexivity).
    apply run_gather_ext. intros a' o'. apply step_gather_comm; [exact Hsep | exact Hxy].
  - rewrite (IH1 m0 Hnd a o).
    apply IH2. eapply Permutation_NoDup; [exact H1 | exact Hnd].
Qed.

(** ** 2. Injective plain scatter race-freedom and permutation determinism *)

Theorem indirect_injective_scatter_race_free : forall s i j a b,
  indices_in_bounds (is_count s) (is_extent s) (is_indices s) ->
  indices_injective (is_count s) (is_indices s) ->
  (i < is_count s)%nat ->
  (j < is_count s)%nat ->
  In a (scatter_task_accesses s i) ->
  In b (scatter_task_accesses s j) ->
  (0 <= ia_index a < is_extent s) /\ ~ indirect_access_conflicts a b.
Proof.
  intros s i j a b Hbnd Hinj Hi Hj Ha Hb.
  cbn [scatter_task_accesses In] in Ha, Hb.
  destruct Ha as [<- | []]; destruct Hb as [<- | []]; cbn.
  split; [apply Hbnd; exact Hi|].
  intros (Htask & _ & Hidx & _).
  apply Htask. apply Hinj; assumption.
Qed.

Lemma step_scatter_comm : forall s m i j,
  indices_injective (is_count s) (is_indices s) ->
  (i < is_count s)%nat ->
  (j < is_count s)%nat ->
  i <> j ->
  forall a o,
    step_scatter s (step_scatter s m i) j a o =
    step_scatter s (step_scatter s m j) i a o.
Proof.
  intros s m i j Hinj Hi Hj Hneq a o.
  unfold step_scatter, word_mem_write.
  destruct (Nat.eqb a (is_dst_alloc s)) eqn:Ea; cbn [andb]; [|reflexivity].
  destruct (Z.eqb_spec o (4 * is_indices s j)) as [Ej | Ej];
    destruct (Z.eqb_spec o (4 * is_indices s i)) as [Ei | Ei]; try reflexivity.
  exfalso. apply Hneq. apply Hinj; [exact Hi | exact Hj | lia].
Qed.

Lemma run_scatter_ext : forall s ord m1 m2,
  (forall a o, m1 a o = m2 a o) ->
  forall a o, run_scatter s ord m1 a o = run_scatter s ord m2 a o.
Proof.
  intros s ord. induction ord as [|i rest IH]; intros m1 m2 Heq a o; cbn; [apply Heq|].
  apply IH. intros a' o'. unfold step_scatter, word_mem_write. rewrite (Heq a' o'). reflexivity.
Qed.

Theorem indirect_injective_scatter_perm_deterministic : forall s ord1 ord2 m0,
  indices_injective (is_count s) (is_indices s) ->
  Forall (fun i => (i < is_count s)%nat) ord1 ->
  NoDup ord1 ->
  Permutation ord1 ord2 ->
  forall a o, run_scatter s ord1 m0 a o = run_scatter s ord2 m0 a o.
Proof.
  intros s ord1 ord2 m0 Hinj Hall Hnd Hperm.
  revert m0 Hall Hnd.
  induction Hperm as [| x l1 l2 _ IH | x y l | l1 l2 l3 H1 IH1 H2 IH2]; intros m0 Hall Hnd a o; cbn.
  - reflexivity.
  - inversion Hall as [|? ? _ Hall']; subst.
    inversion Hnd as [|? ? _ Hnd']; subst.
    apply IH; assumption.
  - inversion Hall as [|? ? Hx Hall1]; subst.
    inversion Hall1 as [|? ? Hy _]; subst.
    inversion Hnd as [|? ? Hnx _]; subst.
    assert (Hxy : y <> x) by (intro Heq; subst; apply Hnx; left; reflexivity).
    apply run_scatter_ext. intros a' o'.
    apply step_scatter_comm; assumption.
  - rewrite (IH1 m0 Hall Hnd a o).
    apply IH2.
    + rewrite Forall_forall in Hall |- *. intros k Hk.
      apply Hall. eapply Permutation_in; [apply Permutation_sym; exact H1 | exact Hk].
    + eapply Permutation_NoDup; [exact H1 | exact Hnd].
Qed.

(** ** 3. Non-injective colliding atomic scatter-add determinism *)

Fixpoint scatter_add_updates_at (sa : indirect_scatter_add_spec) (a : nat) (o : Z)
    (ord : list nat) : list Z :=
  match ord with
  | [] => []
  | i :: rest =>
      if Nat.eqb a (isa_dst_alloc sa) && Z.eqb o (4 * isa_indices sa i)
      then isa_values sa i :: scatter_add_updates_at sa a o rest
      else scatter_add_updates_at sa a o rest
  end.

Lemma scatter_add_updates_perm : forall sa a o ord1 ord2,
  Permutation ord1 ord2 ->
  Permutation (scatter_add_updates_at sa a o ord1) (scatter_add_updates_at sa a o ord2).
Proof.
  intros sa a o ord1 ord2 Hperm.
  induction Hperm as [| x l1 l2 _ IH | x y l | l1 l2 l3 _ IH1 _ IH2]; cbn [scatter_add_updates_at].
  - constructor.
  - destruct (Nat.eqb a (isa_dst_alloc sa) && Z.eqb o (4 * isa_indices sa x)); [apply perm_skip; exact IH | exact IH].
  - destruct (Nat.eqb a (isa_dst_alloc sa) && Z.eqb o (4 * isa_indices sa x));
      destruct (Nat.eqb a (isa_dst_alloc sa) && Z.eqb o (4 * isa_indices sa y));
      try apply Permutation_refl.
    apply perm_swap.
  - eapply perm_trans; [exact IH1 | exact IH2].
Qed.

Lemma run_scatter_add_characterize : forall sa ord m0 a o,
  run_scatter_add sa ord m0 a o =
  fold_left (apply_atomic_int_op (isa_op sa)) (scatter_add_updates_at sa a o ord) (m0 a o).
Proof.
  intros sa ord. unfold run_scatter_add.
  induction ord as [|i rest IH]; intros m0 a o; cbn [fold_left scatter_add_updates_at]; [reflexivity|].
  rewrite IH. unfold step_scatter_add, word_mem_atomic.
  destruct (Nat.eqb a (isa_dst_alloc sa) && Z.eqb o (4 * isa_indices sa i)); reflexivity.
Qed.

(** Non-injective colliding scatter-add determinism: for ARBITRARY (even
    maximally colliding!) indices, any commutative integer atomic op, and any
    two execution schedules [ord1], [ord2] that are permutations of each other,
    the final memory state is bitwise-identical at EVERY location. *)
Theorem indirect_scatter_add_deterministic : forall sa ord1 ord2 m0,
  atomic_op_is_int_commutative (isa_op sa) = true ->
  (forall a o, 0 <= m0 a o < u32_modulus) ->
  Permutation ord1 ord2 ->
  forall a o, run_scatter_add sa ord1 m0 a o = run_scatter_add sa ord2 m0 a o.
Proof.
  intros sa ord1 ord2 m0 Hcomm Hm0 Hperm a o.
  rewrite !run_scatter_add_characterize.
  pose proof (atomic_int_reduction_perm_invariant (isa_op sa) (m0 a o)
                (scatter_add_updates_at sa a o ord1)
                (scatter_add_updates_at sa a o ord2)
                Hcomm (scatter_add_updates_perm sa a o ord1 ord2 Hperm)) as Hinv.
  unfold fold_atomic_int in Hinv.
  rewrite wrap_u32_small in Hinv by (apply Hm0).
  exact Hinv.
Qed.

(** Exact signed 32-bit scatter-add under checked per-bucket magnitude bound:
    even under arbitrary collisions and arbitrary thread arrival order [ord2],
    the final signed bucket value equals the exact mathematical integer sum. *)
Theorem indirect_scatter_add_s32_exact_no_overflow : forall sa ord1 ord2 m0 a o,
  isa_op sa = AtomAddI32 ->
  (forall a' o', 0 <= m0 a' o' < u32_modulus) ->
  Permutation ord1 ord2 ->
  Z.abs (to_s32 (m0 a o)) + sum_abs_Z (scatter_add_updates_at sa a o ord1) <= i32_max ->
  to_s32 (run_scatter_add sa ord2 m0 a o) =
  to_s32 (m0 a o) + sum_Z (scatter_add_updates_at sa a o ord1).
Proof.
  intros sa ord1 ord2 m0 a o Hop Hm0 Hperm Hbound.
  rewrite run_scatter_add_characterize, Hop.
  pose proof (atomic_add_s32_exact_no_overflow (to_s32 (m0 a o))
                (scatter_add_updates_at sa a o ord1)
                (scatter_add_updates_at sa a o ord2)
                (scatter_add_updates_perm sa a o ord1 ord2 Hperm)
                Hbound) as Hexact.
  unfold fold_atomic_int in Hexact.
  rewrite wrap_u32_to_s32, wrap_u32_small in Hexact by (apply Hm0).
  exact Hexact.
Qed.

(** Bounds safety of colliding scatter-add: under checked index bounds
    [0 <= isa_indices sa i < isa_extent sa] for every token [i < isa_count sa],
    every atomic write targets a word offset inside [[0, 4 * isa_extent sa)],
    and any memory cell outside [(isa_dst_alloc sa, [0, 4 * isa_extent sa))]
    remains untouched across any execution order [ord] of in-range token IDs. *)
Theorem indirect_scatter_add_in_bounds : forall sa ord m0 a o,
  (forall i, (i < isa_count sa)%nat -> 0 <= isa_indices sa i < isa_extent sa) ->
  (forall i, In i ord -> (i < isa_count sa)%nat) ->
  (a <> isa_dst_alloc sa \/ o < 0 \/ o >= 4 * isa_extent sa) ->
  run_scatter_add sa ord m0 a o = m0 a o.
Proof.
  intros sa ord m0 a o Hb Hord Hout.
  unfold run_scatter_add.
  induction ord as [|i rest IH] in m0, Hord |- *; [reflexivity|].
  cbn [fold_left].
  rewrite IH by (intros j Hj; apply Hord; right; exact Hj).
  unfold step_scatter_add, word_mem_atomic.
  assert (Hi : (i < isa_count sa)%nat) by (apply Hord; left; reflexivity).
  pose proof (Hb i Hi) as [Hlo Hhi].
  destruct (Nat.eqb a (isa_dst_alloc sa)) eqn:Ha;
  destruct (Z.eqb o (4 * isa_indices sa i)) eqn:Ho; cbn; try reflexivity.
  apply Nat.eqb_eq in Ha; apply Z.eqb_eq in Ho. lia.
Qed.

(** ** 4. Symbolic / variable-length [cu_seqlens] segment disjointness & partition *)

Lemma nth_error_last : forall (cu : list Z) (d : Z),
  cu <> [] ->
  nth_error cu (length cu - 1) = Some (last cu d).
Proof.
  intros cu d. induction cu as [|x xs IH]; intro Hne; [contradiction|].
  destruct xs as [|y ys]; cbn in *; [reflexivity|].
  rewrite Nat.sub_0_r in IH. exact (IH ltac:(discriminate)).
Qed.

Lemma cu_seqlens_monotone_step : forall cu total_tokens i j a b,
  cu_seqlens_wf cu total_tokens ->
  (i <= j)%nat ->
  nth_error cu i = Some a ->
  nth_error cu j = Some b ->
  a <= b.
Proof.
  intros cu total_tokens i j a b Hwf Hle.
  destruct cu as [|c0 rest]; [contradiction|].
  destruct Hwf as (_ & _ & Hstep).
  revert a b.
  induction Hle as [| j' Hle IH]; intros a b Hi Hj.
  - rewrite Hi in Hj. inversion Hj. lia.
  - assert (Hlt : (j' < length (c0 :: rest))%nat).
    { assert (Hj' : nth_error (c0 :: rest) (S j') <> None) by congruence.
      apply nth_error_Some in Hj'. lia. }
    destruct (nth_error (c0 :: rest) j') as [m|] eqn:Hm;
      [|apply nth_error_None in Hm; lia].
    specialize (IH a m Hi eq_refl).
    specialize (Hstep j' m b Hm Hj).
    lia.
Qed.

Theorem varlen_segments_wf : forall cu total_tokens b seg,
  cu_seqlens_wf cu total_tokens ->
  cu_seqlens_segment cu b = Some seg ->
  varlen_segment_wf total_tokens seg.
Proof.
  intros cu total_tokens b seg Hwf Hseg.
  unfold cu_seqlens_segment in Hseg.
  destruct (nth_error cu b) as [s|] eqn:Hs; [|discriminate].
  destruct (nth_error cu (S b)) as [e|] eqn:He; [|discriminate].
  inversion Hseg; subst seg; cbn.
  destruct cu as [|c0 rest]; [contradiction|].
  destruct Hwf as (Hc0 & Hlast & Hstep).
  assert (Hwf' : cu_seqlens_wf (c0 :: rest) total_tokens) by (repeat split; assumption).
  assert (H0s : 0 <= s).
  { subst c0. eapply cu_seqlens_monotone_step with (i := 0%nat); [exact Hwf' | lia | reflexivity | exact Hs]. }
  assert (Hse : s <= e) by (eapply Hstep; eassumption).
  assert (Hlast_nth : nth_error (c0 :: rest) (length (c0 :: rest) - 1) = Some total_tokens).
  { rewrite <- Hlast. apply nth_error_last. discriminate. }
  assert (HSb_lt : (S b < length (c0 :: rest))%nat) by (apply nth_error_Some; congruence).
  assert (Het : e <= total_tokens).
  { eapply cu_seqlens_monotone_step with (i := S b) (j := (length (c0 :: rest) - 1)%nat);
      [exact Hwf' | lia | exact He | exact Hlast_nth]. }
  unfold varlen_segment_wf; cbn; lia.
Qed.

(** Cross-sequence disjointness: any two distinct variable-length segments
    [b1 <> b2] of a monotone [cu_seqlens] array have ZERO overlapping tokens. *)
Theorem varlen_segments_disjoint : forall cu total_tokens b1 b2 s1 s2 tok,
  cu_seqlens_wf cu total_tokens ->
  b1 <> b2 ->
  cu_seqlens_segment cu b1 = Some s1 ->
  cu_seqlens_segment cu b2 = Some s2 ->
  ~ (token_in_segment tok s1 /\ token_in_segment tok s2).
Proof.
  intros cu total_tokens b1 b2 s1 s2 tok Hwf Hneq H1 H2 [Hin1 Hin2].
  unfold cu_seqlens_segment in H1, H2.
  destruct (nth_error cu b1) as [a1|] eqn:Ha1; [|discriminate].
  destruct (nth_error cu (S b1)) as [e1|] eqn:He1; [|discriminate].
  destruct (nth_error cu b2) as [a2|] eqn:Ha2; [|discriminate].
  destruct (nth_error cu (S b2)) as [e2|] eqn:He2; [|discriminate].
  inversion H1; subst s1; inversion H2; subst s2.
  unfold token_in_segment in Hin1, Hin2; cbn in Hin1, Hin2.
  destruct (Nat.lt_trichotomy b1 b2) as [Hlt | [Heq | Hgt]].
  - assert (Hle : e1 <= a2).
    { eapply cu_seqlens_monotone_step with (i := S b1) (j := b2); [exact Hwf | lia | exact He1 | exact Ha2]. }
    lia.
  - contradiction.
  - assert (Hle : e2 <= a1).
    { eapply cu_seqlens_monotone_step with (i := S b2) (j := b1); [exact Hwf | lia | exact He2 | exact Ha1]. }
    lia.
Qed.

Lemma varlen_find_segment : forall cu k lo hi tok,
  (forall i a b, nth_error cu i = Some a -> nth_error cu (S i) = Some b -> a <= b) ->
  nth_error cu 0 = Some lo ->
  nth_error cu k = Some hi ->
  lo <= tok < hi ->
  exists b s e,
    (b < k)%nat /\
    nth_error cu b = Some s /\
    nth_error cu (S b) = Some e /\
    s <= tok < e.
Proof.
  intros cu k. induction k as [|k IH]; intros lo hi tok Hstep H0 Hk Hrng.
  - rewrite H0 in Hk; inversion Hk; lia.
  - assert (Hlt : (k < length cu)%nat).
    { assert (Hk' : nth_error cu (S k) <> None) by congruence.
      apply nth_error_Some in Hk'. lia. }
    destruct (nth_error cu k) as [mid|] eqn:Hmid; [|apply nth_error_None in Hmid; lia].
    destruct (Z_lt_ge_dec tok mid) as [Htok_lt | Htok_ge].
    + destruct (IH lo mid tok Hstep H0 eq_refl ltac:(lia)) as (b & s & e & Hb & Hs & He & Hr).
      exists b, s, e. repeat split; try assumption; lia.
    + exists k, mid, hi. repeat split; try assumption; lia.
Qed.

(** Complete unique partition: every token [0 <= tok < total_tokens] belongs
    to a UNIQUE variable-length segment [b] in [cu_seqlens]. *)
Theorem varlen_segments_partition : forall cu total_tokens tok,
  cu_seqlens_wf cu total_tokens ->
  0 <= tok < total_tokens ->
  exists! b, exists seg, cu_seqlens_segment cu b = Some seg /\ token_in_segment tok seg.
Proof.
  intros cu total_tokens tok Hwf Htok.
  destruct cu as [|c0 rest]; [contradiction|].
  destruct Hwf as (Hc0 & Hlast & Hstep).
  assert (Hwf' : cu_seqlens_wf (c0 :: rest) total_tokens) by (repeat split; assumption).
  assert (Hlast_nth : nth_error (c0 :: rest) (length (c0 :: rest) - 1) = Some total_tokens).
  { rewrite <- Hlast. apply nth_error_last. discriminate. }
  destruct (varlen_find_segment (c0 :: rest) (length (c0 :: rest) - 1) 0 total_tokens tok
              Hstep ltac:(cbn; congruence) Hlast_nth Htok)
    as (b & s & e & _ & Hs & He & Hrng).
  exists b. split.
  - exists {| seg_start := s; seg_end := e |}.
    unfold cu_seqlens_segment, token_in_segment; rewrite Hs, He; cbn; auto.
  - intros b' [seg' [Hseg' Hin']].
    destruct (Nat.eq_dec b b') as [Heq | Hneq]; [exact Heq|].
    exfalso.
    eapply (varlen_segments_disjoint (c0 :: rest) total_tokens b b'
              {| seg_start := s; seg_end := e |} seg' tok Hwf' Hneq);
      [unfold cu_seqlens_segment; rewrite Hs, He; reflexivity | exact Hseg' |].
    split; [exact Hrng | exact Hin'].
Qed.
