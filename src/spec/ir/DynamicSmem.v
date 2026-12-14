(** * Dynamic shared memory arena views decoded as disjoint static attributions (#1701 G3)

    A kernel that requests a dynamic workgroup arena via the function attribute
    [kcert.dynamic_smem_bytes = N : i64] and [gpu.dynamic_shared_memory] views
    it through one or more typed 1D [memref.view] projections at constant byte
    offsets. Every view must be aligned to its element's [storage_bytes], fit
    within [[0, N)], and be strictly pairwise disjoint from every other view
    (regardless of read or write). Each view decodes to a [WorkgroupAttribution]
    in [StaticAttributions.v] with [attribution_offset = 0], so distinct views
    map to non-aliasing reservations whose total size fits inside [N]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding StaticTypes
  NormalizedTypes PipelineProgram.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding FiniteMemory StaticScratch
  TypedStorage StaticAttributions.
From Kcert.Spec.target Require Import Resources.
Import ListNotations.
Open Scope Z_scope.

Record dynamic_smem_view := {
  dsv_identity : nat;
  dsv_byte_offset : Z;
  dsv_element : storage_width;
  dsv_format : option floating_format;
  dsv_extent : Z;
}.

Record dynamic_smem_arena := {
  dsa_bytes : Z;
  dsa_views : list dynamic_smem_view;
}.

Definition dsv_elem_bytes (v : dynamic_smem_view) : Z :=
  Z.of_nat (storage_bytes (dsv_element v)).

Definition dsv_byte_size (v : dynamic_smem_view) : Z :=
  dsv_elem_bytes v * dsv_extent v.

Definition dsv_format_validb (v : dynamic_smem_view) : bool :=
  match dsv_format v with
  | None => true
  | Some fmt => storage_eqb (dsv_element v) (storage_representation (FloatingStorage fmt))
  end.

Definition dsv_format_valid (v : dynamic_smem_view) : Prop :=
  match dsv_format v with
  | None => True
  | Some fmt => dsv_element v = storage_representation (FloatingStorage fmt)
  end.

Lemma dsv_format_validb_spec : forall v, dsv_format_validb v = true <-> dsv_format_valid v.
Proof.
  intros v; unfold dsv_format_validb, dsv_format_valid; destruct (dsv_format v);
    [apply storage_eqb_spec | tauto].
Qed.

Definition dsv_validb (arena_bytes : Z) (v : dynamic_smem_view) : bool :=
  dsv_format_validb v &&
  (0 <? dsv_extent v) &&
  (0 <=? dsv_byte_offset v) &&
  (dsv_byte_offset v mod dsv_elem_bytes v =? 0) &&
  (dsv_byte_offset v + dsv_byte_size v <=? arena_bytes).

Definition dsv_valid (arena_bytes : Z) (v : dynamic_smem_view) : Prop :=
  dsv_format_valid v /\
  0 < dsv_extent v /\
  0 <= dsv_byte_offset v /\
  dsv_byte_offset v mod dsv_elem_bytes v = 0 /\
  dsv_byte_offset v + dsv_byte_size v <= arena_bytes.

Lemma dsv_validb_spec : forall arena_bytes v,
  dsv_validb arena_bytes v = true <-> dsv_valid arena_bytes v.
Proof.
  intros arena_bytes v; unfold dsv_validb, dsv_valid.
  rewrite !Bool.andb_true_iff, dsv_format_validb_spec, Z.ltb_lt, !Z.leb_le, Z.eqb_eq; tauto.
Qed.

(** Strict byte-range disjointness between two arena views (read or write). *)
Definition dsv_disjointb (a b : dynamic_smem_view) : bool :=
  (dsv_byte_offset a + dsv_byte_size a <=? dsv_byte_offset b) ||
  (dsv_byte_offset b + dsv_byte_size b <=? dsv_byte_offset a).

Definition dsv_disjoint (a b : dynamic_smem_view) : Prop :=
  dsv_byte_offset a + dsv_byte_size a <= dsv_byte_offset b \/
  dsv_byte_offset b + dsv_byte_size b <= dsv_byte_offset a.

Lemma dsv_disjointb_spec : forall a b, dsv_disjointb a b = true <-> dsv_disjoint a b.
Proof.
  intros a b; unfold dsv_disjointb, dsv_disjoint; rewrite Bool.orb_true_iff, !Z.leb_le; reflexivity.
Qed.

Fixpoint dsv_pairwise_disjointb (views : list dynamic_smem_view) : bool :=
  match views with
  | [] => true
  | v :: rest => forallb (dsv_disjointb v) rest && dsv_pairwise_disjointb rest
  end.

Inductive dsv_pairwise_disjoint : list dynamic_smem_view -> Prop :=
  | DsvDisjointNil : dsv_pairwise_disjoint []
  | DsvDisjointCons : forall v rest,
      Forall (dsv_disjoint v) rest ->
      dsv_pairwise_disjoint rest ->
      dsv_pairwise_disjoint (v :: rest).

Lemma dsv_pairwise_disjointb_spec : forall views,
  dsv_pairwise_disjointb views = true <-> dsv_pairwise_disjoint views.
Proof.
  induction views as [|v rest IH]; cbn.
  - split; [intros _; constructor | intros _; reflexivity].
  - rewrite Bool.andb_true_iff, IH, forallb_forall.
    setoid_rewrite dsv_disjointb_spec.
    split; [intros [H1 H2]; constructor; [apply Forall_forall; exact H1 | exact H2]
           | intros H; inversion H; subst; split; [rewrite <-Forall_forall; assumption | assumption]].
Qed.

Definition check_dynamic_smem_arena (arena : dynamic_smem_arena) : bool :=
  match dsa_views arena with
  | [] => dsa_bytes arena =? 0
  | views =>
      (0 <? dsa_bytes arena) &&
      nodup_natb (map dsv_identity views) &&
      forallb (dsv_validb (dsa_bytes arena)) views &&
      dsv_pairwise_disjointb views
  end.

Definition dynamic_smem_arena_valid (arena : dynamic_smem_arena) : Prop :=
  match dsa_views arena with
  | [] => dsa_bytes arena = 0
  | views =>
      0 < dsa_bytes arena /\
      NoDup (map dsv_identity views) /\
      Forall (dsv_valid (dsa_bytes arena)) views /\
      dsv_pairwise_disjoint views
  end.

Lemma dsv_nodup_natb_spec : forall xs, nodup_natb xs = true <-> NoDup xs.
Proof.
  induction xs as [|x rest IH]; cbn; [split; [intros _; constructor | intros _; reflexivity]|].
  rewrite Bool.andb_true_iff, Bool.negb_true_iff, IH.
  assert (H : existsb (Nat.eqb x) rest = false <-> ~ In x rest).
  { split.
    - intros Hf Hin; assert (Ht : existsb (Nat.eqb x) rest = true)
        by (apply existsb_exists; exists x; split; [exact Hin | apply Nat.eqb_refl]); congruence.
    - intros Hnot; destruct (existsb (Nat.eqb x) rest) eqn:E; [|reflexivity].
      apply existsb_exists in E as [y [Hin Eq]]; apply Nat.eqb_eq in Eq; subst; contradiction. }
  rewrite H; split; [intros [H1 H2]; constructor; assumption | intros Hnd; inversion Hnd; auto].
Qed.

Theorem check_dynamic_smem_arena_spec : forall arena,
  check_dynamic_smem_arena arena = true <-> dynamic_smem_arena_valid arena.
Proof.
  intros [N views]; unfold check_dynamic_smem_arena, dynamic_smem_arena_valid; cbn [dsa_views dsa_bytes].
  destruct views as [|v rest].
  - apply Z.eqb_eq.
  - rewrite !Bool.andb_true_iff, Z.ltb_lt, dsv_nodup_natb_spec, forallb_forall, Forall_forall,
      dsv_pairwise_disjointb_spec.
    split.
    + intros [[[HN Hnd] Hval] Hpd]; split; [exact HN|]; split; [exact Hnd|]; split; [|exact Hpd].
      intros u Hu; apply dsv_validb_spec, Hval, Hu.
    + intros [HN [Hnd [Hval Hpd]]]; split; [split; [split; [exact HN | exact Hnd] | ] | exact Hpd].
      intros u Hu; apply dsv_validb_spec, Hval, Hu.
Qed.

(** Every decoded dynamic view uses [attribution_offset = 0] on its own
    disjoint workgroup scratch reservation. *)
Definition dsv_to_attribution (v : dynamic_smem_view) : static_attribution :=
  {| attribution_identity := dsv_identity v;
     attribution_kind_id := WorkgroupAttribution;
     attribution_element := dsv_element v;
     attribution_format := dsv_format v;
     attribution_offset := 0;
     attribution_extents := [dsv_extent v];
     attribution_strides := [1] |}.

Definition dsv_normalized_type (v : dynamic_smem_view) : normalized_type :=
  match dsv_format v with
  | None => NormalizedMemref (integer_bits (storage_integer (dsv_element v)))
      WorkgroupSpace [Some (dsv_extent v)] NormalizedIdentity
  | Some fmt => NormalizedFloatingMemref fmt WorkgroupSpace [Some (dsv_extent v)] NormalizedIdentity
  end.

Definition dsv_workgroup_binding (v : dynamic_smem_view) : nat * normalized_type :=
  (dsv_identity v, dsv_normalized_type v).

Lemma dsv_to_attribution_offset_zero : forall v,
  attribution_offset (dsv_to_attribution v) = 0.
Proof. reflexivity. Qed.

Lemma dsv_to_attribution_bytes : forall v,
  attribution_bytes (dsv_to_attribution v) = dsv_byte_size v.
Proof.
  intros v; unfold attribution_bytes, attribution_elements, dsv_to_attribution,
    dsv_byte_size, dsv_elem_bytes; cbn; lia.
Qed.

Lemma dsv_elem_bytes_pos : forall v, 0 < dsv_elem_bytes v.
Proof.
  intros v; unfold dsv_elem_bytes; destruct (dsv_element v); cbn; lia.
Qed.

Lemma dsv_byte_size_pos : forall N v, dsv_valid N v -> 0 < dsv_byte_size v.
Proof.
  intros N v [_ [Hext _]]; unfold dsv_byte_size; pose proof (dsv_elem_bytes_pos v); nia.
Qed.

Theorem dsv_distinct_views_disjoint_ranges : forall arena i j vi vj,
  check_dynamic_smem_arena arena = true ->
  nth_error (dsa_views arena) i = Some vi ->
  nth_error (dsa_views arena) j = Some vj ->
  i <> j ->
  forall addr,
    ~ (dsv_byte_offset vi <= addr < dsv_byte_offset vi + dsv_byte_size vi /\
       dsv_byte_offset vj <= addr < dsv_byte_offset vj + dsv_byte_size vj).
Proof.
  intros arena i j vi vj Hcheck Hi Hj Hneq addr [Hai Haj].
  apply check_dynamic_smem_arena_spec in Hcheck.
  assert (Hpd : dsv_pairwise_disjoint (dsa_views arena)).
  { unfold dynamic_smem_arena_valid in Hcheck; destruct (dsa_views arena);
      [constructor | tauto]. }
  assert (Hpair : forall l a b va vb,
    dsv_pairwise_disjoint l -> nth_error l a = Some va -> nth_error l b = Some vb ->
    a <> b -> dsv_disjoint va vb).
  { induction l as [|x xs IH]; intros a b va vb Hdisj Ha Hb Hne.
    - destruct a; discriminate.
    - inversion Hdisj as [|? ? Hfor Hrest]; subst.
      destruct a as [|a], b as [|b]; cbn in Ha, Hb.
      + contradiction.
      + injection Ha as <-; rewrite Forall_forall in Hfor; apply Hfor; eapply nth_error_In; exact Hb.
      + injection Hb as <-; rewrite Forall_forall in Hfor;
          specialize (Hfor va (nth_error_In _ _ Ha)); unfold dsv_disjoint in *; tauto.
      + eapply IH; [exact Hrest | exact Ha | exact Hb | lia]. }
  pose proof (Hpair _ _ _ _ _ Hpd Hi Hj Hneq) as [Hle | Hle]; lia.
Qed.

(** Pairwise-disjoint half-open subintervals of [[lo, hi)] have total length [<= hi - lo]. *)
Section IntervalSum.
  Fixpoint interval_sum (intervals : list (Z * Z)) : Z :=
    match intervals with
    | [] => 0
    | (l, r) :: rest => (r - l) + interval_sum rest
    end.

  Definition iv_disjoint (a b : Z * Z) : Prop := snd a <= fst b \/ snd b <= fst a.

  Inductive iv_pairwise : list (Z * Z) -> Prop :=
    | IvNil : iv_pairwise []
    | IvCons : forall x xs, Forall (iv_disjoint x) xs -> iv_pairwise xs -> iv_pairwise (x :: xs).

  Lemma iv_split_partition : forall cut xs,
    Forall (fun p => fst p <= snd p) xs ->
    Forall (fun p => snd p <= cut \/ cut <= fst p) xs ->
    iv_pairwise xs ->
    let left_xs := filter (fun p => snd p <=? cut) xs in
    let right_xs := filter (fun p => negb (snd p <=? cut)) xs in
    interval_sum xs = interval_sum left_xs + interval_sum right_xs /\
    Forall (fun p => fst p <= snd p) left_xs /\
    Forall (fun p => fst p <= snd p) right_xs /\
    Forall (fun p => snd p <= cut) left_xs /\
    Forall (fun p => cut <= fst p) right_xs /\
    iv_pairwise left_xs /\ iv_pairwise right_xs /\
    (forall lo hi, Forall (fun p => lo <= fst p /\ snd p <= hi) xs ->
      Forall (fun p => lo <= fst p /\ snd p <= cut) left_xs /\
      Forall (fun p => cut <= fst p /\ snd p <= hi) right_xs).
  Proof.
    intros cut xs; induction xs as [|[l r] rest IH]; intros Hle Hcut Hpw; cbn.
    - repeat split; try constructor; try lia; intros lo hi _; split; constructor.
    - inversion Hle as [|? ? Hlr Hle']; subst.
      inversion Hcut as [|? ? Hc Hcut']; subst.
      inversion Hpw as [|? ? Hdisj Hpw']; subst.
      destruct (IH Hle' Hcut' Hpw') as
        [Hsum [Hll [Hlr' [Hcl [Hcr [Hpl [Hpr Hbnd]]]]]]].
      assert (Hfilter_disj : forall f ys,
        Forall (iv_disjoint (l, r)) ys -> Forall (iv_disjoint (l, r)) (filter f ys)).
      { intros f ys Hf; induction ys as [|y ys' IHy]; cbn; [constructor|].
        inversion Hf; subst; destruct (f y); [constructor; auto | auto]. }
      destruct (r <=? cut) eqn:Erc; cbn.
      + apply Z.leb_le in Erc.
        split; [lia|]; split; [constructor; auto|]; split; [exact Hlr'|];
        split; [constructor; auto|]; split; [exact Hcr|];
        split; [constructor; [apply Hfilter_disj; exact Hdisj | exact Hpl]|]; split; [exact Hpr|].
        intros lo hi Hlo; inversion Hlo as [|? ? [H1 H2] Hlo']; subst.
        destruct (Hbnd lo hi Hlo') as [Bl Br]; split; [constructor; [cbn in *; lia | exact Bl] | exact Br].
      + apply Z.leb_gt in Erc; assert (Hcl' : cut <= l) by (cbn in Hc; lia).
        split; [lia|]; split; [exact Hll|]; split; [constructor; auto|];
        split; [exact Hcl|]; split; [constructor; auto|];
        split; [exact Hpl|]; split; [constructor; [apply Hfilter_disj; exact Hdisj | exact Hpr]|].
        intros lo hi Hlo; inversion Hlo as [|? ? [H1 H2] Hlo']; subst.
        destruct (Hbnd lo hi Hlo') as [Bl Br]; split; [exact Bl | constructor; [cbn in *; lia | exact Br]].
  Qed.

  Lemma filter_length_le : forall A (f : A -> bool) (l : list A),
    (List.length (filter f l) <= List.length l)%nat.
  Proof.
    induction l as [|x xs IH]; cbn; [lia|]; destruct (f x); cbn; lia.
  Qed.

  Lemma interval_sum_bound_len : forall n xs lo hi,
    (List.length xs <= n)%nat ->
    lo <= hi ->
    Forall (fun p => fst p <= snd p) xs ->
    Forall (fun p => lo <= fst p /\ snd p <= hi) xs ->
    iv_pairwise xs ->
    interval_sum xs <= hi - lo.
  Proof.
    induction n as [|n IH]; intros [|[l r] rest] lo hi Hlen Hlohi Hord Hbnd Hpw; cbn in *.
    - lia.
    - lia.
    - lia.
    - inversion Hord as [|? ? Hlr Hord']; subst.
      inversion Hbnd as [|? ? [Hl Hr] Hbnd']; subst.
      inversion Hpw as [|? ? Hdisj Hpw']; subst; cbn in Hlr, Hl, Hr.
      assert (Hcut : Forall (fun p => snd p <= l \/ l <= fst p) rest).
      { eapply Forall_impl; [|exact Hdisj]; intros [a b] [Hab | Hab]; cbn in *; lia. }
      destruct (iv_split_partition l rest Hord' Hcut Hpw') as
        [Hsum [Hll [Hlr' [Hcl [Hcr [Hpl [Hpr Hpart]]]]]]].
      destruct (Hpart lo hi Hbnd') as [Bleft Bright].
      assert (Hright_r : Forall (fun p => r <= fst p /\ snd p <= hi)
          (filter (fun p => negb (snd p <=? l)) rest)).
      { apply Forall_forall; intros [a b] Hin.
        apply filter_In in Hin as [Hin' Hneg]; apply Bool.negb_true_iff, Z.leb_gt in Hneg.
        rewrite Forall_forall in Hdisj, Hbnd'.
        specialize (Hdisj (a, b) Hin'); specialize (Hbnd' (a, b) Hin'); unfold iv_disjoint in Hdisj; cbn in *.
        destruct Hdisj; lia. }
      assert (Hleft_sum : interval_sum (filter (fun p => snd p <=? l) rest) <= l - lo).
      { apply IH with (lo := lo) (hi := l); try assumption; try lia.
        pose proof (filter_length_le _ (fun p => snd p <=? l) rest); lia. }
      assert (Hright_sum : interval_sum (filter (fun p => negb (snd p <=? l)) rest) <= hi - r).
      { apply IH with (lo := r) (hi := hi); try assumption; try lia.
        pose proof (filter_length_le _ (fun p => negb (snd p <=? l)) rest); lia. }
      lia.
  Qed.
End IntervalSum.

Theorem dynamic_smem_total_bytes_bound : forall arena,
  check_dynamic_smem_arena arena = true ->
  declared_workgroup_bytes (map dsv_to_attribution (dsa_views arena)) <= dsa_bytes arena.
Proof.
  intros [N views] Hcheck; apply check_dynamic_smem_arena_spec in Hcheck.
  unfold dynamic_smem_arena_valid in Hcheck; cbn [dsa_views dsa_bytes] in *.
  destruct views as [|v rest]; [cbn; lia|].
  destruct Hcheck as [HN [_ [Hvalid Hdisj]]].
  set (all := v :: rest) in *.
  set (ivs := map (fun u => (dsv_byte_offset u, dsv_byte_offset u + dsv_byte_size u)) all).
  assert (Hsum_eq : declared_workgroup_bytes (map dsv_to_attribution all) = interval_sum ivs).
  { unfold ivs; clear; induction all as [|u us IH]; [reflexivity|].
    unfold declared_workgroup_bytes in *; cbn [map filter fold_right interval_sum].
    rewrite <-IH; unfold attribution_bytes, attribution_elements, dsv_to_attribution, dsv_byte_size, dsv_elem_bytes; cbn; lia. }
  rewrite Hsum_eq.
  replace N with (N - 0) by lia.
  eapply interval_sum_bound_len with (n := List.length ivs); [lia | lia | | |].
  - unfold ivs; apply Forall_map; eapply Forall_impl; [|exact Hvalid]; intros u Hu; cbn.
    pose proof (dsv_byte_size_pos N u Hu); lia.
  - unfold ivs; apply Forall_map; eapply Forall_impl; [|exact Hvalid]; intros u [_ [_ [Ho [_ Hend]]]]; cbn; lia.
  - unfold ivs; clear -Hdisj; induction Hdisj as [|u us Hfor Hrest IH]; cbn; constructor; [|exact IH].
    apply Forall_map; eapply Forall_impl; [|exact Hfor]; intros w Hw; exact Hw.
Qed.

Theorem dsv_attribution_admissible : forall iw cfg N v r block,
  dsv_valid N v ->
  nonnegative_index iw (dsv_extent v) ->
  scratch_owner_id r = BlockScratch block ->
  scratch_byte_size r = dsv_byte_size v ->
  check_finite_memory cfg [scratch_entry r] = true ->
  check_attribution iw cfg (dsv_to_attribution v) r = true.
Proof.
  intros iw cfg N v r block Hv Hext Howner Hsize Hfin.
  apply check_attribution_spec; unfold attribution_valid.
  destruct Hv as [Hfmt [Hpos _]].
  assert (Hnonneg : nonnegative_index iw (attribution_elements (dsv_to_attribution v))).
  { unfold attribution_elements, dsv_to_attribution; cbn; rewrite Z.mul_1_r; exact Hext. }
  assert (Hbytes : scratch_byte_size r = attribution_bytes (dsv_to_attribution v)).
  { rewrite dsv_to_attribution_bytes; exact Hsize. }
  split; [exact Hfmt | split; [| split; [exact Hnonneg | split; [exact Hbytes | split; [exact Hfin |]]]]].
  - unfold attribution_owner_kind; rewrite Howner; cbn; exact I.
  - unfold admit_descriptor.
    assert (Hshape : descriptor_shape_check iw (attribution_descriptor (dsv_to_attribution v) r) = true).
    { unfold descriptor_shape_check, attribution_descriptor, dsv_to_attribution;
      cbn [view_offset view_extents view_strides attribution_offset attribution_extents attribution_strides List.length Nat.eqb forallb].
      rewrite !Bool.andb_true_iff; repeat split; try reflexivity.
      + destruct iw; reflexivity.
      + apply nonnegative_indexb_spec; exact Hext.
      + destruct iw; reflexivity. }
    rewrite Hshape.
    replace (listed_memory [scratch_entry r] (view_allocation (attribution_descriptor (dsv_to_attribution v) r)))
      with (Some (entry_allocation (scratch_entry r)))
      by (unfold listed_memory; cbn; rewrite Nat.eqb_refl; reflexivity).
    assert (Halloc : allocation_validb cfg (entry_allocation (scratch_entry r)) = true).
    { apply check_finite_memory_sound in Hfin as [_ [[_ [Hcb _]] _]].
      unfold listed_bindings in Hcb; cbn in Hcb.
      inversion Hcb as [|? ? Hhd _]; subst; unfold mapping_valid in Hhd.
      destruct Hhd as [a [Ha [Hval _]]]; unfold listed_memory in Ha; cbn in Ha.
      rewrite Nat.eqb_refl in Ha; injection Ha as <-; apply allocation_validb_spec; exact Hval. }
    rewrite Halloc.
    assert (Hdesc : descriptor_allocation_check iw (entry_allocation (scratch_entry r))
                      (attribution_descriptor (dsv_to_attribution v) r) = true).
    { unfold descriptor_allocation_check, attribution_descriptor, dsv_to_attribution,
        view_last_element, view_byte_end, view_empty, view_span, attribution_space,
        scratch_entry, scratch_allocation;
      cbn [view_offset view_extents view_strides view_space view_element
           attribution_offset attribution_extents attribution_strides attribution_element attribution_kind_id
           entry_allocation allocation_domain allocation_size existsb fold_right].
      rewrite Howner; cbn [scratch_domain domain_space space_eqb].
      replace (dsv_extent v =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      cbn [orb andb]; rewrite !Bool.andb_true_iff; split.
      + apply nonnegative_indexb_spec; unfold nonnegative_index in *; cbn in *; destruct iw; cbn in *; lia.
      + apply Z.leb_le; rewrite Hsize; unfold dsv_byte_size, dsv_elem_bytes, view_last_element, view_empty, view_span;
        cbn [view_offset view_extents view_strides existsb].
        replace (dsv_extent v =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
        cbn [orb]; destruct v as [vid voff velem vfmt vext]; cbn [dsv_element dsv_extent];
        destruct velem; cbn [storage_bytes Z.of_nat Pos.of_succ_nat]; lia. }
    rewrite Hdesc; reflexivity.
Qed.

(** Convenience constructor for the common single [c = 0] arena view. *)
Definition single_dynamic_smem_arena (id : nat) (elem : storage_width)
    (fmt : option floating_format) (extent : Z) : dynamic_smem_arena :=
  let v := {| dsv_identity := id; dsv_byte_offset := 0; dsv_element := elem;
              dsv_format := fmt; dsv_extent := extent |} in
  {| dsa_bytes := dsv_byte_size v; dsa_views := [v] |}.

Theorem single_dynamic_smem_arena_valid : forall id elem fmt extent,
  (match fmt with None => True | Some f => elem = storage_representation (FloatingStorage f) end) ->
  0 < extent ->
  check_dynamic_smem_arena (single_dynamic_smem_arena id elem fmt extent) = true.
Proof.
  intros id elem fmt extent Hfmt Hext.
  apply check_dynamic_smem_arena_spec; unfold single_dynamic_smem_arena, dynamic_smem_arena_valid; cbn.
  set (v := {| dsv_identity := id; dsv_byte_offset := 0; dsv_element := elem;
               dsv_format := fmt; dsv_extent := extent |}).
  assert (Hpos : 0 < dsv_byte_size v).
  { unfold dsv_byte_size; pose proof (dsv_elem_bytes_pos v); cbn in *; nia. }
  split; [exact Hpos|]; split; [constructor; [intros H; exact H | constructor]|]; split.
  - constructor; [|constructor]; unfold dsv_valid, dsv_format_valid; cbn; repeat split; try assumption; try lia.
  - constructor; [constructor | constructor].
Qed.
