(** * Concrete footprints of the [loop.map_group_pipeline] kernel for the phase plan (#1639 part B, step 3b).
    Plan.v proves [phase_plan_valid] from an abstract ownership relation [gp_owns] with unique owners. Here it is
    instantiated for the kernel: thread (block b, lane l) of the grid (b = r*D + d) writes
    - phase 0: word [q] of its block's staged copy of z, for q = l (mod T);
    - phase 1: word [o] of its block's duplicate copies WT_i, and the global cell
      [goff v + a*r + (KA*d + o) + c0] of each kept intermediate [v], for o = l (mod T), 0 <= o < KA;
    - phase 2: the global cell [goff v + a*r + (KB*d + o) + c0] of each output [v], 0 <= o < KB.
    [gp_kowns_unique]: the owner (block, lane, phase) of a word is unique, by [Inject.gp_inj_value] (the stores
    are affine with unit column coefficient and row stride at least K*D) and the striped lanes.
    [gp_kreadonly A]: no written view's and no workgroup copy's allocation, hence never owned. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Inject RunSpec.
Import ListNotations.
Open Scope Z_scope.

Definition gp_store_affine (facts:affine_facts) (body:structured_region) (v:nat) : option affine_index :=
  match gp_split_store v body with
  | Some (pre, (_, idx, _)) => affine_lookup (affine_prefix_facts facts pre) idx
  | None => None end.

Lemma gp_injb_affine : forall facts width body v, gp_injb facts width body v = true ->
  exists a, gp_store_affine facts body v = Some a /\ affine_column a = 1 /\ width <= affine_row a.
Proof.
  intros facts width body v C; unfold gp_injb in C; unfold gp_store_affine.
  destruct (gp_split_store v body) as [[pre [[x idx] rest]]|]; [|discriminate].
  apply andb_true_iff in C as [_ A].
  destruct (affine_lookup _ idx) as [a|]; [|discriminate].
  apply andb_true_iff in A as [Ac Ar]; apply Z.eqb_eq in Ac; apply Z.leb_le in Ar.
  exists a; auto.
Qed.

Section Kernel.
Variables (plan:group_pipeline_plan) (T:Z).
Variables (galloc:nat -> nat) (goff:nat -> Z).
Variables (wgalloc:Z -> nat -> nat) (wgoff:nat -> Z).
Variable grid:Z.                                     (* the launch's block count *)
Local Notation F := (gpp_F plan).
Local Notation D := (gpp_D plan).
Local Notation KA := (gpp_KA plan).
Local Notation KB := (gpp_KB plan).
Local Notation ez := (gp_ez plan).
Local Notation dups := (gpp_dupsA plan).
Definition gp_wviews := ge_wview ez :: map ge_wview dups.
Definition gp_written := gpp_ts plan ++ gpp_outs plan.

Definition gp_kowns (b l:Z) (p:nat) (A:nat) (c:Z) : Prop :=
  0 <= b < grid /\ 0 <= l < T /\
  ( (p = 0%nat /\ A = wgalloc b (ge_wview ez) /\ exists q, 0 <= q /\ q mod T = l /\ c = wgoff (ge_wview ez) + q)
 \/ (p = 1%nat /\ exists e, In e dups /\ A = wgalloc b (ge_wview e) /\
       exists o, 0 <= o /\ o mod T = l /\ c = wgoff (ge_wview e) + o)
 \/ (p = 1%nat /\ exists v a o, In v (gpp_ts plan) /\ A = galloc v /\
       gp_store_affine (gp_col_facts F) (gpp_bodyA plan) v = Some a /\
       0 <= o < KA /\ o mod T = l /\ c = goff v + affine_value a (b / D) (KA * (b mod D) + o))
 \/ (p = 2%nat /\ exists v a o, In v (gpp_outs plan) /\ A = galloc v /\
       gp_store_affine (gp_colB_facts F) (gpp_bodyB plan) v = Some a /\
       0 <= o < KB /\ o mod T = l /\ c = goff v + affine_value a (b / D) (KB * (b mod D) + o)) ).

Definition gp_kreadonly (A:nat) : Prop :=
  (forall v, In v gp_written -> A <> galloc v) /\ (forall b w, 0 <= b < grid -> In w gp_wviews -> A <> wgalloc b w).

Hypothesis threads_positive : 0 < T.
Hypothesis groups_positive : 0 < D.
Hypothesis injective : gp_injectiveb plan = true.
Hypothesis wviews_nodup : NoDup gp_wviews.
Hypothesis ts_not_outs : forall v, In v (gpp_ts plan) -> ~ In v (gpp_outs plan).
Hypothesis galloc_injective : forall v v', In v gp_written -> In v' gp_written -> galloc v = galloc v' -> v = v'.
Hypothesis wgalloc_injective : forall b b' w w', 0 <= b < grid -> 0 <= b' < grid -> In w gp_wviews -> In w' gp_wviews ->
  wgalloc b w = wgalloc b' w' -> b = b' /\ w = w'.
Hypothesis wgalloc_global : forall b w v, 0 <= b < grid -> In w gp_wviews -> In v gp_written -> wgalloc b w <> galloc v.

Theorem gp_kreadonly_unowned : forall A b l p c, gp_kreadonly A -> ~ gp_kowns b l p A c.
Proof.
  intros A b l p c [G W] [B [_ O]].
  assert (Wz : In (ge_wview ez) gp_wviews) by (left; reflexivity).
  assert (Wd : forall e, In e dups -> In (ge_wview e) gp_wviews) by (intros e I; right; apply in_map; exact I).
  destruct O as [[_ [E _]]|[[_ [e [I [E _]]]]|[[_ [v [a [o [I [E _]]]]]]|[_ [v [a [o [I [E _]]]]]]]]].
  - exact (W b _ B Wz E).
  - exact (W b _ B (Wd e I) E).
  - exact (G v (in_or_app _ _ _ (or_introl I)) E).
  - exact (G v (in_or_app _ _ _ (or_intror I)) E).
Qed.

(** Group decomposition: the block from its row and column, the column from (d, o). *)
Lemma block_decompose : forall b b', 0 <= b -> 0 <= b' -> b / D = b' / D -> b mod D = b' mod D -> b = b'.
Proof.
  intros b b' _ _ R M; rewrite (Z.div_mod b D), (Z.div_mod b' D) by lia; rewrite R, M; reflexivity.
Qed.

Lemma column_split : forall K d d' o o', 0 <= o < K -> 0 <= o' < K -> K * d + o = K * d' + o' -> d = d' /\ o = o'.
Proof.
  intros K d d' o o' Ho Ho' E.
  assert (d = d') by (destruct (Z.lt_trichotomy d d') as [L|[Q|L]]; [|exact Q|]; exfalso;
    [assert (K * d + K <= K * d') by (clear - L Ho; nia)|assert (K * d' + K <= K * d) by (clear - L Ho; nia)]; lia).
  subst; split; [reflexivity|lia].
Qed.

Lemma global_unique : forall K a b b' o o' c, 0 < K -> affine_column a = 1 -> K * D <= affine_row a ->
  0 <= b -> 0 <= b' -> 0 <= o < K -> 0 <= o' < K ->
  c + affine_value a (b / D) (K * (b mod D) + o) = c + affine_value a (b' / D) (K * (b' mod D) + o') ->
  b = b' /\ o = o'.
Proof.
  intros K a b b' o o' c K0 Ac Ar Hb Hb' Ho Ho' E.
  assert (Md : 0 <= b mod D < D) by (apply Z.mod_pos_bound; lia).
  assert (Md' : 0 <= b' mod D < D) by (apply Z.mod_pos_bound; lia).
  assert (Col : 0 <= K * (b mod D) + o < K * D) by (clear - Md Ho K0; nia).
  assert (Col' : 0 <= K * (b' mod D) + o' < K * D) by (clear - Md' Ho' K0; nia).
  destruct (gp_inj_value a (K * D) (b / D) (b' / D) _ _ Ac Ar
    ltac:(apply Z.div_pos; lia) ltac:(apply Z.div_pos; lia) Col Col' ltac:(lia)) as [R C].
  destruct (column_split K _ _ o o' Ho Ho' C) as [M O].
  split; [exact (block_decompose b b' Hb Hb' R M)|exact O].
Qed.

Theorem gp_kowns_unique : forall b l p b' l' p' A c,
  gp_kowns b l p A c -> gp_kowns b' l' p' A c -> b = b' /\ l = l' /\ p = p'.
Proof.
  intros b l p b' l' p' A c [HbG [Hl O]] [HbG' [Hl' O']].
  pose proof (proj1 HbG) as Hb; pose proof (proj1 HbG') as Hb'.
  destruct (gp_injectiveb_sound plan injective) as [InjA InjB].
  assert (Wz : In (ge_wview ez) gp_wviews) by (left; reflexivity).
  assert (Wd : forall e, In e dups -> In (ge_wview e) gp_wviews) by (intros e I; right; apply in_map; exact I).
  assert (Wt : forall v, In v (gpp_ts plan) -> In v gp_written) by (intros v I; apply in_or_app; left; exact I).
  assert (Wo : forall v, In v (gpp_outs plan) -> In v gp_written) by (intros v I; apply in_or_app; right; exact I).
  assert (Zdup : forall e, In e dups -> ge_wview ez <> ge_wview e).
  { intros e I E; unfold gp_wviews in wviews_nodup; apply NoDup_cons_iff in wviews_nodup as [N _].
    apply N; rewrite E; apply in_map; exact I. }
  assert (AffA : forall v a, In v (gpp_ts plan) -> gp_store_affine (gp_col_facts F) (gpp_bodyA plan) v = Some a ->
    affine_column a = 1 /\ KA * D <= affine_row a).
  { intros v a I S; unfold gp_injectiveb in injective; apply andb_true_iff in injective as [Ia _].
    rewrite forallb_forall in Ia; destruct (gp_injb_affine _ _ _ _ (Ia v I)) as [a' [S' [C R]]].
    rewrite S in S'; injection S' as <-; auto. }
  assert (AffB : forall v a, In v (gpp_outs plan) -> gp_store_affine (gp_colB_facts F) (gpp_bodyB plan) v = Some a ->
    affine_column a = 1 /\ KB * D <= affine_row a).
  { intros v a I S; unfold gp_injectiveb in injective; apply andb_true_iff in injective as [_ Ib].
    rewrite forallb_forall in Ib; destruct (gp_injb_affine _ _ _ _ (Ib v I)) as [a' [S' [C R]]].
    rewrite S in S'; injection S' as <-; auto. }
  destruct O as [[P [E [q [Hq [Lq Cq]]]]]|[[P [e [Ie [E [o [Ho [Lo Co]]]]]]]|
    [[P [v [a [o [Iv [E [Sa [Ho [Lo Co]]]]]]]]]|[P [v [a [o [Iv [E [Sa [Ho [Lo Co]]]]]]]]]]]];
  destruct O' as [[P' [E' [q' [Hq' [Lq' Cq']]]]]|[[P' [e' [Ie' [E' [o' [Ho' [Lo' Co']]]]]]]|
    [[P' [v' [a' [o' [Iv' [E' [Sa' [Ho' [Lo' Co']]]]]]]]]|[P' [v' [a' [o' [Iv' [E' [Sa' [Ho' [Lo' Co']]]]]]]]]]]];
  subst p p' A.
  (* copy / copy *)
  - destruct (wgalloc_injective _ _ _ _ HbG HbG' Wz Wz E') as [<- _].
    assert (q = q') by lia; subst; auto.
  - exfalso; destruct (wgalloc_injective _ _ _ _ HbG HbG' Wz (Wd e' Ie') E') as [_ W]; exact (Zdup e' Ie' W).
  - exfalso; exact (wgalloc_global _ _ _ HbG Wz (Wt v' Iv') E').
  - exfalso; exact (wgalloc_global _ _ _ HbG Wz (Wo v' Iv') E').
  (* WT dup *)
  - exfalso; destruct (wgalloc_injective _ _ _ _ HbG HbG' (Wd e Ie) Wz E') as [_ W]; exact (Zdup e Ie (eq_sym W)).
  - destruct (wgalloc_injective _ _ _ _ HbG HbG' (Wd e Ie) (Wd e' Ie') E') as [<- W].
    rewrite W in Co; assert (o = o') by lia; subst; auto.
  - exfalso; exact (wgalloc_global _ _ _ HbG (Wd e Ie) (Wt v' Iv') E').
  - exfalso; exact (wgalloc_global _ _ _ HbG (Wd e Ie) (Wo v' Iv') E').
  (* global T *)
  - exfalso; exact (wgalloc_global _ _ _ HbG' Wz (Wt v Iv) (eq_sym E')).
  - exfalso; exact (wgalloc_global _ _ _ HbG' (Wd e' Ie') (Wt v Iv) (eq_sym E')).
  - pose proof (galloc_injective _ _ (Wt v Iv) (Wt v' Iv') E') as <-.
    rewrite Sa in Sa'; injection Sa' as <-.
    destruct (AffA v a Iv Sa) as [Ac Ar].
    assert (K0 : 0 < KA) by lia.
    destruct (global_unique KA a b b' o o' (goff v) K0 Ac Ar Hb Hb' Ho Ho' ltac:(congruence)) as [<- <-]; subst; auto.
  - exfalso; pose proof (galloc_injective _ _ (Wt v Iv) (Wo v' Iv') E') as <-; exact (ts_not_outs v Iv Iv').
  (* outputs *)
  - exfalso; exact (wgalloc_global _ _ _ HbG' Wz (Wo v Iv) (eq_sym E')).
  - exfalso; exact (wgalloc_global _ _ _ HbG' (Wd e' Ie') (Wo v Iv) (eq_sym E')).
  - exfalso; pose proof (galloc_injective _ _ (Wo v Iv) (Wt v' Iv') E') as <-; exact (ts_not_outs v Iv' Iv).
  - pose proof (galloc_injective _ _ (Wo v Iv) (Wo v' Iv') E') as <-.
    rewrite Sa in Sa'; injection Sa' as <-.
    destruct (AffB v a Iv Sa) as [Ac Ar].
    assert (K0 : 0 < KB) by lia.
    destruct (global_unique KB a b b' o o' (goff v) K0 Ac Ar Hb Hb' Ho Ho' ltac:(congruence)) as [<- <-]; subst; auto.
Qed.
End Kernel.
