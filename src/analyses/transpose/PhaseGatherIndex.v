(** Symbolic indices of the flat phase KRSC loop. Bounds are inclusive and
    checked on the actual SSA operations before interpreting them over Z. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Lia.
Import ListNotations.
Open Scope Z_scope.

Inductive pg_expr :=
| PgIndex | PgConst (z:Z)
| PgAdd (x y:pg_expr) | PgMul (x y:pg_expr)
| PgDiv (x:pg_expr) (d:Z) | PgRem (x:pg_expr) (d:Z).

Definition pg_expr_eq_dec : forall x y:pg_expr, {x=y}+{x<>y}.
Proof. decide equality; apply Z.eq_dec. Defined.

Fixpoint pg_eval i e := match e with
| PgIndex => i | PgConst z => z
| PgAdd x y => pg_eval i x + pg_eval i y
| PgMul x y => pg_eval i x * pg_eval i y
| PgDiv x d => pg_eval i x / d | PgRem x d => pg_eval i x mod d
end.

Fixpoint pg_bound last e := match e with
| PgIndex => last | PgConst z => z
| PgAdd x y => pg_bound last x + pg_bound last y
| PgMul x y => pg_bound last x * pg_bound last y
| PgDiv x d => pg_bound last x / d | PgRem _ d => d-1
end.

(** A group contains one output SSA identity and tap geometry per view.
    Different orientations can have the same product TH*TW. *)
Record pg2_geometry := { pg_ic:Z; pg_oc:Z; pg_kh:Z; pg_kw:Z }.
Record pg2_phase := { pg_th:Z; pg_tw:Z; pg_rh:Z; pg_rw:Z }.
Definition pg2_count g p := pg_ic g * pg_oc g * pg_th p * pg_tw p.

Definition pg_tap_expr j t r :=
  PgAdd (PgMul (PgRem (PgMul (PgAdd j (PgConst 1)) (PgConst (t-1))) t) (PgConst 2)) (PgConst r).

Definition pg2_address_expr g p :=
  let t := PgDiv PgIndex (pg_ic g) in
  let h := PgDiv t (pg_tw p) in
  let row := PgAdd (PgMul (PgRem PgIndex (pg_ic g)) (PgConst (pg_oc g))) (PgDiv h (pg_th p)) in
  let height := PgAdd (PgMul row (PgConst (pg_kh g)))
                      (pg_tap_expr (PgRem h (pg_th p)) (pg_th p) (pg_rh p)) in
  PgAdd (PgMul height (PgConst (pg_kw g)))
        (pg_tap_expr (PgRem t (pg_tw p)) (pg_tw p) (pg_rw p)).

Definition pg2_source_index g p i :=
  let t := i / pg_ic g in let h := t / pg_tw p in
  let oc := h / pg_th p in let ic := i mod pg_ic g in
  let jh := h mod pg_th p in let jw := t mod pg_tw p in
  let tap_h := pg_rh p + 2*(pg_th p-1-jh) in
  let tap_w := pg_rw p + 2*(pg_tw p-1-jw) in
  ((ic*pg_oc g+oc)*pg_kh g+tap_h)*pg_kw g+tap_w.

Lemma pg_reverse : forall t j, 0<=j<t -> ((j+1)*(t-1)) mod t=t-1-j.
Proof. intros; symmetry; apply Z.mod_unique with (q:=j); [left;lia|ring]. Qed.

Lemma pg2_address_flipped : forall g p i, 0<pg_th p -> 0<pg_tw p ->
  pg_eval i (pg2_address_expr g p)=pg2_source_index g p i.
Proof.
  intros g p i H W; unfold pg2_address_expr, pg2_source_index, pg_tap_expr; cbn [pg_eval].
  rewrite !pg_reverse by (apply Z.mod_pos_bound;assumption). ring.
Qed.

Definition pg2_phase_validb g n p :=
  (0 <? pg_ic g) && (0 <? pg_oc g) && (0 <? pg_th p) && (0 <? pg_tw p) &&
  (0 <=? pg_rh p) && (pg_rh p <? 2) && (0 <=? pg_rw p) && (pg_rw p <? 2) &&
  (pg_rh p + 2*(pg_th p-1) <? pg_kh g) && (pg_rw p + 2*(pg_tw p-1) <? pg_kw g) &&
  (pg2_count g p =? n).

Lemma pg_flat_bound : forall a b rows cols, 0<=a<rows -> 0<=b<cols ->
  0<=a*cols+b<rows*cols.
Proof.
  intros. pose proof (Z.mul_nonneg_nonneg a cols ltac:(lia) ltac:(lia)).
  pose proof (Z.mul_le_mono_nonneg_r (a+1) rows cols ltac:(lia) ltac:(lia)). lia.
Qed.

(** This bound lets a consumer apply a predicate on the caller's original
    weight range directly to the source word named in the execution theorem. *)
Theorem pg2_source_index_range : forall g p n i, pg2_phase_validb g n p=true -> 0<=i<n ->
  0<=pg2_source_index g p i<pg_ic g*pg_oc g*pg_kh g*pg_kw g.
Proof.
  intros [ic oc kh kw] [th tw rh rw] n i Valid I.
  unfold pg2_phase_validb, pg2_count in Valid; cbn [pg_ic pg_oc pg_kh pg_kw pg_th pg_tw pg_rh pg_rw] in Valid.
  repeat rewrite Bool.andb_true_iff in Valid.
  repeat match type of Valid with _ /\ _ => destruct Valid as [Valid ?] end.
  repeat match goal with H:(_ <? _)=true |- _ => apply Z.ltb_lt in H
                       | H:(_ <=? _)=true |- _ => apply Z.leb_le in H
                       | H:(_ =? _)=true |- _ => apply Z.eqb_eq in H end.
  unfold pg2_source_index; cbn [pg_ic pg_oc pg_kh pg_kw pg_th pg_tw pg_rh pg_rw].
  assert (T:0<=i/ic<oc*th*tw).
  { split; [apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
  assert (Height:0<=i/ic/tw<oc*th).
  { split; [apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
  assert (O:0<=i/ic/tw/th<oc).
  { split; [apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
  pose proof (Z.mod_pos_bound i ic ltac:(lia)).
  pose proof (Z.mod_pos_bound (i/ic) tw ltac:(lia)).
  pose proof (Z.mod_pos_bound (i/ic/tw) th ltac:(lia)).
  repeat apply pg_flat_bound; lia.
Qed.

(** A decoded flat gather can use any of the unsigned index expressions above.
    Its interval bound is checked against the actual input view extent. The
    planar recipe additionally identifies the mathematical flipped tap. *)
Inductive pg_geometry :=
| PgPlanar (geometry:pg2_geometry)
| PgIndexed (source_words output_words:Z) (rounded:bool) (upper_parameter:option nat).
Inductive pg_phase :=
| PgPlane (phase:pg2_phase)
| PgIndexedAddress (index_ops:nat) (address:pg_expr).

Definition Build_pg_geometry ic oc kh kw := PgPlanar (Build_pg2_geometry ic oc kh kw).
Definition Build_pg_phase th tw rh rw := PgPlane (Build_pg2_phase th tw rh rw).
Definition pg_input_words g := match g with
  | PgPlanar s => pg_ic s*pg_oc s*pg_kh s*pg_kw s | PgIndexed size _ _ _ => size end.
Definition pg_count g p := match g,p with
  | PgPlanar s,PgPlane q => pg2_count s q | PgIndexed _ n _ _,_ => n | _,_ => 0 end.
Definition pg_address_expr g p := match g,p with
  | PgPlanar s,PgPlane q => pg2_address_expr s q
  | _,PgIndexedAddress _ e => e | _,_ => PgIndex end.
Definition pg_source_index g p i := match g,p with
  | PgPlanar s,PgPlane q => pg2_source_index s q i
  | _,_ => pg_eval i (pg_address_expr g p) end.
Definition pg_index_ops first p := match p with
  | PgPlane _ => if first:bool then 22%nat else 19%nat | PgIndexedAddress k _ => k end.
Definition pg_rounded g := match g with PgPlanar _ => true | PgIndexed _ _ r _ => r end.
Definition pg_upper_parameter g := match g with PgPlanar _ => None | PgIndexed _ _ _ p => p end.

Fixpoint pg_nonnegativeb e := match e with
  | PgIndex => true | PgConst z => 0 <=? z
  | PgAdd x y | PgMul x y => pg_nonnegativeb x && pg_nonnegativeb y
  | PgDiv x d | PgRem x d => pg_nonnegativeb x && (0 <? d) end.

Lemma pg_eval_bound : forall e last i, pg_nonnegativeb e=true -> 0<=i<=last ->
  0<=pg_eval i e<=pg_bound last e.
Proof.
  induction e;cbn;intros * Check I;try assumption.
  - apply Z.leb_le in Check;lia.
  - apply andb_true_iff in Check as [X Y];specialize (IHe1 _ _ X I);specialize (IHe2 _ _ Y I);lia.
  - apply andb_true_iff in Check as [X Y];specialize (IHe1 _ _ X I);specialize (IHe2 _ _ Y I);nia.
  - apply andb_true_iff in Check as [X D];apply Z.ltb_lt in D;specialize (IHe _ _ X I).
    split;[apply Z.div_pos|apply Z.div_le_mono];lia.
  - apply andb_true_iff in Check as [_ D];apply Z.ltb_lt in D;pose proof (Z.mod_pos_bound (pg_eval i e) d D);lia.
Qed.

Definition pg_phase_validb g n p := match g,p with
  | PgPlanar s,PgPlane q => pg2_phase_validb s n q
  | PgIndexed size words _ _,PgIndexedAddress _ e =>
    (words =? n) && pg_nonnegativeb e && (pg_bound (n-1) e <? size)
  | _,_ => false end.

Lemma pg_address_flipped : forall g n p i, pg_phase_validb g n p=true ->
  pg_eval i (pg_address_expr g p)=pg_source_index g p i.
Proof.
  intros [s|] n [q|] i V;try discriminate;try reflexivity.
  apply pg2_address_flipped;unfold pg_phase_validb,pg2_phase_validb in V;
    repeat rewrite andb_true_iff in V;apply Z.ltb_lt;tauto.
Qed.
Theorem pg_source_index_range : forall g p n i, pg_phase_validb g n p=true -> 0<=i<n ->
  0<=pg_source_index g p i<pg_input_words g.
Proof.
  intros [s|size words r upper] [q|k e] n i V I;try discriminate.
  - eapply pg2_source_index_range;eassumption.
  - cbn in V;repeat rewrite andb_true_iff in V;destruct V as [[_ E] B].
    apply Z.ltb_lt in B;pose proof (pg_eval_bound e (n-1) i E ltac:(lia));cbn;lia.
Qed.
