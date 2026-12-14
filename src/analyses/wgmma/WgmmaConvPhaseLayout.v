(** Independent stride-two phase convolutions.  Each produces one ordinary
    channel row at a time. [wc_phase_axis] drops the symmetric-padding halo
    before expanding the coordinate. The two parities may have different
    offsets and their physical planes may have different pitches. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
From Kcert.Analyses.tf32conv Require Import Tf32ConvInterleaveIndex.
Local Open Scope Z_scope.

Record wc_phase_layout := {
  wc_phase_pitch : Z;
  wc_phase_top : Z; wc_phase_left : Z;
  wc_phase_y : Z; wc_phase_x : Z
}.

Definition wc_phase_axis extent offset parity q : option Z :=
  let o := (q-offset)*2+parity in
  if (offset <=? q) && (o <? extent) then Some o else None.

Definition wc_phase_store height width l row pos : option Z :=
  match wc_phase_axis height (wc_phase_top l) (wc_phase_y l) (pos / wc_phase_pitch l),
        wc_phase_axis width (wc_phase_left l) (wc_phase_x l) (pos mod wc_phase_pitch l) with
  | Some h, Some w => Some ((row*height+h)*width+w)
  | _, _ => None end.

Lemma wc_phase_axis_live extent off phase q o :
  0 <= phase < 2 -> wc_phase_axis extent off phase q = Some o ->
  0 <= o < extent /\ o mod 2 = phase /\ o / 2 + off = q.
Proof.
  unfold wc_phase_axis. intros P.
  destruct ((_ <=? _) && (_ <? _)) eqn:G; [|discriminate].
  apply andb_true_iff in G as [Lo Hi]. apply Z.leb_le in Lo. apply Z.ltb_lt in Hi.
  intros E; injection E as <-. destruct (tgi_digit (q-off) phase 2 P). lia.
Qed.

Lemma wc_phase_axis_inverse extent off o :
  0 <= o < extent ->
  wc_phase_axis extent off (o mod 2) (o/2+off) = Some o.
Proof.
  intros Range. unfold wc_phase_axis.
  replace ((o/2+off-off)*2+o mod 2) with o by (pose proof (Z.div_mod o 2 ltac:(lia)); lia).
  assert (Lo : off <= o/2+off) by (pose proof (Z.div_pos o 2 (proj1 Range) ltac:(lia)); lia).
  rewrite (proj2 (Z.leb_le off (o/2+off)) Lo).
  rewrite (proj2 (Z.ltb_lt o extent) (proj2 Range)). reflexivity.
Qed.

(** Any successful store decodes to the phase, channel row, and physical
    plane position that issued it, including when a different phase has a
    different pitch. *)
Theorem wc_phase_store_decode height width l rows row pos a :
  0 < wc_phase_pitch l -> 0 <= wc_phase_y l < 2 -> 0 <= wc_phase_x l < 2 ->
  0 <= row < rows -> wc_phase_store height width l row pos = Some a ->
  let h := a / width mod height in let w := a mod width in
  0 <= a < rows*height*width /\ a/width/height = row /\
  h mod 2 = wc_phase_y l /\ w mod 2 = wc_phase_x l /\
  (h/2+wc_phase_top l)*wc_phase_pitch l+(w/2+wc_phase_left l) = pos.
Proof.
  intros Pitch Py Px Row. unfold wc_phase_store.
  destruct (wc_phase_axis height _ _ _) as [h|] eqn:H; [|discriminate].
  destruct (wc_phase_axis width _ _ _) as [w|] eqn:W; [|discriminate].
  intros Hit; injection Hit as <-. cbv zeta.
  destruct (wc_phase_axis_live _ _ _ _ _ Py H) as [HR [HP HQ]].
  destruct (wc_phase_axis_live _ _ _ _ _ Px W) as [WR [WP WQ]].
  destruct (tgi_digit (row*height+h) w width WR) as [DW MW].
  destruct (tgi_digit row h height HR) as [DH MH].
  rewrite DW,MW,DH,MH,HQ,WQ. repeat split; try assumption.
  - apply Z.add_nonneg_nonneg; [apply Z.mul_nonneg_nonneg; [apply Z.add_nonneg_nonneg; [apply Z.mul_nonneg_nonneg|]|]|]; lia.
  - apply tgi_step_lt; [apply Z.add_nonneg_nonneg; [apply Z.mul_nonneg_nonneg|]; lia|apply tgi_step_lt;lia|lia].
  - rewrite Z.mul_comm. symmetry. apply Z.div_mod. lia.
Qed.

Theorem wc_phase_store_injective height width l rows r j r' j' a :
  0 < wc_phase_pitch l -> 0 <= wc_phase_y l < 2 -> 0 <= wc_phase_x l < 2 ->
  0 <= r < rows -> 0 <= r' < rows ->
  wc_phase_store height width l r j = Some a ->
  wc_phase_store height width l r' j' = Some a -> r = r' /\ j = j'.
Proof.
  intros P Y X R R' H H'.
  destruct (wc_phase_store_decode _ _ _ _ _ _ _ P Y X R H) as [_ [A [_ [_ J]]]].
  destruct (wc_phase_store_decode _ _ _ _ _ _ _ P Y X R' H') as [_ [B [_ [_ K]]]]. split; congruence.
Qed.

Theorem wc_phase_store_disjoint height width l l' rows r j r' j' a :
  0 < wc_phase_pitch l -> 0 <= wc_phase_y l < 2 -> 0 <= wc_phase_x l < 2 ->
  0 < wc_phase_pitch l' -> 0 <= wc_phase_y l' < 2 -> 0 <= wc_phase_x l' < 2 ->
  (wc_phase_y l, wc_phase_x l) <> (wc_phase_y l', wc_phase_x l') ->
  0 <= r < rows -> 0 <= r' < rows ->
  wc_phase_store height width l r j = Some a ->
  wc_phase_store height width l' r' j' <> Some a.
Proof.
  intros P Y X P' Y' X' Diff R R' H H'.
  destruct (wc_phase_store_decode _ _ _ _ _ _ _ P Y X R H) as [_ [_ [A [B _]]]].
  destruct (wc_phase_store_decode _ _ _ _ _ _ _ P' Y' X' R' H') as [_ [_ [A' [B' _]]]].
  congruence.
Qed.

Lemma wc_phase_store_inverse height width l row h w :
  0 <= h < height -> 0 <= w < width ->
  wc_phase_y l = h mod 2 -> wc_phase_x l = w mod 2 ->
  0 <= w/2+wc_phase_left l < wc_phase_pitch l ->
  wc_phase_store height width l row
    ((h/2+wc_phase_top l)*wc_phase_pitch l+(w/2+wc_phase_left l)) =
  Some ((row*height+h)*width+w).
Proof.
  intros H W Y X Q. unfold wc_phase_store.
  destruct (tgi_digit (h/2+wc_phase_top l) _ _ Q) as [D M].
  rewrite D,M,Y,X, !wc_phase_axis_inverse by assumption. reflexivity.
Qed.

(** #5 maps 257 even coordinates and 256 odd coordinates on each axis
    into its compact 513 by 513 plane. The odd phase skips its first
    physical row and column. Check both endpoints and the next NCHW row. *)
Example wc_phase_store_odd_extent :
  let even:=Build_wc_phase_layout 257 0 0 0 0 in
  let odd:=Build_wc_phase_layout 257 1 1 1 1 in
  wc_phase_store 513 513 even 0 66048=Some 263168 /\
  wc_phase_store 513 513 odd 0 0=None /\
  wc_phase_store 513 513 odd 0 257=None /\
  wc_phase_store 513 513 odd 0 258=Some 514 /\
  wc_phase_store 513 513 odd 0 66048=Some 262654 /\
  wc_phase_store 513 513 even 1 0=Some 263169.
Proof. vm_compute;repeat split. Qed.

(** ** The W-folded (sub-pixel) store (#1083)
    One convolution serves both W parities of an H parity. Its channel row [row] is
    [2 * (b*OC + c) + parity], so the register pair of a wgmma fragment (channels [2c] and [2c + 1]) holds the
    output words [2q] and [2q + 1]. The fold store is the phase store of channel row [row / 2] with the W parity
    [row mod 2]; it does not read the layout's own [wc_phase_x]. *)
Definition wc_fold_layout l parity :=
  {| wc_phase_pitch:=wc_phase_pitch l; wc_phase_top:=wc_phase_top l; wc_phase_left:=wc_phase_left l;
     wc_phase_y:=wc_phase_y l; wc_phase_x:=parity |}.

Definition wc_fold_store height width l row pos : option Z :=
  wc_phase_store height width (wc_fold_layout l (row mod 2)) (row/2) pos.

(** A successful fold store decodes to its folded row (both digits) and its physical position. *)
Theorem wc_fold_store_decode height width l rows row pos a :
  0 < wc_phase_pitch l -> 0 <= wc_phase_y l < 2 ->
  0 <= row < rows -> wc_fold_store height width l row pos = Some a ->
  let h := a / width mod height in let w := a mod width in
  0 <= a < rows*height*width /\ (a/width/height)*2 + w mod 2 = row /\
  h mod 2 = wc_phase_y l /\
  (h/2+wc_phase_top l)*wc_phase_pitch l+(w/2+wc_phase_left l) = pos.
Proof.
  intros Pitch Py Row Hit. unfold wc_fold_store in Hit.
  assert (Px:0 <= wc_phase_x (wc_fold_layout l (row mod 2)) < 2)
    by (cbn [wc_phase_x wc_fold_layout];apply Z.mod_pos_bound;lia).
  assert (R2:0 <= row/2 < rows) by (split;[apply Z.div_pos|apply Z.div_lt_upper_bound];lia).
  destruct (wc_phase_store_decode height width (wc_fold_layout l (row mod 2)) rows (row/2) pos a Pitch Py Px R2 Hit)
    as [Range [Row' [Y [X P]]]].
  cbn [wc_phase_x wc_phase_y wc_phase_top wc_phase_left wc_phase_pitch wc_fold_layout] in *. cbv zeta in *.
  split;[exact Range|split;[|split;[exact Y|exact P]]].
  rewrite Row',X. rewrite Z.mul_comm. symmetry. apply Z.div_mod. lia.
Qed.

Theorem wc_fold_store_injective height width l rows r j r' j' a :
  0 < wc_phase_pitch l -> 0 <= wc_phase_y l < 2 ->
  0 <= r < rows -> 0 <= r' < rows ->
  wc_fold_store height width l r j = Some a ->
  wc_fold_store height width l r' j' = Some a -> r = r' /\ j = j'.
Proof.
  intros P Y R R' H H'.
  destruct (wc_fold_store_decode _ _ _ _ _ _ _ P Y R H) as [_ [A [_ J]]].
  destruct (wc_fold_store_decode _ _ _ _ _ _ _ P Y R' H') as [_ [B [_ K]]]. split; congruence.
Qed.

(** The two H-parity kernels of a fold write disjoint words. *)
Theorem wc_fold_store_disjoint height width l l' rows r j r' j' a :
  0 < wc_phase_pitch l -> 0 <= wc_phase_y l < 2 ->
  0 < wc_phase_pitch l' -> 0 <= wc_phase_y l' < 2 ->
  wc_phase_y l <> wc_phase_y l' ->
  0 <= r < rows -> 0 <= r' < rows ->
  wc_fold_store height width l r j = Some a ->
  wc_fold_store height width l' r' j' <> Some a.
Proof.
  intros P Y P' Y' Diff R R' H H'.
  destruct (wc_fold_store_decode _ _ _ _ _ _ _ P Y R H) as [_ [_ [A _]]].
  destruct (wc_fold_store_decode _ _ _ _ _ _ _ P' Y' R' H') as [_ [_ [A' _]]].
  congruence.
Qed.

(** The inverse: output [(h, w)] of channel row [row] is written by folded row [2*row + w mod 2] at its physical
    position. *)
Lemma wc_fold_store_inverse height width l row h w :
  0 <= row -> 0 <= h < height -> 0 <= w < width -> wc_phase_y l = h mod 2 ->
  0 <= w/2+wc_phase_left l < wc_phase_pitch l ->
  wc_fold_store height width l (2*row + w mod 2)
    ((h/2+wc_phase_top l)*wc_phase_pitch l+(w/2+wc_phase_left l)) =
  Some ((row*height+h)*width+w).
Proof.
  intros Row H W Y Q. unfold wc_fold_store.
  pose proof (Z.mod_pos_bound w 2 ltac:(lia)) as B.
  replace (2*row + w mod 2) with (row*2 + w mod 2) by ring.
  destruct (tgi_digit row (w mod 2) 2 B) as [D M]. rewrite D,M.
  exact (wc_phase_store_inverse height width (wc_fold_layout l (w mod 2)) row h w H W Y eq_refl Q).
Qed.

(** #2's even H parity folded (#1083): a 128 by 129 plane with left offset 1. Physical column 0 is the halo;
    column 1 holds output columns 0 (folded row 0) and 1 (folded row 1); folded row 2 is the next NCHW row. *)
Example wc_fold_store_l2_2 :
  let even:=Build_wc_phase_layout 129 0 1 0 0 in
  wc_fold_store 256 256 even 0 0=None /\ wc_fold_store 256 256 even 1 0=None /\
  wc_fold_store 256 256 even 0 1=Some 0 /\ wc_fold_store 256 256 even 1 1=Some 1 /\
  wc_fold_store 256 256 even 0 128=Some 254 /\ wc_fold_store 256 256 even 1 128=Some 255 /\
  wc_fold_store 256 256 even 0 130=Some 512 /\ wc_fold_store 256 256 even 2 1=Some 65536.
Proof. vm_compute;repeat split. Qed.
