(** * Strided output addresses around readonly scalar folds.
    One output owner may store several elements after its folds. Every store
    uses the address [(S*P)*row + column + k*P] with [0 <= k < S], where [P]
    is the inner bound. Distinct owners then write distinct elements.
    [S = 1] is the row-major address of [OutputFoldAccess]. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Analyses Require Import memory.IndexProvenance affine.AffineAccessFootprints mapping.RectangularAccessPlan mapping.RectangularOwnership mapping.OutputFoldAccess.
Import ListNotations.
Open Scope Z_scope.

Definition strided_output_affine pitch stride slot :=
  {|affine_row:=stride*pitch;affine_column:=1;affine_constant:=slot*pitch|}.
Lemma strided_output_affine_value : forall pitch stride slot row column,
  affine_value (strided_output_affine pitch stride slot) row column=(row*stride+slot)*pitch+column.
Proof. intros;change ((stride*pitch)*row+1*column+slot*pitch=(row*stride+slot)*pitch+column);ring. Qed.

Definition output_fold_strided_writeb pitch stride footprint :=
  let expression:=affine_access_expression footprint in
  (affine_row expression=?stride*pitch) && (affine_column expression=?1) &&
  (0<=?affine_constant expression) && (affine_constant expression<?stride*pitch) &&
  (affine_constant expression mod pitch=?0).
Definition output_fold_write_stride pitch writes := match writes with
  | footprint::_=>affine_row (affine_access_expression footprint)/pitch
  | []=>1 end.
Definition check_output_fold_strided_writes parameters facts pitch region :=
  match output_fold_writes parameters facts region with
  | Some writes=>let stride:=output_fold_write_stride pitch writes in
      if (0<?pitch) && (0<?stride) && forallb (output_fold_strided_writeb pitch stride) writes
      then Some (stride,writes) else None
  | None=>None end.

(** The capacity check of the row stride reuses the rectangular plan check. *)
Definition strided_output_capacity_plan plan stride : rectangular_access_plan :=
  {|rectangular_plan_pitch:=stride*rectangular_plan_pitch plan;
    rectangular_plan_row_accesses:=rectangular_plan_row_accesses plan;
    rectangular_plan_element_accesses:=rectangular_plan_element_accesses plan|}.

Lemma output_fold_strided_writeb_sound : forall pitch stride footprint,
  0<pitch -> output_fold_strided_writeb pitch stride footprint=true ->
  exists slot,0<=slot<stride /\ affine_access_expression footprint=strided_output_affine pitch stride slot.
Proof.
  intros pitch stride footprint Hpitch E;unfold output_fold_strided_writeb in E.
  destruct (affine_access_expression footprint) as [row column constant] eqn:Eexpression;cbn in E.
  repeat rewrite Bool.andb_true_iff in E;destruct E as [[[[Hrow Hcolumn] Hlower] Hupper] Hmod].
  apply Z.eqb_eq in Hrow,Hcolumn,Hmod;apply Z.leb_le in Hlower;apply Z.ltb_lt in Hupper;subst row column.
  pose proof (Z.div_mod constant pitch ltac:(lia)) as Hdecompose;rewrite Hmod,Z.add_0_r in Hdecompose.
  exists (constant/pitch);split.
  - split;[apply Z.div_pos;lia|];nia.
  - unfold strided_output_affine;f_equal;lia.
Qed.
Theorem checked_output_fold_strided_writes : forall parameters facts pitch region stride writes,
  check_output_fold_strided_writes parameters facts pitch region=Some (stride,writes) ->
  0<pitch /\ 0<stride /\ output_fold_writes parameters facts region=Some writes /\
  (forall footprint,In footprint writes -> exists slot,0<=slot<stride /\
    affine_access_expression footprint=strided_output_affine pitch stride slot).
Proof.
  intros parameters facts pitch region stride writes E;unfold check_output_fold_strided_writes in E.
  destruct (output_fold_writes parameters facts region) as [found|] eqn:Ewrites;[|discriminate].
  destruct ((0<?pitch) && (0<?output_fold_write_stride pitch found) &&
    forallb (output_fold_strided_writeb pitch (output_fold_write_stride pitch found)) found) eqn:Echeck;[|discriminate].
  inversion E;subst stride writes.
  repeat rewrite Bool.andb_true_iff in Echeck;destruct Echeck as [[Hpitch Hstride] Hall].
  apply Z.ltb_lt in Hpitch,Hstride.
  split;[exact Hpitch|];split;[exact Hstride|];split;[reflexivity|].
  intros footprint Hin;apply output_fold_strided_writeb_sound;[exact Hpitch|].
  apply forallb_forall with (x:=footprint) in Hall;[exact Hall|exact Hin].
Qed.

(** Every row-major write set is the stride-one case. *)
Theorem check_output_fold_writes_strided : forall parameters facts pitch region writes,
  check_output_fold_writes parameters facts pitch region=Some writes ->
  check_output_fold_strided_writes parameters facts pitch region=Some (1,writes).
Proof.
  intros parameters facts pitch region writes E.
  destruct (checked_output_fold_writes _ _ _ _ _ E) as [Hpitch [Ewrites Hexpressions]].
  unfold check_output_fold_strided_writes;rewrite Ewrites.
  assert (Hstride:output_fold_write_stride pitch writes=1).
  { destruct writes as [|footprint rest];[reflexivity|];cbn.
    rewrite (Hexpressions footprint (or_introl eq_refl));cbn;apply Z.div_same;lia. }
  rewrite Hstride.
  assert (Hall:forallb (output_fold_strided_writeb pitch 1) writes=true).
  { apply forallb_forall;intros footprint Hin;unfold output_fold_strided_writeb.
    rewrite (Hexpressions footprint Hin);unfold row_major_affine;cbn [affine_row affine_column affine_constant].
    replace (pitch=?1*pitch) with true by (symmetry;apply Z.eqb_eq;ring).
    replace (0 mod pitch=?0) with true by (symmetry;apply Z.eqb_eq;apply Z.mod_0_l;lia).
    replace (0<?1*pitch) with true by (symmetry;apply Z.ltb_lt;lia);reflexivity. }
  rewrite Hall;replace (0<?pitch) with true by (symmetry;apply Z.ltb_lt;lia);reflexivity.
Qed.

Theorem strided_output_index_range : forall pitch stride rows row column slot,
  0<pitch -> 0<stride -> 0<=row<rows -> 0<=column<pitch -> 0<=slot<stride ->
  0<=(row*stride+slot)*pitch+column<rows*(stride*pitch).
Proof.
  intros pitch stride rows row column slot Hpitch Hstride Hrow Hcolumn Hslot.
  assert (Hlinear:0<=row*stride+slot<=(row+1)*stride-1) by nia.
  assert (Hscaled:0<=(row*stride+slot)*pitch<=((row+1)*stride-1)*pitch) by nia.
  assert (Hrows:(row+1)*(stride*pitch)<=rows*(stride*pitch)) by (apply Z.mul_le_mono_nonneg_r;nia).
  nia.
Qed.

Theorem strided_output_index_injective : forall pitch stride row column slot other_row other_column other_slot,
  0<pitch -> 0<stride -> 0<=column<pitch -> 0<=other_column<pitch -> 0<=slot<stride -> 0<=other_slot<stride ->
  (row*stride+slot)*pitch+column=(other_row*stride+other_slot)*pitch+other_column ->
  row=other_row /\ column=other_column.
Proof.
  intros pitch stride row column slot other_row other_column other_slot Hpitch Hstride Hcolumn Hother Hslot Hotherslot E.
  destruct (rectangular_linear_index_injective pitch _ _ _ _ Hpitch Hcolumn Hother E) as [Erow Ecolumn].
  split;[|exact Ecolumn].
  destruct (rectangular_owner_coordinates_injective stride 1 slot row 0 0 other_slot other_row 0 0 Hstride ltac:(lia)
    Hslot Hotherslot ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Eslot _].
  subst other_slot;nia.
Qed.
