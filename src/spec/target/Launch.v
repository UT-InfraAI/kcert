(** * Portable launch geometry contracts
    Limits are modeled contract data, without hardware conformance evidence.
    This module does not validate shared memory, registers, or backend settings. *)

From Stdlib Require Import Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
Open Scope string_scope.
Open Scope Z_scope.

Record dimensions := { dim_x : Z; dim_y : Z; dim_z : Z }.
Definition dimensions_volume (d : dimensions) := dim_x d * dim_y d * dim_z d.
Definition dimensions_positive (d : dimensions) : Prop := 0 < dim_x d /\ 0 < dim_y d /\ 0 < dim_z d.
Definition dimensions_positiveb (d : dimensions) : bool := (0 <? dim_x d) && (0 <? dim_y d) && (0 <? dim_z d).
Definition dimensions_bounded (d limit : dimensions) : Prop :=
  dim_x d <= dim_x limit /\ dim_y d <= dim_y limit /\ dim_z d <= dim_z limit.
Definition dimensions_boundedb (d limit : dimensions) : bool :=
  (dim_x d <=? dim_x limit) && (dim_y d <=? dim_y limit) && (dim_z d <=? dim_z limit).

Lemma dimensions_positiveb_spec : forall d, dimensions_positiveb d = true <-> dimensions_positive d.
Proof. intros. unfold dimensions_positiveb, dimensions_positive. rewrite !Bool.andb_true_iff, !Z.ltb_lt. tauto. Qed.
Lemma dimensions_boundedb_spec : forall d limit,
  dimensions_boundedb d limit = true <-> dimensions_bounded d limit.
Proof. intros. unfold dimensions_boundedb, dimensions_bounded. rewrite !Bool.andb_true_iff, !Z.leb_le. tauto. Qed.

Definition dimensions_representable (iw : index_width) (d : dimensions) : Prop :=
  dim_x d < scalar_half iw Index /\ dim_y d < scalar_half iw Index /\ dim_z d < scalar_half iw Index.
Definition dimensions_representableb (iw : index_width) (d : dimensions) : bool :=
  (dim_x d <? scalar_half iw Index) && (dim_y d <? scalar_half iw Index) && (dim_z d <? scalar_half iw Index).

Record launch_limits := {
  launch_index_width : index_width;
  maximum_grid : dimensions;
  maximum_block : dimensions;
  maximum_block_threads : Z;
}.

Definition launch_limits_well_formed (l : launch_limits) : Prop :=
  dimensions_positive (maximum_grid l) /\ dimensions_positive (maximum_block l) /\
  dimensions_representable (launch_index_width l) (maximum_grid l) /\
  dimensions_representable (launch_index_width l) (maximum_block l) /\ 0 < maximum_block_threads l.
Definition launch_limits_check (l : launch_limits) : bool :=
  dimensions_positiveb (maximum_grid l) && dimensions_positiveb (maximum_block l) &&
  dimensions_representableb (launch_index_width l) (maximum_grid l) &&
  dimensions_representableb (launch_index_width l) (maximum_block l) && (0 <? maximum_block_threads l).

Theorem launch_limits_check_spec : forall l,
  launch_limits_check l = true <-> launch_limits_well_formed l.
Proof.
  intros. unfold launch_limits_check, launch_limits_well_formed, dimensions_representableb, dimensions_representable.
  rewrite !Bool.andb_true_iff, !dimensions_positiveb_spec, !Z.ltb_lt. tauto.
Qed.

Record launch_shape := { launch_grid : dimensions; launch_block : dimensions }.
Definition dimensions_eqb (a b : dimensions) : bool :=
  (dim_x a =? dim_x b) && (dim_y a =? dim_y b) && (dim_z a =? dim_z b).
Lemma dimensions_eqb_spec : forall a b, dimensions_eqb a b = true <-> a = b.
Proof.
  intros [x y z] [u v w]. unfold dimensions_eqb; cbn.
  rewrite !Bool.andb_true_iff, !Z.eqb_eq. split; [intros [[Ex Ey] Ez]; subst; reflexivity|].
  intros E. inversion E. auto.
Qed.
Definition launch_shape_eqb (a b : launch_shape) : bool :=
  dimensions_eqb (launch_grid a) (launch_grid b) && dimensions_eqb (launch_block a) (launch_block b).
Lemma launch_shape_eqb_spec : forall a b, launch_shape_eqb a b = true <-> a = b.
Proof.
  intros [g b] [h c]. unfold launch_shape_eqb; cbn.
  rewrite Bool.andb_true_iff, !dimensions_eqb_spec. split; [intros [Eg Eb]; subst; reflexivity|].
  intros E. inversion E. auto.
Qed.
Definition launch_valid (l : launch_limits) (s : launch_shape) : Prop :=
  dimensions_positive (launch_grid s) /\ dimensions_positive (launch_block s) /\
  dimensions_bounded (launch_grid s) (maximum_grid l) /\
  dimensions_bounded (launch_block s) (maximum_block l) /\
  dimensions_volume (launch_block s) <= maximum_block_threads l.
Definition launch_validb (l : launch_limits) (s : launch_shape) : bool :=
  dimensions_positiveb (launch_grid s) && dimensions_positiveb (launch_block s) &&
  dimensions_boundedb (launch_grid s) (maximum_grid l) &&
  dimensions_boundedb (launch_block s) (maximum_block l) &&
  (dimensions_volume (launch_block s) <=? maximum_block_threads l).

Theorem launch_validb_spec : forall l s, launch_validb l s = true <-> launch_valid l s.
Proof.
  intros. unfold launch_validb, launch_valid. rewrite !Bool.andb_true_iff,
    !dimensions_positiveb_spec, !dimensions_boundedb_spec, Z.leb_le. tauto.
Qed.

Definition check_launch (l : launch_limits) (s : launch_shape) : execution_outcome unit :=
  if launch_limits_check l then
    if launch_validb l s then Returned tt else Undefined "launch geometry exceeds contract"
  else Unsupported "malformed launch limits".

Theorem check_launch_sound : forall l s,
  check_launch l s = Returned tt -> launch_limits_well_formed l /\ launch_valid l s.
Proof.
  intros l s H. unfold check_launch in H.
  destruct (launch_limits_check l) eqn:El; [|discriminate].
  destruct (launch_validb l s) eqn:Es; [|discriminate].
  split; [apply launch_limits_check_spec|apply launch_validb_spec]; assumption.
Qed.

Theorem launch_dimensions_representable : forall l s,
  launch_limits_well_formed l -> launch_valid l s ->
  dimensions_representable (launch_index_width l) (launch_grid s) /\
  dimensions_representable (launch_index_width l) (launch_block s).
Proof.
  intros l s Hl Hs. unfold launch_limits_well_formed, launch_valid,
    dimensions_bounded, dimensions_representable in *. intuition lia.
Qed.

Lemma dimensions_volume_positive : forall d, dimensions_positive d -> 0 < dimensions_volume d.
Proof. intros [x y z] H. unfold dimensions_positive, dimensions_volume in *. cbn in *. nia. Qed.

Lemma index_half_below_modulus : forall iw, scalar_half iw Index < scalar_modulus iw Index.
Proof. destruct iw; vm_compute; reflexivity. Qed.

Definition index_width_eqb (a b : index_width) : bool :=
  match a, b with Index32, Index32 | Index64, Index64 => true | _, _ => false end.
Lemma index_width_eqb_spec : forall a b, index_width_eqb a b = true <-> a = b.
Proof. destruct a, b; cbn; split; intros H; try discriminate; congruence. Qed.
