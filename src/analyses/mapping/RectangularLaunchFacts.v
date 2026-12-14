(** * Signed launch strides and distinct rectangular owner coordinates. *)
From Stdlib Require Import ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses Require Import mapping.RectangularLaunchGroups.
Open Scope Z_scope.
Theorem rectangular_launch_strides : forall limits grid block,
  check_launch limits (rectangular_launch grid block)=Returned tt ->
  0<grid<scalar_half (launch_index_width limits) Index /\ 0<block<scalar_half (launch_index_width limits) Index.
Proof.
  intros limits grid block H;destruct (check_launch_sound _ _ H) as [Hl Hv].
  destruct (launch_dimensions_representable _ _ Hl Hv) as [Hg Hb].
  destruct (rectangular_launch_positive _ _ _ H) as [Hgrid Hblock].
  unfold dimensions_representable in Hg,Hb;cbn in Hg,Hb;tauto.
Qed.
Theorem rectangular_checked_context_shape : forall limits grid block context,
  check_bound_launch_context limits (rectangular_launch grid block) context=Returned tt ->
  context=rectangular_context grid block (rectangular_row_owner context) (rectangular_column_owner context).
Proof.
  intros limits grid block [shape [rx ry rz] [tx ty tz]] H.
  destruct (check_bound_launch_context_sound _ _ _ H) as [Eshape [_ [_ [Hr Hc]]]].
  cbn in Eshape;subst shape;unfold coordinates_in_bounds in Hr,Hc;cbn in Hr,Hc.
  assert (ry=0 /\ rz=0 /\ ty=0 /\ tz=0) by lia.
  destruct H0 as [-> [-> [-> ->]]];reflexivity.
Qed.
Theorem rectangular_launch_owner_injective : forall limits grid block first second,
  check_bound_launch_context limits (rectangular_launch grid block) first=Returned tt ->
  check_bound_launch_context limits (rectangular_launch grid block) second=Returned tt ->
  rectangular_row_owner first=rectangular_row_owner second -> rectangular_column_owner first=rectangular_column_owner second ->
  physical_access_context first=physical_access_context second.
Proof.
  intros limits grid block first second Hfirst Hsecond Er Ec;f_equal.
  transitivity (rectangular_context grid block (rectangular_row_owner first) (rectangular_column_owner first)).
  - eapply rectangular_checked_context_shape;exact Hfirst.
  - rewrite Er,Ec;symmetry;eapply rectangular_checked_context_shape;exact Hsecond.
Qed.
