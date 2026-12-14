(** Uses the same bound argument flow as source pipeline admission. Both
    runtime arguments and construction-time index constants are supported. *)
From Stdlib Require Import Bool.Bool Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import RuntimeBinding Scalar.
From Kcert.Framework Require Import SourcePipeline.
Import ListNotations.
Open Scope nat_scope.

Definition opc65_index_argument (args : list runtime_binding) position :=
  match nth_error args position with
  | Some (ScalarBinding (Bits Index value)) => Some value
  | _ => None
  end.

Definition opc65_activity (materialize reduce fused : list runtime_binding) : option Z :=
  match opc65_index_argument materialize 3, opc65_index_argument reduce 2, opc65_index_argument fused 4 with
  | Some rows, Some images, Some fused_images =>
      if ((0 <=? images) && (images <=? 128) && (rows =? 64 * images) && (fused_images =? images))%Z
      then Some images else None
  | _,_,_ => None
  end.

Theorem opc65_activity_sound materialize reduce fused images :
  opc65_activity materialize reduce fused = Some images ->
  (0 <= images <= 128)%Z /\
  nth_error materialize 3 = Some (ScalarBinding (Bits Index (64 * images)%Z)) /\
  nth_error reduce 2 = Some (ScalarBinding (Bits Index images)) /\
  nth_error fused 4 = Some (ScalarBinding (Bits Index images)).
Proof.
  intros Check; unfold opc65_activity,opc65_index_argument in Check.
  destruct (nth_error materialize 3) as [[ [ty rows|ty] | | | ]|] eqn:A; try discriminate.
  destruct ty; try discriminate.
  destruct (nth_error reduce 2) as [[ [ty active|ty] | | | ]|] eqn:B; try discriminate.
  destruct ty; try discriminate.
  destruct (nth_error fused 4) as [[ [ty fused_active|ty] | | | ]|] eqn:F; try discriminate.
  destruct ty; try discriminate.
  destruct ((_ <=? active) && (active <=? _) && (rows =? _ ) && (fused_active =? active))%Z eqn:Guard;
    try discriminate.
  injection Check as <-.
  repeat rewrite andb_true_iff in Guard; destruct Guard as [[[Lower Upper] Rows] Equal].
  apply Z.leb_le in Lower,Upper; apply Z.eqb_eq in Rows,Equal; subst rows fused_active.
  repeat split; assumption || reflexivity.
Qed.

Lemma opc65_activity_covers images image channel position :
  (0 <= images <= 128)%Z -> (0 <= image < images)%Z -> (0 <= channel < 64)%Z -> (0 <= position < 9025)%Z ->
  (0 <= image * 64 + channel < images * 64)%Z /\
  (0 <= ((image * 64 + channel) * 9025 + position) < images * 64 * 9025)%Z.
Proof. lia. Qed.


Definition opc65_pipeline_activity materialize reduce fused values :=
  match bind_pipeline_arguments materialize values, bind_pipeline_arguments reduce values,
        bind_pipeline_arguments fused values with
  | Some materialize_args, Some reduce_args, Some fused_args =>
      opc65_activity materialize_args reduce_args fused_args
  | _,_,_ => None
  end.

Theorem opc65_pipeline_activity_sound materialize reduce fused values images :
  opc65_pipeline_activity materialize reduce fused values = Some images ->
  exists materialize_args reduce_args fused_args,
    bind_pipeline_arguments materialize values = Some materialize_args /\
    bind_pipeline_arguments reduce values = Some reduce_args /\
    bind_pipeline_arguments fused values = Some fused_args /\
    (0 <= images <= 128)%Z /\
    nth_error materialize_args 3 = Some (ScalarBinding (Bits Index (64 * images)%Z)) /\
    nth_error reduce_args 2 = Some (ScalarBinding (Bits Index images)) /\
    nth_error fused_args 4 = Some (ScalarBinding (Bits Index images)).
Proof.
  unfold opc65_pipeline_activity.
  destruct (bind_pipeline_arguments materialize values) as [a|],
    (bind_pipeline_arguments reduce values) as [b|],
    (bind_pipeline_arguments fused values) as [f|]; intros Check; try discriminate.
  exists a,b,f; split; [reflexivity|split; [reflexivity|split; [reflexivity|]]].
  now apply opc65_activity_sound.
Qed.

Local Definition activity_binding_fixture rows images :=
  opc65_pipeline_activity (map PipelineArgument [0;1;2;4]) (map PipelineArgument [2;3;5])
    (map PipelineArgument [0;1;2;3;5])
    (repeat (ScalarBinding (Poison Index)) 4 ++ map (fun z => ScalarBinding (Bits Index z)) [rows;images]).

Example opc65_bound_activity_full : activity_binding_fixture 8192 128 = Some 128%Z.
Proof. reflexivity. Qed.
Example opc65_bound_activity_partial : activity_binding_fixture 192 3 = Some 3%Z.
Proof. reflexivity. Qed.
Example opc65_bound_activity_empty : activity_binding_fixture 0 0 = Some 0%Z.
Proof. reflexivity. Qed.
Example opc65_bound_activity_short_rows : activity_binding_fixture 191 3 = None.
Proof. reflexivity. Qed.
Example opc65_bound_activity_fixed :
  opc65_pipeline_activity (map PipelineIndex [7;8;9;64]%Z) (map PipelineIndex [9;10;1]%Z)
    (map PipelineIndex [7;8;9;10;1]%Z) [] = Some 1%Z.
Proof. reflexivity. Qed.
