(** * Compact complete launches with an exact explicit-context bridge.
    A descriptor stores one shape. Coordinate lookup uses binary integers.
    Materialization occurs at the existing collective execution boundary. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.ir Require Import ExecutionOutcome.
From Kcert.Spec.machine Require Import LaunchContext.
Import ListNotations.
Open Scope Z_scope.

Definition delinearize_coordinates ordinal dimensions :=
  {|dim_x:=ordinal mod dim_x dimensions;
    dim_y:=(ordinal / dim_x dimensions) mod dim_y dimensions;
    dim_z:=(ordinal / dim_x dimensions) / dim_y dimensions|}.
Theorem delinearize_coordinates_bounds : forall ordinal dimensions,
  dimensions_positive dimensions -> 0<=ordinal<dimensions_volume dimensions ->
  coordinates_in_bounds (delinearize_coordinates ordinal dimensions) dimensions.
Proof.
  intros ordinal [dx dy dz] Hp Ho;unfold dimensions_positive,dimensions_volume in *;cbn in *.
  assert (Hx:0<=ordinal mod dx<dx) by (apply Z.mod_pos_bound;lia).
  assert (Hq:0<=ordinal/dx<dy*dz).
  { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
  assert (Hy:0<=(ordinal/dx) mod dy<dy) by (apply Z.mod_pos_bound;lia).
  assert (Hz:0<=(ordinal/dx)/dy<dz).
  { split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia]. }
  unfold coordinates_in_bounds,delinearize_coordinates;cbn;tauto.
Qed.

Theorem delinearize_coordinates_roundtrip : forall ordinal dimensions,
  dimensions_positive dimensions -> linearize_coordinates (delinearize_coordinates ordinal dimensions) dimensions=ordinal.
Proof.
  intros ordinal [dx dy dz] Hp;unfold dimensions_positive in Hp;cbn in Hp.
  pose proof (Z.div_mod ordinal dx ltac:(lia)) as Ex.
  pose proof (Z.div_mod (ordinal/dx) dy ltac:(lia)) as Ey.
  unfold linearize_coordinates,delinearize_coordinates;cbn;nia.
Qed.
Theorem delinearize_coordinates_inverse : forall coordinates dimensions,
  dimensions_positive dimensions -> coordinates_in_bounds coordinates dimensions ->
  delinearize_coordinates (linearize_coordinates coordinates dimensions) dimensions=coordinates.
Proof.
  intros coordinates dimensions Hp Hc;eapply linearize_coordinates_injective;[exact Hp| |exact Hc|].
  - apply delinearize_coordinates_bounds;[exact Hp|apply linearize_coordinates_bounds;assumption].
  - apply delinearize_coordinates_roundtrip;exact Hp.
Qed.
Definition launch_participant_count shape := dimensions_volume (launch_grid shape)*dimensions_volume (launch_block shape).
Definition launch_participant_context shape ordinal :=
  {|context_launch:=shape;
    context_block_coordinates:=delinearize_coordinates (ordinal / dimensions_volume (launch_block shape)) (launch_grid shape);
    context_thread_coordinates:=delinearize_coordinates (ordinal mod dimensions_volume (launch_block shape)) (launch_block shape)|}.
Definition launch_context_ordinal context :=
  linearize_coordinates (context_block_coordinates context) (launch_grid (context_launch context))*
    dimensions_volume (launch_block (context_launch context))+
  linearize_coordinates (context_thread_coordinates context) (launch_block (context_launch context)).
Lemma positive_dimensions_volume : forall dimensions,dimensions_positive dimensions -> 0<dimensions_volume dimensions.
Proof. intros [dx dy dz] H;unfold dimensions_positive,dimensions_volume in *;cbn in *;nia. Qed.
Theorem launch_participant_context_valid : forall limits shape ordinal,
  launch_limits_well_formed limits -> launch_valid limits shape -> 0<=ordinal<launch_participant_count shape ->
  launch_context_valid limits (launch_participant_context shape ordinal).
Proof.
  intros limits shape ordinal Hl Hs Ho;pose proof Hs as Hsaved;destruct Hs as [Hg [Hb Hrest]].
  pose proof (positive_dimensions_volume _ Hg) as Hgv;pose proof (positive_dimensions_volume _ Hb) as Hbv.
  unfold launch_context_valid,launch_participant_context;cbn;split;[exact Hl|];split;[exact Hsaved|].
  split;apply delinearize_coordinates_bounds;try assumption.
  - unfold launch_participant_count in Ho;split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia].
  - apply Z.mod_pos_bound;exact Hbv.
Qed.
Theorem launch_participant_ordinal_bounds : forall limits context,
  launch_context_valid limits context -> 0<=launch_context_ordinal context<launch_participant_count (context_launch context).
Proof.
  intros limits context [_ [[Hg [Hb Hrest]] [Hc Ht]]].
  pose proof (linearize_coordinates_bounds _ _ Hg Hc) as Ec.
  pose proof (linearize_coordinates_bounds _ _ Hb Ht) as Et.
  unfold launch_context_ordinal,launch_participant_count;nia.
Qed.
Theorem launch_participant_lookup_complete : forall limits context,
  launch_context_valid limits context ->
  launch_participant_context (context_launch context) (launch_context_ordinal context)=context.
Proof.
  intros limits [shape block thread] [_ [[Hg [Hb Hrest]] [Hc Ht]]].
  pose proof (linearize_coordinates_bounds _ _ Hb Ht) as Et.
  pose proof (positive_dimensions_volume _ Hb) as Hbv.
  cbn in Hg,Hb,Hc,Ht,Et,Hbv.
  unfold launch_participant_context,launch_context_ordinal;cbn [context_launch context_block_coordinates context_thread_coordinates].
  rewrite Z.div_add_l by lia;rewrite Z.div_small by lia;rewrite Z.add_0_r.
  assert (Ethread:(linearize_coordinates block (launch_grid shape)*dimensions_volume (launch_block shape)+
    linearize_coordinates thread (launch_block shape)) mod dimensions_volume (launch_block shape)=
    linearize_coordinates thread (launch_block shape)).
  { rewrite Z.add_comm;rewrite Z.mod_add by lia;apply Z.mod_small;exact Et. }
  rewrite Ethread.
  rewrite !delinearize_coordinates_inverse by assumption;reflexivity.
Qed.
Theorem launch_participant_lookup_unique : forall shape ordinal,
  dimensions_positive (launch_grid shape) -> dimensions_positive (launch_block shape) ->
  launch_context_ordinal (launch_participant_context shape ordinal)=ordinal.
Proof.
  intros shape ordinal Hg Hb;unfold launch_context_ordinal,launch_participant_context;cbn.
  rewrite !delinearize_coordinates_roundtrip by assumption.
  pose proof (positive_dimensions_volume _ Hb) as Hbv;pose proof (Z.div_mod ordinal (dimensions_volume (launch_block shape)) ltac:(lia));nia.
Qed.

Inductive participant_representation :=
  | ExplicitParticipants (contexts:list launch_context)
  | CompleteLaunchParticipants.
Definition participant_count shape representation := match representation with
  | ExplicitParticipants contexts=>Z.of_nat (List.length contexts)
  | CompleteLaunchParticipants=>launch_participant_count shape end.
Definition participant_at shape representation ordinal :=
  if (0<=?ordinal) && (ordinal<?participant_count shape representation) then match representation with
  | ExplicitParticipants contexts=>nth_error contexts (Z.to_nat ordinal)
  | CompleteLaunchParticipants=>Some (launch_participant_context shape ordinal) end else None.
Definition materialize_participants shape representation := match representation with
  | ExplicitParticipants contexts=>contexts
  | CompleteLaunchParticipants=>map (fun ordinal=>launch_participant_context shape (Z.of_nat ordinal))
      (seq 0 (Z.to_nat (launch_participant_count shape))) end.
Theorem complete_participant_at_sound : forall limits shape ordinal context,
  check_launch limits shape=Returned tt -> participant_at shape CompleteLaunchParticipants ordinal=Some context ->
  launch_context_valid limits context /\ context_launch context=shape /\ launch_context_ordinal context=ordinal.
Proof.
  intros limits shape ordinal context Hlaunch H;unfold participant_at,participant_count in H.
  destruct (_ && _)%bool eqn:E;[|discriminate];apply Bool.andb_true_iff in E as [Hlo Hhi].
  apply Z.leb_le in Hlo;apply Z.ltb_lt in Hhi;inversion H;subst context.
  destruct (check_launch_sound _ _ Hlaunch) as [Hl Hs].
  split;[apply launch_participant_context_valid;try assumption;split;assumption|];split;[reflexivity|].
  apply launch_participant_lookup_unique;destruct Hs as [Hg [Hb _]];assumption.
Qed.
Theorem complete_participant_coverage : forall limits shape context,
  launch_context_valid limits context -> context_launch context=shape ->
  participant_at shape CompleteLaunchParticipants (launch_context_ordinal context)=Some context.
Proof.
  intros limits shape context Hvalid Hshape;subst shape.
  pose proof (launch_participant_ordinal_bounds _ _ Hvalid) as Hbound.
  unfold participant_at,participant_count;rewrite (proj2 (Z.leb_le _ _) (proj1 Hbound)),
    (proj2 (Z.ltb_lt _ _) (proj2 Hbound));cbn;rewrite (launch_participant_lookup_complete limits context Hvalid);reflexivity.
Qed.
Theorem materialized_complete_participants : forall limits shape context,
  check_launch limits shape=Returned tt ->
  (In context (materialize_participants shape CompleteLaunchParticipants) <->
    launch_context_valid limits context /\ context_launch context=shape).
Proof.
  intros limits shape context Hlaunch;cbn [materialize_participants];rewrite in_map_iff;split.
  - intros [ordinal [<- Hin]];apply in_seq in Hin;destruct (check_launch_sound _ _ Hlaunch) as [Hl Hs].
    split;[apply launch_participant_context_valid;try assumption;unfold launch_participant_count in Hin|-*;lia|reflexivity].
  - intros [Hvalid Hshape];pose proof (launch_participant_ordinal_bounds _ _ Hvalid) as Hbound.
    exists (Z.to_nat (launch_context_ordinal context));split.
    + rewrite Z2Nat.id by lia;rewrite <-Hshape;exact (launch_participant_lookup_complete limits context Hvalid).
    + apply in_seq;rewrite Hshape in Hbound;lia.
Qed.
Lemma nodup_map_on : forall (A B:Type) (function:A->B) values,
  NoDup values -> (forall x y,In x values -> In y values -> function x=function y -> x=y) ->
  NoDup (map function values).
Proof.
  intros A B function values H;induction H as [|head rest Hnot Hdup IH];intros Hinjective;cbn;constructor.
  - intros Hmember;apply in_map_iff in Hmember as [value [E Hvalue]].
    apply Hnot;assert (Ehead:head=value) by (apply Hinjective;[now left|now right|congruence]);now rewrite Ehead.
  - apply IH;intros x y Hx Hy;apply Hinjective;now right.
Qed.
Theorem materialized_participant_count : forall shape,
  List.length (materialize_participants shape CompleteLaunchParticipants)=Z.to_nat (launch_participant_count shape).
Proof. intros;unfold materialize_participants;rewrite length_map,length_seq;reflexivity. Qed.
Theorem materialized_participants_unique : forall shape,
  dimensions_positive (launch_grid shape) -> dimensions_positive (launch_block shape) ->
  NoDup (materialize_participants shape CompleteLaunchParticipants).
Proof.
  intros shape Hg Hb;unfold materialize_participants;apply nodup_map_on;[apply seq_NoDup|].
  intros x y Hx Hy E;apply (f_equal launch_context_ordinal) in E.
  rewrite !launch_participant_lookup_unique in E by assumption;apply Nat2Z.inj;exact E.
Qed.
