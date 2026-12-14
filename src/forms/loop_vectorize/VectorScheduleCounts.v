(** * Lane schedules preserve source operation counts.
    Stable lane partitioning restores complete scalar iterations.
    No operation in one source lane changes its position. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Analyses Require Import vector.VectorLanePlan vector.VectorLaneSchedule vector.VectorLaneEmbedding vector.VectorOperationPlan.
Import ListNotations.

Lemma vector_replace_lane_length : forall A position (value:A) values,
  List.length (vector_replace_lane position value values)=List.length values.
Proof. intros A position value values;revert position;induction values;intros [|position];cbn;try reflexivity;rewrite IHvalues;reflexivity. Qed.

Theorem vector_lane_body_plan_counts : forall bound fresh local_ids bodies lanes candidate final,
  vector_lane_body_plan bound fresh local_ids bodies lanes candidate final ->
  forall lane body,nth_error bodies lane=Some body ->
  exists last,nth_error final lane=Some last /\
    vector_element_instruction_count body=
      (List.length (filter (Nat.eqb lane) lanes)+vector_element_instruction_count last)%nat.
Proof.
  intros bound fresh local_ids bodies lanes candidate final Hplan.
  induction Hplan as [bodies Hfinished|bodies selected instruction following candidate tail lanes final
    Ebody Hbounded Hlocals Erename Htail IH];intros lane body E.
  - exists body;split;[exact E|reflexivity].
  - destruct (Nat.eq_dec lane selected) as [->|Hdifferent].
    + assert (Efollowing:nth_error (vector_replace_lane selected following bodies) selected=Some following)
        by (eapply vector_replace_lane_selected;exact Ebody).
      destruct (IH selected following Efollowing) as [last [Elast Hcount]].
      rewrite Ebody in E;inversion E;subst body.
      exists last;split;[exact Elast|];cbn [filter vector_element_instruction_count];rewrite Nat.eqb_refl;cbn;lia.
    + assert (Efollowing:nth_error (vector_replace_lane selected following bodies) lane=Some body)
        by (rewrite vector_replace_lane_other by exact Hdifferent;exact E).
      destruct (IH lane body Efollowing) as [last [Elast Hcount]].
      exists last;split;[exact Elast|];cbn [filter].
      rewrite (proj2 (Nat.eqb_neq lane selected) Hdifferent);exact Hcount.
Qed.

Theorem vector_lane_body_plan_positions : forall bound fresh local_ids bodies lanes candidate final,
  vector_lane_body_plan bound fresh local_ids bodies lanes candidate final ->
  Forall (fun lane=>(lane<List.length bodies)%nat) lanes.
Proof.
  intros bound fresh local_ids bodies lanes candidate final Hplan;induction Hplan.
  - constructor.
  - constructor.
    + apply nth_error_Some;rewrite H;discriminate.
    + rewrite vector_replace_lane_length in IHHplan;exact IHHplan.
Qed.

Lemma vector_lane_filter_repeat : forall lane schedule,
  filter (Nat.eqb lane) schedule=repeat lane (List.length (filter (Nat.eqb lane) schedule)).
Proof.
  intros lane schedule;induction schedule as [|head rest IH];cbn;[reflexivity|].
  destruct (Nat.eqb lane head) eqn:E;[apply Nat.eqb_eq in E;subst head;cbn;f_equal;exact IH|exact IH].
Qed.

Lemma vector_lane_filter_excluding : forall lane excluded schedule,
  lane<>excluded ->
  filter (Nat.eqb lane) (filter (fun other=>negb (Nat.eqb excluded other)) schedule)=filter (Nat.eqb lane) schedule.
Proof.
  intros lane excluded schedule H;induction schedule as [|head rest IH];cbn;[reflexivity|].
  destruct (Nat.eqb excluded head) eqn:Eexcluded,(Nat.eqb lane head) eqn:Elane;cbn.
  - apply Nat.eqb_eq in Eexcluded,Elane;congruence.
  - exact IH.
  - rewrite Elane;f_equal;exact IH.
  - rewrite Elane;exact IH.
Qed.

Lemma vector_flat_map_ext_in : forall A B (first second:A->list B) values,
  (forall value,In value values -> first value=second value) -> flat_map first values=flat_map second values.
Proof.
  intros A B first second values;induction values as [|head rest IH];intros H;[reflexivity|].
  cbn [flat_map];rewrite (H head (or_introl eq_refl));f_equal;apply IH;intros value Hin;apply H;right;exact Hin.
Qed.

Theorem vector_lane_sorted_complete : forall labels schedule,
  NoDup labels -> Forall (fun lane=>In lane labels) schedule ->
  vector_lane_sorted labels schedule=flat_map (fun lane=>filter (Nat.eqb lane) schedule) labels.
Proof.
  induction labels as [|head rest IH];intros schedule Hunique Hcovered.
  - inversion Hcovered;[reflexivity|contradiction].
  - inversion Hunique as [|head' rest' Hmissing Hrest];subst head' rest'.
    assert (Hremaining:Forall (fun lane=>In lane rest) (filter (fun other=>negb (Nat.eqb head other)) schedule)).
    { apply Forall_forall;intros lane Hin;apply filter_In in Hin as [Hin Hne].
      pose proof (proj1 (Forall_forall _ _) Hcovered lane Hin) as Hlabel.
      destruct Hlabel as [E|Hlabel];[subst lane;rewrite Nat.eqb_refl in Hne;discriminate|exact Hlabel]. }
    cbn [vector_lane_sorted flat_map];rewrite (IH _ Hrest Hremaining);f_equal.
    apply vector_flat_map_ext_in;intros lane Hin;apply vector_lane_filter_excluding.
    intros E;subst lane;apply Hmissing;exact Hin.
Qed.

Theorem vector_lane_body_schedule : forall bound fresh local_ids width body lanes candidate,
  vector_lane_body_plan bound fresh local_ids (repeat body width) lanes candidate (repeat (RegionEnd YieldExit []) width) ->
  vector_lane_schedule_reordering lanes (vector_iteration_major width (vector_element_instruction_count body)).
Proof.
  intros bound fresh local_ids width body lanes candidate Hplan.
  pose proof (vector_lane_body_plan_positions _ _ _ _ _ _ _ Hplan) as Hpositions.
  assert (Hcovered:Forall (fun lane=>In lane (seq 0 width)) lanes).
  { apply Forall_forall;intros lane Hin;pose proof (proj1 (Forall_forall _ _) Hpositions lane Hin) as Hlane.
    rewrite repeat_length in Hlane;apply in_seq;lia. }
  pose proof (vector_lane_sorted_reordering (seq 0 width) lanes) as Hsorted.
  rewrite (vector_lane_sorted_complete (seq 0 width) lanes (seq_NoDup _ _) Hcovered) in Hsorted.
  assert (Hfilter:forall lane,(lane<width)%nat ->
    filter (Nat.eqb lane) lanes=repeat lane (vector_element_instruction_count body)).
  { intros lane Hlane.
    destruct (vector_lane_body_plan_counts _ _ _ _ _ _ _ Hplan lane body (nth_error_repeat body Hlane)) as [last [Elast Hcount]].
    rewrite (nth_error_repeat (RegionEnd YieldExit []) Hlane) in Elast;inversion Elast;subst last.
    cbn [vector_element_instruction_count] in Hcount.
    transitivity (repeat lane (List.length (filter (Nat.eqb lane) lanes)));
      [apply vector_lane_filter_repeat|rewrite Nat.add_0_r in Hcount;rewrite <-Hcount;reflexivity]. }
  unfold vector_iteration_major.
  rewrite (vector_flat_map_ext_in _ _ (fun lane=>filter (Nat.eqb lane) lanes) (fun lane=>repeat lane (vector_element_instruction_count body))
    (seq 0 width)) in Hsorted;[exact Hsorted|].
  intros lane Hin;apply in_seq in Hin;apply Hfilter;lia.
Qed.
