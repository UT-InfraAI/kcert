(** * Actual merged bindings initialize the source lane projections of a group.
    Each source lane receives the exact runtime values of its fresh names.
    Original parameter identifiers stay free under lane renaming. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import LaunchContext VectorTransport.
From Kcert.Analyses Require Import execution.IterationFootprints execution.IterationControl vector.VectorScalarRenaming vector.VectorLanePlan vector.VectorLaneEmbedding vector.VectorExpandedLanePlan.
From Kcert.Forms.loop_vectorize Require Import VectorGroupProgress.
Import ListNotations.
Open Scope Z_scope.

Definition vector_source_projection body bound fresh local_ids lane (merged:runtime_environment) : vector_source_lane:=
  {|vector_source_body:=body;vector_source_environment:=fun id=>merged (vector_lane_rename bound fresh lane local_ids id)|}.
Definition vector_source_projections width body bound fresh local_ids merged:=
  map (fun lane=>vector_source_projection body bound fresh local_ids lane merged) (seq 0 width).
Definition vector_canonical_induction width bound fresh local_ids induction:list nat:=
  map (fun lane=>vector_lane_rename bound fresh lane local_ids induction) (seq 0 width).
Definition vector_lane_indices width index:=map (fun lane=>index+Z.of_nat lane) (seq 0 width).

Lemma vector_lane_seq_nth : forall A (f:nat->A) width lane value,
  nth_error (map f (seq 0 width)) lane=Some value -> (lane<width)%nat /\ value=f lane.
Proof.
  intros A f width lane value E;rewrite nth_error_map,nth_error_seq in E.
  destruct (Nat.ltb lane width) eqn:Elane;[|discriminate].
  apply Nat.ltb_lt in Elane;cbn in E;inversion E;split;[exact Elane|reflexivity].
Qed.
Lemma vector_lane_seq_nth_some : forall A (f:nat->A) width lane,
  (lane<width)%nat -> nth_error (map f (seq 0 width)) lane=Some (f lane).
Proof.
  intros A f width lane Hlane;rewrite nth_error_map,nth_error_seq,(proj2 (Nat.ltb_lt _ _) Hlane);reflexivity.
Qed.
Lemma vector_canonical_induction_length : forall width bound fresh local_ids induction,
  List.length (vector_canonical_induction width bound fresh local_ids induction)=width.
Proof. intros;unfold vector_canonical_induction;rewrite length_map,length_seq;reflexivity. Qed.
Lemma vector_source_projections_length : forall width body bound fresh local_ids merged,
  List.length (vector_source_projections width body bound fresh local_ids merged)=width.
Proof. intros;unfold vector_source_projections;rewrite length_map,length_seq;reflexivity. Qed.
Lemma vector_source_projections_bodies : forall width body bound fresh local_ids merged,
  vector_source_bodies (vector_source_projections width body bound fresh local_ids merged)=repeat body width.
Proof.
  intros width body bound fresh local_ids merged;unfold vector_source_bodies,vector_source_projections;rewrite map_map.
  cbn [vector_source_projection vector_source_body];generalize 0%nat;induction width as [|width IH];intros start;
    cbn [seq map repeat];[reflexivity|f_equal;apply IH].
Qed.

Theorem vector_source_projection_values : forall width body bound fresh local_ids merged,
  vector_lane_projections bound fresh local_ids (vector_source_projections width body bound fresh local_ids merged) merged.
Proof.
  intros width body bound fresh local_ids merged lane source Esource;unfold vector_source_projections in Esource.
  apply vector_lane_seq_nth in Esource as [_ ->];intros id Hid;reflexivity.
Qed.
Theorem vector_projection_parameter_environment : forall parameters values body bound fresh local_ids lane merged,
  (forall id ty,In (id,ty) parameters -> ~In id local_ids) -> parameter_environment parameters values merged ->
  parameter_environment parameters values (vector_source_environment (vector_source_projection body bound fresh local_ids lane merged)).
Proof.
  intros parameters values body bound fresh local_ids lane merged Hfree Hparameters position id ty Eparameter.
  destruct (Hparameters position id ty Eparameter) as [value [Evalue Ebind]].
  exists value;split;[exact Evalue|];cbn [vector_source_projection vector_source_environment].
  rewrite vector_lane_rename_free;[exact Ebind|eapply Hfree;eapply nth_error_In;exact Eparameter].
Qed.
Theorem vector_source_projection_origins : forall width parameters values induction body bound fresh local_ids base_index index merged,
  (forall id ty,In (id,ty) parameters -> ~In id local_ids) -> parameter_environment parameters values merged ->
  vector_group_bindings (vector_canonical_induction width bound fresh local_ids induction) base_index index merged ->
  vector_lane_source_origins parameters values induction body (vector_lane_indices width index)
    (vector_source_projections width body bound fresh local_ids merged).
Proof.
  intros width parameters values induction body bound fresh local_ids base_index index merged Hfree Hparameters
    [Bbase Blanes] lane source Esource.
  unfold vector_source_projections in Esource;apply vector_lane_seq_nth in Esource as [Hlane ->].
  exists (index+Z.of_nat lane);split;[unfold vector_lane_indices;apply (vector_lane_seq_nth_some _ (fun lane=>index+Z.of_nat lane));exact Hlane|].
  split;[constructor|];split.
  - eapply vector_projection_parameter_environment;eassumption.
  - cbn [vector_source_projection vector_source_environment];apply Blanes.
    unfold vector_canonical_induction;apply (vector_lane_seq_nth_some _ (fun lane=>vector_lane_rename bound fresh lane local_ids induction));exact Hlane.
Qed.
Theorem vector_group_progress_initialized : forall width parameters values induction body bound fresh local_ids base_index divisors index
    iw context expanded erased final merged,
  vector_expanded_lane_template bound fresh local_ids (vector_canonical_induction width bound fresh local_ids induction) base_index
    divisors [] [] (repeat body width) expanded erased final ->
  (bound<=fresh)%nat -> check_execution_context iw context=Returned tt ->
  (forall id ty,In (id,ty) parameters -> ~In id local_ids) -> parameter_environment parameters values merged ->
  vector_group_bindings (vector_canonical_induction width bound fresh local_ids induction) base_index index merged ->
  vector_divisor_bindings divisors merged -> index mod 4=0 ->
  0<=index -> index+Z.of_nat width<=scalar_half iw Index ->
  vector_group_progress parameters values induction body (vector_lane_indices width index)
    bound fresh local_ids (vector_canonical_induction width bound fresh local_ids induction) base_index index iw context expanded merged.
Proof.
  intros width parameters values induction body bound fresh local_ids base_index divisors index iw context expanded erased final merged
    Htemplate Hfresh Hcontext Hfree Hparameters Hbindings Hdivisors Hfour Hindex Hlast.
  eapply vector_template_group_progress with (sources:=vector_source_projections width body bound fresh local_ids merged);
    [exact Htemplate|apply vector_source_projections_bodies|exact Hfresh|exact Hcontext|apply vector_source_projection_values| | |exact Hbindings|
      apply vector_divisor_bindings_initial;exact Hdivisors|exact Hfour|
      eapply vector_source_projection_origins;eassumption|exact Hindex|rewrite vector_canonical_induction_length;exact Hlast].
  - intros lane source Esource;unfold vector_source_projections in Esource;apply vector_lane_seq_nth in Esource as [Hlane _].
    rewrite vector_canonical_induction_length;exact Hlane.
  - intros original alias Hin;contradiction.
Qed.
