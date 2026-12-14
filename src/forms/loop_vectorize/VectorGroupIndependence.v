(** * Checked source facts establish independence inside an actual group.
    Logical lanes retain distinct source element indices.
    The proof pool uses existing scalar controls and actual caller bindings. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory LaunchContext Interleaving Barrier AddressBinding.
From Kcert.Analyses Require Import base.AnalysisInterface execution.IterationFootprints execution.IterationControl execution.IterationIndependence vector.VectorLanePlan vector.VectorLaneEmbedding vector.VectorLaneSchedule.
From Kcert.Forms.loop_vectorize Require Import VectorLaneOrigins.
From Kcert.Analyses Require Import vector.VectorExpandedLanePlan.
From Kcert.Forms.loop_vectorize Require Import VectorGroupProgress VectorGroupInitialization.
Import ListNotations.
Open Scope Z_scope.

Theorem vector_initial_source_pool_origins : forall settings capabilities context parameters values induction body indices sources memory,
  check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
  vector_lane_source_origins parameters values induction body indices sources ->
  vector_source_pool_origins parameters values induction body indices
    (vector_source_pool settings capabilities context sources memory).
Proof.
  intros settings capabilities context parameters values induction body indices sources memory Hcontext Horigins position thread Ethread.
  cbn [vector_source_pool collective_threads] in Ethread;rewrite nth_error_map in Ethread.
  destruct (nth_error sources position) as [source|] eqn:Esource;[|discriminate].
  inversion Ethread;subst thread.
  destruct (Horigins _ _ Esource) as [index [Eindex [Hsuffix Henv]]].
  exists index,context,(vector_source_control source);split;[exact Eindex|];split;[reflexivity|];split;[exact Hcontext|].
  unfold vector_source_control;constructor;assumption.
Qed.

Lemma vector_lane_indices_unique : forall width index,NoDup (vector_lane_indices width index).
Proof.
  intros width index;unfold vector_lane_indices;apply NoDup_map_inv with (f:=fun value=>Z.to_nat (value-index)).
  rewrite map_map;replace (map (fun lane=>Z.to_nat (index+Z.of_nat lane-index)) (seq 0 width)) with (seq 0 width);[apply seq_NoDup|].
  rewrite <-(map_id (seq 0 width)) at 1;apply map_ext_in;intros lane _;lia.
Qed.

Theorem vector_checked_group_independence : forall width settings capabilities context parameters schema values entries
    lower upper step induction body footprints bound fresh local_ids base_index index merged memory,
  check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
  region_iteration_footprints parameters induction body=Some footprints ->
  iteration_independence_check {|iteration_parameters:=parameters;iteration_schema:=schema;
    iteration_instruction:=ForInstruction lower upper step induction [] [] [] [] body|} tt tt=WitnessProved ->
  input_contract_valid (launch_index_width (settings_limits settings)) (settings_memory settings)
    (map snd parameters) schema values entries -> memory_headers_equal (listed_memory entries) memory ->
  (forall id ty,In (id,ty) parameters -> ~In id local_ids) -> parameter_environment parameters values merged ->
  vector_group_bindings (vector_canonical_induction width bound fresh local_ids induction) base_index index merged ->
  vector_lane_schedule_nonconflicting
    (vector_source_pool settings capabilities context
      (vector_source_projections width body bound fresh local_ids merged) memory).
Proof.
  intros width settings capabilities context parameters schema values entries lower upper step induction body footprints bound fresh
    local_ids base_index index merged memory Hcontext Efoot Hindependent Hinput Hheaders Hfree Hparameters Hbindings.
  eapply vector_source_pool_schedule_independence with (indices:=vector_lane_indices width index);
    [exact Efoot|apply vector_lane_indices_unique|exact Hindependent|exact Hinput|exact Hheaders|].
  eapply vector_initial_source_pool_origins;[exact Hcontext|].
  eapply vector_source_projection_origins;eassumption.
Qed.
