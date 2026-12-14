(** * Successful source lanes construct the actual expanded group execution.
    The scalar reference retains each lane's original operation order.
    Checked independence permits operation transposition before transport expansion. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedVector.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace FixedViews
  MemoryEquivalence.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.BodyCorrespondence memory.GlobalMemoryContext admission.MappedCollectiveAdmission vector.VectorScalarRenaming vector.VectorGroupIndices vector.VectorMacroProjection vector.VectorLanePlan vector.VectorLaneSchedule vector.VectorLaneEmbedding vector.VectorOperationPlan.
From Kcert.Forms.loop_vectorize Require Import VectorTemplateCheck VectorTemplateForward VectorExpandedForward.
From Kcert.Analyses Require Import vector.VectorIndexAliases.
From Kcert.Forms.loop_vectorize Require Import VectorMacroTotal.
From Kcert.Analyses Require Import vector.VectorExpandedLanePlan.
Import ListNotations.
Open Scope Z_scope.

Theorem vector_template_erased_operation_region : forall body divisors bound fresh local_ids canonical base_index facts aliases transports result,
  vector_build_template divisors bound fresh local_ids canonical base_index facts aliases transports body=Some result ->
  vector_operation_region bound fresh local_ids (List.length canonical) body=Some (vector_template_erased result).
Proof.
  induction body as [kind ids|instruction following IH];
    intros divisors bound fresh local_ids canonical base_index facts aliases transports result E.
  - destruct kind,ids;cbn [vector_build_template] in E;try discriminate;inversion E;reflexivity.
  - cbn [vector_build_template] in E.
    destruct (vector_renamed_lanes bound fresh local_ids (seq 0 (List.length canonical)) instruction) as [copies|] eqn:Ecopies;[|discriminate].
    destruct (vector_memory_expansion divisors bound fresh local_ids canonical base_index facts aliases transports instruction copies)
      as [[[[prefix next_aliases] rest] next_facts]|].
    + destruct (vector_build_template divisors bound fresh local_ids canonical base_index next_facts next_aliases rest following)
        as [tail|] eqn:Etail;[|discriminate].
      inversion E;subst result.
      cbn [vector_operation_region];rewrite (IH _ _ _ _ _ _ _ _ _ _ Etail).
      unfold vector_renamed_instruction;rewrite Ecopies;reflexivity.
    + destruct (vector_source_memory_instruction local_ids instruction);[discriminate|].
      destruct (vector_build_template divisors bound fresh local_ids canonical base_index
        (vector_lane_facts divisors canonical facts copies) aliases transports following) as [tail|] eqn:Etail;[|discriminate].
      inversion E;subst result.
      cbn [vector_operation_region];rewrite (IH _ _ _ _ _ _ _ _ _ _ Etail).
      unfold vector_renamed_instruction;rewrite Ecopies;reflexivity.
Qed.

Theorem vector_group_forward_reference_execution : forall body divisors bound fresh local_ids canonical base_index transports result cutoff
    settings capabilities context sources merged memory reference events index continuation,
  bounded_elementwise_region bound body ->
  (forall id,In id (vector_element_result_ids body) -> In id local_ids) ->
  vector_build_template divisors bound fresh local_ids canonical base_index [] [] transports body=Some result ->
  (bound<=fresh)%nat -> (fresh+List.length canonical*bound<=cutoff)%nat -> vector_macro_orderb cutoff transports=true ->
  vector_source_bodies sources=repeat body (List.length canonical) -> fixed_views_region body=true ->
  check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
  vector_lane_schedule_nonconflicting (vector_source_pool settings capabilities context sources memory) ->
  run_trace (vector_lane_actions (vector_iteration_major (List.length canonical) (vector_element_instruction_count body)))
    (vector_source_pool settings capabilities context sources memory)=Returned (reference,events) ->
  memory_global_domains memory -> vector_lane_projections bound fresh local_ids sources merged ->
  vector_environment_bounded cutoff merged -> vector_group_bindings canonical base_index index merged ->
  vector_divisor_bindings divisors merged -> index mod 4=0 ->
  0<=index -> index+Z.of_nat (List.length canonical)<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  exists after final,
    thread_execution (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) context)
      (ThreadRunning YieldExit [] (vector_template_expanded result) merged continuation) memory
      (ThreadRunning YieldExit [] (RegionEnd YieldExit []) after continuation) final /\
    byte_memory_equiv final (collective_memory reference) /\ memory_global_domains final.
Proof.
  intros body divisors bound fresh local_ids canonical base_index transports result cutoff settings capabilities context sources merged memory
    reference events index continuation Hbounded Hlocals Etemplate Hfresh Hcutoff Horder Ebodies Hfixed Hcontext Hindependent Ereference
    Hglobal Hprojection Hscope Hbindings Hdivisors Hfour Hindex Hlast.
  assert (Hviews:forall source,In source sources -> fixed_views_region (vector_source_body source)=true).
  { intros source Hin;assert (Hinbody:In (vector_source_body source) (vector_source_bodies sources))
      by (unfold vector_source_bodies;apply in_map;exact Hin).
    rewrite Ebodies in Hinbody;apply repeat_spec in Hinbody;rewrite Hinbody;exact Hfixed. }
  pose proof (vector_template_erased_operation_region _ _ _ _ _ _ _ _ _ _ _ Etemplate) as Eerased.
  destruct (vector_operation_region_actual_execution body bound fresh local_ids (List.length canonical) (vector_template_erased result)
    settings capabilities context sources memory reference events merged (S (List.length canonical*vector_element_instruction_count body))
    Hbounded Hlocals Eerased Ebodies Hcontext Hviews Hindependent Ereference Hfresh Hglobal Hprojection ltac:(lia))
    as [final [Escalar [Hequiv Hfinal]]].
  pose proof (vector_build_template_forward _ _ _ _ _ _ _ _ _ _ _ _ Hbounded Hfresh Hcutoff Horder Etemplate) as Hordered.
  destruct (vector_ordered_expansion_execution _ _ _ _ _ _ _ _ _ Hordered
    (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context) merged merged memory
    (S (List.length canonical*vector_element_instruction_count body)) index final continuation Hcutoff
    (bound_context_execution _ _ _ Hcontext) Hglobal ltac:(intros id Hid;reflexivity) Hscope
    ltac:(intros original alias Hin;contradiction) Hbindings (vector_divisor_bindings_initial _ _ _ Hdivisors) Hfour Hindex Hlast Escalar)
    as [after [Hsteps Hdomains]].
  exists after,final;split;[exact Hsteps|];split;assumption.
Qed.
