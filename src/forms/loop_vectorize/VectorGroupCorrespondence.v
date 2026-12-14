(** * Complete expanded groups preserve original scalar lane computations.
    Existing traced execution restores each lane's operation order.
    Checked independence permits every transport lane permutation. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Interleaving Barrier Trace FixedViews OperationalMemory MemoryEquivalence.
From Kcert.Analyses Require Import memory.GlobalMemoryContext admission.MappedCollectiveAdmission vector.VectorLanePlan vector.VectorLaneEmbedding vector.VectorLaneSchedule vector.VectorOperationPlan.
From Kcert.Forms.loop_vectorize Require Import VectorScheduleCounts.
From Kcert.Analyses Require Import vector.VectorExpandedLanePlan.
Import ListNotations.
Open Scope Z_scope.

Theorem vector_expanded_group_reference_equivalence : forall bound fresh local_ids canonical base_index divisors facts aliases body expanded erased
    settings capabilities context sources merged memory fuel index final reference reference_events,
  vector_expanded_lane_template bound fresh local_ids canonical base_index divisors facts aliases
    (repeat body (List.length canonical)) expanded erased (repeat (RegionEnd YieldExit []) (List.length canonical)) ->
  vector_source_bodies sources=repeat body (List.length canonical) -> (bound<=fresh)%nat ->
  check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
  memory_global_domains memory -> fixed_views_region body=true ->
  vector_lane_projections bound fresh local_ids sources merged ->
  vector_present_alias_agreement aliases merged -> vector_group_bindings canonical base_index index merged ->
  vector_modular_invariant divisors facts index merged -> index mod 4=0 ->
  0<=index -> index+Z.of_nat (List.length canonical)<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  vector_lane_schedule_nonconflicting (vector_source_pool settings capabilities context sources memory) ->
  eval_region_in_context fuel (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context) YieldExit [] expanded merged memory=Returned ([],final) ->
  run_trace (vector_lane_actions (vector_iteration_major (List.length canonical) (vector_element_instruction_count body)))
    (vector_source_pool settings capabilities context sources memory)=Returned (reference,reference_events) ->
  byte_memory_equiv final (collective_memory reference) /\ memory_global_domains final.
Proof.
  intros bound fresh local_ids canonical base_index divisors facts aliases body expanded erased settings capabilities context sources merged memory fuel
    index final reference reference_events Htemplate Ebodies Hfresh Hcontext Hglobal Hfixed Hprojection Haliases Hbindings Hmodular Hfour
    Hindex Hlast Hindependent Eactual Ereference.
  assert (Hlanes:forall lane source,nth_error sources lane=Some source -> (lane<List.length canonical)%nat).
  { intros lane source Esource;assert (Hlength:List.length sources=List.length canonical).
    { pose proof (f_equal (@List.length structured_region) Ebodies) as Hlength.
      unfold vector_source_bodies in Hlength;rewrite length_map,repeat_length in Hlength;exact Hlength. }
    rewrite <-Hlength;apply nth_error_Some;rewrite Esource;discriminate. }
  assert (Hviews:forall source,In source sources -> fixed_views_region (vector_source_body source)=true).
  { intros source Hin;assert (Hinbody:In (vector_source_body source) (vector_source_bodies sources))
      by (unfold vector_source_bodies;apply in_map;exact Hin).
    rewrite Ebodies in Hinbody;apply repeat_spec in Hinbody;rewrite Hinbody;exact Hfixed. }
  destruct (vector_expanded_lane_actual_inverse _ _ _ _ _ _ _ _ _ _ _ _ Htemplate
    (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context) sources merged memory fuel index final
    Ebodies Hfresh (bound_context_execution _ _ _ Hcontext) Hglobal Hprojection Hlanes Haliases Hbindings Hmodular Hfour Hindex Hlast Eactual)
    as [steps [final_sources [Hplan [Efinal Hdomains]]]].
  destruct (vector_lane_plan_traced_execution bound fresh local_ids settings capabilities context
    sources memory erased steps final_sources final Hplan Hcontext Hviews)
    as [lanes [events [Hlength [Hsyntax Etrace]]]].
  rewrite Ebodies,Efinal in Hsyntax.
  pose proof (vector_lane_body_schedule _ _ _ _ _ _ _ Hsyntax) as Horder.
  destruct (vector_lane_schedule_actual_reordering _ _ Horder _ _ _ Hindependent Etrace)
    as [after [observations [Eafter Hequivalent]]].
  rewrite Ereference in Eafter;inversion Eafter;subst after observations.
  destruct Hequivalent as [_ [_ [_ [Hmemory _]]]];split;[exact Hmemory|exact Hdomains].
Qed.
