(** * Original runtime iterations of a group construct actual expanded group steps.
    Source dependency bounds exclude generated GPU identities.
    Fresh lane projections retain exact scalar values and memory effects. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence Interleaving Barrier Trace FixedViews MemoryEquivalence.
From Kcert.Analyses Require Import memory.RankOneAccess base.BoundedEnvironment rewrite.BodyCorrespondence memory.GlobalMemoryContext admission.MappedCollectiveAdmission execution.IterationControl execution.ScalarIterationDecomposition vector.VectorScalarRenaming vector.VectorLanePlan vector.VectorLaneEmbedding vector.VectorLaneSchedule vector.VectorLaneReference.
From Kcert.Forms.loop_vectorize Require Import VectorGroupInitialization.
From Kcert.Analyses Require Import vector.VectorExpandedLanePlan vector.VectorOperationPlan.
From Kcert.Forms.loop_vectorize Require Import VectorTemplateCheck VectorTemplateForward VectorMacroTotal VectorGroupForward.
Import ListNotations.
Open Scope Z_scope.

Definition vector_reference_parent_relation dependency_bound bound fresh width local_ids induction (parent merged:runtime_environment) :=
  (forall id,(id<dependency_bound)%nat -> ~In id local_ids -> parent id=merged id) /\
  (forall id,(id<dependency_bound)%nat -> In id local_ids -> id<>induction -> parent id=None) /\
  (forall lane id,(lane<width)%nat -> (id<dependency_bound)%nat -> In id local_ids -> id<>induction ->
    merged (vector_lane_rename bound fresh lane local_ids id)=None).

Theorem vector_projection_bind_agreement : forall dependency_bound bound fresh width local_ids induction body lane index iw parent merged local,
  (lane<width)%nat -> In induction local_ids ->
  vector_reference_parent_relation dependency_bound bound fresh width local_ids induction parent merged ->
  merged (vector_lane_rename bound fresh lane local_ids induction)=Some (ScalarBinding (Bits Index index)) ->
  0<=index<scalar_half iw Index ->
  bind_fresh parent induction (ScalarBinding (make_bits iw Index index))=Returned local ->
  environments_agree_below dependency_bound local
    (vector_source_environment (vector_source_projection body bound fresh local_ids lane merged)).
Proof.
  intros dependency_bound bound fresh width local_ids induction body lane index iw parent merged local Hlane Hinduction
    [Hfree [Hparent Hmerged]] Bindex Hindex Ebind id Hid.
  cbn [vector_source_projection vector_source_environment].
  destruct (Nat.eq_dec id induction) as [->|Hdifferent].
  - rewrite (bind_fresh_lookup _ _ _ _ Ebind),Bindex.
    assert (Hvalue:value_well_formed iw (Bits Index index)) by (unfold value_well_formed;pose proof (index_half_modulus iw);lia).
    unfold make_bits;rewrite (normalize_bits_small _ _ _ Hvalue);reflexivity.
  - rewrite (bind_fresh_frame _ _ _ _ _ Ebind Hdifferent).
    destruct (in_dec Nat.eq_dec id local_ids) as [Hlocal|Houtside].
    + rewrite (Hparent id Hid Hlocal Hdifferent),(Hmerged lane id Hlane Hid Hlocal Hdifferent);reflexivity.
    + rewrite vector_lane_rename_free by exact Houtside;apply Hfree;assumption.
Qed.

Lemma vector_runtime_projection_chain : forall dependency_bound bound fresh width local_ids induction body
    settings context reference_context fuel parent merged base_index index count start memory final,
  bounded_elementwise_region dependency_bound body ->
  check_execution_context (launch_index_width (settings_limits settings)) reference_context=Returned tt ->
  check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
  memory_global_domains memory -> In induction local_ids ->
  vector_reference_parent_relation dependency_bound bound fresh width local_ids induction parent merged ->
  vector_group_bindings (vector_canonical_induction width bound fresh local_ids induction) base_index index merged ->
  (start+count<=width)%nat ->
  0<=index -> index+Z.of_nat width<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  run_runtime_for count (launch_index_width (settings_limits settings)) []
    (loop_region_body (launch_index_width (settings_limits settings)) (iteration_parent parent) induction [] [] body
      (eval_region_in_context fuel (launch_index_width (settings_limits settings)) (settings_memory settings) reference_context))
    (index+Z.of_nat start) (index+Z.of_nat start+Z.of_nat count) 1 [] memory=Returned ([],final) ->
  vector_reference_chain fuel (launch_index_width (settings_limits settings)) (settings_memory settings)
    (PhysicalContext (settings_limits settings) context) body
    (map (fun lane=>vector_source_environment (vector_source_projection body bound fresh local_ids lane merged)) (seq start count))
    memory final.
Proof.
  intros dependency_bound bound fresh width local_ids induction body settings context reference_context fuel parent merged base_index index
    count;induction count as [|count IH];intros start memory final Hbody Hreference Hcontext Hglobal Hinduction Hrelation Hbindings
    Hcount Hindex Hlast E.
  - replace (index+Z.of_nat start+Z.of_nat 0) with (index+Z.of_nat start) in E by lia.
    cbn [run_runtime_for run_typed_for] in E;rewrite Z.ltb_irrefl in E;inversion E;subst final;reflexivity.
  - destruct (runtime_empty_iteration_origin count _ _ (index+Z.of_nat start) (index+Z.of_nat start+Z.of_nat (S count)) 1 memory final ltac:(lia) E) as [middle [Ehead Erest]].
    destruct (scalar_empty_body_origin _ _ _ _ _ _ _ _ Ehead) as [local [Ebind Eeval]].
    cbn [iteration_parent resume_environment] in Ebind.
    pose proof (bound_context_execution _ _ _ Hcontext) as Hphysical.
    assert (Blane:merged (vector_lane_rename bound fresh start local_ids induction)=
      Some (ScalarBinding (Bits Index (index+Z.of_nat start)))).
    { apply (proj2 Hbindings);unfold vector_canonical_induction;
        apply (vector_lane_seq_nth_some _ (fun lane=>vector_lane_rename bound fresh lane local_ids induction));lia. }
    destruct (bounded_elementwise_region_correspondence_global fuel dependency_bound _ _ reference_context _ body local _ memory middle
      Hreference Hphysical Hglobal
      (vector_projection_bind_agreement dependency_bound bound fresh width local_ids induction body start (index+Z.of_nat start)
        (launch_index_width (settings_limits settings)) parent merged local ltac:(lia) Hinduction Hrelation Blane ltac:(lia) Ebind)
      Hbody Eeval) as [Eprojection Hmiddle].
    cbn [seq map vector_reference_chain].
    exists middle;split;[exact Eprojection|].
    apply (IH (S start) middle final Hbody Hreference Hcontext Hmiddle Hinduction Hrelation Hbindings ltac:(lia) Hindex Hlast).
    replace (index+Z.of_nat (S start)) with (index+Z.of_nat start+1) by lia.
    replace (index+Z.of_nat start+1+Z.of_nat count) with (index+Z.of_nat start+Z.of_nat (S count)) by lia.
    exact Erest.
Qed.

Theorem vector_runtime_group_expanded_execution : forall dependency_bound bound fresh width local_ids induction body divisors base_index transports result cutoff
    settings capabilities context reference_context fuel parent merged index memory final continuation,
  bounded_elementwise_region dependency_bound body -> bounded_elementwise_region bound body ->
  (forall id,In id (vector_element_result_ids body) -> In id local_ids) ->
  vector_build_template divisors bound fresh local_ids (vector_canonical_induction width bound fresh local_ids induction) base_index [] []
    transports body=Some result ->
  (bound<=fresh)%nat -> (fresh+width*bound<=cutoff)%nat -> vector_macro_orderb cutoff transports=true ->
  fixed_views_region body=true ->
  check_execution_context (launch_index_width (settings_limits settings)) reference_context=Returned tt ->
  check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
  memory_global_domains memory -> In induction local_ids ->
  vector_reference_parent_relation dependency_bound bound fresh width local_ids induction parent merged ->
  vector_group_bindings (vector_canonical_induction width bound fresh local_ids induction) base_index index merged ->
  vector_divisor_bindings divisors merged -> index mod 4=0 ->
  vector_environment_bounded cutoff merged ->
  vector_lane_schedule_nonconflicting (vector_source_pool settings capabilities context
    (vector_source_projections width body bound fresh local_ids merged) memory) ->
  0<=index -> index+Z.of_nat width<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  run_runtime_for width (launch_index_width (settings_limits settings)) []
    (loop_region_body (launch_index_width (settings_limits settings)) (iteration_parent parent) induction [] [] body
      (eval_region_in_context fuel (launch_index_width (settings_limits settings)) (settings_memory settings) reference_context))
    index (index+Z.of_nat width) 1 [] memory=Returned ([],final) ->
  exists after written,
    thread_execution (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) context)
      (ThreadRunning YieldExit [] (vector_template_expanded result) merged continuation) memory
      (ThreadRunning YieldExit [] (RegionEnd YieldExit []) after continuation) written /\
    byte_memory_equiv final written /\ memory_global_domains written.
Proof.
  intros dependency_bound bound fresh width local_ids induction body divisors base_index transports result cutoff settings capabilities context reference_context fuel
    parent merged index memory final continuation Hdependency Hbody Hlocals Etemplate Hfresh Hcutoff Horder Hfixed Hreference Hcontext Hglobal
    Hinduction Hrelation Hbindings Hdivisors Hfour Hscope Hindependent Hindex Hlast E.
  pose proof (vector_runtime_projection_chain dependency_bound bound fresh width local_ids induction body settings context reference_context
    fuel parent merged base_index index width 0 memory final Hdependency Hreference Hcontext Hglobal Hinduction Hrelation Hbindings
    ltac:(lia) Hindex Hlast ltac:(rewrite Z.add_0_r;exact E)) as Hchain.
  destruct (vector_sources_reference_execution body dependency_bound settings capabilities context fuel _ memory final
    Hdependency Hfixed Hcontext Hchain) as [final_sources [events [Hfinished Etrace]]].
  rewrite length_map,length_seq in Hfinished,Etrace.
  assert (Esources:vector_reference_sources body
    (map (fun lane=>vector_source_environment (vector_source_projection body bound fresh local_ids lane merged)) (seq 0 width))=
    vector_source_projections width body bound fresh local_ids merged).
  { unfold vector_reference_sources,vector_source_projections;rewrite map_map;reflexivity. }
  rewrite Esources in Etrace.
  pose proof (vector_canonical_induction_length width bound fresh local_ids induction) as Hwidth.
  destruct (vector_group_forward_reference_execution body divisors bound fresh local_ids
    (vector_canonical_induction width bound fresh local_ids induction) base_index transports result cutoff settings capabilities context
    (vector_source_projections width body bound fresh local_ids merged) merged memory
    (vector_source_pool settings capabilities context final_sources final) events index continuation
    Hbody Hlocals Etemplate Hfresh ltac:(rewrite Hwidth;exact Hcutoff) Horder
    ltac:(rewrite Hwidth;apply vector_source_projections_bodies) Hfixed Hcontext Hindependent
    ltac:(rewrite Hwidth;exact Etrace) Hglobal
    (vector_source_projection_values _ _ _ _ _ _) Hscope Hbindings Hdivisors Hfour Hindex ltac:(rewrite Hwidth;exact Hlast))
    as [after [written [Hsteps [Hequiv Hdomains]]]].
  exists after,written;split;[exact Hsteps|];split;[apply byte_memory_equiv_sym;exact Hequiv|exact Hdomains].
Qed.
