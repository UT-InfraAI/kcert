(** * A closed group executor constructs actual candidate loop iterations.
    Saved parent facts come from the checked generated prefix.
    The callback retains caller allocation headers and exact byte observations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured Structured StructuredIR StaticStructured.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.machine Require Import ByteMemory Memref AddressBinding FiniteMemory LaunchContext ThreadStep ThreadCorrespondence
  Interleaving Barrier FixedViews OperationalMemory MemoryEquivalence VectorTransport.
From Kcert.Analyses Require Import base.AnalysisInterface base.BoundedEnvironment rewrite.BodyCorrespondence memory.RankOneAccess prefix.PurePrefix prefix.PurePrefixCorrespondence execution.IterationControl collective.IterationCollective execution.IterationFootprints execution.IterationIndependence memory.GlobalMemoryContext admission.MappedCollectiveAdmission correspondence.SerialIterationContinuation execution.RuntimeLoopPartition correspondence.CanonicalIterationParent memory.ElementwiseMemoryHeaders vector.VectorScalarRenaming vector.VectorLanePlan vector.VectorLaneSchedule vector.VectorLaneEmbedding.
From Kcert.Forms.loop_vectorize Require Import VectorMacroTotal VectorGroupHeader VectorGroupHeaderTotal VectorGroupInitialization.
From Kcert.Analyses Require Import vector.VectorExpandedLanePlan vector.VectorOperationPlan.
From Kcert.Forms.loop_vectorize Require Import VectorTemplateCheck VectorTemplateForward VectorGroupIndependence VectorRuntimeGroup VectorReferenceInitialization.
Import ListNotations.
Open Scope Z_scope.

Definition vector_group_saved_parent parameters values width group four constants divisors (parent:runtime_environment) :=
  vector_environment_bounded group parent /\ parameter_environment parameters values parent /\
  parent four=Some (ScalarBinding (Bits Index (Z.of_nat width))) /\
  vector_constant_bindings constants 0 parent /\ vector_divisor_bindings divisors parent.

Theorem vector_group_reference_iteration_executor : forall width dependency_bound bound fresh local_ids induction body divisors base_index transports result
    settings (capabilities:barrier_capabilities) parameters schema values entries lower upper step footprints group four constants
    source_parent reference_context fuel following rest owner groups stride P,
  (0<width)%nat -> (Nat.modulo width 4=0)%nat -> Z.of_nat width<scalar_half (launch_index_width (settings_limits settings)) Index ->
  (width<=List.length constants)%nat ->
  bounded_elementwise_region dependency_bound body -> bounded_elementwise_region bound body ->
  (forall id,In id (vector_element_result_ids body) -> In id local_ids) ->
  vector_build_template divisors bound fresh local_ids (vector_canonical_induction width bound fresh local_ids induction) base_index [] []
    transports body=Some result ->
  (dependency_bound<=bound<=fresh)%nat ->
  ((dependency_bound<=group)%nat /\ (group<base_index)%nat /\ (base_index<fresh)%nat) ->
  (induction<bound)%nat -> In induction local_ids ->
  (forall id,(id<dependency_bound)%nat -> In id local_ids -> id<>induction -> source_parent id=None) ->
  NoDup (flat_map instruction_result_ids (vector_group_header_prefix group base_index four constants
    (vector_canonical_induction width bound fresh local_ids induction))) ->
  Forall (fun id=>(base_index<=id<fresh+width*bound)%nat)
    (flat_map instruction_result_ids (vector_group_header_prefix group base_index four constants
      (vector_canonical_induction width bound fresh local_ids induction))) ->
  vector_macro_orderb (fresh+width*bound)%nat transports=true -> fixed_views_region body=true ->
  check_execution_context (launch_index_width (settings_limits settings)) reference_context=Returned tt ->
  region_iteration_footprints parameters induction body=Some footprints ->
  iteration_independence_check {|iteration_parameters:=parameters;iteration_schema:=schema;
    iteration_instruction:=ForInstruction lower upper step induction [] [] [] [] body|} tt tt=WitnessProved ->
  input_contract_valid (launch_index_width (settings_limits settings)) (settings_memory settings)
    (map snd parameters) schema values entries ->
  (forall id ty,In (id,ty) parameters -> ~In id local_ids) ->
  Z.of_nat width*groups<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  canonical_parent_executor_equiv dependency_bound settings P
    (fun _=>vector_group_saved_parent parameters values width group four constants divisors)
    (memory_headers_equal (listed_memory entries)) source_parent following rest group
    (vector_prefix_region (vector_group_header_prefix group base_index four constants
      (vector_canonical_induction width bound fresh local_ids induction)) (vector_template_expanded result)) owner groups stride
    (runtime_group_iteration_body width (launch_index_width (settings_limits settings))
      (loop_region_body (launch_index_width (settings_limits settings)) (iteration_parent source_parent) induction [] [] body
        (eval_region_in_context fuel (launch_index_width (settings_limits settings)) (settings_memory settings) reference_context))).
Proof.
  intros width dependency_bound bound fresh local_ids induction body divisors base_index transports result settings capabilities parameters schema values entries
    lower upper step footprints group four constants source_parent reference_context fuel following rest owner groups stride P
    Hpositive Hquad Hsmall Hconstants_length Hdependency Hbody Hlocals Etemplate [Hdependencybound Hfresh] [Hgroup [Hbase Hbasefresh]] Hinduction Hlocal Hsource_none
    Hunique Hresults Horder Hfixed Hreference Efoot Hindependent Hinput Hfree Hgroups
    context parent control memory index final Hstride Hlast Hindex Hcontext Howner Hagree
    [Hscope [Hparameters [Bfour [Bconstants Bdivisors]]]] Hviews Hglobal Hheaders Eenter Ebody.
  set (canonical:=vector_canonical_induction width bound fresh local_ids induction).
  pose proof (vector_canonical_induction_length width bound fresh local_ids induction) as Hwidth;fold canonical in Hwidth.
  set (header:=vector_group_header_prefix group base_index four constants canonical).
  set (whole:=vector_prefix_region header (vector_template_expanded result)).
  destruct (continuation_enter_loop_active_origin _ _ _ _ _ _ _ _ _ _ (proj2 Hindex) Eenter) as [before [Ebind Econtrol]].
  assert (Hphysical:check_execution_context (launch_index_width (settings_limits settings))
    (PhysicalContext (settings_limits settings) context)=Returned tt) by (eapply bound_context_execution;exact Hcontext).
  assert (Hindexwf:value_well_formed (launch_index_width (settings_limits settings)) (Bits Index index))
    by (unfold value_well_formed;pose proof (index_half_modulus (launch_index_width (settings_limits settings)));nia).
  assert (Bgroup:before group=Some (ScalarBinding (Bits Index index))).
  { pose proof (bind_fresh_lookup _ _ _ _ Ebind) as B;unfold make_bits in B;rewrite (normalize_bits_small _ _ _ Hindexwf) in B;exact B. }
  assert (Hbefore:vector_environment_bounded base_index before).
  { eapply vector_bind_bounded_environment with (cutoff:=group) (next:=base_index) (id:=group)
      (before:=parent) (after:=before);[lia|lia|exact Hscope|exact Ebind]. }
  assert (Hnone:Forall (fun id=>before id=None) (flat_map instruction_result_ids header)).
  { apply Forall_forall;intros id Hin;apply Hbefore.
    apply (proj1 (Forall_forall _ _) Hresults) in Hin;lia. }
  assert (Hgroupindex:0<=index /\ Z.of_nat width*index+Z.of_nat width<=scalar_half (launch_index_width (settings_limits settings)) Index) by nia.
  unfold header in Hunique,Hnone;rewrite (vector_group_header_result_ids _ _ _ _ _ ltac:(rewrite Hwidth;exact Hconstants_length)) in Hunique,Hnone.
  destruct (vector_group_header_total _ _ group base_index four constants canonical index before Hphysical Bgroup
    ltac:(rewrite Hwidth;eapply bind_fresh_preserves_existing;[exact Ebind|exact Bfour])
    ltac:(intros lane id Eid;eapply bind_fresh_preserves_existing;[exact Ebind|apply Bconstants;exact Eid])
    ltac:(rewrite Hwidth;exact Hconstants_length) ltac:(rewrite Hwidth;exact Hpositive) Hunique Hnone
    ltac:(rewrite Hwidth;exact Hsmall) (proj1 Hgroupindex) ltac:(rewrite Hwidth;exact (proj2 Hgroupindex))) as [merged [Eheader Hbindings]].
  rewrite Hwidth in Hbindings.
  assert (Hmerged:vector_environment_bounded (fresh+width*bound)%nat merged).
  { eapply vector_pure_prefix_bounded_environment with (prefix:=header)
      (cutoff:=(fresh+width*bound)%nat) (before:=before);
      [intros id Hid;apply Hbefore;lia| |exact Eheader].
    apply Forall_forall;intros id Hin;
      exact (proj2 ((proj1 (Forall_forall _ _) Hresults) id Hin)). }
  assert (Hrelation:vector_reference_parent_relation dependency_bound bound fresh width local_ids induction source_parent merged).
  { eapply vector_group_header_reference_parent with (dependency_bound:=dependency_bound)
      (bound:=bound) (fresh:=fresh) (width:=width) (local_ids:=local_ids) (induction:=induction)
      (group:=group) (element:=base_index) (four:=four) (constants:=constants)
      (parent:=source_parent) (before:=before);
      [split;assumption|split;lia|exact Hinduction|exact Hlocal| |exact Hsource_none| |exact Eheader].
    - intros id Hid Houtside;rewrite (bind_fresh_frame _ _ _ _ _ Ebind) by lia;apply Hagree;exact Hid.
    - intros id Hid;apply Hbefore;lia. }
  assert (Hmerged_parameters:parameter_environment parameters values merged).
  { eapply parameter_environment_preserved;[eapply pure_prefix_preserves_existing;exact Eheader|].
    eapply parameter_environment_preserved;[eapply bind_fresh_preserves_existing;exact Ebind|exact Hparameters]. }
  assert (Hindependent_group:vector_lane_schedule_nonconflicting
    (vector_source_pool settings capabilities context (vector_source_projections width body bound fresh local_ids merged) memory)).
  { eapply vector_checked_group_independence;
      [exact Hcontext|exact Efoot|exact Hindependent|exact Hinput|exact Hheaders|exact Hfree|exact Hmerged_parameters|exact Hbindings]. }
  unfold runtime_group_iteration_body in Ebody.
  assert (Hmerged_divisors:vector_divisor_bindings divisors merged).
  { eapply vector_divisor_bindings_preserved;[eapply pure_prefix_preserves_existing;exact Eheader|].
    eapply vector_divisor_bindings_preserved;[eapply bind_fresh_preserves_existing;exact Ebind|exact Bdivisors]. }
  destruct (vector_runtime_group_expanded_execution dependency_bound bound fresh width local_ids induction body divisors base_index transports result
    (fresh+width*bound)%nat settings capabilities context reference_context fuel source_parent merged (Z.of_nat width*index) memory final
    (ResumeLoop (iteration_resume_continuation parent following group whole index groups stride) rest)
    Hdependency Hbody Hlocals Etemplate Hfresh ltac:(lia) Horder Hfixed Hreference Hcontext Hglobal Hlocal Hrelation Hbindings
    Hmerged_divisors (vector_width_quad_index width index Hquad) Hmerged
    Hindependent_group ltac:(nia) ltac:(nia) Ebody) as [after [written [Hexecution [Hequiv Hwritten]]]].
  destruct (continuation_enter_loop_total (launch_index_width (settings_limits settings)) parent following rest group whole (index+stride) groups stride
    ltac:(apply Hscope;lia) ltac:(intros Hactive;unfold signed_index_range;nia)) as [active Eactive].
  exists active,written;split;[exact Eactive|];split.
  - rewrite Econtrol;change (thread_execution (launch_index_width (settings_limits settings)) (settings_memory settings)
      (PhysicalContext (settings_limits settings) context)
      (ThreadRunning YieldExit [] whole before
        (ResumeLoop (iteration_resume_continuation parent following group whole index groups stride) rest)) memory active written).
    eapply thread_execution_trans.
    + eapply pure_prefix_thread_execution;[exact Hphysical|apply vector_group_header_pure|exact Eheader].
    + eapply thread_execution_trans;[exact Hexecution|];apply thread_execution_once.
      unfold step_thread;rewrite Hphysical;cbn [bind_execution exit_eqb lookup_bindings runtime_arguments_check resume_continuation
        iteration_resume_continuation loop_parent loop_induction loop_arguments loop_types loop_region loop_next_index loop_upper loop_step].
      rewrite Eactive;reflexivity.
  - split;[exact Hequiv|];split;[exact Hwritten|].
    eapply memory_headers_equal_trans;[exact Hheaders|].
    eapply memory_headers_equal_trans;[|apply byte_memory_equiv_headers;exact Hequiv].
    eapply run_runtime_for_empty_headers;[eapply scalar_loop_body_headers;[exact Hreference|exact Hdependency]|exact Ebody].
Qed.
