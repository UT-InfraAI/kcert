(** * Instantiate collective access independence from checked strided fold evidence.
    The same ownership, affine source indices and caller provenance cover
    each participant; the strided write check separates owners that store
    several elements. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory LaunchContext ThreadStep Interleaving Barrier FixedViews AccessEvents Trace
  Ordering MemoryTotality Progress OperationalCommutation OperationalFork BlockCommutation SingleThread AddressBinding.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import prefix.PurePrefix readonly.ReadonlySetup execution.IterationControl collective.IterationCollective admission.ArgumentAdmission mapping.NestedOwnership mapping.NestedIndexOwnership memory.IndexProvenance affine.AffineAccessFootprints mapping.RectangularAccessPlan execution.StructuredControlFrame execution.StructuredFootprints mapping.OutputFoldAccess mapping.OutputFoldStridedAccess execution.FoldAccessIndependence execution.FoldStridedAccessIndependence collective.CollectiveControlInvariant execution.FoldControlOwnership execution.FoldIndexOwnership collective.FoldCollectiveOwnership contextual.ContextualValueCollectiveAdmission admission.IndependentCollectiveAdmission collective.NestedCollectiveIndependence.
Import ListNotations.
Open Scope Z_scope.

Theorem fold_collective_strided_accesses_independent : forall P scope parameters schema values entries facts ids prefix initial setup body pitch_plan stride writes
    root footprints row_owner row_stride column_owner column_stride launch,
  input_contract_valid (launch_index_width (settings_limits (collective_settings launch))) (settings_memory (collective_settings launch))
    (map snd parameters) schema values entries ->
  derive_parameter_facts (launch_index_width (settings_limits (collective_settings launch))) (settings_memory (collective_settings launch))
    schema 0 parameters=Some facts ->
  check_rectangular_access_plan (launch_index_width (settings_limits (collective_settings launch))) parameters ids prefix setup (RegionEnd YieldExit [])=Some pitch_plan ->
  rectangular_index_capacity_check (launch_index_width (settings_limits (collective_settings launch))) facts (nested_row_upper ids) (strided_output_capacity_plan pitch_plan stride)=true ->
  check_output_fold_strided_writes parameters (nested_column_seed ids prefix setup) (rectangular_plan_pitch pitch_plan) body=Some (stride,writes) ->
  caller_region_footprints parameters root=Some footprints ->
  fold_access_pairs_check parameters schema setup (nested_column_seed ids prefix setup) body writes footprints=true ->
  forallb pure_prefix_instruction prefix=true -> forallb ReadonlySetup.readonly_setup_instructionb setup=true -> 0<row_stride -> 0<column_stride ->
  (forall context,check_bound_launch_context (settings_limits (collective_settings launch)) (settings_shape (collective_settings launch)) context=Returned tt ->
    0<=row_owner context<row_stride /\ 0<=column_owner context<column_stride) ->
  (forall first second,check_bound_launch_context (settings_limits (collective_settings launch)) (settings_shape (collective_settings launch)) first=Returned tt ->
    check_bound_launch_context (settings_limits (collective_settings launch)) (settings_shape (collective_settings launch)) second=Returned tt ->
    row_owner first=row_owner second -> column_owner first=column_owner second -> physical_access_context first=physical_access_context second) ->
  contextual_value_collective_admitted scope (listed_memory entries) launch ->
  (forall state,reachable_collective launch state ->
    nested_fold_collective_owned P parameters values ids prefix initial setup body row_owner row_stride column_owner column_stride state) ->
  (forall state,reachable_collective launch state -> nested_fold_collective_indices P ids prefix initial setup body state) ->
  (forall state,reachable_collective launch state ->
    collective_control_invariant P (structured_caller_invariant parameters values root) state) ->
  collective_accesses_independent launch.
Proof.
  intros P scope parameters schema values entries facts ids prefix initial setup body pitch_plan stride writes root footprints row_owner row_stride column_owner column_stride launch
    Hi Ederive Hplan Hcapacity Hwrites Hquery Haccesspairs Hprefix Hsetup Hrs Hcs Hrange Hinjective Hadmitted Howned Hindices Hcaller
    sa sb ia ib ta tb a b Hra Hrb Eta Etb Eaa Eab Howners.
  assert (Hta:nested_fold_participant_owned P (collective_settings sa) parameters values ids prefix initial setup body row_owner row_stride column_owner column_stride ta).
  { apply (proj1 (Forall_forall _ _) (Howned sa Hra));eapply nth_error_In;exact Eta. }
  assert (Htb:nested_fold_participant_owned P (collective_settings sb) parameters values ids prefix initial setup body row_owner row_stride column_owner column_stride tb).
  { apply (proj1 (Forall_forall _ _) (Howned sb Hrb));eapply nth_error_In;exact Etb. }
  assert (Htia:participant_control_invariant P (nested_fold_index_invariant ids prefix initial setup body) (collective_settings sa) ta).
  { apply (proj1 (Forall_forall _ _) (Hindices sa Hra));eapply nth_error_In;exact Eta. }
  assert (Htib:participant_control_invariant P (nested_fold_index_invariant ids prefix initial setup body) (collective_settings sb) tb).
  { apply (proj1 (Forall_forall _ _) (Hindices sb Hrb));eapply nth_error_In;exact Etb. }
  assert (Hcra:participant_control_invariant P (structured_caller_invariant parameters values root) (collective_settings sa) ta).
  { apply (proj1 (Forall_forall _ _) (Hcaller sa Hra));eapply nth_error_In;exact Eta. }
  assert (Hcrb:participant_control_invariant P (structured_caller_invariant parameters values root) (collective_settings sb) tb).
  { apply (proj1 (Forall_forall _ _) (Hcaller sb Hrb));eapply nth_error_In;exact Etb. }
  pose proof (reachable_collective_settings _ _ Hra) as Esa;pose proof (reachable_collective_settings _ _ Hrb) as Esb.
  rewrite Esa in Hta,Htia,Hcra,Eaa;rewrite Esb in Htb,Htib,Hcrb,Eab.
  destruct Hta as [ca [ka [Eta_single [Hca [Hviews_a Hcontrol_a]]]]].
  destruct Htb as [cb [kb [Etb_single [Hcb [Hviews_b Hcontrol_b]]]]].
  destruct Htia as [cia [kia [Eta_indices [Hcia [Hviews_ia Hcontrol_ia]]]]].
  destruct Htib as [cib [kib [Etb_indices [Hcib [Hviews_ib Hcontrol_ib]]]]].
  destruct Hcra as [cra [kra [Eta_caller [Hcra [Hviews_ca Hcaller_a]]]]].
  destruct Hcrb as [crb [krb [Etb_caller [Hcrb [Hviews_cb Hcaller_b]]]]].
  rewrite Eta_single in Eta_indices,Eta_caller;inversion Eta_indices;inversion Eta_caller;subst cia kia cra kra.
  rewrite Etb_single in Etb_indices,Etb_caller;inversion Etb_indices;inversion Etb_caller;subst cib kib crb krb.
  unfold nested_fold_index_invariant in Hcontrol_ia,Hcontrol_ib;unfold structured_caller_invariant in Hcaller_a,Hcaller_b.
  rewrite Eta_single in Eaa;rewrite Etb_single in Eab.
  cbn [collective_access single_thread collective_thread thread_context thread_state] in Eaa,Eab.
  pose proof (proj2 (thread_access_valid _ _ _ _ _ _ Eaa)) as Eoa.
  pose proof (proj2 (thread_access_valid _ _ _ _ _ _ Eab)) as Eob.
  cbn [execution_access_context] in Eoa,Eob.
  assert (Hcoordinates:row_owner ca<>row_owner cb \/ column_owner ca<>column_owner cb).
  { destruct (Z.eq_dec (row_owner ca) (row_owner cb));[|auto].
    destruct (Z.eq_dec (column_owner ca) (column_owner cb));[|auto].
    exfalso;apply Howners;rewrite Eoa,Eob;apply Hinjective;assumption. }
  destruct (Hrange ca Hca) as [Hrowa Hcola];destruct (Hrange cb Hcb) as [Hrowb Hcolb].
  eapply output_fold_epilogue_accesses_nonconflicting with (facts:=facts) (pitch_plan:=pitch_plan) (stride:=stride) (writes:=writes) (root:=root) (footprints:=footprints);
    [exact Hi|exact Ederive|exact Hplan|exact Hcapacity|exact Hwrites|exact Hquery|exact Haccesspairs|exact Hprefix|exact Hsetup|
      exact Hrowa|exact Hrowb|exact Hcola|exact Hcolb|exact Hrs|exact Hcs|exact Hcoordinates|exact Hcontrol_a|exact Hcontrol_ia|exact Hcaller_a|
      exact Hcontrol_b|exact Hcontrol_ib|exact Hcaller_b| | |exact Eaa|exact Eab].
  - apply initialized_extension_headers;exact (proj1 (contextual_value_collective_reachable _ _ _ _ Hadmitted Hra)).
  - apply initialized_extension_headers;exact (proj1 (contextual_value_collective_reachable _ _ _ _ Hadmitted Hrb)).
Qed.
