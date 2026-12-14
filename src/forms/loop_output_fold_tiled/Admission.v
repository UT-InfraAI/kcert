(** * Universal collective admission for rectangular source preparation.
    Checked source structure and caller facts instantiate shared ownership,
    index, access-independence, and phase-order proofs. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory KernelArguments LaunchContext ThreadStep Interleaving Barrier Trace
  Progress FixedViews PhaseAdmission SourceInitialization Invocation CompactParticipants NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import mapping.SerialOutputFoldForm prefix.PurePrefix execution.IterationControl base.LaunchInitialization admission.MappedCollectiveAdmission mapping.RectangularLaunchGroups mapping.RectangularLaunchFacts.
From Kcert.Forms.loop_output_fold_tiled Require Import TiledOutputFoldLaunch TiledOutputFoldPrefix TiledOutputFoldLaunchPrefix.
From Kcert.Analyses Require Import mapping.NestedOwnership mapping.NestedIndexOwnership collective.NestedCollectiveOwnership collective.NestedCollectiveIndices collective.CollectiveControlInvariant collective.NestedCollectiveIndependence collective.FoldCollectiveOwnership execution.FoldControlOwnership execution.FoldIndexOwnership collective.FoldCollectiveIndependence collective.FoldStridedCollectiveIndependence admission.IndependentCollectiveAdmission execution.StructuredControlFrame contextual.ContextualAdmission contextual.ContextualSourceAdmission contextual.ContextualCollectiveAdmission contextual.ContextualValueCollectiveAdmission contextual.ContextualValueSourceAdmission base.ContractInitialization.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass.
From Kcert.Forms.loop_output_fold_tiled Require Import Preparation Structure Initialization Decoded.
Import ListNotations.
Open Scope Z_scope.

Theorem prepared_tiled_output_fold_invariants : forall target source selector schema checked parameters
    (prepared:tiled_output_fold_preparation target source selector schema checked parameters) values entries invocation,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (SerialSourceStage checked))) schema values entries ->
  caller_globalsb entries=true ->
  prepare_source_invocation target (tiled_output_fold_next_source _ _ _ _ _ _ prepared) selector
    (source_launch_input (prepared_tiled_output_fold_launch_plan _ _ _ _ _ _ prepared) (serial_input values entries))=Returned invocation ->
  exists arguments,attach_arguments (checked_parameters _ _ _ _ (SerialSourceStage checked)) values=Returned arguments /\
    (forall state,reachable_collective (prepared_initial invocation) state ->
      nested_fold_collective_owned descriptor_injective (checked_parameters _ _ _ _ (SerialSourceStage checked)) values
        (prepared_tiled_output_fold_ids _ _ _ _ _ _ prepared) (prepared_tiled_output_fold_prefix _ _ _ _ _ _ prepared) (argument_environment arguments)
        (prepared_tiled_output_fold_setup _ _ _ _ _ _ prepared) (prepared_tiled_output_fold_body _ _ _ _ _ _ prepared)
        (tiled_output_fold_row_owner (tiled_output_fold_prepared_tiles _ _ _ _ _ _ prepared)) (tiled_output_fold_prepared_grid _ _ _ _ _ _ prepared)
        (tiled_output_fold_column_owner (tiled_output_fold_prepared_block _ _ _ _ _ _ prepared) (tiled_output_fold_prepared_tiles _ _ _ _ _ _ prepared)) (tiled_output_fold_prepared_block _ _ _ _ _ _ prepared*tiled_output_fold_prepared_tiles _ _ _ _ _ _ prepared) state) /\
    (forall state,reachable_collective (prepared_initial invocation) state ->
      nested_fold_collective_indices descriptor_injective (prepared_tiled_output_fold_ids _ _ _ _ _ _ prepared)
        (prepared_tiled_output_fold_prefix _ _ _ _ _ _ prepared) (argument_environment arguments)
        (prepared_tiled_output_fold_setup _ _ _ _ _ _ prepared) (prepared_tiled_output_fold_body _ _ _ _ _ _ prepared) state).
Proof.
  intros target source selector schema checked parameters prepared values entries invocation Hi Hglobals Ep.
  destruct (prepared_tiled_output_fold_initialized _ _ _ _ _ _ prepared _ _ Hi Hglobals)
    as [reference [arguments [Ereference [Earguments Einitial]]]].
  rewrite Ep in Ereference;inversion Ereference;subst reference.
  rewrite <-(tiled_output_fold_parameters_equal _ _ _ _ _ _ prepared) in Earguments.
  destruct (prepared_tiled_output_fold_invariant_structure _ _ _ _ _ _ prepared) as [Hprefix [Hsetup [Hbody Hfree]]].
  destruct (launch_kernel_check_sound _ _ _ (tiled_output_fold_kernel_checked _ _ _ _ _ _ prepared))
    as [_ [Hids [_ [Hidentity [_ [_ [_ [_ [_ [Hfixed Hrest]]]]]]]]]].
  assert (Hviews:environment_views descriptor_injective (argument_environment arguments)).
  { eapply contract_argument_environment_injective;[exact Hi| |exact Earguments].
    rewrite (tiled_output_fold_parameters_equal _ _ _ _ _ _ prepared);exact Hidentity. }
  assert (Hsettings:collective_settings (prepared_initial invocation)=baseline_settings target (prepared_tiled_output_fold_shape _ _ _ _ _ _ prepared)).
  { rewrite Einitial;reflexivity. }
  destruct (tiled_output_fold_geometry_checked _ _ _ _ _ _ prepared) as [Hg [Hb [Ht [Hpg Hpc]]]].
  assert (Hrs:0<tiled_output_fold_prepared_grid _ _ _ _ _ _ prepared<scalar_half (source_contract_index target) Index) by nia.
  assert (Hcs:0<tiled_output_fold_prepared_block _ _ _ _ _ _ prepared*tiled_output_fold_prepared_tiles _ _ _ _ _ _ prepared<scalar_half (source_contract_index target) Index) by nia.
  pose proof (checked_contexts_bound _ _ (initialization_contexts_checked _ _ _ _ (tiled_output_fold_initialization _ _ _ _ _ _ prepared))) as Hcontexts.
  rewrite (prepared_tiled_output_fold_candidate_shape _ _ _ _ _ _ prepared) in Hfixed.
  exists arguments;split;[exact Earguments|];split.
  - apply nested_fold_collective_reachable.
    + exact Hprefix.
    + exact Hsetup.
    + exact Hbody.
    + eapply attached_parameter_environment;[|exact Earguments].
      rewrite <-(tiled_output_fold_parameters_equal _ _ _ _ _ _ prepared) in Hids;exact Hids.
    + rewrite Hsettings;exact Hrs.
    + rewrite Hsettings;exact Hcs.
    + rewrite Hsettings;intros context Hcontext;eapply tiled_output_fold_owner_ranges;[exact Hcontext|exact Hg|exact Hb|exact Ht].
    + rewrite Hsettings;intros context env Hcontext Eenv.
      destruct (check_bound_launch_context_sound _ _ _ Hcontext) as [Hshape Hvalid].
      unfold prepared_tiled_output_fold_ids,prepared_tiled_output_fold_prefix,tiled_output_fold_mapping_ids,tiled_output_fold_mapping_prefix,nested_mapping_environment.
      cbn [nested_row_lower nested_row_step nested_column_lower nested_column_step].
      eapply tiled_output_fold_full_launch_prefix_values;
        [reflexivity|exact Hcontext|exact Hg|exact Hb|exact Ht|exact Hpg|exact Hpc|exact Eenv].
    + rewrite Einitial,(prepared_tiled_output_fold_candidate_shape _ _ _ _ _ _ prepared).
      eapply nested_fold_collective_initial_owned;[exact Hcontexts|exact Hfixed|exact Hviews].
  - apply nested_fold_collective_indices_reachable;[exact Hprefix|exact Hsetup|exact Hbody|exact Hfree|].
    rewrite Einitial,(prepared_tiled_output_fold_candidate_shape _ _ _ _ _ _ prepared).
    unfold nested_fold_collective_indices;apply collective_control_invariant_initial;[exact Hcontexts|exact Hfixed|exact Hviews|].
    intros context Hin;unfold nested_fold_index_invariant,initial_thread_control.
    apply NestedFoldIndexBase;eapply (NestedIndexPrefix _ _ _ _ _ _ _ [] (prepared_tiled_output_fold_prefix _ _ _ _ _ _ prepared) (argument_environment arguments));reflexivity.
Qed.

Theorem prepared_tiled_output_fold_caller_frames : forall target source selector schema checked parameters
  (prepared:tiled_output_fold_preparation target source selector schema checked parameters) values entries invocation,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (SerialSourceStage checked))) schema values entries -> caller_globalsb entries=true ->
  prepare_source_invocation target (tiled_output_fold_next_source _ _ _ _ _ _ prepared) selector
    (source_launch_input (prepared_tiled_output_fold_launch_plan _ _ _ _ _ _ prepared) (serial_input values entries))=Returned invocation ->
  forall state,reachable_collective (prepared_initial invocation) state ->
    collective_control_invariant descriptor_injective
      (structured_caller_invariant (checked_parameters _ _ _ _ (SerialSourceStage checked)) values
        (decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ (tiled_output_fold_next_contract _ _ _ _ _ _ prepared))))) state.
Proof.
  intros target source selector schema checked parameters prepared values entries invocation Hi Hglobals Ep state Hr.
  destruct (prepared_tiled_output_fold_initialized _ _ _ _ _ _ prepared _ _ Hi Hglobals)
    as [reference [arguments [Ereference [Earguments Einitial]]]].
  rewrite Ep in Ereference;inversion Ereference;subst reference.
  rewrite <-(tiled_output_fold_parameters_equal _ _ _ _ _ _ prepared) in Earguments.
  destruct (launch_kernel_check_sound _ _ _ (tiled_output_fold_kernel_checked _ _ _ _ _ _ prepared))
    as [_ [Hids [_ [Hidentity [_ [_ [_ [_ [_ [Hfixed Hrest]]]]]]]]]].
  eapply structured_collective_caller_reachable;[|exact Hr].
  rewrite Einitial;eapply collective_control_invariant_initial.
  - exact (checked_contexts_bound _ _ (initialization_contexts_checked _ _ _ _ (tiled_output_fold_initialization _ _ _ _ _ _ prepared))).
  - exact Hfixed.
  - eapply contract_argument_environment_injective;[exact Hi| |exact Earguments].
    rewrite (tiled_output_fold_parameters_equal _ _ _ _ _ _ prepared);exact Hidentity.
  - intros context Hin;unfold structured_caller_invariant;apply structured_initial_control_frame.
    eapply attached_parameter_environment;[|exact Earguments].
    rewrite <-(tiled_output_fold_parameters_equal _ _ _ _ _ _ prepared) in Hids;exact Hids.
Qed.

Theorem prepared_tiled_output_fold_phase_certificate : forall target source selector schema checked parameters
    (prepared:tiled_output_fold_preparation target source selector schema checked parameters) values entries invocation,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (SerialSourceStage checked))) schema values entries -> caller_globalsb entries=true ->
  prepare_source_invocation target (tiled_output_fold_next_source _ _ _ _ _ _ prepared) selector
    (source_launch_input (prepared_tiled_output_fold_launch_plan _ _ _ _ _ _ prepared) (serial_input values entries))=Returned invocation ->
  phase_source_certificate (prepared_initial invocation).
Proof.
  intros target source selector schema checked parameters prepared values entries invocation Hi Hglobals Ep.
  destruct (prepared_tiled_output_fold_invariants _ _ _ _ _ _ prepared _ _ _ Hi Hglobals Ep)
    as [arguments [Earguments [Howned Hindices]]].
  assert (Hsettings:collective_settings (prepared_initial invocation)=baseline_settings target (prepared_tiled_output_fold_shape _ _ _ _ _ _ prepared)).
  { destruct (prepared_tiled_output_fold_initialized _ _ _ _ _ _ prepared _ _ Hi Hglobals)
      as [reference [attached [Ereference [Eattached Einitial]]]].
    rewrite Ep in Ereference;inversion Ereference;subst reference;rewrite Einitial;reflexivity. }
  destruct (tiled_output_fold_geometry_checked _ _ _ _ _ _ prepared) as [Hg [Hb [Ht [Hpg Hpc]]]].
  assert (Hrs:0<tiled_output_fold_prepared_grid _ _ _ _ _ _ prepared<scalar_half (source_contract_index target) Index) by nia.
  assert (Hcs:0<tiled_output_fold_prepared_block _ _ _ _ _ _ prepared*tiled_output_fold_prepared_tiles _ _ _ _ _ _ prepared<scalar_half (source_contract_index target) Index) by nia.
  destruct (prepared_source_initial_valid _ _ _ _ _ Ep) as [[Hvalid Hgrid] Hpositive].
  eapply independent_value_collective_phase with
    (scope:=launch_context_scope (prepared_tiled_output_fold_shape _ _ _ _ _ _ prepared)) (base:=listed_memory entries).
  - eapply prepared_tiled_output_fold_initial_admitted;eassumption.
  - exact Hvalid.
  - eapply fold_collective_strided_accesses_independent with (P:=descriptor_injective)
      (scope:=launch_context_scope (prepared_tiled_output_fold_shape _ _ _ _ _ _ prepared))
      (parameters:=checked_parameters _ _ _ _ (SerialSourceStage checked)) (schema:=schema) (values:=values) (entries:=entries)
      (facts:=contextual_value_initial_facts _ _ _ _ _ _ (tiled_output_fold_thread_execution _ _ _ _ _ _ prepared))
      (ids:=prepared_tiled_output_fold_ids _ _ _ _ _ _ prepared) (prefix:=prepared_tiled_output_fold_prefix _ _ _ _ _ _ prepared)
      (initial:=argument_environment arguments) (setup:=prepared_tiled_output_fold_setup _ _ _ _ _ _ prepared)
      (body:=prepared_tiled_output_fold_body _ _ _ _ _ _ prepared) (pitch_plan:=tiled_output_fold_prepared_access_plan _ _ _ _ _ _ prepared)
      (stride:=tiled_output_fold_prepared_stride _ _ _ _ _ _ prepared) (writes:=tiled_output_fold_prepared_writes _ _ _ _ _ _ prepared)
      (root:=decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ (tiled_output_fold_next_contract _ _ _ _ _ _ prepared))))
      (footprints:=tiled_output_fold_prepared_footprints _ _ _ _ _ _ prepared)
      (row_owner:=(tiled_output_fold_row_owner (tiled_output_fold_prepared_tiles _ _ _ _ _ _ prepared))) (row_stride:=tiled_output_fold_prepared_grid _ _ _ _ _ _ prepared)
      (column_owner:=(tiled_output_fold_column_owner (tiled_output_fold_prepared_block _ _ _ _ _ _ prepared) (tiled_output_fold_prepared_tiles _ _ _ _ _ _ prepared))) (column_stride:=tiled_output_fold_prepared_block _ _ _ _ _ _ prepared*tiled_output_fold_prepared_tiles _ _ _ _ _ _ prepared).
    + rewrite Hsettings;exact Hi.
    + rewrite Hsettings,(tiled_output_fold_parameters_equal _ _ _ _ _ _ prepared).
      exact (contextual_value_facts_generated _ _ _ _ _ _ (tiled_output_fold_thread_execution _ _ _ _ _ _ prepared)).
    + rewrite Hsettings;exact (tiled_output_fold_access_plan_checked _ _ _ _ _ _ prepared).
    + rewrite Hsettings;exact (tiled_output_fold_strided_capacity_checked _ _ _ _ _ _ prepared).
    + exact (tiled_output_fold_writes_checked _ _ _ _ _ _ prepared).
    + exact (tiled_output_fold_footprints_checked _ _ _ _ _ _ prepared).
    + exact (tiled_output_fold_access_pairs_checked _ _ _ _ _ _ prepared).
    + exact (proj1 (prepared_tiled_output_fold_invariant_structure _ _ _ _ _ _ prepared)).
    + destruct (checked_serial_output_fold_components _ _ (tiled_output_fold_original_form _ _ _ _ _ _ _ _ (tiled_output_fold_decoded_checked _ _ _ _ _ _ prepared)))
        as [_ [_ [_ [_ [_ [Hread Hrest]]]]]];exact Hread.
    + exact (proj1 Hrs).
    + exact (proj1 Hcs).
    + rewrite Hsettings;intros context Hcontext;eapply tiled_output_fold_owner_ranges;[exact Hcontext|exact Hg|exact Hb|exact Ht].
    + rewrite Hsettings;intros first second Hfirst Hsecond Er Ec.
      eapply tiled_output_fold_owner_injective;[exact Hfirst|exact Hsecond|exact Hb|exact Ht|exact Er|exact Ec].
    + eapply prepared_tiled_output_fold_initial_admitted;eassumption.
    + exact Howned.
    + exact Hindices.
    + eapply prepared_tiled_output_fold_caller_frames;eassumption.
Qed.

Definition prepared_tiled_output_fold_admitted target source selector schema checked parameters
    (prepared:tiled_output_fold_preparation target source selector schema checked parameters)
    : admitted_launch_source target (tiled_output_fold_next_source _ _ _ _ _ _ prepared) selector schema.
Proof.
  refine {|launch_source_contract:=tiled_output_fold_next_contract _ _ _ _ _ _ prepared;
    launch_source_plan:=prepared_tiled_output_fold_launch_plan _ _ _ _ _ _ prepared|}.
  - destruct (serial_source_contract_nonempty _ _ _ _ checked) as [input Hinput].
    destruct Hinput as [values [entries [Einput [Hi Hglobals]]]];subst input.
    exists (serial_input values entries);exists values,entries;split;[reflexivity|];split;[|exact Hglobals].
    change (input_contract_valid (source_contract_index target) (source_contract_memory target)
      (map snd (checked_parameters _ _ _ _ (SerialSourceStage checked))) schema values entries) in Hi.
    unfold decoded_input_contract;rewrite <-(tiled_output_fold_parameters_equal _ _ _ _ _ _ prepared);exact Hi.
  - intros input [values [entries [Einput [Hi Hglobals]]]];subst input.
    unfold decoded_input_contract in Hi;rewrite <-(tiled_output_fold_parameters_equal _ _ _ _ _ _ prepared) in Hi.
    destruct (prepared_tiled_output_fold_initialized _ _ _ _ _ _ prepared _ _ Hi Hglobals)
      as [invocation [arguments [Einvocation Hrest]]];exists invocation;exact Einvocation.
  - intros input invocation [values [entries [Einput [Hi Hglobals]]]] Ep;subst input.
    unfold decoded_input_contract in Hi;rewrite <-(tiled_output_fold_parameters_equal _ _ _ _ _ _ prepared) in Hi.
    eapply prepared_tiled_output_fold_phase_certificate;[exact Hi|exact Hglobals|exact Ep].
Defined.
