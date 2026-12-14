(** * Universal collective admission for rectangular source preparation.
    Checked source structure and caller facts instantiate shared ownership,
    index, access-independence, and phase-order proofs. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory Memref FiniteMemory KernelArguments LaunchContext ThreadStep Interleaving Barrier Trace
  Progress FixedViews PhaseAdmission SourceInitialization Invocation CompactParticipants NormalizedInvocation.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import prefix.PurePrefix execution.IterationControl base.LaunchInitialization admission.MappedCollectiveAdmission mapping.RectangularLaunchGroups mapping.RectangularLaunchFacts mapping.RectangularPrefixBindings mapping.NestedOwnership mapping.NestedIndexOwnership collective.NestedCollectiveOwnership collective.NestedCollectiveIndices collective.CollectiveControlInvariant collective.NestedCollectiveIndependence contextual.ContextualAdmission contextual.ContextualSourceAdmission contextual.ContextualCollectiveAdmission base.ContractInitialization.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass.
From Kcert.Forms.loop_rectangular Require Import Preparation Structure Initialization.
Import ListNotations.
Open Scope Z_scope.

Theorem prepared_rectangular_invariants : forall target source selector schema checked parameters
    (prepared:rectangular_preparation target source selector schema checked parameters) values entries invocation,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (SerialSourceStage checked))) schema values entries ->
  caller_globalsb entries=true ->
  prepare_source_invocation target (rectangular_next_source _ _ _ _ _ _ prepared) selector
    (source_launch_input (prepared_rectangular_launch_plan _ _ _ _ _ _ prepared) (serial_input values entries))=Returned invocation ->
  exists arguments,attach_arguments (checked_parameters _ _ _ _ (SerialSourceStage checked)) values=Returned arguments /\
    (forall state,reachable_collective (prepared_initial invocation) state ->
      nested_collective_owned descriptor_injective (checked_parameters _ _ _ _ (SerialSourceStage checked)) values
        (prepared_rectangular_ids _ _ _ _ _ _ prepared) (prepared_rectangular_prefix _ _ _ _ _ _ prepared) (argument_environment arguments)
        (prepared_rectangular_setup _ _ _ _ _ _ prepared) (prepared_rectangular_body _ _ _ _ _ _ prepared)
        rectangular_row_owner (rectangular_prepared_grid _ _ _ _ _ _ prepared)
        rectangular_column_owner (rectangular_prepared_block _ _ _ _ _ _ prepared) state) /\
    (forall state,reachable_collective (prepared_initial invocation) state ->
      nested_collective_indices descriptor_injective (prepared_rectangular_ids _ _ _ _ _ _ prepared)
        (prepared_rectangular_prefix _ _ _ _ _ _ prepared) (argument_environment arguments)
        (prepared_rectangular_setup _ _ _ _ _ _ prepared) (prepared_rectangular_body _ _ _ _ _ _ prepared) state).
Proof.
  intros target source selector schema checked parameters prepared values entries invocation Hi Hglobals Ep.
  destruct (prepared_rectangular_initialized _ _ _ _ _ _ prepared _ _ Hi Hglobals)
    as [reference [arguments [Ereference [Earguments Einitial]]]].
  rewrite Ep in Ereference;inversion Ereference;subst reference.
  rewrite <-(rectangular_parameters_equal _ _ _ _ _ _ prepared) in Earguments.
  destruct (prepared_rectangular_invariant_structure _ _ _ _ _ _ prepared) as [Hprefix [Hsetup [Hbody Hfree]]].
  destruct (launch_kernel_check_sound _ _ _ (rectangular_kernel_checked _ _ _ _ _ _ prepared))
    as [_ [Hids [_ [Hidentity [_ [_ [_ [_ [_ [Hfixed Hrest]]]]]]]]]].
  assert (Hviews:environment_views descriptor_injective (argument_environment arguments)).
  { eapply contract_argument_environment_injective;[exact Hi| |exact Earguments].
    rewrite (rectangular_parameters_equal _ _ _ _ _ _ prepared);exact Hidentity. }
  assert (Hsettings:collective_settings (prepared_initial invocation)=baseline_settings target (prepared_rectangular_shape _ _ _ _ _ _ prepared)).
  { rewrite Einitial;reflexivity. }
  destruct (rectangular_launch_strides _ _ _ (rectangular_launch_checked _ _ _ _ _ _ prepared)) as [Hrs Hcs].
  pose proof (checked_contexts_bound _ _ (initialization_contexts_checked _ _ _ _ (rectangular_initialization _ _ _ _ _ _ prepared))) as Hcontexts.
  rewrite (prepared_rectangular_candidate_shape _ _ _ _ _ _ prepared) in Hfixed.
  exists arguments;split;[exact Earguments|];split.
  - apply nested_collective_reachable.
    + exact Hprefix.
    + exact Hsetup.
    + exact Hbody.
    + eapply attached_parameter_environment;[|exact Earguments].
      rewrite <-(rectangular_parameters_equal _ _ _ _ _ _ prepared) in Hids;exact Hids.
    + rewrite Hsettings;exact Hrs.
    + rewrite Hsettings;exact Hcs.
    + rewrite Hsettings;intros context Hcontext;eapply rectangular_launch_owner_ranges;exact Hcontext.
    + rewrite Hsettings;intros context env Hcontext Eenv.
      destruct (check_bound_launch_context_sound _ _ _ Hcontext) as [Hshape Hvalid].
      unfold prepared_rectangular_ids,prepared_rectangular_prefix,rectangular_mapping_ids,rectangular_mapping_prefix,nested_mapping_environment.
      cbn [nested_row_lower nested_row_step nested_column_lower nested_column_step].
      eapply rectangular_full_prefix_values;[eapply bound_context_execution;exact Hcontext|exact Hshape|exact Eenv].
    + rewrite Einitial,(prepared_rectangular_candidate_shape _ _ _ _ _ _ prepared).
      eapply nested_collective_initial_owned;[exact Hcontexts|exact Hfixed|exact Hviews].
  - apply nested_collective_indices_reachable;[exact Hprefix|exact Hsetup|exact Hbody|exact Hfree|].
    rewrite Einitial,(prepared_rectangular_candidate_shape _ _ _ _ _ _ prepared).
    unfold nested_collective_indices;apply collective_control_invariant_initial;[exact Hcontexts|exact Hfixed|exact Hviews|].
    intros context Hin;unfold nested_index_invariant,initial_thread_control.
    eapply (NestedIndexPrefix _ _ _ _ _ _ _ [] (prepared_rectangular_prefix _ _ _ _ _ _ prepared) (argument_environment arguments));reflexivity.
Qed.

Theorem prepared_rectangular_phase_certificate : forall target source selector schema checked parameters
    (prepared:rectangular_preparation target source selector schema checked parameters) values entries invocation,
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (checked_parameters _ _ _ _ (SerialSourceStage checked))) schema values entries ->
  caller_globalsb entries=true ->
  prepare_source_invocation target (rectangular_next_source _ _ _ _ _ _ prepared) selector
    (source_launch_input (prepared_rectangular_launch_plan _ _ _ _ _ _ prepared) (serial_input values entries))=Returned invocation ->
  phase_source_certificate (prepared_initial invocation).
Proof.
  intros target source selector schema checked parameters prepared values entries invocation Hi Hglobals Ep.
  destruct (prepared_rectangular_invariants _ _ _ _ _ _ prepared _ _ _ Hi Hglobals Ep)
    as [arguments [Earguments [Howned Hindices]]].
  assert (Hsettings:collective_settings (prepared_initial invocation)=baseline_settings target (prepared_rectangular_shape _ _ _ _ _ _ prepared)).
  { destruct (prepared_rectangular_initialized _ _ _ _ _ _ prepared _ _ Hi Hglobals)
      as [reference [attached [Ereference [Eattached Einitial]]]].
    rewrite Ep in Ereference;inversion Ereference;subst reference;rewrite Einitial;reflexivity. }
  destruct (rectangular_launch_strides _ _ _ (rectangular_launch_checked _ _ _ _ _ _ prepared)) as [Hrs Hcs].
  destruct (prepared_source_initial_valid _ _ _ _ _ Ep) as [[Hvalid Hgrid] Hpositive].
  eapply nested_collective_phase_certificate with (P:=descriptor_injective)
    (scope:=launch_context_scope (prepared_rectangular_shape _ _ _ _ _ _ prepared))
    (parameters:=checked_parameters _ _ _ _ (SerialSourceStage checked)) (schema:=schema) (values:=values) (entries:=entries)
    (facts:=contextual_tree_initial_facts _ _ _ _ _ _ (rectangular_thread_execution _ _ _ _ _ _ prepared))
    (ids:=prepared_rectangular_ids _ _ _ _ _ _ prepared) (prefix:=prepared_rectangular_prefix _ _ _ _ _ _ prepared)
    (initial:=argument_environment arguments) (setup:=prepared_rectangular_setup _ _ _ _ _ _ prepared)
    (body:=prepared_rectangular_body _ _ _ _ _ _ prepared) (plan:=rectangular_prepared_access_plan _ _ _ _ _ _ prepared)
    (row_owner:=rectangular_row_owner) (row_stride:=rectangular_prepared_grid _ _ _ _ _ _ prepared)
    (column_owner:=rectangular_column_owner) (column_stride:=rectangular_prepared_block _ _ _ _ _ _ prepared).
  - rewrite Hsettings;exact Hi.
  - rewrite Hsettings,(rectangular_parameters_equal _ _ _ _ _ _ prepared).
    exact (contextual_tree_facts_generated _ _ _ _ _ _ (rectangular_thread_execution _ _ _ _ _ _ prepared)).
  - rewrite Hsettings;exact (rectangular_access_plan_checked _ _ _ _ _ _ prepared).
  - rewrite Hsettings;exact (rectangular_capacity_checked _ _ _ _ _ _ prepared).
  - exact (rectangular_independence_checked _ _ _ _ _ _ prepared).
  - exact (proj1 (prepared_rectangular_invariant_structure _ _ _ _ _ _ prepared)).
  - exact (proj1 Hrs).
  - exact (proj1 Hcs).
  - rewrite Hsettings;intros context Hcontext;eapply rectangular_launch_owner_ranges;exact Hcontext.
  - rewrite Hsettings;intros first second Hfirst Hsecond Er Ec.
    exact (rectangular_launch_owner_injective (baseline_launch (selected_contract target))
      (rectangular_prepared_grid _ _ _ _ _ _ prepared) (rectangular_prepared_block _ _ _ _ _ _ prepared)
      first second Hfirst Hsecond Er Ec).
  - exact Hvalid.
  - eapply prepared_rectangular_initial_admitted;[exact Hi|exact Hglobals|exact Ep].
  - exact Howned.
  - exact Hindices.
Qed.

Definition prepared_rectangular_admitted target source selector schema checked parameters
    (prepared:rectangular_preparation target source selector schema checked parameters)
    : admitted_launch_source target (rectangular_next_source _ _ _ _ _ _ prepared) selector schema.
Proof.
  refine {|launch_source_contract:=rectangular_next_contract _ _ _ _ _ _ prepared;
    launch_source_plan:=prepared_rectangular_launch_plan _ _ _ _ _ _ prepared|}.
  - destruct (serial_source_contract_nonempty _ _ _ _ checked) as [input Hinput].
    destruct Hinput as [values [entries [Einput [Hi Hglobals]]]];subst input.
    exists (serial_input values entries);exists values,entries;split;[reflexivity|];split;[|exact Hglobals].
    change (input_contract_valid (source_contract_index target) (source_contract_memory target)
      (map snd (checked_parameters _ _ _ _ (SerialSourceStage checked))) schema values entries) in Hi.
    unfold decoded_input_contract;rewrite <-(rectangular_parameters_equal _ _ _ _ _ _ prepared);exact Hi.
  - intros input [values [entries [Einput [Hi Hglobals]]]];subst input.
    unfold decoded_input_contract in Hi;rewrite <-(rectangular_parameters_equal _ _ _ _ _ _ prepared) in Hi.
    destruct (prepared_rectangular_initialized _ _ _ _ _ _ prepared _ _ Hi Hglobals)
      as [invocation [arguments [Einvocation Hrest]]];exists invocation;exact Einvocation.
  - intros input invocation [values [entries [Einput [Hi Hglobals]]]] Ep;subst input.
    unfold decoded_input_contract in Hi;rewrite <-(rectangular_parameters_equal _ _ _ _ _ _ prepared) in Hi.
    eapply prepared_rectangular_phase_certificate;[exact Hi|exact Hglobals|exact Ep].
Defined.
