(** * Exact transport of a source-derived structured output certificate.
    The certificate retains actual checked mapping preparation, and binds it to
    a newly derived serial scope. Replay reconstructs these proof objects from
    immutable source/parameters and compares finite identities. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR StaticTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding MemoryEquivalence FiniteMemory KernelArguments LaunchContext ThreadStep AccessEvents Invocation NormalizedInvocation Memref.
From Kcert.Spec.problem Require Import InputContract FloatingObservation BaselineSource.
From Kcert.Analyses Require Import execution.StructuredEquality execution.StructuredFoldObservation execution.StructuredObservationSlots base.ArithmeticObservation mapping.SerialOutputFoldForm mapping.SerialRectangularForm mapping.RectangularAccessPlan collective.FoldCollectiveOwnership execution.FoldIndexOwnership mapping.NestedIndexOwnership mapping.NestedOwnership mapping.RectangularLaunchGroups memory.IndexProvenance mapping.RectangularOwnership execution.IterationFootprints affine.AffineAccessFootprints mapping.OutputFoldAccess.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourcePass SourceLaunch.
From Kcert.Core Require Import SourceFloatingObservation.
From Kcert.Forms.loop_output_fold Require Import Preparation Structure Decoded Admission SourceRefinement.
Import ListNotations.
Open Scope Z_scope.

Fixpoint observation_normalized_region_eq_dec (first second:normalized_region) {struct first}:{first=second}+{first<>second}
with observation_normalized_body_eq_dec (first second:normalized_body) {struct first}:{first=second}+{first<>second}
with observation_normalized_instruction_eq_dec (first second:normalized_instruction) {struct first}:{first=second}+{first<>second}.
Proof.
  - decide equality;try apply observation_normalized_body_eq_dec;repeat decide equality.
  - decide equality;try apply observation_normalized_body_eq_dec;try apply observation_normalized_instruction_eq_dec;repeat decide equality.
  - decide equality;try apply observation_normalized_region_eq_dec;repeat decide equality.
Defined.
Definition observation_normalized_module_eq_dec (first second:normalized_module):{first=second}+{first<>second}.
Proof. repeat (decide equality;try apply observation_normalized_region_eq_dec). Defined.
Definition observation_rectangular_eq_dec (first second:serial_rectangular_description):{first=second}+{first<>second}.
Proof. repeat (decide equality;try apply structured_region_eq_dec;try apply structured_instruction_eq_dec). Defined.

Definition structured_prepared_description target source selector schema checked parameters
    (prepared:output_fold_preparation target source selector schema checked parameters) :=
  serial_output_fold_data _ _ (output_fold_original_form _ _ _ _ (output_fold_decoded_checked _ _ _ _ _ _ prepared)).
Definition structured_prepared_scope target source selector schema checked parameters
    (prepared:output_fold_preparation target source selector schema checked parameters) (fuel:nat) format :=
  structured_arithmetic_scope (source_contract_index target) (output_fold_decoded_base _ _ _ _ _ _ prepared) fuel format
    (checked_parameters _ _ _ _ (SerialSourceStage checked)) (checked_body _ _ _ _ (SerialSourceStage checked)).
Record structured_mapped_observation target source selector schema checked parameters (fuel:nat) format := {
  structured_mapping_preparation:output_fold_preparation target source selector schema checked parameters;
  structured_mapping_scope:structured_prepared_scope _ _ _ _ _ _ structured_mapping_preparation fuel format;
  structured_mapping_form_equal:
    serial_output_fold_data _ _ (structured_scope_form _ _ _ _ _ _ structured_mapping_scope)=
      structured_prepared_description _ _ _ _ _ _ structured_mapping_preparation;
  structured_mapping_write_order:
    map (fun footprint=>iteration_argument (affine_access_slot footprint))
      (output_fold_prepared_writes _ _ _ _ _ _ structured_mapping_preparation)=
    arithmetic_output_arguments (structured_scope_plan _ _ _ _ _ _ structured_mapping_scope);
  structured_mapping_write_widths:
    forall footprint,In footprint (output_fold_prepared_writes _ _ _ _ _ _ structured_mapping_preparation) ->
      iteration_width (affine_access_slot footprint)=structured_format_storage format;
  structured_mapping_pitch_equal:
    arithmetic_elements_per_count (structured_scope_plan _ _ _ _ _ _ structured_mapping_scope)=
      rectangular_plan_pitch (output_fold_prepared_access_plan _ _ _ _ _ _ structured_mapping_preparation);
}.
Definition certify_structured_mapped_observation target source selector schema checked parameters fuel format :
    option (structured_mapped_observation target source selector schema checked parameters fuel format).
Proof.
  destruct (prepare_output_fold_source target source selector schema checked parameters) as [prepared|];[|exact None].
  destruct (certify_structured_arithmetic_scope (source_contract_index target)
    (output_fold_decoded_base _ _ _ _ _ _ prepared) fuel format
    (checked_parameters _ _ _ _ (SerialSourceStage checked)) (checked_body _ _ _ _ (SerialSourceStage checked))) as [scope|];[|exact None].
  destruct (observation_rectangular_eq_dec
    (serial_output_fold_data _ _ (structured_scope_form _ _ _ _ _ _ scope))
    (structured_prepared_description _ _ _ _ _ _ prepared)) as [E|];[|exact None].
  destruct (Z.eqb (arithmetic_elements_per_count (structured_scope_plan _ _ _ _ _ _ scope))
    (rectangular_plan_pitch (output_fold_prepared_access_plan _ _ _ _ _ _ prepared))) eqn:P;[|exact None].
  destruct (list_equalb Nat.eqb
    (map (fun footprint=>iteration_argument (affine_access_slot footprint)) (output_fold_prepared_writes _ _ _ _ _ _ prepared))
    (arithmetic_output_arguments (structured_scope_plan _ _ _ _ _ _ scope))) eqn:O;[|exact None].
  destruct (forallb (fun footprint=>storage_eqb (iteration_width (affine_access_slot footprint)) (structured_format_storage format))
    (output_fold_prepared_writes _ _ _ _ _ _ prepared)) eqn:W;[|exact None].
  apply (list_equalb_spec _ _ Nat.eqb_eq) in O.
  assert (Widths:forall footprint,In footprint (output_fold_prepared_writes _ _ _ _ _ _ prepared) ->
    iteration_width (affine_access_slot footprint)=structured_format_storage format).
  { intros footprint Hin;apply forallb_forall with (x:=footprint) in W;[|exact Hin].
    destruct format,(iteration_width (affine_access_slot footprint));cbn [storage_eqb structured_format_storage] in W|-*;
      try reflexivity;discriminate. }
  exact (Some {|structured_mapping_preparation:=prepared;structured_mapping_scope:=scope;
    structured_mapping_form_equal:=E;structured_mapping_write_order:=O;structured_mapping_write_widths:=Widths;structured_mapping_pitch_equal:=proj1 (Z.eqb_eq _ _) P|}).
Defined.
Record structured_mapping_identity := {
  structured_identity_target:target_selection;
  structured_identity_selector:kernel_selector;
  structured_identity_contract:input_contract_schema;
  structured_identity_source:normalized_module;
  structured_identity_candidate:normalized_module;
  structured_identity_parameters:list (nat*runtime_type);
  structured_identity_serial_body:structured_region;
  structured_identity_candidate_body:structured_region;
  structured_identity_site:nat;
  structured_identity_grid:Z;
  structured_identity_block:Z;
  structured_identity_format:floating_format;
  structured_identity_count:nat;
  structured_identity_pitch:Z;
  structured_identity_outputs:list nat;
  structured_identity_views:list nat;
}.
Definition structured_mapping_identity_of target source selector schema checked parameters fuel format
    (certificate:structured_mapped_observation target source selector schema checked parameters fuel format) :=
  let prepared:=structured_mapping_preparation _ _ _ _ _ _ _ _ certificate in
  let scope:=structured_mapping_scope _ _ _ _ _ _ _ _ certificate in
  let plan:=structured_scope_plan _ _ _ _ _ _ scope in
  {|structured_identity_target:=selected_identity target;structured_identity_selector:=selector;structured_identity_contract:=schema;
    structured_identity_source:=source;
    structured_identity_candidate:=output_fold_next_source _ _ _ _ _ _ prepared;
    structured_identity_parameters:=checked_parameters _ _ _ _ (SerialSourceStage checked);
    structured_identity_serial_body:=checked_body _ _ _ _ (SerialSourceStage checked);
    structured_identity_candidate_body:=decoded_body (decoded_function_region
      (contract_decoded_kernel _ _ _ _ (output_fold_next_contract _ _ _ _ _ _ prepared)));
    structured_identity_site:=output_fold_prepared_site _ _ _ _ _ _ prepared;
    structured_identity_grid:=output_fold_prepared_grid _ _ _ _ _ _ prepared;
    structured_identity_block:=output_fold_prepared_block _ _ _ _ _ _ prepared;
    structured_identity_format:=arithmetic_format plan;structured_identity_count:=arithmetic_count_argument plan;
    structured_identity_pitch:=arithmetic_elements_per_count plan;structured_identity_outputs:=arithmetic_output_arguments plan;
    structured_identity_views:=structured_scope_views _ _ _ _ _ _ scope|}.
Definition structured_mapping_identity_eq_dec (first second:structured_mapping_identity):{first=second}+{first<>second}.
Proof.
  decide equality;try apply observation_normalized_module_eq_dec;try apply structured_region_eq_dec;repeat decide equality.
Defined.
Definition structured_mapping_identity_equalb first second := if structured_mapping_identity_eq_dec first second then true else false.
Theorem structured_mapping_identity_equalb_spec : forall first second,
  structured_mapping_identity_equalb first second=true <-> first=second.
Proof. intros;unfold structured_mapping_identity_equalb;destruct (structured_mapping_identity_eq_dec first second);intuition discriminate. Qed.
Definition replay_structured_mapped_observation target source selector schema checked parameters fuel format claimed :=
  match certify_structured_mapped_observation target source selector schema checked parameters fuel format with
  | Some actual=>if structured_mapping_identity_equalb claimed (structured_mapping_identity_of _ _ _ _ _ _ _ _ actual)
      then Some actual else None
  | None=>None end.
Theorem replay_structured_mapping_bound : forall target source selector schema checked parameters fuel format claimed actual,
  replay_structured_mapped_observation target source selector schema checked parameters fuel format claimed=Some actual ->
  claimed=structured_mapping_identity_of _ _ _ _ _ _ _ _ actual.
Proof.
  intros target source selector schema checked parameters fuel format claimed actual H;unfold replay_structured_mapped_observation in H.
  destruct (certify_structured_mapped_observation _ _ _ _ _ _ _ _) as [rebuilt|];[|discriminate].
  destruct (structured_mapping_identity_equalb _ _) eqn:E;[|discriminate];inversion H;subst.
  apply structured_mapping_identity_equalb_spec;exact E.
Qed.
Definition structured_mapped_stage target source selector schema checked parameters fuel format
    (certificate:structured_mapped_observation target source selector schema checked parameters fuel format) :=
  LaunchedSourceStage (prepared_output_fold_admitted _ _ _ _ _ _
    (structured_mapping_preparation _ _ _ _ _ _ _ _ certificate)).
Definition structured_mapped_slots target source selector schema checked parameters fuel format
    (certificate:structured_mapped_observation target source selector schema checked parameters fuel format) values :=
  structured_observation_slots (source_contract_index target)
    (structured_scope_plan _ _ _ _ _ _ (structured_mapping_scope _ _ _ _ _ _ _ _ certificate)) values.

Theorem structured_mapped_exact_refinement : forall target source selector schema checked parameters fuel format
    (certificate:structured_mapped_observation target source selector schema checked parameters fuel format),
  source_stage_refines target source
    (output_fold_next_source _ _ _ _ _ _ (structured_mapping_preparation _ _ _ _ _ _ _ _ certificate)) selector schema
    (SerialSourceStage checked) (structured_mapped_stage _ _ _ _ _ _ _ _ certificate).
Proof. intros;apply prepared_output_fold_refines. Qed.
Theorem structured_mapping_retains_checked_scope : forall target source selector schema checked parameters fuel format
    (certificate:structured_mapped_observation target source selector schema checked parameters fuel format),
  let prepared:=structured_mapping_preparation _ _ _ _ _ _ _ _ certificate in
  let scope:=structured_mapping_scope _ _ _ _ _ _ _ _ certificate in
  prepared_output_fold_body _ _ _ _ _ _ prepared=
    rectangular_body (rectangular_row (serial_output_fold_data _ _ (structured_scope_form _ _ _ _ _ _ scope))) /\
  structured_outer_store_views (prepared_output_fold_body _ _ _ _ _ _ prepared)=structured_scope_views _ _ _ _ _ _ scope /\
  NoDup (structured_outer_store_views (prepared_output_fold_body _ _ _ _ _ _ prepared)).
Proof.
  intros;unfold prepared_output_fold_body,prepared_output_fold_description.
  pose proof (structured_mapping_form_equal _ _ _ _ _ _ _ _ certificate) as E.
  change (serial_output_fold_data _ _ (structured_scope_form _ _ _ _ _ _ scope)=structured_prepared_description _ _ _ _ _ _ prepared) in E.
  unfold structured_prepared_description in E;rewrite <-E;split;[reflexivity|apply structured_scope_complete_unique_views].
Qed.
Theorem structured_mapping_actual_write_plan : forall target source selector schema checked parameters fuel format
    (certificate:structured_mapped_observation target source selector schema checked parameters fuel format),
  let prepared:=structured_mapping_preparation _ _ _ _ _ _ _ _ certificate in
  check_output_fold_writes (checked_parameters _ _ _ _ (SerialSourceStage checked))
    (nested_column_seed (prepared_output_fold_ids _ _ _ _ _ _ prepared) (prepared_output_fold_prefix _ _ _ _ _ _ prepared)
      (prepared_output_fold_setup _ _ _ _ _ _ prepared))
    (arithmetic_elements_per_count (structured_scope_plan _ _ _ _ _ _
      (structured_mapping_scope _ _ _ _ _ _ _ _ certificate)))
    (prepared_output_fold_body _ _ _ _ _ _ prepared)=Some (output_fold_prepared_writes _ _ _ _ _ _ prepared).
Proof.
  intros;rewrite (structured_mapping_pitch_equal _ _ _ _ _ _ _ _ certificate).
  exact (output_fold_writes_checked _ _ _ _ _ _ prepared).
Qed.
Definition structured_mapping_reachable_ownership target source selector schema checked parameters fuel format
    (certificate:structured_mapped_observation target source selector schema checked parameters fuel format) :=
  prepared_output_fold_invariants _ _ _ _ _ _ (structured_mapping_preparation _ _ _ _ _ _ _ _ certificate).

Definition structured_mapped_floating_result target source selector schema checked parameters fuel format
    (certificate:structured_mapped_observation target source selector schema checked parameters fuel format) order input actual : Prop :=
  exists slots,structured_mapped_slots _ _ _ _ _ _ _ _ certificate (input_values input)=Some slots /\
    source_stage_floating_result target
      (output_fold_next_source _ _ _ _ _ _ (structured_mapping_preparation _ _ _ _ _ _ _ _ certificate)) selector schema
      (structured_mapped_stage _ _ _ _ _ _ _ _ certificate) order (fun _=>slots) input actual.
Theorem structured_mapped_floating_acceptance : forall target source selector schema checked parameters fuel format
    (certificate:structured_mapped_observation target source selector schema checked parameters fuel format) order input actual,
  source_stage_callers target source selector schema (SerialSourceStage checked) input ->
  structured_mapped_floating_result _ _ _ _ _ _ _ _ certificate order input actual ->
  exists slots,structured_mapped_slots _ _ _ _ _ _ _ _ certificate (input_values input)=Some slots /\
    source_stage_floating_result target source selector schema (SerialSourceStage checked) order (fun _=>slots) input actual.
Proof.
  intros target source selector schema checked parameters fuel format certificate order input actual Hi [slots [S H]].
  exists slots;split;[exact S|].
  eapply source_stage_floating_acceptance;[apply structured_mapped_exact_refinement|exact Hi|exact H].
Qed.
Theorem structured_mapped_non_nan_exact : forall target source selector schema checked parameters fuel format
    (certificate:structured_mapped_observation target source selector schema checked parameters fuel format) order input actual reference slots slot x y,
  source_stage_outcome target
    (output_fold_next_source _ _ _ _ _ _ (structured_mapping_preparation _ _ _ _ _ _ _ _ certificate)) selector schema
    (structured_mapped_stage _ _ _ _ _ _ _ _ certificate) input reference ->
  structured_mapped_slots _ _ _ _ _ _ _ _ certificate (input_values input)=Some slots ->
  floating_memory_observation order slots reference actual -> In slot slots ->
  floating_slot_value order reference slot=Some x -> floating_slot_value order actual slot=Some y ->
  ~Kcert.Spec.ir.FloatingResult.floating_is_nan (output_format slot) x -> x=y.
Proof. intros;eapply source_stage_floating_non_nan_exact with (slots:=fun _=>slots);eassumption. Qed.
Theorem structured_mapped_frame_exact : forall order slots reference actual id address a b,
  floating_memory_observation order slots reference actual -> reference id=Some a -> actual id=Some b ->
  ~floating_output_byte slots id address -> allocation_header a=allocation_header b /\ allocation_cells a address=allocation_cells b address.
Proof. intros;eapply floating_observation_nonoutput_exact;eassumption. Qed.

(** Proof-free receipt and runtime data remain bound to one actual candidate.
    The public consumer must pass the current handle's normalized module. *)
Definition structured_mapping_candidate_check target source selector schema checked parameters fuel format
    (certificate:structured_mapped_observation target source selector schema checked parameters fuel format) candidate :=
  if observation_normalized_module_eq_dec candidate
    (output_fold_next_source _ _ _ _ _ _ (structured_mapping_preparation _ _ _ _ _ _ _ _ certificate)) then true else false.
Theorem structured_mapping_candidate_check_spec : forall target source selector schema checked parameters fuel format
    (certificate:structured_mapped_observation target source selector schema checked parameters fuel format) candidate,
  structured_mapping_candidate_check _ _ _ _ _ _ _ _ certificate candidate=true <->
  candidate=output_fold_next_source _ _ _ _ _ _ (structured_mapping_preparation _ _ _ _ _ _ _ _ certificate).
Proof. intros;unfold structured_mapping_candidate_check;destruct (observation_normalized_module_eq_dec _ _);intuition discriminate. Qed.
Definition derive_structured_mapped_identity target source selector schema checked parameters fuel format candidate :=
  match certify_structured_mapped_observation target source selector schema checked parameters fuel format with
  | Some certificate=>if structured_mapping_candidate_check _ _ _ _ _ _ _ _ certificate candidate
      then Some (structured_mapping_identity_of _ _ _ _ _ _ _ _ certificate) else None
  | None=>None end.
Definition derive_structured_mapped_slots target source selector schema checked parameters fuel format candidate values :=
  match certify_structured_mapped_observation target source selector schema checked parameters fuel format with
  | Some certificate=>if structured_mapping_candidate_check _ _ _ _ _ _ _ _ certificate candidate
      then structured_mapped_slots _ _ _ _ _ _ _ _ certificate values else None
  | None=>None end.
Theorem derive_structured_mapped_identity_bound : forall target source selector schema checked parameters fuel format candidate identity,
  derive_structured_mapped_identity target source selector schema checked parameters fuel format candidate=Some identity ->
  structured_identity_source identity=source /\ structured_identity_candidate identity=candidate /\
  structured_identity_parameters identity=checked_parameters _ _ _ _ (SerialSourceStage checked) /\
  structured_identity_serial_body identity=checked_body _ _ _ _ (SerialSourceStage checked).
Proof.
  intros target source selector schema checked parameters fuel format candidate identity H.
  unfold derive_structured_mapped_identity in H.
  destruct (certify_structured_mapped_observation _ _ _ _ _ _ _ _) as [certificate|];[|discriminate].
  destruct (structured_mapping_candidate_check _ _ _ _ _ _ _ _ certificate candidate) eqn:E;[|discriminate].
  apply structured_mapping_candidate_check_spec in E;inversion H;subst identity.
  cbn [structured_mapping_identity_of];repeat split;try reflexivity;symmetry;exact E.
Qed.

(** An actual checked mapped write at an owned in-range linear index has a
    corresponding comparison slot. The index premise is the range supplied
    by the retained mapping ownership/capacity proof, not a public parameter. *)
Theorem structured_mapping_write_has_slot : forall target source selector schema checked parameters fuel format
    (certificate:structured_mapped_observation target source selector schema checked parameters fuel format)
    values slots count index footprint event,
  structured_mapped_slots _ _ _ _ _ _ _ _ certificate values=Some slots ->
  structured_count_binding (source_contract_index target)
    (arithmetic_count_argument (structured_scope_plan _ _ _ _ _ _
      (structured_mapping_scope _ _ _ _ _ _ _ _ certificate))) values=Some count ->
  In footprint (output_fold_prepared_writes _ _ _ _ _ _
    (structured_mapping_preparation _ _ _ _ _ _ _ _ certificate)) ->
  iteration_event_matches values index (affine_access_slot footprint) event ->
  0<=index<count*arithmetic_elements_per_count (structured_scope_plan _ _ _ _ _ _
    (structured_mapping_scope _ _ _ _ _ _ _ _ certificate)) ->
  exists slot,In slot slots /\ output_format slot=format /\
    output_allocation slot=event_allocation event /\ output_offset slot=event_offset event /\
    event_width event=structured_format_storage format.
Proof.
  intros target source selector schema checked parameters fuel format certificate values slots count index footprint event S C Hin Hevent Hi.
  set (prepared:=structured_mapping_preparation _ _ _ _ _ _ _ _ certificate) in *.
  set (scope:=structured_mapping_scope _ _ _ _ _ _ _ _ certificate) in *.
  set (plan:=structured_scope_plan _ _ _ _ _ _ scope) in *.
  change (structured_observation_slots (source_contract_index target) plan values=Some slots) in S.
  change (structured_count_binding (source_contract_index target) (arithmetic_count_argument plan) values=Some count) in C.
  change (0<=index<count*arithmetic_elements_per_count plan) in Hi.
  assert (P:In (iteration_argument (affine_access_slot footprint)) (arithmetic_output_arguments plan)).
  { pose proof (structured_mapping_write_order _ _ _ _ _ _ _ _ certificate) as Order.
    change (map (fun item=>iteration_argument (affine_access_slot item)) (output_fold_prepared_writes _ _ _ _ _ _ prepared)=arithmetic_output_arguments plan) in Order.
    rewrite <-Order;apply in_map_iff;exists footprint;split;[reflexivity|exact Hin]. }
  destruct (structured_observation_slots_count _ _ _ _ S) as [actual [layouts [A [L Slots]]]].
  rewrite C in A;inversion A;subst actual.
  destruct (structured_output_layouts_position _ _ _ _ _ _ L P) as [layout [Hlayout [Position Binding]]].
  destruct (structured_output_binding_sound _ _ _ _ _ Binding) as [_ [Actual Rest]].
  assert (Indexed:iteration_indexed (affine_access_slot footprint)=true).
  { pose proof (structured_mapping_actual_write_plan _ _ _ _ _ _ _ _ certificate) as Checked.
    destruct (checked_output_fold_writes _ _ _ _ _ Checked) as [_ [Writes _]].
    eapply output_fold_writes_indexed;[exact Writes|exact Hin]. }
  destruct Hevent as [view [V [Alloc [Mode [Width Offset]]]]].
  rewrite Indexed in Offset.
  unfold argument_view in V;rewrite Actual in V;inversion V;subst view.
  pose proof (structured_mapping_write_widths _ _ _ _ _ _ _ _ certificate footprint Hin) as W.
  pose proof (structured_scope_format _ _ _ _ _ _ scope) as F.
  change (arithmetic_format plan=format) in F.
  exists {|output_format:=arithmetic_format plan;output_allocation:=view_allocation (structured_layout_view layout);
    output_offset:=Z.of_nat (storage_bytes (structured_format_storage (arithmetic_format plan)))*index|}.
  split.
  - eapply structured_observation_slots_complete;[exact S|exact C|exact P|exact Binding|exact Hi].
  - cbn;split;[exact F|split;[symmetry;exact Alloc|split]].
    + rewrite F,<-W;symmetry;exact Offset.
    + rewrite Width;exact W.
Qed.
Theorem structured_mapping_write_bytes_in_scope : forall target source selector schema checked parameters fuel format
    (certificate:structured_mapped_observation target source selector schema checked parameters fuel format)
    values slots count index footprint event address,
  structured_mapped_slots _ _ _ _ _ _ _ _ certificate values=Some slots ->
  structured_count_binding (source_contract_index target)
    (arithmetic_count_argument (structured_scope_plan _ _ _ _ _ _
      (structured_mapping_scope _ _ _ _ _ _ _ _ certificate))) values=Some count ->
  In footprint (output_fold_prepared_writes _ _ _ _ _ _
    (structured_mapping_preparation _ _ _ _ _ _ _ _ certificate)) ->
  iteration_event_matches values index (affine_access_slot footprint) event ->
  0<=index<count*arithmetic_elements_per_count (structured_scope_plan _ _ _ _ _ _
    (structured_mapping_scope _ _ _ _ _ _ _ _ certificate)) ->
  event_offset event<=address<event_offset event+Z.of_nat (storage_bytes (event_width event)) ->
  floating_output_byte slots (event_allocation event) address.
Proof.
  intros target source selector schema checked parameters fuel format certificate values slots count index footprint event address S C Hin E Hi Range.
  destruct (structured_mapping_write_has_slot _ _ _ _ _ _ _ _ certificate _ _ _ _ _ _ S C Hin E Hi)
    as [slot [Hslot [F [A [O W]]]]].
  exists slot;split;[exact Hslot|split;[exact A|]].
  rewrite O,F,W in *;destruct format;cbn [floating_bytes structured_format_storage storage_bytes] in *;exact Range.
Qed.
