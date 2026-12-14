(** * Portable baseline contract assembly and versioned target selection
    Identity checks bind supplied evidence; they do not prove external
    inspection, compiler refinement, hardware conformance, or launch fidelity. *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier MemoryLayout Visibility Resources Floating Vector Capabilities.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage LaunchContext ThreadStep Interleaving Barrier Trace FiniteMemory KernelArguments
  LaunchCoverage StaticScratch StaticAttributions AttributedInvocation.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Record baseline_contract := {
  baseline_floating : option floating_capabilities;
  baseline_vector_transport : option checked_vector_transport_capabilities;
  baseline_launch : launch_limits;
  baseline_launch_valid : launch_limits_well_formed baseline_launch;
  baseline_layout : memory_layout_contract;
  baseline_index_matches : layout_index_width (contract_layout baseline_layout)=launch_index_width baseline_launch;
  baseline_barriers : barrier_capabilities;
  baseline_barriers_valid : barrier_capabilities_satisfy baseline_barriers;
  baseline_visibility : visibility_contract;
  baseline_resources : resource_limits;
  baseline_resource_limits_valid : resource_limits_valid baseline_resources;
  baseline_capabilities : target_capabilities;
}.
Record target_selection := {
  selection_fragment : string;
  selection_profile : string;
  selection_architecture : string;
  selection_device : string;
  selection_backend : string;
  selection_abi : string;
  selection_recipe : string;
}.
Definition target_selection_eqb a b :=
  String.eqb (selection_fragment a) (selection_fragment b) &&
  String.eqb (selection_profile a) (selection_profile b) &&
  String.eqb (selection_architecture a) (selection_architecture b) &&
  String.eqb (selection_device a) (selection_device b) &&
  String.eqb (selection_backend a) (selection_backend b) &&
  String.eqb (selection_abi a) (selection_abi b) &&
  String.eqb (selection_recipe a) (selection_recipe b).
Theorem target_selection_eqb_spec : forall a b, target_selection_eqb a b=true <-> a=b.
Proof.
  intros [af ap aa ad ab ai ar] [bf bp ba bd bb bi br]. unfold target_selection_eqb;cbn.
  rewrite !Bool.andb_true_iff,!String.eqb_eq. split;[intros [[[[[[E1 E2] E3] E4] E5] E6] E7];subst;reflexivity|].
  intros E. inversion E. repeat split;reflexivity.
Qed.
Record baseline_target := {
  selected_identity : target_selection;
  selected_contract : baseline_contract;
  selected_device_resources : resource_limits;
  selected_device_resources_valid : resource_limits_valid selected_device_resources;
  selected_device_restricts : resource_restriction selected_device_resources (baseline_resources selected_contract);
}.
(** The instruction capabilities of a selected target (#561). A capability
    holds when the contract declares it for the selected architecture. *)
Definition target_capabilities_of target := baseline_capabilities (selected_contract target).
Definition target_capableb (capability:target_capabilities->bool) target :=
  capability_selectedb capability (target_capabilities_of target) (selection_architecture (selected_identity target)).
Definition target_mma_policy_profileb target :=
  mma_policy_profileb (target_capabilities_of target) (selection_profile (selected_identity target)).
Theorem target_capableb_spec : forall capability target,
  target_capableb capability target=true <->
  capability (target_capabilities_of target)=true /\
  selection_architecture (selected_identity target)=capability_architecture (target_capabilities_of target).
Proof. intros;apply capability_selectedb_spec. Qed.
(** The static workgroup bytes a kernel of the selected device may declare
    without opt-in: the printers' shared-memory limit. *)
Definition target_static_workgroup_bytes target : nat :=
  Z.to_nat (resource_static_workgroup_limit (selected_device_resources target)).
Definition target_optin_workgroup_bytes target : Z :=
  let caps:=target_capabilities_of target in
  if String.eqb (selection_architecture (selected_identity target)) (capability_architecture caps)
  then capability_native_optin_workgroup_bytes caps else 0%Z.
Theorem target_static_workgroup_bytes_limit : forall target,
  Z.of_nat (target_static_workgroup_bytes target)=resource_static_workgroup_limit (selected_device_resources target).
Proof.
  intros;unfold target_static_workgroup_bytes;apply Z2Nat.id.
  destruct (selected_device_resources_valid target) as [Static _];exact Static.
Qed.
Definition check_target_vector_transport target shape :=
  match baseline_vector_transport (selected_contract target) with
  | Some checked=>vector_transport_supportedb (checked_vector_capabilities checked) shape
  | None=>false end.
Theorem checked_target_vector_transport : forall target shape,
  check_target_vector_transport target shape=true ->
  exists checked,baseline_vector_transport (selected_contract target)=Some checked /\
    vector_transport_capabilities_valid (checked_vector_capabilities checked) /\
    In shape (vector_supported_shapes (checked_vector_capabilities checked)) /\
    vector_transport_fragment shape.
Proof.
  intros target shape H;unfold check_target_vector_transport in H.
  destruct (baseline_vector_transport (selected_contract target)) as [checked|] eqn:E;[|discriminate].
  exists checked;split;[reflexivity|apply vector_transport_supportedb_sound;exact H].
Qed.
Definition baseline_fragment contract := match baseline_floating contract with
  | None=>"gpu-core-int/v1" | Some _=>"gpu-core-scalar-fp/v1" end.
Definition numerical_attribution_supported capabilities declaration := match attribution_format declaration with
  | None=>true | Some format=>numerical_runtime_type_supported capabilities (FloatingType format) end.
Definition check_target_program target body (parameters:list (nat*runtime_type)) declarations :=
  String.eqb (selection_fragment (selected_identity target)) (baseline_fragment (selected_contract target)) &&
  forallb (fun parameter=>numerical_runtime_type_supported (baseline_floating (selected_contract target)) (snd parameter)) parameters &&
  forallb (numerical_attribution_supported (baseline_floating (selected_contract target))) declarations &&
  numerical_region_supported (baseline_floating (selected_contract target)) body.
Definition target_program_valid target body (parameters:list (nat*runtime_type)) declarations : Prop :=
  selection_fragment (selected_identity target)=baseline_fragment (selected_contract target) /\
  Forall (fun parameter=>numerical_runtime_type_supported (baseline_floating (selected_contract target)) (snd parameter)=true) parameters /\
  Forall (fun declaration=>numerical_attribution_supported (baseline_floating (selected_contract target)) declaration=true) declarations /\
  numerical_region_supported (baseline_floating (selected_contract target)) body=true.
Theorem check_target_program_spec : forall target body parameters declarations,
  check_target_program target body parameters declarations=true <-> target_program_valid target body parameters declarations.
Proof.
  intros;unfold check_target_program,target_program_valid.
  rewrite !Bool.andb_true_iff,String.eqb_eq,!forallb_forall,!Forall_forall;tauto.
Qed.
Record resource_receipt := {
  receipt_selection : target_selection;
  receipt_function : string;
  receipt_binary_digest : string;
  receipt_usage : binary_resources;
}.
Definition selection_labels identity := [selection_fragment identity;selection_profile identity;selection_architecture identity;
  selection_device identity;selection_backend identity;selection_abi identity;selection_recipe identity].
Definition binding_labels target function digest := selection_labels (selected_identity target)++[function;digest].
Definition label_presentb label := negb (String.eqb label "").
Lemma label_presentb_spec : forall label, label_presentb label=true <-> label<>"".
Proof. intros [|character rest];cbn;split;intros;discriminate || congruence. Qed.
Definition receipt_matches target function digest receipt : Prop :=
  Forall (fun label => label<>"") (binding_labels target function digest) /\
  receipt_selection receipt=selected_identity target /\ receipt_function receipt=function /\ receipt_binary_digest receipt=digest.
Definition check_receipt_binding target function digest receipt :=
  forallb label_presentb (binding_labels target function digest) &&
  target_selection_eqb (receipt_selection receipt) (selected_identity target) &&
  String.eqb (receipt_function receipt) function && String.eqb (receipt_binary_digest receipt) digest.
Theorem check_receipt_binding_spec : forall target function digest receipt,
  check_receipt_binding target function digest receipt=true <-> receipt_matches target function digest receipt.
Proof.
  intros. unfold check_receipt_binding,receipt_matches. rewrite !Bool.andb_true_iff,target_selection_eqb_spec,!String.eqb_eq,
    forallb_forall,Forall_forall. setoid_rewrite label_presentb_spec. tauto.
Qed.
Definition baseline_settings target shape : interleaving_settings :=
  {|settings_limits:=baseline_launch (selected_contract target);settings_shape:=shape;
    settings_memory:=layout_memory_config (contract_layout (baseline_layout (selected_contract target)))|}.
Definition check_target_request target shape declarations dynamic function digest receipt :=
  check_receipt_binding target function digest receipt &&
  launch_validb (baseline_launch (selected_contract target)) shape &&
  check_baseline_resources (selected_device_resources target) shape declarations (receipt_usage receipt) dynamic.
Definition target_request_valid target shape declarations dynamic function digest receipt : Prop :=
  receipt_matches target function digest receipt /\ launch_valid (baseline_launch (selected_contract target)) shape /\
  baseline_resources_valid (selected_device_resources target) shape declarations (receipt_usage receipt) dynamic.
Theorem check_target_request_spec : forall target shape declarations dynamic function digest receipt,
  check_target_request target shape declarations dynamic function digest receipt=true <->
  target_request_valid target shape declarations dynamic function digest receipt.
Proof.
  intros. unfold check_target_request,target_request_valid. rewrite !Bool.andb_true_iff,check_receipt_binding_spec,
    launch_validb_spec,check_baseline_resources_spec. tauto.
Qed.
Theorem checked_target_architecture_resources : forall target shape declarations dynamic function digest receipt,
  check_target_request target shape declarations dynamic function digest receipt=true ->
  baseline_resources_valid (baseline_resources (selected_contract target)) shape declarations (receipt_usage receipt) dynamic.
Proof.
  intros. apply check_target_request_spec in H. destruct H as [_ [_ [Hv [Hd [Hb Hz]]]]].
  split;[apply baseline_resource_limits_valid|]. split;[eapply restricted_declared_storage;[apply selected_device_restricts|exact Hd]|].
  split;[eapply restricted_binary_resources;[apply selected_device_restricts|exact Hb]|exact Hz].
Qed.
Definition execute_target_invocation target shape body contexts parameters values caller declarations instances dynamic function digest receipt schedule :=
  if check_target_program target body parameters declarations && check_target_request target shape declarations dynamic function digest receipt then
    execute_attributed_invocation (baseline_settings target shape) (baseline_barriers (selected_contract target))
      body contexts parameters values caller declarations instances schedule
  else Unsupported "target identity, launch, or resources".
Theorem target_invocation_origin : forall target shape body contexts parameters values caller declarations instances dynamic function digest receipt schedule next events,
  execute_target_invocation target shape body contexts parameters values caller declarations instances dynamic function digest receipt schedule=Returned (next,events) ->
  target_program_valid target body parameters declarations /\
  target_request_valid target shape declarations dynamic function digest receipt /\
  execute_attributed_invocation (baseline_settings target shape) (baseline_barriers (selected_contract target))
    body contexts parameters values caller declarations instances schedule=Returned (next,events).
Proof.
  intros. unfold execute_target_invocation in H. destruct (check_target_program _ _ _ _ && check_target_request _ _ _ _ _ _ _) eqn:E;[|discriminate].
  apply Bool.andb_true_iff in E as [Ep Er].
  split;[apply check_target_program_spec;exact Ep|]. split;[apply check_target_request_spec;exact Er|exact H].
Qed.
Theorem target_invocation_complete : forall target shape body contexts parameters values caller declarations instances dynamic function digest receipt schedule next events,
  execute_target_invocation target shape body contexts parameters values caller declarations instances dynamic function digest receipt schedule=Returned (next,events) ->
  launch_pool_complete next /\
  Forall (fun thread => thread_state (collective_thread thread)=ThreadFinished /\ collective_wait thread=None) (collective_threads next).
Proof. intros. destruct (target_invocation_origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as [_ [_ He]]. eapply checked_attributed_invocation_complete;exact He. Qed.
Theorem target_invocation_visibility : forall target shape body contexts parameters values caller declarations instances dynamic function digest receipt schedule next events,
  execute_target_invocation target shape body contexts parameters values caller declarations instances dynamic function digest receipt schedule=Returned (next,events) ->
  exists sources, admitted_visibility (baseline_visibility (selected_contract target)) (listed_memory (invocation_entries caller instances)) events sources.
Proof. intros. destruct (target_invocation_origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as [_ [_ He]]. eapply checked_attributed_invocation_visibility_witness;exact He. Qed.
Theorem baseline_settings_index_consistent : forall target shape,
  launch_index_width (settings_limits (baseline_settings target shape))=
  layout_index_width (contract_layout (baseline_layout (selected_contract target))).
Proof. intros. symmetry. apply baseline_index_matches. Qed.
