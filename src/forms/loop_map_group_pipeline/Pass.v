(** * The [loop.map_group_pipeline] pass (#1639 part B, step 4).
    The proposal names the source's row loop ([sites = [i]], the path of the row loop: its top-level position i) and gives
    [integers = [threads; staged input position; pad width]]. The pass accepts only a
    checked serial stage in the group-pipeline form ([group_pipeline_check], Form.v)
    that also passes every side check of the kernel proof ([gp_pass_checkb]: contract
    separation and readability, store injectivity, phase-A pair creation, identity
    freedom, unit strides, the staging-copy extent and the launch arithmetic). The
    row bound [Rm] comes from the input contract, not from the proposal. The pass
    builds the normalized candidate ([gp_candidate_module], Candidate.v), certifies its
    owned preparation and checks that the candidate decodes to the proved structured
    form, the source's parameters and the expected workgroup attributions. Every
    accepted proposal is an exact execution step.

    The proof of the kernel (step 3b) is a separate development. This file is written
    against its interface (STATUS.md, "Interface for the pass agent"). The contract row
    bound [gp_row_limit] and the side check [gp_pass_checkb] come from PassCheck.v; the
    launch shape, the attribution list and the owned stage with its refinement theorem
    are Section variables until Stage.v lands. [Extension.v]
    instantiates them with the proved definitions. There is no axiom and no admitted
    proof here: an instantiation can only supply a proved theorem. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Strings.String NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StaticTypes FloatingValue StructuredIR
  NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref StaticAttributions LaunchContext.
From Kcert.Spec.problem Require Import PassInterface InputContract.
From Kcert.Analyses Require Import execution.StructuredEquality.
From Kcert.Framework Require Import SourceApi SourceFamily SourceLaunch OwnedSourcePreparation OwnedSourceStage
  OwnedStageRepresentation NumericalExecutionPass NumericalExecutionHandle TrackedExecutionCatalog.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate PassCheck.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition group_pipeline_entry_name:string:="loop.map_group_pipeline".

(** ** Parameters. *)
Record gp_proposal := { gpq_site:nat; gpq_threads:Z; gpq_zpos:nat; gpq_padw:Z }.

Definition group_pipeline_parameters (parameters:pass_parameters) : option gp_proposal :=
  match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
  | [site],[threads;zpos;padw],[] =>
      if (0<=?zpos) && (0<=?padw) then
        Some {|gpq_site:=site;gpq_threads:=threads;gpq_zpos:=Z.to_nat zpos;gpq_padw:=padw|}
      else None
  | _,_,_ => None end.

(** The site of the source's row loop, in the session's path convention ([at=] resolves to a path of op
    positions, as for the other loop passes): the row loop is the first top-level loop of the stage, so its path
    is [[i]] with [i] its position in the function body. *)
Definition gp_row_site (source:normalized_module) : option nat :=
  match module_items source with
  | [GpuModuleItem gpu] => match gpu_module_functions gpu with
    | [function] => match function_body function with
      | NormalizedRegion _ body => match gn_until_for body with
        | Some (prefix, _, _, _) => Some (List.length prefix)
        | None => None end
      end
    | _ => None end
  | _ => None end.

(** ** Decidable comparisons of the candidate's declarations. *)
Definition gp_parameter_eqb (first second:nat*runtime_type) :=
  Nat.eqb (fst first) (fst second) && runtime_type_eqb (snd first) (snd second).
Lemma gp_parameter_eqb_spec : forall first second,gp_parameter_eqb first second=true <-> first=second.
Proof.
  intros [a x] [b y];unfold gp_parameter_eqb;cbn;rewrite Bool.andb_true_iff,Nat.eqb_eq,runtime_type_eqb_spec.
  split;[intros [-> ->];reflexivity|intros Same;injection Same;auto].
Qed.
Definition gp_parameters_equalb := list_equalb gp_parameter_eqb.
Lemma gp_parameters_equalb_spec : forall first second,gp_parameters_equalb first second=true <-> first=second.
Proof. apply list_equalb_spec,gp_parameter_eqb_spec. Qed.

Definition gp_attribution_eqb (first second:static_attribution) :=
  Nat.eqb (attribution_identity first) (attribution_identity second) &&
  match attribution_kind_id first,attribution_kind_id second with
  | WorkgroupAttribution,WorkgroupAttribution=>true | PrivateAttribution,PrivateAttribution=>true | _,_=>false end &&
  storage_eqb (attribution_element first) (attribution_element second) &&
  match attribution_format first,attribution_format second with
  | Some lhs_format,Some rhs_format=>floating_format_eqb lhs_format rhs_format | None,None=>true | _,_=>false end &&
  Z.eqb (attribution_offset first) (attribution_offset second) &&
  list_equalb Z.eqb (attribution_extents first) (attribution_extents second) &&
  list_equalb Z.eqb (attribution_strides first) (attribution_strides second).
Lemma gp_attribution_eqb_spec : forall first second,gp_attribution_eqb first second=true <-> first=second.
Proof.
  intros [i k e f o x t] [i' k' e' f' o' x' t'];unfold gp_attribution_eqb;cbn [attribution_identity attribution_kind_id
    attribution_element attribution_format attribution_offset attribution_extents attribution_strides].
  rewrite !Bool.andb_true_iff,Nat.eqb_eq,storage_eqb_spec,Z.eqb_eq,!(list_equalb_spec _ Z.eqb Z.eqb_eq).
  split.
  - intros [[[[[[I K] E] F] O] X] T];subst i' e' o' x' t'.
    destruct k,k';try discriminate;(destruct f as [[| | | |]|],f' as [[| | | |]|];try discriminate);reflexivity.
  - intros Same;injection Same as <- <- <- <- <- <- <-.
    split;[split;[split;[split;[split;[split;[reflexivity|destruct k;reflexivity]|reflexivity]|destruct f as [[| | | |]|];reflexivity]|
      reflexivity]|reflexivity]|reflexivity].
Qed.
Definition gp_attributions_equalb := list_equalb gp_attribution_eqb.
Lemma gp_attributions_equalb_spec : forall first second,gp_attributions_equalb first second=true <-> first=second.
Proof. apply list_equalb_spec,gp_attribution_eqb_spec. Qed.

(** ** The pass, parametric in the kernel proof's interface. *)
Section Pass.
(** [gp_launch] and [gp_declarations] are Candidate.v's. *)

Local Notation kernel_of serial := (source_stage_kernel _ _ _ _ (SerialSourceStage serial)).
Local Notation params_of serial := (decoded_function_parameters (kernel_of serial)).
Local Notation body_of serial := (decoded_body (decoded_function_region (kernel_of serial))).
Local Notation owned_of prepared := (owned_preparation_kernel _ _ _ _ prepared).

(** The owned stage and its refinement over the full candidate interface; Extension.v instantiates them with
    StageFinal.v's [group_pipeline_owned_final] / [group_pipeline_refines_final]. *)
Variable gp_owned : forall target source selector schema (serial:checked_serial_source target source selector schema)
  (zpos:nat) (Rm padw threads grid:Z) (plan:group_pipeline_plan) (candidate:normalized_module)
  (prepared:owned_source_preparation target candidate selector (gp_launch grid threads)),
  group_pipeline_check Index64 (params_of serial) (body_of serial) zpos Rm padw=Some plan ->
  gp_pass_checkb schema (params_of serial) plan Rm threads grid=true ->
  decoded_body (decoded_function_region (owned_of prepared))=gp_expected plan threads Index64 ->
  decoded_function_parameters (owned_of prepared)=params_of serial ->
  decoded_function_attributions (owned_of prepared)=gp_declarations plan ->
  source_contract_index target=Index64 ->
  config_alignment (source_contract_memory target) Store32=4 ->
  admitted_owned_source_stage target source selector schema (SerialSourceStage serial) candidate selector (gp_launch grid threads).

Hypothesis gp_refines : forall target source selector schema (serial:checked_serial_source target source selector schema)
  (zpos:nat) (Rm padw threads grid:Z) (plan:group_pipeline_plan) (candidate:normalized_module)
  (prepared:owned_source_preparation target candidate selector (gp_launch grid threads))
  (source_check:group_pipeline_check Index64 (params_of serial) (body_of serial) zpos Rm padw=Some plan)
  (pass_check:gp_pass_checkb schema (params_of serial) plan Rm threads grid=true)
  (candidate_body:decoded_body (decoded_function_region (owned_of prepared))=gp_expected plan threads Index64)
  (candidate_parameters:decoded_function_parameters (owned_of prepared)=params_of serial)
  (candidate_attributions:decoded_function_attributions (owned_of prepared)=gp_declarations plan)
  (index:source_contract_index target=Index64)
  (alignment:config_alignment (source_contract_memory target) Store32=4),
  execution_stage_refines target source candidate selector schema
    (ExistingExecutionStage (SerialSourceStage serial))
    (OwnedExecutionStage source selector (SerialSourceStage serial) (gp_launch grid threads)
      (gp_owned target source selector schema serial zpos Rm padw threads grid plan candidate prepared
        source_check pass_check candidate_body candidate_parameters candidate_attributions index alignment)).

Definition prepare_group_pipeline_exact_step target (session:source_session target) source
  (checked:checked_execution_stage target source (session_selector _ session) (session_schema _ session))
  (parameters:pass_parameters) : option (@exact_execution_step target session source checked).
Proof.
  destruct (group_pipeline_parameters parameters) as [proposal|];[|exact None].
  destruct checked as [previous|original original_selector previous shape owned];[|exact None].
  destruct previous as [serial|launched];[|exact None].
  destruct (gp_row_site source) as [site|];[|exact None].
  destruct (Nat.eqb site (gpq_site proposal));[|exact None].
  destruct (gp_row_limit (session_schema _ session)) as [Rm|];[|exact None].
  destruct (group_pipeline_check Index64 (params_of serial) (body_of serial) (gpq_zpos proposal) Rm (gpq_padw proposal))
    as [plan|] eqn:Source_check;[|exact None].
  set (threads:=gpq_threads proposal).
  set (grid:=Rm*gpp_D plan).
  destruct (gp_pass_checkb (session_schema _ session) (params_of serial) plan Rm threads grid) eqn:Pass_check;[|exact None].
  destruct (index_width_eqb (source_contract_index target) Index64) eqn:Index;[|exact None].
  apply index_width_eqb_spec in Index.
  destruct (Z.eqb (config_alignment (source_contract_memory target) Store32) 4) eqn:Alignment;[|exact None].
  apply Z.eqb_eq in Alignment.
  destruct (gp_candidate_module plan threads grid source) as [candidate|];[|exact None].
  destruct (certify_owned_source_preparation target candidate (session_selector _ session) (gp_launch grid threads))
    as [prepared|];[|exact None].
  destruct (structured_region_equalb (decoded_body (decoded_function_region (owned_of prepared))) (gp_expected plan threads Index64))
    eqn:Candidate_body;[|exact None].
  apply structured_region_equalb_spec in Candidate_body.
  destruct (gp_parameters_equalb (decoded_function_parameters (owned_of prepared)) (params_of serial))
    eqn:Candidate_parameters;[|exact None].
  apply gp_parameters_equalb_spec in Candidate_parameters.
  destruct (gp_attributions_equalb (decoded_function_attributions (owned_of prepared)) (gp_declarations plan))
    eqn:Candidate_attributions;[|exact None].
  apply gp_attributions_equalb_spec in Candidate_attributions.
  refine (Some {|exact_execution_source:=candidate;
    exact_execution_checked:=OwnedExecutionStage source (session_selector _ session) (SerialSourceStage serial)
      (gp_launch grid threads)
      (gp_owned target source (session_selector _ session) (session_schema _ session) serial (gpq_zpos proposal) Rm
        (gpq_padw proposal) threads grid plan candidate prepared Source_check Pass_check Candidate_body
        Candidate_parameters Candidate_attributions Index Alignment);
    exact_execution_parameters:=_;
    exact_execution_refinement:=gp_refines target source (session_selector _ session) (session_schema _ session) serial
      (gpq_zpos proposal) Rm (gpq_padw proposal) threads grid plan candidate prepared Source_check Pass_check
      Candidate_body Candidate_parameters Candidate_attributions Index Alignment|}).
  cbn [execution_stage_parameters];symmetry;apply owned_stage_parameter_preservation.
Defined.

(** Malformed proposals are refused before any check runs. *)
Theorem group_pipeline_refuses_malformed : forall target session source checked parameters,
  group_pipeline_parameters parameters=None -> prepare_group_pipeline_exact_step target session source checked parameters=None.
Proof.
  intros target session source checked parameters Malformed;unfold prepare_group_pipeline_exact_step.
  rewrite Malformed;reflexivity.
Qed.

(** Soundness: every step the pass returns refines the stage it replaces. *)
Theorem group_pipeline_step_refines : forall target session source checked parameters step,
  prepare_group_pipeline_exact_step target session source checked parameters=Some step ->
  execution_stage_refines _ _ _ _ _ checked (exact_execution_checked _ _ step).
Proof. intros target session source checked parameters step _;exact (exact_execution_refinement _ _ step). Qed.
End Pass.
