(** * [floating.reassociate_fma_carries]: interleaved carries for a serial FP32 FMA fold.
    Request: sites [root; outer; row] select the fold (the operation indexes of
    the kernel body, the outer loop body and the row loop body) and one integer
    [lanes], a power of two from 2 to 1024. The candidate is built from the
    immutable original, re-admitted under the original caller contract, and
    accepted under [fp32-reassociated-fma/v1] with the selected per-output
    limit. The step requires an exact current history, like every initial
    numerical step; exact passes such as [loop.distribute_carries] may follow. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import StaticTypes NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import PassInterface NumericalProfiles.
From Kcert.Framework Require Import SourceAdmission SourceFamily SourceLaunch SourcePass SourceApi SourceStepCheck SourceNumericalPolicy SourceNumericalContext
  SerialSourceReintake OwnedStageRepresentation NumericalExecutionPass NumericalExecutionHandle TrackedExecutionHistory TrackedExecutionCatalog.
From Kcert.Core Require Import TrackedOriginalCatalogAssembly TrackedOriginalPolicyStep.
From Kcert.Forms.reassociate_fma_carries Require Import Rewrite Initialization Refinement AwqContext AwqRewrite AwqRefinement.
Import ListNotations.
Open Scope string_scope.

Definition reassociate_fma_entry_name:string:="floating.reassociate_fma_carries".
Definition reassociate_fma_entry_version:nat:=1.
Definition reassociate_fma_lanesb (lanes:Z) :=
  existsb (Z.eqb lanes) [2;4;8;16;32;64;128;256;512;1024]%Z.
Definition decode_reassociate_fma_parameters (parameters:pass_parameters) : option (list nat*nat) :=
  match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
  | [root;outer;row],[lanes],[]=>if reassociate_fma_lanesb lanes then Some ([root;outer;row],Z.to_nat lanes) else None
  | _,_,_=>None end.

Definition reassociate_fma_candidate {target:baseline_target}{session:source_session target}{bound:nat}
  {policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
    (session_schema _ session) (session_admission _ session)}
  (initialized:compiled_fma_initialization target session bound policy) (parameters:pass_parameters)
  : option (internally_checked_original_fp16_candidate (initialized_fma_context initialized)).
Proof.
  destruct (decode_reassociate_fma_parameters parameters) as [[sites lanes]|];[|exact None].
  destruct (fma_reassociated_source lanes sites (session_original _ session)) as [next|] eqn:Generated;[|exact None].
  destruct (reintake_serial_source target (session_original _ session) next (session_selector _ session) (session_schema _ session)
    (session_admission _ session)) as [after|];[|exact None].
  destruct (list_equalb parameter_pair_eqb (checked_parameters _ _ _ _ (SerialSourceStage (session_admission _ session)))
    (checked_parameters _ _ _ _ (SerialSourceStage after))) eqn:SameParameters;[|exact None].
  apply (list_equalb_spec _ _ parameter_pair_eqb_spec) in SameParameters.
  destruct (certify_reassociated_fma_refinement target session bound policy initialized lanes next after SameParameters) as [Refines|];[|exact None].
  exact (Some {|original_fp16_source:=next;original_fp16_checked:=ExistingExecutionStage (SerialSourceStage after);
    original_fp16_signature:=SameParameters;original_fp16_refinement:=Refines|}).
Defined.
Definition reassociate_fma_extension {target:baseline_target}{session:source_session target}{bound:nat}
  {policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
    (session_schema _ session) (session_admission _ session)}
  (initialized:compiled_fma_initialization target session bound policy) : tracked_execution_extension (initialized_fma_context initialized) :=
  {|tracked_extension_name:=reassociate_fma_entry_name;tracked_extension_version:=reassociate_fma_entry_version;
    tracked_extension_stage:=NormalizedGpuStage;
    tracked_extension_apply:=fun current parameters=>match reassociate_fma_candidate initialized parameters with
      | Some candidate=>prepare_tracked_original_fp16_entry (initialized_fma_context initialized) current candidate | None=>None end|}.
Theorem reassociate_fma_requires_exact_history : forall target session bound policy
  (initialized:compiled_fma_initialization target session bound policy) current parameters,
  tracked_execution_exact (initialized_fma_context initialized) current=None ->
  tracked_extension_apply _ (reassociate_fma_extension initialized) current parameters=None.
Proof.
  intros target session bound policy initialized current parameters Missing;cbn [reassociate_fma_extension tracked_extension_apply].
  destruct (reassociate_fma_candidate initialized parameters) as [candidate|];[|reflexivity].
  apply prepared_original_entry_refuses_missing_exact_tag;exact Missing.
Qed.
Theorem reassociate_fma_drops_exact_history : forall target session bound policy
  (initialized:compiled_fma_initialization target session bound policy) current parameters step,
  tracked_extension_apply _ (reassociate_fma_extension initialized) current parameters=Some step ->
  tracked_execution_exact (initialized_fma_context initialized) (compose_tracked_execution_step (initialized_fma_context initialized) current step)=None.
Proof.
  intros target session bound policy initialized current parameters step Applied;cbn [reassociate_fma_extension tracked_extension_apply] in Applied.
  destruct (reassociate_fma_candidate initialized parameters) as [candidate|];[|discriminate].
  eapply prepared_original_entry_drops_exact_tag;exact Applied.
Qed.

(** ** AWQ FP16-output variant (32 interleaved FP32 carries + descending XOR tree) *)
Definition awq_reassociate_fma_candidate {target:baseline_target}{session:source_session target}{bound:nat}
  {policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
    (session_schema _ session) (session_admission _ session)}
  (initialized:compiled_awq_initialization target session bound policy) (parameters:pass_parameters)
  : option (internally_checked_original_fp16_candidate (initialized_awq_context initialized)).
Proof.
  destruct (decode_reassociate_fma_parameters parameters) as [[sites lanes]|];[|exact None].
  destruct (Nat.eqb lanes 32%nat);[|exact None].
  destruct (awq_reassociated_source sites (session_original _ session)) as [next|] eqn:Generated;[|exact None].
  destruct (reintake_serial_source target (session_original _ session) next (session_selector _ session) (session_schema _ session)
    (session_admission _ session)) as [after|];[|exact None].
  destruct (list_equalb parameter_pair_eqb (checked_parameters _ _ _ _ (SerialSourceStage (session_admission _ session)))
    (checked_parameters _ _ _ _ (SerialSourceStage after))) eqn:SameParameters;[|exact None].
  apply (list_equalb_spec _ _ parameter_pair_eqb_spec) in SameParameters.
  destruct (certify_awq_reassociated_refinement target session bound policy initialized next after SameParameters) as [Refines|];[|exact None].
  exact (Some {|original_fp16_source:=next;original_fp16_checked:=ExistingExecutionStage (SerialSourceStage after);
    original_fp16_signature:=SameParameters;original_fp16_refinement:=Refines|}).
Defined.

Definition awq_reassociate_fma_extension {target:baseline_target}{session:source_session target}{bound:nat}
  {policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
    (session_schema _ session) (session_admission _ session)}
  (initialized:compiled_awq_initialization target session bound policy) : tracked_execution_extension (initialized_awq_context initialized) :=
  {|tracked_extension_name:=reassociate_fma_entry_name;tracked_extension_version:=reassociate_fma_entry_version;
    tracked_extension_stage:=NormalizedGpuStage;
    tracked_extension_apply:=fun current parameters=>match awq_reassociate_fma_candidate initialized parameters with
      | Some candidate=>prepare_tracked_original_fp16_entry (initialized_awq_context initialized) current candidate | None=>None end|}.
