(** * Compiled numerical sessions with a source-derived domain.
    A numerical session binds one immutable original, one checked policy and
    one statically certified source domain: the nested half-dot domain of the
    FP16 dot passes, the serial FP32 FMA fold of
    [floating.reassociate_fma_carries], or the serial AWQ FP16-output FMA fold.
    The domain supplies the source numerical context. Requests cannot choose
    the domain: it follows from the policy name and the original source. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import NormalizedDeclarations.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import PassInterface NumericalProfiles ValuePremise.
From Kcert.Framework Require Import SourceFamily SourceLaunch SourceApi SourcePass SourceNumericalPolicy SourceNumericalContext
  NumericalBudgetRecipe NumericalExecutionHandle TrackedExecutionHistory TrackedExecutionCatalog.
From Kcert.Domains.halfdot Require Import NestedHalfDotContextInitialization.
From Kcert.Forms.reassociate_fma_carries Require Import Initialization AwqContext.
Import ListNotations.
Open Scope string_scope.

Inductive nested_numerical_domain target (session:source_session target) bound
  (policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
    (session_schema _ session) (session_admission _ session)) :=
| NestedHalfDotDomain (initialized:compiled_halfdot_initialization target session bound)
    (agrees:initialized_halfdot_policy _ _ _ initialized=policy)
| NestedFmaDomain (initialized:compiled_fma_initialization target session bound policy)
| NestedAwqFmaDomain (initialized:compiled_awq_initialization target session bound policy).
Arguments NestedHalfDotDomain {target session bound policy} initialized agrees.
Arguments NestedFmaDomain {target session bound policy} initialized.
Arguments NestedAwqFmaDomain {target session bound policy} initialized.
Record compiled_nested_initialization target (session:source_session target) bound := {
  initialized_nested_policy:bound_source_numerical_policy target (session_original _ session) (session_selector _ session)
    (session_schema _ session) (session_admission _ session);
  initialized_nested_domain:nested_numerical_domain target session bound initialized_nested_policy
}.
Arguments initialized_nested_policy {target session bound} _.
Arguments initialized_nested_domain {target session bound} _.

Definition initialized_nested_relations target session bound (initialized:compiled_nested_initialization target session bound) :=
  match initialized_nested_domain initialized with
  | NestedHalfDotDomain halfdot _=>initialized_halfdot_relations _ _ _ halfdot
  | NestedFmaDomain fma=>initialized_fma_relations fma
  | NestedAwqFmaDomain awq=>initialized_awq_relations awq end.
Definition initialized_nested_context target session bound (initialized:compiled_nested_initialization target session bound)
  : source_numerical_context target session (initialized_nested_policy initialized)
      (initialized_nested_relations target session bound initialized).
Proof.
  destruct initialized as [policy [halfdot Agrees|fma|awq]];cbn [initialized_nested_relations initialized_nested_policy initialized_nested_domain].
  - destruct Agrees;exact (initialized_halfdot_context _ _ _ halfdot).
  - exact (initialized_fma_context fma).
  - exact (initialized_awq_context awq).
Defined.
Definition halfdot_nested_initialization target session bound (halfdot:compiled_halfdot_initialization target session bound)
  : compiled_nested_initialization target session bound :=
  {|initialized_nested_policy:=initialized_halfdot_policy _ _ _ halfdot;initialized_nested_domain:=NestedHalfDotDomain halfdot eq_refl|}.
Definition fma_nested_initialization target session bound policy (fma:compiled_fma_initialization target session bound policy)
  : compiled_nested_initialization target session bound :=
  {|initialized_nested_policy:=policy;initialized_nested_domain:=NestedFmaDomain fma|}.
Definition awq_nested_initialization target session bound policy (awq:compiled_awq_initialization target session bound policy)
  : compiled_nested_initialization target session bound :=
  {|initialized_nested_policy:=policy;initialized_nested_domain:=NestedAwqFmaDomain awq|}.
Theorem halfdot_nested_context_is_existing : forall target session bound halfdot,
  initialized_nested_context target session bound (halfdot_nested_initialization target session bound halfdot)=
  initialized_halfdot_context target session bound halfdot.
Proof. reflexivity. Qed.

(** The reassociated FMA policies select the FMA/AWQ domains; every other dot policy the half-dot domain. *)
Definition certify_nested_context_initialization target (session:source_session target) bound (premises:list value_premise) (name:string)
  : option (compiled_nested_initialization target session bound) :=
  if String.eqb name (source_numerical_policy_name target (SourceDotPolicy DotFP32Reassociated)) then
    match certify_fma_context_initialization target session bound premises name with
    | Some (existT _ policy fma)=>Some (fma_nested_initialization target session bound policy fma)
    | None=>None end
  else if String.eqb name (source_numerical_policy_name target (SourceDotPolicy DotFP16Reassociated)) then
    match certify_awq_context_initialization target session bound premises name with
    | Some (existT _ policy awq)=>Some (awq_nested_initialization target session bound policy awq)
    | None=>None end
  else match certify_halfdot_context_initialization target session bound name with
    | Some halfdot=>Some (halfdot_nested_initialization target session bound halfdot)
    | None=>None end.

(** A rule over one domain refuses every request in the other domain. *)
Definition refusing_tracked_extension {target session policy relations}
  (context:@source_numerical_context target session policy relations) name version stage : tracked_execution_extension context :=
  {|tracked_extension_name:=name;tracked_extension_version:=version;tracked_extension_stage:=stage;
    tracked_extension_apply:=fun _ _=>None|}.
Definition halfdot_tracked_rule (name:string) (version:nat)
  (rule:forall target session bound (halfdot:compiled_halfdot_initialization target session bound),
    tracked_execution_extension (initialized_halfdot_context target session bound halfdot))
  target session bound (initialized:compiled_nested_initialization target session bound)
  : tracked_execution_extension (initialized_nested_context target session bound initialized).
Proof.
  destruct initialized as [policy [halfdot Agrees|fma|awq]].
  - destruct Agrees;exact (rule target session bound halfdot).
  - exact (refusing_tracked_extension _ name version NormalizedGpuStage).
  - exact (refusing_tracked_extension _ name version NormalizedGpuStage).
Defined.
Definition fma_tracked_rule (name:string) (version:nat)
  (rule:forall target session bound policy (fma:compiled_fma_initialization target session bound policy),
    tracked_execution_extension (initialized_fma_context fma))
  (awq_rule:forall target session bound policy (awq:compiled_awq_initialization target session bound policy),
    tracked_execution_extension (initialized_awq_context awq))
  target session bound (initialized:compiled_nested_initialization target session bound)
  : tracked_execution_extension (initialized_nested_context target session bound initialized).
Proof.
  destruct initialized as [policy [halfdot Agrees|fma|awq]].
  - exact (refusing_tracked_extension _ name version NormalizedGpuStage).
  - exact (rule target session bound policy fma).
  - exact (awq_rule target session bound policy awq).
Defined.
Definition halfdot_exact_step_rule
  (prepare:forall target session bound (halfdot:compiled_halfdot_initialization target session bound),@exact_step_rule target session)
  target session bound (initialized:compiled_nested_initialization target session bound) : @exact_step_rule target session :=
  match initialized_nested_domain initialized with
  | NestedHalfDotDomain halfdot _=>prepare target session bound halfdot
  | NestedFmaDomain _=>fun _ _ _=>None
  | NestedAwqFmaDomain _=>fun _ _ _=>None end.
Theorem halfdot_tracked_rule_identity : forall name version rule target session bound initialized,
  (forall target session bound halfdot,
    tracked_extension_entry _ (rule target session bound halfdot)=
    {|Kcert.Framework.SourceCatalog.catalog_entry_name:=name;Kcert.Framework.SourceCatalog.catalog_entry_version:=version;
      Kcert.Framework.SourceCatalog.catalog_entry_stage:=NormalizedGpuStage|}) ->
  tracked_extension_entry _ (halfdot_tracked_rule name version rule target session bound initialized)=
    {|Kcert.Framework.SourceCatalog.catalog_entry_name:=name;Kcert.Framework.SourceCatalog.catalog_entry_version:=version;
      Kcert.Framework.SourceCatalog.catalog_entry_stage:=NormalizedGpuStage|}.
Proof.
  intros name version rule target session bound [policy [halfdot Agrees|fma|awq]] Identity;[destruct Agrees;apply Identity|reflexivity|reflexivity].
Qed.
Theorem fma_tracked_rule_identity : forall name version rule awq_rule target session bound initialized,
  (forall target session bound policy fma,
    tracked_extension_entry _ (rule target session bound policy fma)=
    {|Kcert.Framework.SourceCatalog.catalog_entry_name:=name;Kcert.Framework.SourceCatalog.catalog_entry_version:=version;
      Kcert.Framework.SourceCatalog.catalog_entry_stage:=NormalizedGpuStage|}) ->
  (forall target session bound policy awq,
    tracked_extension_entry _ (awq_rule target session bound policy awq)=
    {|Kcert.Framework.SourceCatalog.catalog_entry_name:=name;Kcert.Framework.SourceCatalog.catalog_entry_version:=version;
      Kcert.Framework.SourceCatalog.catalog_entry_stage:=NormalizedGpuStage|}) ->
  tracked_extension_entry _ (fma_tracked_rule name version rule awq_rule target session bound initialized)=
    {|Kcert.Framework.SourceCatalog.catalog_entry_name:=name;Kcert.Framework.SourceCatalog.catalog_entry_version:=version;
      Kcert.Framework.SourceCatalog.catalog_entry_stage:=NormalizedGpuStage|}.
Proof. intros name version rule awq_rule target session bound [policy [halfdot Agrees|fma|awq]] Identity AwqIdentity;[reflexivity|apply Identity|apply AwqIdentity]. Qed.
