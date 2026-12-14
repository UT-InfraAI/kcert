(** * Pipeline-level soundness of [fuse.same_group] in drop mode (#1639).
    For two checked exact source stages [A; B] of a pipeline, where [A] is a row/column nest whose
    column body ends in stores of several intermediates at the row-major group index and [B] a flat
    stage over [N = R*P*S] elements that reads the intermediates only at its group [i / S], and a third
    session [F] whose decoded kernel is their group fusion ([same_group_check],
    analyses/samefusion/SameGroupForm.v), every serial outcome of [F] on its own caller is an outcome
    of the pipeline [A; B], byte-equal on every caller allocation except the intermediates'
    ([bitwise-outside/v1] over a set). Separations come from the pipeline ([seps]), counts from
    prefix constants or the pipeline's index bindings. Serial source semantics only. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding NormalizedStructured NormalizedDeclarations StructuredIR PipelineProgram.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence MemoryTotality FiniteMemory
  KernelArguments Invocation NormalizedInvocation LaunchContext SerialInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Analyses Require Import admission.SourceAdmission memory.InitializedCallerTransport.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexForm SameIndexNestForm SameGroupStores SameGroupForm
  SameGroupKeepForm.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch
  SourcePass SourceApi LaunchRefinement SourcePipeline SourcePipelineFusion SourcePipelineNestFusion
  SourcePipelinePruneFusion ProgramSession.
Import ListNotations.

(** The positions, in [A]'s parameters, of the dropped intermediates. *)
Definition same_group_fusable target (cA cB cF : source_pipeline_component target)
    (seps : list (nat * nat)) : option (list nat) :=
  let kA := pipeline_component_kernel target cA in
  let kB := pipeline_component_kernel target cB in
  let kF := pipeline_component_kernel target cF in
  let bA := pipeline_arguments _ cA in
  let bB := pipeline_arguments _ cB in
  let bF := pipeline_arguments _ cF in
  match same_group_check (source_contract_index target)
          (decoded_function_parameters kA) (decoded_body (decoded_function_region kA))
          (decoded_function_parameters kB) (decoded_body (decoded_function_region kB))
          (decoded_function_parameters kF) (decoded_body (decoded_function_region kF))
          (pipeline_sepAB bA bB seps) (pipeline_linked bA bB) (pipeline_linked bA bF) (pipeline_linked bB bF)
          (pipeline_fixed bA) (pipeline_fixed bB) with
  | Some plan => Some (sgp_tpos plan)
  | None => None
  end.

Theorem same_group_fusion_refines :
  forall target (cA cB cF : source_pipeline_component target) seps tpos
         values entries argsA argsB argsF memoryF,
    same_group_fusable target cA cB cF seps = Some tpos ->
    Forall (argument_separation values) seps ->
    source_pipeline_arguments target [cA; cB] values = Some [argsA; argsB] ->
    bind_pipeline_arguments (pipeline_arguments _ cF) values = Some argsF ->
    source_pipeline_callers target [cA; cB] [argsA; argsB] entries ->
    pipeline_component_callers target cF argsF entries ->
    pipeline_component_outcome target false cF argsF entries memoryF ->
    exists memory (Tl : list (runtime_binding * memref_descriptor)),
      source_pipeline_outcome target false [cA; cB] [argsA; argsB] entries memory /\
      Forall2 (fun pT bd => argument_view argsA pT = Some (snd bd)) tpos Tl /\
      (forall id, ~ In id (t_allocs Tl) -> allocation_agree memory memoryF id).
Proof.
  intros target cA cB cF seps tpos values entries argsA argsB argsF memoryF
    Fusable Hseps Arguments ArgumentsF Callers CallerF OutcomeF.
  cbn [source_pipeline_arguments] in Arguments.
  destruct (bind_pipeline_arguments (pipeline_arguments _ cA) values) as [argsA'|] eqn:BindA; [|discriminate].
  destruct (bind_pipeline_arguments (pipeline_arguments _ cB) values) as [argsB'|] eqn:BindB; [|discriminate].
  injection Arguments as -> ->.
  destruct (source_pipeline_complete target false [cA; cB] [argsA; argsB] entries Callers) as [memory Pipeline].
  inversion Pipeline as [|componentA restA argumentsA followingA entriesA middle memoryA OutcomeA PipelineB]; subst.
  inversion PipelineB as [|componentB restB argumentsB followingB entriesB memoryB memoryB' OutcomeB End]; subst.
  inversion End as [entriesEnd memoryEnd EquivEnd|]; subst.
  destruct Callers as [CallerA [CallerB _]].
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ CallerA OutcomeA) as ExtensionMiddle.
  pose proof (pipeline_callers_refresh target [cB] [argsB] entries middle (conj CallerB I) ExtensionMiddle) as [CallerB' _].
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ CallerB' OutcomeB) as ExtensionB.
  destruct (pipeline_component_run _ _ _ _ CallerA)
    as [argumentsA [fuelA [finalA [IdsA [AttachA [ContractA [Context [RunA [ExtA OutA]]]]]]]]].
  destruct (pipeline_component_run _ _ _ _ CallerB')
    as [argumentsB [fuelB [finalB [IdsB [AttachB [_ [_ [RunB [ExtB OutB]]]]]]]]].
  destruct (pipeline_component_run _ _ _ _ CallerF)
    as [argumentsF [fuelF [finalF [IdsF [AttachF [_ [_ [RunF [ExtF OutF]]]]]]]]].
  pose proof (OutA _ OutcomeA) as EquivA; pose proof (OutB _ OutcomeB) as EquivB; pose proof (OutF _ OutcomeF) as EquivF.
  assert (MB0 : byte_memory_equiv (listed_memory (refreshed_entries middle entries)) finalA).
  { eapply byte_memory_equiv_trans; [apply refreshed_memory_equiv; exact ExtensionMiddle|].
    eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact EquivA|apply caller_result_extension; exact ExtA]. }
  assert (Left : byte_memory_equiv memory finalB).
  { eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact EquivEnd|].
    eapply byte_memory_equiv_trans; [apply refreshed_memory_equiv; exact ExtensionB|].
    eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact EquivB|apply caller_result_extension; exact ExtB]. }
  assert (Right : byte_memory_equiv finalF memoryF).
  { eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; apply caller_result_extension; exact ExtF|exact EquivF]. }
  unfold same_group_fusable in Fusable.
  destruct (same_group_check _ _ _ _ _ _ _ _ _ _ _ _ _) as [plan|] eqn:Hchk; [|discriminate].
  injection Fusable as <-.
  destruct (same_group_kernel_fusion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ plan
    argsA argsB argsF argumentsA argumentsB argumentsF entries fuelA fuelB fuelF
    (listed_memory entries) (listed_memory (refreshed_entries middle entries)) [] [] [] finalA finalB finalF
    Context Hchk
    (pipeline_linked_sound _ _ _ _ _ BindA BindB)
    (pipeline_linked_sound _ _ _ _ _ BindA ArgumentsF)
    (pipeline_linked_sound _ _ _ _ _ BindB ArgumentsF)
    (pipeline_fixed_sound _ _ _ BindA) (pipeline_fixed_sound _ _ _ BindB)
    (pipeline_sepAB_sound _ _ _ _ _ _ BindA BindB Hseps)
    IdsA IdsB IdsF AttachA AttachB AttachF ContractA MB0 RunA RunB RunF) as [Tl [Views Rel]].
  exists memory, Tl; split; [exact Pipeline|split; [exact Views|]].
  intros id Hne; eapply allocation_agree_trans; [exact (Left id)|].
  eapply allocation_agree_trans; [exact (Rel id Hne)|exact (Right id)].
Qed.

(** ** Keep mode. [A]'s and [B]'s nests run over the same rows; the fused kernel interleaves, per row
    and group [d], [A]'s columns [[KA*d, KA*d+KA)] (stores kept) and [B]'s columns [[KB*d, KB*d+KB)]
    ([same_group_keep_check], analyses/samefusion/SameGroupKeepForm.v). Every caller allocation, the
    intermediates' included, is byte-equal ([bitwise/v1]). Returns the intermediates' positions in [A]. *)
Definition same_group_keep_fusable target (cA cB cF : source_pipeline_component target)
    (seps : list (nat * nat)) : option (list nat) :=
  let kA := pipeline_component_kernel target cA in
  let kB := pipeline_component_kernel target cB in
  let kF := pipeline_component_kernel target cF in
  let bA := pipeline_arguments _ cA in
  let bB := pipeline_arguments _ cB in
  let bF := pipeline_arguments _ cF in
  match same_group_keep_check (source_contract_index target)
          (decoded_function_parameters kA) (decoded_body (decoded_function_region kA))
          (decoded_function_parameters kB) (decoded_body (decoded_function_region kB))
          (decoded_function_parameters kF) (decoded_body (decoded_function_region kF))
          (pipeline_sepAB bA bB seps) (pipeline_linked bA bB) (pipeline_linked bA bF) (pipeline_linked bB bF)
          (pipeline_fixed bA) (pipeline_fixed bB) None with
  | Some plan => Some (gkp_tpos plan)
  | None => None
  end.

Theorem same_group_keep_fusion_refines :
  forall target (cA cB cF : source_pipeline_component target) seps tpos
         values entries argsA argsB argsF memoryF,
    same_group_keep_fusable target cA cB cF seps = Some tpos ->
    Forall (argument_separation values) seps ->
    source_pipeline_arguments target [cA; cB] values = Some [argsA; argsB] ->
    bind_pipeline_arguments (pipeline_arguments _ cF) values = Some argsF ->
    source_pipeline_callers target [cA; cB] [argsA; argsB] entries ->
    pipeline_component_callers target cF argsF entries ->
    pipeline_component_outcome target false cF argsF entries memoryF ->
    exists memory,
      source_pipeline_outcome target false [cA; cB] [argsA; argsB] entries memory /\
      byte_memory_equiv memory memoryF.
Proof.
  intros target cA cB cF seps tpos values entries argsA argsB argsF memoryF
    Fusable Hseps Arguments ArgumentsF Callers CallerF OutcomeF.
  cbn [source_pipeline_arguments] in Arguments.
  destruct (bind_pipeline_arguments (pipeline_arguments _ cA) values) as [argsA'|] eqn:BindA; [|discriminate].
  destruct (bind_pipeline_arguments (pipeline_arguments _ cB) values) as [argsB'|] eqn:BindB; [|discriminate].
  injection Arguments as -> ->.
  destruct (source_pipeline_complete target false [cA; cB] [argsA; argsB] entries Callers) as [memory Pipeline].
  inversion Pipeline as [|componentA restA argumentsA followingA entriesA middle memoryA OutcomeA PipelineB]; subst.
  inversion PipelineB as [|componentB restB argumentsB followingB entriesB memoryB memoryB' OutcomeB End]; subst.
  inversion End as [entriesEnd memoryEnd EquivEnd|]; subst.
  destruct Callers as [CallerA [CallerB _]].
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ CallerA OutcomeA) as ExtensionMiddle.
  pose proof (pipeline_callers_refresh target [cB] [argsB] entries middle (conj CallerB I) ExtensionMiddle) as [CallerB' _].
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ CallerB' OutcomeB) as ExtensionB.
  destruct (pipeline_component_run _ _ _ _ CallerA)
    as [argumentsA [fuelA [finalA [IdsA [AttachA [ContractA [Context [RunA [ExtA OutA]]]]]]]]].
  destruct (pipeline_component_run _ _ _ _ CallerB')
    as [argumentsB [fuelB [finalB [IdsB [AttachB [_ [_ [RunB [ExtB OutB]]]]]]]]].
  destruct (pipeline_component_run _ _ _ _ CallerF)
    as [argumentsF [fuelF [finalF [IdsF [AttachF [_ [_ [RunF [ExtF OutF]]]]]]]]].
  pose proof (OutA _ OutcomeA) as EquivA; pose proof (OutB _ OutcomeB) as EquivB; pose proof (OutF _ OutcomeF) as EquivF.
  assert (MB0 : byte_memory_equiv (listed_memory (refreshed_entries middle entries)) finalA).
  { eapply byte_memory_equiv_trans; [apply refreshed_memory_equiv; exact ExtensionMiddle|].
    eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact EquivA|apply caller_result_extension; exact ExtA]. }
  assert (Left : byte_memory_equiv memory finalB).
  { eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact EquivEnd|].
    eapply byte_memory_equiv_trans; [apply refreshed_memory_equiv; exact ExtensionB|].
    eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact EquivB|apply caller_result_extension; exact ExtB]. }
  assert (Right : byte_memory_equiv finalF memoryF).
  { eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; apply caller_result_extension; exact ExtF|exact EquivF]. }
  unfold same_group_keep_fusable in Fusable.
  destruct (same_group_keep_check _ _ _ _ _ _ _ _ _ _ _ _ _ _) as [plan|] eqn:Hchk; [|discriminate].
  pose proof (same_group_keep_kernel_fusion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ plan
    argsA argsB argsF argumentsA argumentsB argumentsF entries fuelA fuelB fuelF
    (listed_memory entries) (listed_memory (refreshed_entries middle entries)) [] [] [] finalA finalB finalF
    Context Hchk
    (pipeline_linked_sound _ _ _ _ _ BindA BindB)
    (pipeline_linked_sound _ _ _ _ _ BindA ArgumentsF)
    (pipeline_linked_sound _ _ _ _ _ BindB ArgumentsF)
    (pipeline_fixed_sound _ _ _ BindA) (pipeline_fixed_sound _ _ _ BindB)
    (pipeline_sepAB_sound _ _ _ _ _ _ BindA BindB Hseps)
    IdsA IdsB IdsF AttachA AttachB AttachF ContractA MB0 RunA RunB RunF) as Rel.
  exists memory; split; [exact Pipeline|].
  eapply byte_memory_equiv_trans; [exact Left|].
  eapply byte_memory_equiv_trans; [|exact Right].
  intros id; exact (Rel id).
Qed.
