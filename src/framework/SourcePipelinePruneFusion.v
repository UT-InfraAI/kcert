(** * Pipeline-level soundness for multi-load / dead-param-pruning same-index fusion
    and horizontal sibling loop fusion.
    Lifts [SameIndexPrune.same_index_prune_flat_kernel_fusion],
    [SameIndexPrune.same_index_prune_nest_kernel_fusion], and
    [HorizontalFusion.horizontal_kernel_fusion] to [source_pipeline_outcome]
    using pipeline-level separations [seps] rather than [F]'s pruned contract. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding NormalizedStructured NormalizedDeclarations StructuredIR PipelineProgram.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence MemoryTotality FiniteMemory
  KernelArguments Invocation NormalizedInvocation LaunchContext SerialInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Analyses Require Import admission.SourceAdmission memory.InitializedCallerTransport.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexForm SameIndexNestForm SameIndexPrune HorizontalFusion.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch
  SourcePass SourceApi LaunchRefinement SourcePipeline SourcePipelineFusion SourcePipelineNestFusion ProgramSession.
Import ListNotations.

Definition pipeline_sepAB (bindingsA bindingsB : list source_pipeline_argument)
    (seps : list (nat * nat)) (i j : nat) : bool :=
  match nth_error (bindingsA ++ bindingsB) i, nth_error (bindingsA ++ bindingsB) j with
  | Some (PipelineArgument a), Some (PipelineArgument b) => pair_in_separationsb seps a b
  | _, _ => false
  end.

Lemma pipeline_sepAB_sound : forall bindingsA bindingsB values argsA argsB seps,
  bind_pipeline_arguments bindingsA values = Some argsA ->
  bind_pipeline_arguments bindingsB values = Some argsB ->
  Forall (argument_separation values) seps ->
  forall i j, pipeline_sepAB bindingsA bindingsB seps i j = true ->
    argument_separation (argsA ++ argsB) (i, j).
Proof.
  intros bindingsA bindingsB values argsA argsB seps Hba Hbb Hseps i j Hchk.
  unfold pipeline_sepAB in Hchk.
  destruct (nth_error (bindingsA ++ bindingsB) i) as [[a|za]|] eqn:Ei; try discriminate.
  destruct (nth_error (bindingsA ++ bindingsB) j) as [[b|zb]|] eqn:Ej; try discriminate.
  assert (Hbab : bind_pipeline_arguments (bindingsA ++ bindingsB) values = Some (argsA ++ argsB)).
  { rewrite bind_pipeline_arguments_app, Hba, Hbb; reflexivity. }
  pose proof (bind_pipeline_arguments_nth _ _ _ _ _ Hbab Ei) as Hni.
  pose proof (bind_pipeline_arguments_nth _ _ _ _ _ Hbab Ej) as Hnj.
  cbn [pipeline_argument_value] in Hni, Hnj.
  apply pair_in_separationsb_spec in Hchk; rewrite Forall_forall in Hseps.
  destruct Hchk as [Hin|Hin]; specialize (Hseps _ Hin); destruct Hseps as [lv [rv [Hlv [Hrv Hne]]]];
    cbn in Hlv, Hrv; unfold argument_separation; cbn.
  - exists lv, rv; repeat split; try assumption;
      [unfold argument_view in Hlv |- *; rewrite Hni; exact Hlv|
       unfold argument_view in Hrv |- *; rewrite Hnj; exact Hrv].
  - exists rv, lv; repeat split; [unfold argument_view in Hrv |- *; rewrite Hni; exact Hrv|
       unfold argument_view in Hlv |- *; rewrite Hnj; exact Hlv|intro E; apply Hne; symmetry; exact E].
Qed.

Lemma pipeline_linked_sound : forall bindings1 bindings2 values args1 args2,
  bind_pipeline_arguments bindings1 values = Some args1 ->
  bind_pipeline_arguments bindings2 values = Some args2 ->
  forall p q, pipeline_linked bindings1 bindings2 p q = true ->
    nth_error args1 p = nth_error args2 q.
Proof.
  intros b1 b2 values a1 a2 Hb1 Hb2 p q Hlnk; unfold pipeline_linked in Hlnk.
  destruct (nth_error b1 p) as [x|] eqn:Ex; [|discriminate].
  destruct (nth_error b2 q) as [y|] eqn:Ey; [|discriminate].
  apply pipeline_argument_eqb_sound in Hlnk; subst y.
  rewrite (bind_pipeline_arguments_nth _ _ _ _ _ Hb1 Ex),
          (bind_pipeline_arguments_nth _ _ _ _ _ Hb2 Ey); reflexivity.
Qed.

Lemma pipeline_fixed_sound : forall bindings values args,
  bind_pipeline_arguments bindings values = Some args ->
  forall p z, pipeline_fixed bindings p = Some z ->
    nth_error args p = Some (ScalarBinding (Bits Index z)).
Proof.
  intros bindings values args Hb p z Hfix; unfold pipeline_fixed in Hfix.
  destruct (nth_error bindings p) as [[k|v]|] eqn:Ep; try discriminate.
  injection Hfix as ->.
  rewrite (bind_pipeline_arguments_nth _ _ _ _ _ Hb Ep); reflexivity.
Qed.

(** ** 1. Multi-load + dead-param-pruning same-index fusion (flat or nest producer). *)

Definition same_index_prune_fusable target (cA cB cF : source_pipeline_component target)
    (seps : list (nat * nat)) (keep inplace : bool) : option nat :=
  let kA := pipeline_component_kernel target cA in
  let kB := pipeline_component_kernel target cB in
  let kF := pipeline_component_kernel target cF in
  let bA := pipeline_arguments _ cA in
  let bB := pipeline_arguments _ cB in
  let bF := pipeline_arguments _ cF in
  let sepAB := pipeline_sepAB bA bB seps in
  let linked := pipeline_linked bA bB in
  let linkAF := pipeline_linked bA bF in
  let linkBF := pipeline_linked bB bF in
  match same_index_prune_flat_check
          (decoded_function_parameters kA) (decoded_body (decoded_function_region kA))
          (decoded_function_parameters kB) (decoded_body (decoded_function_region kB))
          (decoded_function_parameters kF) (decoded_body (decoded_function_region kF))
          sepAB linked linkAF linkBF keep inplace with
  | Some plan => Some (spfp_positionT plan)
  | None =>
      match same_index_prune_nest_check inplace (source_contract_index target)
              (decoded_function_parameters kA) (decoded_body (decoded_function_region kA))
              (decoded_function_parameters kB) (decoded_body (decoded_function_region kB))
              (decoded_function_parameters kF) (decoded_body (decoded_function_region kF))
              sepAB linked linkAF linkBF (pipeline_fixed bA) (pipeline_fixed bB) keep with
      | Some plan => Some (spnp_positionT plan)
      | None => None
      end
  end.

Theorem same_index_prune_fusion_refines :
  forall target (cA cB cF : source_pipeline_component target) seps keep inplace pos
         values entries argsA argsB argsF memoryF,
    same_index_prune_fusable target cA cB cF seps keep inplace = Some pos ->
    Forall (argument_separation values) seps ->
    source_pipeline_arguments target [cA; cB] values = Some [argsA; argsB] ->
    bind_pipeline_arguments (pipeline_arguments _ cF) values = Some argsF ->
    source_pipeline_callers target [cA; cB] [argsA; argsB] entries ->
    pipeline_component_callers target cF argsF entries ->
    pipeline_component_outcome target false cF argsF entries memoryF ->
    exists memory view,
      source_pipeline_outcome target false [cA; cB] [argsA; argsB] entries memory /\
      argument_view argsA pos = Some view /\
      (if inplace || keep then byte_memory_equiv memory memoryF
       else byte_memory_equiv_outside (view_allocation view) memory memoryF).
Proof.
  intros target cA cB cF seps keep inplace pos values entries argsA argsB argsF memoryF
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
  pose proof (pipeline_linked_sound _ _ _ _ _ BindA BindB) as Linked.
  pose proof (pipeline_linked_sound _ _ _ _ _ BindA ArgumentsF) as LinkAF.
  pose proof (pipeline_linked_sound _ _ _ _ _ BindB ArgumentsF) as LinkBF.
  pose proof (pipeline_sepAB_sound _ _ _ _ _ _ BindA BindB Hseps) as SepAB.
  unfold same_index_prune_fusable in Fusable.
  destruct (same_index_prune_flat_check _ _ _ _ _ _ _ _ _ _ keep inplace) as [plan|] eqn:Hflat.
  - injection Fusable as <-.
    destruct (same_index_prune_flat_kernel_fusion _ _ _ _ _ _ _ _ _ _ _ _ _ _ keep inplace plan
      argsA argsB argsF argumentsA argumentsB argumentsF entries fuelA fuelB fuelF
      (listed_memory entries) (listed_memory (refreshed_entries middle entries)) [] [] [] finalA finalB finalF
      Context Hflat Linked LinkAF LinkBF SepAB IdsA IdsB IdsF AttachA AttachB AttachF ContractA MB0 RunA RunB RunF)
      as [view [Hview Hrel]].
    exists memory, view; split; [exact Pipeline|split; [exact Hview|]].
    destruct (inplace || keep).
    + eapply byte_memory_equiv_trans; [exact Left|eapply byte_memory_equiv_trans; [exact Hrel|exact Right]].
    + intros id Hne; eapply allocation_agree_trans; [exact (Left id)|].
      eapply allocation_agree_trans; [exact (Hrel id Hne)|exact (Right id)].
  - destruct (same_index_prune_nest_check inplace _ _ _ _ _ _ _ _ _ _ _ _ _ keep) as [plan|] eqn:Hnest; [|discriminate].
    injection Fusable as <-.
    destruct (same_index_prune_nest_kernel_fusion inplace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ keep plan
      argsA argsB argsF argumentsA argumentsB argumentsF entries fuelA fuelB fuelF
      (listed_memory entries) (listed_memory (refreshed_entries middle entries)) [] [] [] finalA finalB finalF
      Context Hnest Linked LinkAF LinkBF (pipeline_fixed_sound _ _ _ BindA) (pipeline_fixed_sound _ _ _ BindB)
      SepAB IdsA IdsB IdsF AttachA AttachB AttachF ContractA MB0 RunA RunB RunF)
      as [view [Hview Hrel]].
    exists memory, view; split; [exact Pipeline|split; [exact Hview|]].
    destruct (inplace || keep).
    + eapply byte_memory_equiv_trans; [exact Left|eapply byte_memory_equiv_trans; [exact Hrel|exact Right]].
    + intros id Hne; eapply allocation_agree_trans; [exact (Left id)|].
      eapply allocation_agree_trans; [exact (Hrel id Hne)|exact (Right id)].
Qed.

(** ** 2. Horizontal sibling loop fusion ([via="horizontal"]). *)

Definition horizontal_fusable target (cA cB cF : source_pipeline_component target)
    (seps : list (nat * nat)) : bool :=
  let kA := pipeline_component_kernel target cA in
  let kB := pipeline_component_kernel target cB in
  let kF := pipeline_component_kernel target cF in
  let bA := pipeline_arguments _ cA in
  let bB := pipeline_arguments _ cB in
  let bF := pipeline_arguments _ cF in
  match horizontal_fusion_check
          (decoded_function_parameters kA) (decoded_body (decoded_function_region kA))
          (decoded_function_parameters kB) (decoded_body (decoded_function_region kB))
          (decoded_function_parameters kF) (decoded_body (decoded_function_region kF))
          (pipeline_sepAB bA bB seps) (pipeline_linked bA bB)
          (pipeline_linked bA bF) (pipeline_linked bB bF) with
  | Some _ => true
  | None => false
  end.

Theorem horizontal_fusion_refines :
  forall target (cA cB cF : source_pipeline_component target) seps
         values entries argsA argsB argsF memoryF,
    horizontal_fusable target cA cB cF seps = true ->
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
  intros target cA cB cF seps values entries argsA argsB argsF memoryF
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
    as [argumentsB [fuelB [finalB [IdsB [AttachB [ContractB [_ [RunB [ExtB OutB]]]]]]]]].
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
  unfold horizontal_fusable in Fusable.
  destruct (horizontal_fusion_check _ _ _ _ _ _ _ _ _ _) as [plan|] eqn:Hchk; [|discriminate].
  pose proof (horizontal_kernel_fusion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ plan
    argsA argsB argsF argumentsA argumentsB argumentsF entries (refreshed_entries middle entries)
    fuelA fuelB fuelF (listed_memory entries) (listed_memory (refreshed_entries middle entries)) [] [] [] finalA finalB finalF
    Context Hchk
    (pipeline_linked_sound _ _ _ _ _ BindA BindB)
    (pipeline_linked_sound _ _ _ _ _ BindA ArgumentsF)
    (pipeline_linked_sound _ _ _ _ _ BindB ArgumentsF)
    (pipeline_sepAB_sound _ _ _ _ _ _ BindA BindB Hseps)
    IdsA IdsB IdsF AttachA AttachB AttachF ContractA ContractB MB0 RunA RunB RunF) as Hrel.
  exists memory; split; [exact Pipeline|].
  eapply byte_memory_equiv_trans; [exact Left|eapply byte_memory_equiv_trans; [exact Hrel|exact Right]].
Qed.
