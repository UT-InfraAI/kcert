(** * Pipeline-level same-group fusion with runtime (scaled) counts (#1639, reusing #1637).
    [same_group_fusable] / [same_group_keep_fusable] take the row counts as integers (kernel literals
    or [PipelineIndex] bindings). In the benchmark pipelines the counts are the public scalar [%rows]
    and, for a flat consumer, [%scaled_rows = arith.muli %rows, %(P*S)] ([PScaledArg]).

    Drop (L2_34): the producer row count is bound to a pipeline slot [base], the consumer's element
    count to a slot [slot], and the slot table lists [(slot, base, P*S, upper)]. Keep (L2_3): both row
    counts are bound to the same slot [base], and the table lists [(base, base, 1, upper)]
    ([group_slot_bounds] adds such an entry for every public scalar with a contract bound).
    Each check runs once with the counts fixed to [0] (the keep check bounds its slice facts by
    [upper]); its soundness theorem takes the listed fact as a premise on the pipeline values
    ([scaled_slots_hold], #1637) and re-instantiates the check at the runtime counts
    (SameGroupRecount.v). The checkers return the slot facts they used. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding NormalizedStructured NormalizedDeclarations StructuredIR PipelineProgram.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence MemoryTotality FiniteMemory
  KernelArguments Invocation NormalizedInvocation LaunchContext SerialInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Analyses Require Import admission.SourceAdmission memory.InitializedCallerTransport memory.IndexProvenance.
From Kcert.Analyses.mapping Require Import SerialElementwiseForm.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexForm SameIndexNestForm SameIndexPrune
  SameGroupStores SameGroupForm SameGroupKeepForm SameGroupRecount.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch
  SourcePass SourceApi LaunchRefinement SourcePipeline SourcePipelineFusion SourcePipelineNestFusion
  ProgramSession SourcePipelinePruneFusion SourcePipelineScaledFusion SourcePipelineGroupFusion.
Import ListNotations.

(** ** 1. The slot table: scaled slots plus one stride-1 entry per bounded public scalar. *)
Definition group_slot_bounds (reqs : list scalar_requirement) (base_pub : nat)
    (scaled : list (nat * nat * Z)) : list (nat * nat * Z * Z) :=
  scaled_slot_bounds reqs base_pub scaled ++
  map (fun r => ((base_pub + scalar_argument r)%nat, (base_pub + scalar_argument r)%nat, 1%Z, scalar_upper r)) reqs.

(** ** 2. Drop mode. *)
Definition same_group_scaled_check (iw : index_width)
    (paramsA : list (nat * runtime_type)) bodyA (paramsB : list (nat * runtime_type)) bodyB
    (paramsF : list (nat * runtime_type)) bodyF (bA bB : list source_pipeline_argument)
    (sepAB linked linkAF linkBF : nat -> nat -> bool) (slots : list (nat * nat * Z * Z))
    : option (same_group_plan * nat * nat * Z * (nat * nat * Z * Z)) :=
  match same_group_extract paramsA bodyA paramsB bodyB paramsF bodyF linked linkAF linkBF with
  | None => None
  | Some plan =>
      match literal_of (affine_prefix_facts [] (gp_prefix (sgp_A plan))) (gp_upper (sgp_A plan)),
            literal_of (affine_prefix_facts [] (elementwise_prefix (sgp_B plan))) (elementwise_upper (sgp_B plan)),
            find_position (gp_upper (sgp_A plan)) (map fst paramsA),
            find_position (elementwise_upper (sgp_B plan)) (map fst paramsB),
            literal_of (affine_prefix_facts [] (gp_prefix (sgp_A plan))) (gp_cupper (sgp_A plan)),
            affine_lookup (group_factsX (rename_of (sgp_sigma plan)) (rename_of (sgp_rho plan)) plan)
              (gfu_b (sgp_F plan)) with
      | None, None, Some pR, Some pN, Some zP, Some eb =>
          match nth_error bA pR, nth_error bB pN with
          | Some (PipelineArgument base), Some (PipelineArgument slot) =>
              let stride := (zP * affine_row eb)%Z in
              match find_scaled_slot slots slot base stride with
              | Some upper =>
                  if Z.leb 0 upper && Z.ltb upper (scalar_half iw Index) && Z.leb 0 stride &&
                     Z.ltb (upper * stride) (scalar_half iw Index) &&
                     same_group_checkb iw paramsA paramsB paramsF sepAB linked linkAF linkBF
                       (fixed_override (pipeline_fixed bA) pR 0) (fixed_override (pipeline_fixed bB) pN 0) plan
                  then Some (plan, pR, pN, stride, (slot, base, stride, upper))
                  else None
              | None => None
              end
          | _, _ => None
          end
      | _, _, _, _, _, _ => None
      end
  end.

Lemma same_group_scaled_check_instantiate :
  forall iw paramsA bodyA paramsB bodyB paramsF bodyF bA bB sepAB linked linkAF linkBF slots
         plan pR pN zS slot base stride upper v,
    same_group_scaled_check iw paramsA bodyA paramsB bodyB paramsF bodyF bA bB
      sepAB linked linkAF linkBF slots = Some (plan, pR, pN, zS, (slot, base, stride, upper)) ->
    (0 <= v <= upper)%Z ->
    nth_error bA pR = Some (PipelineArgument base) /\
    nth_error bB pN = Some (PipelineArgument slot) /\
    same_group_check iw paramsA bodyA paramsB bodyB paramsF bodyF sepAB linked linkAF linkBF
      (fixed_override (pipeline_fixed bA) pR v) (fixed_override (pipeline_fixed bB) pN (v * stride)) = Some plan.
Proof.
  intros iw paramsA bodyA paramsB bodyB paramsF bodyF bA bB sepAB linked linkAF linkBF slots
    plan pR pN zS slot base stride upper v Check Hv.
  unfold same_group_scaled_check in Check.
  destruct (same_group_extract paramsA bodyA paramsB bodyB paramsF bodyF linked linkAF linkBF)
    as [found|] eqn:Extract; [|discriminate].
  destruct (literal_of (affine_prefix_facts [] (gp_prefix (sgp_A found))) (gp_upper (sgp_A found)))
    as [?|] eqn:LitR; [discriminate|].
  destruct (literal_of (affine_prefix_facts [] (elementwise_prefix (sgp_B found))) (elementwise_upper (sgp_B found)))
    as [?|] eqn:LitN; [discriminate|].
  destruct (find_position (gp_upper (sgp_A found)) (map fst paramsA)) as [qR|] eqn:FindR; [|discriminate].
  destruct (find_position (elementwise_upper (sgp_B found)) (map fst paramsB)) as [qN|] eqn:FindN; [|discriminate].
  destruct (literal_of (affine_prefix_facts [] (gp_prefix (sgp_A found))) (gp_cupper (sgp_A found)))
    as [zP|] eqn:LitP; [|discriminate].
  destruct (affine_lookup (group_factsX (rename_of (sgp_sigma found)) (rename_of (sgp_rho found)) found)
    (gfu_b (sgp_F found))) as [eb|] eqn:Eb; [|discriminate].
  destruct (nth_error bA qR) as [[base0|]|] eqn:BR; try discriminate.
  destruct (nth_error bB qN) as [[slot0|]|] eqn:BN; try discriminate.
  destruct (find_scaled_slot slots slot0 base0 (zP * affine_row eb)) as [upper0|] eqn:Find; [|discriminate].
  destruct (Z.leb 0 upper0 && Z.ltb upper0 (scalar_half iw Index) && Z.leb 0 (zP * affine_row eb) &&
            Z.ltb (upper0 * (zP * affine_row eb)) (scalar_half iw Index)) eqn:Range; [|discriminate].
  destruct (same_group_checkb iw paramsA paramsB paramsF sepAB linked linkAF linkBF
              (fixed_override (pipeline_fixed bA) qR 0) (fixed_override (pipeline_fixed bB) qN 0) found)
    eqn:Valid; [|discriminate].
  cbn in Check; injection Check as E1 E2 E3 E4 E5 E6 E7 E8.
  subst found qR qN slot0 base0 upper0 stride.
  repeat rewrite Bool.andb_true_iff in Range; destruct Range as [[[U0 U1] S0] US].
  apply Z.leb_le in U0, S0; apply Z.ltb_lt in U1, US.
  split; [exact BR|split; [exact BN|]].
  unfold same_group_check; rewrite Extract.
  assert (Counts0 : forall z0 z1,
    group_counts paramsA paramsB (fixed_override (pipeline_fixed bA) pR z0)
      (fixed_override (pipeline_fixed bB) pN z1) (sgp_A plan) (sgp_B plan) = Some (z0, zP, z1)).
  { intros z0 z1; unfold group_counts, fixed_value, fixed_override.
    rewrite LitR, LitN, FindR, FindN, LitP; cbv beta iota; rewrite !Nat.eqb_refl; reflexivity. }
  rewrite (same_group_checkb_recount iw paramsA paramsB paramsF sepAB linked linkAF linkBF
    _ _ _ _ plan 0 zP 0 v (v * (zP * affine_row eb)) eb (Counts0 0%Z 0%Z) (Counts0 v (v * (zP * affine_row eb))%Z) Eb
    ltac:(lia) ltac:(ring) ltac:(clear - Hv S0 US; nia) Valid).
  reflexivity.
Qed.

Definition same_group_scaled_fusable target (cA cB cF : source_pipeline_component target)
    (seps : list (nat * nat)) (slots : list (nat * nat * Z * Z)) : option (list nat * list (nat * nat * Z * Z)) :=
  let kA := pipeline_component_kernel target cA in
  let kB := pipeline_component_kernel target cB in
  let kF := pipeline_component_kernel target cF in
  let bA := pipeline_arguments _ cA in
  let bB := pipeline_arguments _ cB in
  let bF := pipeline_arguments _ cF in
  match same_group_scaled_check (source_contract_index target)
          (decoded_function_parameters kA) (decoded_body (decoded_function_region kA))
          (decoded_function_parameters kB) (decoded_body (decoded_function_region kB))
          (decoded_function_parameters kF) (decoded_body (decoded_function_region kF))
          bA bB (pipeline_sepAB bA bB seps) (pipeline_linked bA bB) (pipeline_linked bA bF)
          (pipeline_linked bB bF) slots with
  | Some (plan, _, _, _, entry) => Some (sgp_tpos plan, [entry])
  | None => None
  end.

(** The common tail of the drop and keep lifts: the three runs of a fused pair. *)
Section Runs.
Variables (target : baseline_target) (cA cB cF : source_pipeline_component target).
Variables (values : list runtime_binding) (entries : list allocation_entry) (argsA argsB argsF : list runtime_binding)
  (memoryF : byte_memory).
Hypothesis BindA : bind_pipeline_arguments (pipeline_arguments _ cA) values = Some argsA.
Hypothesis BindB : bind_pipeline_arguments (pipeline_arguments _ cB) values = Some argsB.
Hypothesis Callers : source_pipeline_callers target [cA; cB] [argsA; argsB] entries.
Hypothesis CallerF : pipeline_component_callers target cF argsF entries.
Hypothesis OutcomeF : pipeline_component_outcome target false cF argsF entries memoryF.

Lemma fused_pair_runs : exists memory argumentsA argumentsB argumentsF fuelA fuelB fuelF finalA finalB finalF MB0 context,
  source_pipeline_outcome target false [cA; cB] [argsA; argsB] entries memory /\
  check_execution_context (source_contract_index target) context = Returned tt /\
  NoDup (map fst (decoded_function_parameters (pipeline_component_kernel target cA))) /\
  NoDup (map fst (decoded_function_parameters (pipeline_component_kernel target cB))) /\
  NoDup (map fst (decoded_function_parameters (pipeline_component_kernel target cF))) /\
  attach_arguments (decoded_function_parameters (pipeline_component_kernel target cA)) argsA = Returned argumentsA /\
  attach_arguments (decoded_function_parameters (pipeline_component_kernel target cB)) argsB = Returned argumentsB /\
  attach_arguments (decoded_function_parameters (pipeline_component_kernel target cF)) argsF = Returned argumentsF /\
  input_contract_valid (source_contract_index target) (source_contract_memory target)
    (map snd (decoded_function_parameters (pipeline_component_kernel target cA)))
    (session_schema _ (pipeline_session _ cA)) argsA entries /\
  byte_memory_equiv MB0 finalA /\
  eval_region_in_context fuelA (source_contract_index target) (source_contract_memory target) context ReturnExit []
    (decoded_body (decoded_function_region (pipeline_component_kernel target cA))) (argument_environment argumentsA)
    (listed_memory entries) = Returned ([], finalA) /\
  eval_region_in_context fuelB (source_contract_index target) (source_contract_memory target) context ReturnExit []
    (decoded_body (decoded_function_region (pipeline_component_kernel target cB))) (argument_environment argumentsB)
    MB0 = Returned ([], finalB) /\
  eval_region_in_context fuelF (source_contract_index target) (source_contract_memory target) context ReturnExit []
    (decoded_body (decoded_function_region (pipeline_component_kernel target cF))) (argument_environment argumentsF)
    (listed_memory entries) = Returned ([], finalF) /\
  byte_memory_equiv memory finalB /\ byte_memory_equiv finalF memoryF.
Proof.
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
  exists memory, argumentsA, argumentsB, argumentsF, fuelA, fuelB, fuelF, finalA, finalB, finalF,
    (listed_memory (refreshed_entries middle entries)),
    (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context).
  split; [exact Pipeline|split; [exact Context|]].
  do 7 (split; [assumption|]).
  split.
  { eapply byte_memory_equiv_trans; [apply refreshed_memory_equiv; exact ExtensionMiddle|].
    eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact EquivA|apply caller_result_extension; exact ExtA]. }
  split; [exact RunA|split; [exact RunB|split; [exact RunF|split]]].
  - eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact EquivEnd|].
    eapply byte_memory_equiv_trans; [apply refreshed_memory_equiv; exact ExtensionB|].
    eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact EquivB|apply caller_result_extension; exact ExtB].
  - eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; apply caller_result_extension; exact ExtF|exact EquivF].
Qed.
End Runs.

Theorem same_group_scaled_fusion_refines :
  forall target (cA cB cF : source_pipeline_component target) seps slots tpos used
         values entries argsA argsB argsF memoryF,
    same_group_scaled_fusable target cA cB cF seps slots = Some (tpos, used) ->
    scaled_slots_hold used values ->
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
  intros target cA cB cF seps slots tpos used values entries argsA argsB argsF memoryF
    Fusable Hold Hseps Arguments ArgumentsF Callers CallerF OutcomeF.
  cbn [source_pipeline_arguments] in Arguments.
  destruct (bind_pipeline_arguments (pipeline_arguments _ cA) values) as [argsA'|] eqn:BindA; [|discriminate].
  destruct (bind_pipeline_arguments (pipeline_arguments _ cB) values) as [argsB'|] eqn:BindB; [|discriminate].
  injection Arguments as -> ->.
  destruct (fused_pair_runs target cA cB cF entries argsA argsB argsF memoryF Callers CallerF OutcomeF)
    as [memory [argumentsA [argumentsB [argumentsF [fuelA [fuelB [fuelF [finalA [finalB [finalF [MB [context
       [Pipeline [Context [IdsA [IdsB [IdsF [AttachA [AttachB [AttachF [ContractA [MB0 [RunA [RunB [RunF [Left Right]]]]]]]]]]]]]]]]]]]]]]]]]].
  unfold same_group_scaled_fusable in Fusable; cbv zeta in Fusable.
  destruct (same_group_scaled_check _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    as [[[[[plan pR] pN] zS] [[[slot base] stride] upper]]|] eqn:Hscaled; [|discriminate].
  injection Fusable as <- <-.
  destruct (Hold slot base stride upper (or_introl eq_refl)) as [v [ValueBase [ValueSlot RangeV]]].
  destruct (same_group_scaled_check_instantiate _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ v Hscaled RangeV) as [BindingR [BindingN Hcheck]].
  destruct (same_group_kernel_fusion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ plan
    argsA argsB argsF argumentsA argumentsB argumentsF entries fuelA fuelB fuelF
    (listed_memory entries) MB [] [] [] finalA finalB finalF
    Context Hcheck
    (pipeline_linked_sound _ _ _ _ _ BindA BindB)
    (pipeline_linked_sound _ _ _ _ _ BindA ArgumentsF)
    (pipeline_linked_sound _ _ _ _ _ BindB ArgumentsF)
    (fixed_override_sound _ _ _ _ _ _ BindA BindingR ValueBase)
    (fixed_override_sound _ _ _ _ _ _ BindB BindingN ValueSlot)
    (pipeline_sepAB_sound _ _ _ _ _ _ BindA BindB Hseps)
    IdsA IdsB IdsF AttachA AttachB AttachF ContractA MB0 RunA RunB RunF) as [Tl [Views Rel]].
  exists memory, Tl; split; [exact Pipeline|split; [exact Views|]].
  intros id Hne; eapply allocation_agree_trans; [exact (Left id)|].
  eapply allocation_agree_trans; [exact (Rel id Hne)|exact (Right id)].
Qed.

(** ** 3. Keep mode: both row counts bound to the same slot. *)
Definition same_group_keep_scaled_check (iw : index_width)
    (paramsA : list (nat * runtime_type)) bodyA (paramsB : list (nat * runtime_type)) bodyB
    (paramsF : list (nat * runtime_type)) bodyF (bA bB : list source_pipeline_argument)
    (sepAB linked linkAF linkBF : nat -> nat -> bool) (slots : list (nat * nat * Z * Z))
    : option (same_group_keep_plan * nat * nat * (nat * nat * Z * Z)) :=
  match same_group_keep_extract paramsA bodyA paramsB bodyB paramsF bodyF linked linkAF linkBF with
  | None => None
  | Some plan =>
      match literal_of (affine_prefix_facts [] (gp_prefix (gkp_A plan))) (gp_upper (gkp_A plan)),
            literal_of (affine_prefix_facts [] (gc_prefix (gkp_B plan))) (gc_upper (gkp_B plan)),
            find_position (gp_upper (gkp_A plan)) (map fst paramsA),
            find_position (gc_upper (gkp_B plan)) (map fst paramsB) with
      | None, None, Some pR, Some pN =>
          match nth_error bA pR, nth_error bB pN with
          | Some (PipelineArgument base), Some (PipelineArgument base') =>
              if Nat.eqb base base' then
                match find_scaled_slot slots base base 1 with
                | Some upper =>
                    if Z.leb 0 upper &&
                       same_group_keep_checkb iw paramsA paramsB paramsF sepAB linked linkAF linkBF
                         (fixed_override (pipeline_fixed bA) pR 0) (fixed_override (pipeline_fixed bB) pN 0)
                         (Some upper) plan
                    then Some (plan, pR, pN, (base, base, 1%Z, upper))
                    else None
                | None => None
                end
              else None
          | _, _ => None
          end
      | _, _, _, _ => None
      end
  end.

Lemma same_group_keep_scaled_check_instantiate :
  forall iw paramsA bodyA paramsB bodyB paramsF bodyF bA bB sepAB linked linkAF linkBF slots
         plan pR pN slot base stride upper v,
    same_group_keep_scaled_check iw paramsA bodyA paramsB bodyB paramsF bodyF bA bB
      sepAB linked linkAF linkBF slots = Some (plan, pR, pN, (slot, base, stride, upper)) ->
    (0 <= v <= upper)%Z ->
    slot = base /\ stride = 1%Z /\
    nth_error bA pR = Some (PipelineArgument base) /\
    nth_error bB pN = Some (PipelineArgument base) /\
    same_group_keep_check iw paramsA bodyA paramsB bodyB paramsF bodyF sepAB linked linkAF linkBF
      (fixed_override (pipeline_fixed bA) pR v) (fixed_override (pipeline_fixed bB) pN v) (Some upper) = Some plan.
Proof.
  intros iw paramsA bodyA paramsB bodyB paramsF bodyF bA bB sepAB linked linkAF linkBF slots
    plan pR pN slot base stride upper v Check Hv.
  unfold same_group_keep_scaled_check in Check.
  destruct (same_group_keep_extract paramsA bodyA paramsB bodyB paramsF bodyF linked linkAF linkBF)
    as [found|] eqn:Extract; [|discriminate].
  destruct (literal_of (affine_prefix_facts [] (gp_prefix (gkp_A found))) (gp_upper (gkp_A found)))
    as [?|] eqn:LitR; [discriminate|].
  destruct (literal_of (affine_prefix_facts [] (gc_prefix (gkp_B found))) (gc_upper (gkp_B found)))
    as [?|] eqn:LitN; [discriminate|].
  destruct (find_position (gp_upper (gkp_A found)) (map fst paramsA)) as [qR|] eqn:FindR; [|discriminate].
  destruct (find_position (gc_upper (gkp_B found)) (map fst paramsB)) as [qN|] eqn:FindN; [|discriminate].
  destruct (nth_error bA qR) as [[base0|]|] eqn:BR; try discriminate.
  destruct (nth_error bB qN) as [[base1|]|] eqn:BN; try discriminate.
  destruct (Nat.eqb base0 base1) eqn:Same; [|discriminate]; apply Nat.eqb_eq in Same; subst base1.
  destruct (find_scaled_slot slots base0 base0 1) as [upper0|] eqn:Find; [|discriminate].
  destruct (Z.leb 0 upper0 &&
            same_group_keep_checkb iw paramsA paramsB paramsF sepAB linked linkAF linkBF
              (fixed_override (pipeline_fixed bA) qR 0) (fixed_override (pipeline_fixed bB) qN 0) (Some upper0) found)
    eqn:Valid; [|discriminate].
  cbn in Check; injection Check as E1 E2 E3 E4 E5 E6 E7.
  subst found qR qN slot base0 stride upper0.
  apply Bool.andb_true_iff in Valid as [_ Valid].
  split; [reflexivity|split; [reflexivity|split; [exact BR|split; [exact BN|]]]].
  unfold same_group_keep_check; rewrite Extract.
  unfold group_keep_counts in *.
  assert (Counts0 : forall z0 z1,
    group_keep_counts paramsA paramsB (fixed_override (pipeline_fixed bA) pR z0)
      (fixed_override (pipeline_fixed bB) pN z1) (gkp_A plan) (gkp_B plan) =
    match literal_of (affine_prefix_facts [] (gp_prefix (gkp_A plan))) (gp_cupper (gkp_A plan)),
          literal_of (affine_prefix_facts [] (gc_prefix (gkp_B plan))) (gc_cupper (gkp_B plan)) with
    | Some zP, Some zQ => if Z.eqb z0 z1 then Some (z0, zP, zQ, z1) else None
    | _, _ => None end).
  { intros z0 z1; unfold group_keep_counts, fixed_value, fixed_override.
    rewrite LitR, LitN, FindR, FindN; cbv beta iota; rewrite !Nat.eqb_refl; reflexivity. }
  destruct (literal_of (affine_prefix_facts [] (gp_prefix (gkp_A plan))) (gp_cupper (gkp_A plan))) as [zP|] eqn:LP.
  2:{ exfalso; unfold same_group_keep_checkb in Valid; cbv beta zeta in Valid; rewrite (Counts0 0%Z 0%Z) in Valid;
      discriminate. }
  destruct (literal_of (affine_prefix_facts [] (gc_prefix (gkp_B plan))) (gc_cupper (gkp_B plan))) as [zQ|] eqn:LQ.
  2:{ exfalso; unfold same_group_keep_checkb in Valid; cbv beta zeta in Valid; rewrite (Counts0 0%Z 0%Z) in Valid;
      discriminate. }
  rewrite (same_group_keep_checkb_recount iw paramsA paramsB paramsF sepAB linked linkAF linkBF
    _ _ _ _ upper plan 0 zP zQ 0 v
    ltac:(rewrite (Counts0 0%Z 0%Z); reflexivity)
    ltac:(rewrite (Counts0 v v), Z.eqb_refl; reflexivity) Hv Valid).
  reflexivity.
Qed.

Definition same_group_keep_scaled_fusable target (cA cB cF : source_pipeline_component target)
    (seps : list (nat * nat)) (slots : list (nat * nat * Z * Z)) : option (list nat * list (nat * nat * Z * Z)) :=
  let kA := pipeline_component_kernel target cA in
  let kB := pipeline_component_kernel target cB in
  let kF := pipeline_component_kernel target cF in
  let bA := pipeline_arguments _ cA in
  let bB := pipeline_arguments _ cB in
  let bF := pipeline_arguments _ cF in
  match same_group_keep_scaled_check (source_contract_index target)
          (decoded_function_parameters kA) (decoded_body (decoded_function_region kA))
          (decoded_function_parameters kB) (decoded_body (decoded_function_region kB))
          (decoded_function_parameters kF) (decoded_body (decoded_function_region kF))
          bA bB (pipeline_sepAB bA bB seps) (pipeline_linked bA bB) (pipeline_linked bA bF)
          (pipeline_linked bB bF) slots with
  | Some (plan, _, _, entry) => Some (gkp_tpos plan, [entry])
  | None => None
  end.

Theorem same_group_keep_scaled_fusion_refines :
  forall target (cA cB cF : source_pipeline_component target) seps slots tpos used
         values entries argsA argsB argsF memoryF,
    same_group_keep_scaled_fusable target cA cB cF seps slots = Some (tpos, used) ->
    scaled_slots_hold used values ->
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
  intros target cA cB cF seps slots tpos used values entries argsA argsB argsF memoryF
    Fusable Hold Hseps Arguments ArgumentsF Callers CallerF OutcomeF.
  cbn [source_pipeline_arguments] in Arguments.
  destruct (bind_pipeline_arguments (pipeline_arguments _ cA) values) as [argsA'|] eqn:BindA; [|discriminate].
  destruct (bind_pipeline_arguments (pipeline_arguments _ cB) values) as [argsB'|] eqn:BindB; [|discriminate].
  injection Arguments as -> ->.
  destruct (fused_pair_runs target cA cB cF entries argsA argsB argsF memoryF Callers CallerF OutcomeF)
    as [memory [argumentsA [argumentsB [argumentsF [fuelA [fuelB [fuelF [finalA [finalB [finalF [MB [context
       [Pipeline [Context [IdsA [IdsB [IdsF [AttachA [AttachB [AttachF [ContractA [MB0 [RunA [RunB [RunF [Left Right]]]]]]]]]]]]]]]]]]]]]]]]]].
  unfold same_group_keep_scaled_fusable in Fusable; cbv zeta in Fusable.
  destruct (same_group_keep_scaled_check _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    as [[[[plan pR] pN] [[[slot base] stride] upper]]|] eqn:Hscaled; [|discriminate].
  injection Fusable as <- <-.
  destruct (Hold slot base stride upper (or_introl eq_refl)) as [v [ValueBase [_ RangeV]]].
  destruct (same_group_keep_scaled_check_instantiate _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ v Hscaled RangeV) as [_ [_ [BindingR [BindingN Hcheck]]]].
  pose proof (same_group_keep_kernel_fusion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ plan
    argsA argsB argsF argumentsA argumentsB argumentsF entries fuelA fuelB fuelF
    (listed_memory entries) MB [] [] [] finalA finalB finalF
    Context Hcheck
    (pipeline_linked_sound _ _ _ _ _ BindA BindB)
    (pipeline_linked_sound _ _ _ _ _ BindA ArgumentsF)
    (pipeline_linked_sound _ _ _ _ _ BindB ArgumentsF)
    (fixed_override_sound _ _ _ _ _ _ BindA BindingR ValueBase)
    (fixed_override_sound _ _ _ _ _ _ BindB BindingN ValueBase)
    (pipeline_sepAB_sound _ _ _ _ _ _ BindA BindB Hseps)
    IdsA IdsB IdsF AttachA AttachB AttachF ContractA MB0 RunA RunB RunF) as Rel.
  exists memory; split; [exact Pipeline|].
  eapply byte_memory_equiv_trans; [exact Left|].
  eapply byte_memory_equiv_trans; [|exact Right].
  intros id; exact (Rel id).
Qed.
