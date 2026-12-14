(** * Pipeline-level nest same-index fusion with runtime (scaled) counts (#1637).
    [same_index_prune_fusable] checks the producer row count [R] and the consumer count [N] as
    integers: kernel literals or [PipelineIndex] bindings. A pipeline whose counts are the public
    scalar [%rows] and [%scaled_rows = arith.muli %rows, %P] binds [N] to its own pipeline slot
    ([PScaledArg] in the launch glue), unrelated to [%rows] by the bindings alone.

    The scaled check below accepts such a pair when [R] is bound to a pipeline slot [base], [N] to a
    pipeline slot [slot], and the caller-supplied slot table lists [(slot, base, P, upper)] with
    [upper < half] and [upper * P < half]. It runs [same_index_prune_nest_checkb] once with both counts
    fixed to [0]. Its soundness theorem takes the listed fact as a premise on the pipeline values
    ([scaled_slots_hold]): [values[slot] = values[base] * P] and [0 <= values[base] <= upper].
    Under that premise the check re-instantiates at the runtime counts
    ([same_index_prune_nest_checkb_recount]) and [same_index_prune_nest_kernel_fusion] applies
    unchanged. The checker returns the slot facts it used, so callers can state them. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding NormalizedStructured NormalizedDeclarations StructuredIR PipelineProgram.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence MemoryTotality FiniteMemory
  KernelArguments Invocation NormalizedInvocation LaunchContext SerialInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract BaselineSource.
From Kcert.Analyses Require Import admission.SourceAdmission memory.InitializedCallerTransport memory.IndexProvenance.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexForm SameIndexNestForm SameIndexPrune
  SameIndexPruneScaled.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch
  SourcePass SourceApi LaunchRefinement SourcePipeline SourcePipelineFusion SourcePipelineNestFusion
  ProgramSession SourcePipelinePruneFusion.
Import ListNotations.

(** ** 1. The scaled-slot premise. *)

(** [(slot, base, stride, upper)]: pipeline slot [slot] holds [values[base] * stride], and
    [values[base]] lies in [0, upper]. *)
Definition scaled_slots_hold (slots : list (nat * nat * Z * Z)) (values : list runtime_binding) : Prop :=
  forall slot base stride upper, In (slot, base, stride, upper) slots ->
    exists v, nth_error values base = Some (ScalarBinding (Bits Index v)) /\
      nth_error values slot = Some (ScalarBinding (Bits Index (v * stride))) /\
      (0 <= v <= upper)%Z.

(** The slot table of a pipeline: each [PScaledArg (p, stride)] slot [slot] with base slot
    [base_pub + p] and the contract upper bound of public scalar [p]. Slots of scalars without a
    contract requirement are omitted. *)
Definition scaled_slot_bounds (reqs : list scalar_requirement) (base_pub : nat)
    (scaled : list (nat * nat * Z)) : list (nat * nat * Z * Z) :=
  flat_map (fun '(slot, p, stride) =>
    match lookup_scalar_req reqs p with
    | Some r => [(slot, (base_pub + p)%nat, stride, scalar_upper r)]
    | None => []
    end) scaled.

Fixpoint find_scaled_slot (slots : list (nat * nat * Z * Z)) (slot base : nat) (stride : Z) : option Z :=
  match slots with
  | [] => None
  | (s, b, st, u) :: rest =>
      if Nat.eqb s slot && Nat.eqb b base && Z.eqb st stride then Some u
      else find_scaled_slot rest slot base stride
  end.

Lemma find_scaled_slot_in : forall slots slot base stride upper,
  find_scaled_slot slots slot base stride = Some upper -> In (slot, base, stride, upper) slots.
Proof.
  induction slots as [|[[[s b] st] u] rest IH]; intros slot base stride upper H; cbn in H; [discriminate|].
  destruct (Nat.eqb s slot && Nat.eqb b base && Z.eqb st stride) eqn:E.
  - injection H as <-; repeat rewrite Bool.andb_true_iff in E; destruct E as [[E1 E2] E3].
    apply Nat.eqb_eq in E1, E2; apply Z.eqb_eq in E3; subst; left; reflexivity.
  - right; exact (IH _ _ _ _ H).
Qed.

Definition fixed_override (fixed : nat -> option Z) (p : nat) (z : Z) : nat -> option Z :=
  fun q => if Nat.eqb q p then Some z else fixed q.

Lemma fixed_override_sound : forall bindings values args p base v,
  bind_pipeline_arguments bindings values = Some args ->
  nth_error bindings p = Some (PipelineArgument base) ->
  nth_error values base = Some (ScalarBinding (Bits Index v)) ->
  forall q z, fixed_override (pipeline_fixed bindings) p v q = Some z ->
    nth_error args q = Some (ScalarBinding (Bits Index z)).
Proof.
  intros bindings values args p base v Hb Hp Hv q z Hq; unfold fixed_override in Hq.
  destruct (Nat.eqb q p) eqn:E.
  - apply Nat.eqb_eq in E; subst q; injection Hq as <-.
    rewrite (bind_pipeline_arguments_nth _ _ _ _ _ Hb Hp); cbn [pipeline_argument_value]; exact Hv.
  - exact (pipeline_fixed_sound _ _ _ Hb q z Hq).
Qed.

(** ** 2. The scaled nest check. *)

Definition same_index_prune_scaled_nest_check (iw : index_width)
    (paramsA : list (nat * runtime_type)) bodyA (paramsB : list (nat * runtime_type)) bodyB
    (paramsF : list (nat * runtime_type)) bodyF (bA bB : list source_pipeline_argument)
    (sepAB linked linkAF linkBF : nat -> nat -> bool) (inplace keep : bool)
    (slots : list (nat * nat * Z * Z))
    : option (same_index_prune_nest_plan * nat * nat * Z * (nat * nat * Z * Z)) :=
  match same_index_prune_nest_extract paramsA bodyA paramsB bodyB paramsF bodyF linked linkAF linkBF keep with
  | None => None
  | Some plan =>
      match literal_of (nest_facts_of (spnp_A plan)) (nl_upper (spnp_A plan)),
            literal_of (affine_prefix_facts [] (sl_prefix (spnp_B plan))) (sl_upper (spnp_B plan)),
            find_position (nl_upper (spnp_A plan)) (map fst paramsA),
            find_position (sl_upper (spnp_B plan)) (map fst paramsB),
            literal_of (nest_facts_of (spnp_A plan)) (nl_cupper (spnp_A plan)) with
      | None, None, Some pR, Some pN, Some zP =>
          match nth_error bA pR, nth_error bB pN with
          | Some (PipelineArgument base), Some (PipelineArgument slot) =>
              match find_scaled_slot slots slot base zP with
              | Some upper =>
                  if Z.leb 0 upper && Z.ltb upper (scalar_half iw Index) && Z.leb 0 zP &&
                     Z.ltb (upper * zP) (scalar_half iw Index) &&
                     same_index_prune_nest_checkb inplace iw paramsA paramsB paramsF sepAB linked linkAF linkBF
                       (fixed_override (pipeline_fixed bA) pR 0) (fixed_override (pipeline_fixed bB) pN 0)
                       keep plan
                  then Some (plan, pR, pN, zP, (slot, base, zP, upper))
                  else None
              | None => None
              end
          | _, _ => None
          end
      | _, _, _, _, _ => None
      end
  end.

Lemma same_index_prune_scaled_nest_check_instantiate :
  forall iw paramsA bodyA paramsB bodyB paramsF bodyF bA bB sepAB linked linkAF linkBF inplace keep slots
         plan pR pN zP slot base stride upper v,
    same_index_prune_scaled_nest_check iw paramsA bodyA paramsB bodyB paramsF bodyF bA bB
      sepAB linked linkAF linkBF inplace keep slots = Some (plan, pR, pN, zP, (slot, base, stride, upper)) ->
    (0 <= v <= upper)%Z ->
    stride = zP /\
    nth_error bA pR = Some (PipelineArgument base) /\
    nth_error bB pN = Some (PipelineArgument slot) /\
    same_index_prune_nest_check inplace iw paramsA bodyA paramsB bodyB paramsF bodyF sepAB linked linkAF linkBF
      (fixed_override (pipeline_fixed bA) pR v) (fixed_override (pipeline_fixed bB) pN (v * zP)) keep = Some plan.
Proof.
  intros iw paramsA bodyA paramsB bodyB paramsF bodyF bA bB sepAB linked linkAF linkBF inplace keep slots
    plan pR pN zP slot base stride upper v Check Hv.
  unfold same_index_prune_scaled_nest_check in Check.
  destruct (same_index_prune_nest_extract paramsA bodyA paramsB bodyB paramsF bodyF linked linkAF linkBF keep)
    as [found|] eqn:Extract; [|discriminate].
  destruct (literal_of (nest_facts_of (spnp_A found)) (nl_upper (spnp_A found))) as [?|] eqn:LitR; [discriminate|].
  destruct (literal_of (affine_prefix_facts [] (sl_prefix (spnp_B found))) (sl_upper (spnp_B found)))
    as [?|] eqn:LitN; [discriminate|].
  destruct (find_position (nl_upper (spnp_A found)) (map fst paramsA)) as [qR|] eqn:FindR; [|discriminate].
  destruct (find_position (sl_upper (spnp_B found)) (map fst paramsB)) as [qN|] eqn:FindN; [|discriminate].
  destruct (literal_of (nest_facts_of (spnp_A found)) (nl_cupper (spnp_A found))) as [zP0|] eqn:LitP; [|discriminate].
  destruct (nth_error bA qR) as [[base0|]|] eqn:BR; try discriminate.
  destruct (nth_error bB qN) as [[slot0|]|] eqn:BN; try discriminate.
  destruct (find_scaled_slot slots slot0 base0 zP0) as [upper0|] eqn:Find; [|discriminate].
  destruct (Z.leb 0 upper0 && Z.ltb upper0 (scalar_half iw Index) && Z.leb 0 zP0 &&
            Z.ltb (upper0 * zP0) (scalar_half iw Index)) eqn:Range; [|discriminate].
  destruct (same_index_prune_nest_checkb inplace iw paramsA paramsB paramsF sepAB linked linkAF linkBF
              (fixed_override (pipeline_fixed bA) qR 0) (fixed_override (pipeline_fixed bB) qN 0) keep found)
    eqn:Valid; [|discriminate].
  cbn in Check; injection Check as E1 E2 E3 E4 E5 E6 E7 E8.
  subst found qR qN zP0 slot0 base0 upper0; subst stride.
  repeat rewrite Bool.andb_true_iff in Range; destruct Range as [[[U0 U1] P0] UP].
  apply Z.leb_le in U0, P0; apply Z.ltb_lt in U1, UP.
  split; [reflexivity|split; [exact BR|split; [exact BN|]]].
  unfold same_index_prune_nest_check; rewrite Extract.
  assert (Counts0 : forall z0 z1,
    nest_prune_counts paramsA paramsB (fixed_override (pipeline_fixed bA) pR z0)
      (fixed_override (pipeline_fixed bB) pN z1) (spnp_A plan) (spnp_B plan) = Some (z0, zP, z1)).
  { intros z0 z1; unfold nest_prune_counts, fixed_value, fixed_override.
    rewrite LitR, LitN, FindR, FindN, LitP; cbv beta iota; rewrite !Nat.eqb_refl; reflexivity. }
  rewrite (same_index_prune_nest_checkb_recount inplace iw paramsA paramsB paramsF sepAB linked linkAF linkBF
    _ _ _ _ keep plan 0 zP 0 v (v * zP) (Counts0 0%Z 0%Z) (Counts0 v (v * zP)%Z)
    ltac:(lia) eq_refl ltac:(nia) Valid).
  reflexivity.
Qed.

(** ** 3. Pipeline-level soundness. *)

Definition same_index_prune_scaled_fusable target (cA cB cF : source_pipeline_component target)
    (seps : list (nat * nat)) (keep inplace : bool) (slots : list (nat * nat * Z * Z))
    : option (nat * list (nat * nat * Z * Z)) :=
  let kA := pipeline_component_kernel target cA in
  let kB := pipeline_component_kernel target cB in
  let kF := pipeline_component_kernel target cF in
  let bA := pipeline_arguments _ cA in
  let bB := pipeline_arguments _ cB in
  let bF := pipeline_arguments _ cF in
  match same_index_prune_scaled_nest_check (source_contract_index target)
          (decoded_function_parameters kA) (decoded_body (decoded_function_region kA))
          (decoded_function_parameters kB) (decoded_body (decoded_function_region kB))
          (decoded_function_parameters kF) (decoded_body (decoded_function_region kF))
          bA bB (pipeline_sepAB bA bB seps) (pipeline_linked bA bB) (pipeline_linked bA bF)
          (pipeline_linked bB bF) inplace keep slots with
  | Some (plan, _, _, _, entry) => Some (spnp_positionT plan, [entry])
  | None => None
  end.

Theorem same_index_prune_scaled_fusion_refines :
  forall target (cA cB cF : source_pipeline_component target) seps keep inplace slots pos used
         values entries argsA argsB argsF memoryF,
    same_index_prune_scaled_fusable target cA cB cF seps keep inplace slots = Some (pos, used) ->
    scaled_slots_hold used values ->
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
  intros target cA cB cF seps keep inplace slots pos used values entries argsA argsB argsF memoryF
    Fusable Hold Hseps Arguments ArgumentsF Callers CallerF OutcomeF.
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
  unfold same_index_prune_scaled_fusable in Fusable; cbv zeta in Fusable.
  destruct (same_index_prune_scaled_nest_check _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    as [[[[[plan pR] pN] zP] [[[slot base] stride] upper]]|] eqn:Hscaled; [|discriminate].
  injection Fusable as <- <-.
  destruct (Hold slot base stride upper (or_introl eq_refl)) as [v [ValueBase [ValueSlot RangeV]]].
  destruct (same_index_prune_scaled_nest_check_instantiate _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ _ _ _ v Hscaled RangeV) as [-> [BindingR [BindingN Hnest]]].
  destruct (same_index_prune_nest_kernel_fusion inplace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ keep plan
    argsA argsB argsF argumentsA argumentsB argumentsF entries fuelA fuelB fuelF
    (listed_memory entries) (listed_memory (refreshed_entries middle entries)) [] [] [] finalA finalB finalF
    Context Hnest Linked LinkAF LinkBF
    (fixed_override_sound _ _ _ _ _ _ BindA BindingR ValueBase)
    (fixed_override_sound _ _ _ _ _ _ BindB BindingN ValueSlot)
    SepAB IdsA IdsB IdsF AttachA AttachB AttachF ContractA MB0 RunA RunB RunF)
    as [view [Hview Hrel]].
  exists memory, view; split; [exact Pipeline|split; [exact Hview|]].
  destruct (inplace || keep).
  - eapply byte_memory_equiv_trans; [exact Left|eapply byte_memory_equiv_trans; [exact Hrel|exact Right]].
  - intros id Hne; eapply allocation_agree_trans; [exact (Left id)|].
    eapply allocation_agree_trans; [exact (Hrel id Hne)|exact (Right id)].
Qed.
