(** * Multi-consumer guarded producer inlining (form F3g, #1638 part 2).

    The rewrite [[A; S1; ...; Sm] -> [S1'; ...; Sm']] drops a flat producer
    [A] and its intermediate [T] in one step. Every stage [Si] of the window
    that reads [T] (a consumer) is replaced by a fused stage [Si'] that the
    F3g check [guard_fusable] relates to the pair [A; Si]: [Si] with [A]'s
    body inlined, behind the signed guard [e < N], at every load of [T].
    Every other stage of the window is kept unchanged. It must not load [T].
    No stage of the fused window may store into [T] or into an allocation
    [A] loads, and no stage after the window may load [T]. [T] must be an
    internal buffer.

    [program_inline_multi_check_sound]: every serial outcome of the
    rewritten pipeline is the outcome of the original pipeline on every
    allocation except the internal ones ([bitwise-outside/v1]). After the
    rewrite nothing writes [T], and the guarded else branches still read it:
    they read the words [A] never wrote, so the original consumers read the
    same words. [T] stays an unconstrained internal parameter, exactly as for
    the two-stage F3g drop. No premise, no numerical foundation: serial
    source semantics only. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory NormalizedStructured
  NormalizedDeclarations StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence MemoryTotality FiniteMemory KernelArguments
  LaunchContext SerialInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.contract Require Import SourceGuarantee.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.InitializationEvidence execution.StoreViewFrame memory.InitializedCallerTransport.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexTransport SameIndexIteration SameIndexForm
  InlineGuardForm InlineGuardAt InlineRangeFacts InlineRangeAt.
From Kcert.Framework Require Import SourceApi SourceLaunch SourcePipeline SourcePipelineFusion SourcePipelineChain
  SourcePipelineInlineGuard SourcePipelineScaledFusion SourcePipelineInlineRange ProgramSession.
From Kcert.Core Require Import ProgramCheck.
Import ListNotations.

(** ** The check *)
Definition inline_step_fused target
    (step:source_pipeline_component target * option (source_pipeline_component target)) :=
  match snd step with Some f => f | None => fst step end.

Definition component_stores_separated_fromb target (seps:list (nat*nat)) (protect:list nat)
    (c:source_pipeline_component target) : bool :=
  component_views_memrefb target c &&
  match component_store_pipeline_args target c with
  | Some writes => arg_lists_separatedb seps protect writes
  | None => false
  end.

Definition inline_stepb target (cA:source_pipeline_component target) (pT k:nat) (loadsA:list nat)
    (seps:list (nat*nat)) (slots:list (nat*nat*Z*Z))
    (step:source_pipeline_component target * option (source_pipeline_component target)) : bool :=
  match step with
  | (c, Some f) =>
      match guard_fusable target cA c f with
      | Some plan => Nat.eqb (gp_positionT plan) pT && component_stores_separated_fromb target seps (k :: loadsA) f
      | None =>
          match range_fusable target cA c f slots with
          | Some (plan, _) => Nat.eqb (gp_positionT plan) pT && component_stores_separated_fromb target seps (k :: loadsA) f
          | None => false
          end
      end
  | (c, None) =>
      component_loads_separated_fromb target seps [k] c && component_stores_separated_fromb target seps (k :: loadsA) c
  end.

(** The slot facts a ranged consumer relies on ([range_fusable]); none for any other step. *)
Definition inline_step_slots target (cA:source_pipeline_component target) (slots:list (nat*nat*Z*Z))
    (step:source_pipeline_component target * option (source_pipeline_component target)) : list (nat*nat*Z*Z) :=
  match step with
  | (c, Some f) =>
      match guard_fusable target cA c f with
      | Some _ => []
      | None => match range_fusable target cA c f slots with Some (_, used) => used | None => [] end
      end
  | (_, None) => []
  end.

(** The premise of the rewrite: [scaled_slots_hold] of these slot facts at the pipeline's values. *)
Definition program_inline_multi_slots target (cA:source_pipeline_component target) (slots:list (nat*nat*Z*Z))
    (steps:list (source_pipeline_component target * option (source_pipeline_component target))) :=
  flat_map (inline_step_slots target cA slots) steps.

Lemma scaled_slots_hold_app : forall a b values,
  scaled_slots_hold (a ++ b) values -> scaled_slots_hold a values /\ scaled_slots_hold b values.
Proof.
  intros a b values H; split; intros s bs st u I; apply H; apply in_or_app; [left|right]; exact I.
Qed.

(** [pT] is the position of [T] among [A]'s parameters (chosen by the untrusted caller, checked here).
    [slots] is the pipeline's scaled-argument table ([scaled_slot_bounds]). *)
Definition program_inline_multi_check target (cA:source_pipeline_component target)
    (steps:list (source_pipeline_component target * option (source_pipeline_component target)))
    (later:list (source_pipeline_component target)) (internal_args:list nat) (seps:list (nat*nat)) (pT:nat)
    (slots:list (nat*nat*Z*Z)) : bool :=
  component_views_memrefb target cA &&
  match nth_error (pipeline_arguments _ cA) pT, component_load_pipeline_args target cA,
        component_store_pipeline_args target cA with
  | Some (PipelineArgument k), Some loadsA, Some storesA =>
      existsb (Nat.eqb k) internal_args &&
      negb (Nat.eqb (List.length storesA) 0) && forallb (Nat.eqb k) storesA &&
      forallb (inline_stepb target cA pT k loadsA seps slots) steps &&
      forallb (component_loads_separated_fromb target seps [k]) later
  | _, _, _ => false
  end.

(** ** Helpers *)
Lemma fusion_load_views_flat : forall prefix lower upper step induction view value body v,
  In v (fusion_load_views body) ->
  In v (ProgramSession.region_load_views
    (flat_region prefix lower upper step induction (store_region view value induction body))).
Proof.
  intros prefix lower upper step induction view value body v Hin.
  unfold flat_region.
  induction prefix as [|i rest IH]; cbn [fold_right].
  - cbn [ProgramSession.region_load_views ProgramSession.instruction_load_views].
    rewrite app_nil_r.
    unfold store_region; induction body as [|j more IHb]; [contradiction|].
    cbn [fold_right ProgramSession.region_load_views]; cbn [fusion_load_views flat_map] in Hin.
    apply in_app_or in Hin as [Here|There]; apply in_or_app; [left|right; exact (IHb There)].
    destruct j; cbn in Here |- *; try contradiction; exact Here.
  - cbn [ProgramSession.region_load_views]; apply in_or_app; right; exact IH.
Qed.

Lemma source_pipeline_outcome_extension : forall target components values entries memory,
  source_pipeline_callers target components values entries ->
  source_pipeline_outcome target false components values entries memory ->
  memory_initialized_extension (listed_memory entries) memory.
Proof.
  intros target components values entries memory Callers Out.
  induction Out as [entries memory End|c rest args following entries middle memory First Rest IH].
  - apply initialized_extension_equiv; exact End.
  - destruct Callers as [C RestC].
    pose proof (pipeline_original_initialized_extension _ _ _ _ _ C First) as Ext.
    eapply memory_initialized_extension_trans; [exact Ext|].
    eapply memory_initialized_extension_trans;
      [apply initialized_extension_equiv, byte_memory_equiv_sym, refreshed_memory_equiv; exact Ext|].
    apply IH; eapply pipeline_callers_refresh; eassumption.
Qed.

Lemma source_pipeline_arguments_cons_inv : forall target (c:source_pipeline_component target) rest values v,
  source_pipeline_arguments target (c :: rest) values = Some v ->
  exists a v', bind_pipeline_arguments (pipeline_arguments _ c) values = Some a /\
    source_pipeline_arguments target rest values = Some v' /\ v = a :: v'.
Proof.
  intros target c rest values v H; cbn [source_pipeline_arguments] in H.
  destruct (bind_pipeline_arguments (pipeline_arguments _ c) values) as [a|]; [|discriminate].
  destruct (source_pipeline_arguments target rest values) as [v'|]; [|discriminate].
  injection H as <-; exists a, v'; auto.
Qed.

Lemma pipeline_arg_allocations_single : forall values k d,
  argument_view values k = Some d -> pipeline_arg_allocations values [k] = [view_allocation d].
Proof. intros values k d H; cbn; rewrite H; reflexivity. Qed.

(** A stage whose stores are separated from [protect] keeps every allocation of [protect]. *)
Lemma stores_separated_frame : forall target c values a entries memory seps protect,
  Forall (argument_separation values) seps ->
  component_stores_separated_fromb target seps protect c = true ->
  bind_pipeline_arguments (pipeline_arguments _ c) values = Some a ->
  pipeline_component_callers target c a entries ->
  pipeline_component_outcome target false c a entries memory ->
  memory_headers_match (listed_memory entries) memory /\
  forall id, In id (pipeline_arg_allocations values protect) -> allocation_agree (listed_memory entries) memory id.
Proof.
  intros target c values a entries memory seps protect Hseps Hchk Hba C Out.
  unfold component_stores_separated_fromb in Hchk; apply Bool.andb_true_iff in Hchk as [Hmem Hsep].
  pose proof Hmem as Hmem'; unfold component_views_memrefb in Hmem'; apply Bool.andb_true_iff in Hmem' as [Hms _].
  destruct (component_store_pipeline_args target c) as [writes|] eqn:Ew; [|discriminate].
  assert (W : stage_writes_within target c a (fun id => In id (pipeline_arg_allocations values writes))).
  { intros att Hatt v Hv.
    eapply component_views_bound_to_allocs; [exact C|exact Hba|exact Ew|exact Hms|exact Hatt|exact Hv]. }
  destruct (component_write_frame _ _ _ _ _ _ C W Out) as [Hh Hag].
  split; [exact Hh|].
  intros id Hin; apply Hag.
  exact (arg_lists_separated_allocs _ _ _ _ Hseps Hsep _ Hin).
Qed.

(** ** The window invariant *)
Section Window.
Variable target : baseline_target.
Variables (cA:source_pipeline_component target) (pT k:nat) (loadsA:list nat) (seps:list (nat*nat)).
Variables (values aA:list runtime_binding) (mid:list allocation_entry) (argumentsA:list kernel_argument).
Variables (fuelA:nat) (finalA:byte_memory) (dT:memref_descriptor).
Let kA := pipeline_component_kernel target cA.
Let M0 := listed_memory mid.
Let Tal := view_allocation dT.
Let LAP := pipeline_arg_allocations values loadsA.
Hypothesis Seps : Forall (argument_separation values) seps.
Hypothesis BindA : bind_pipeline_arguments (pipeline_arguments _ cA) values = Some aA.
Hypothesis PosT : nth_error (pipeline_arguments _ cA) pT = Some (PipelineArgument k).
Hypothesis ViewT : argument_view values k = Some dT.
Hypothesis CallerA : pipeline_component_callers target cA aA mid.
Hypothesis MemA : component_views_memrefb target cA = true.
Hypothesis LoadsA : component_load_pipeline_args target cA = Some loadsA.
Hypothesis IdsA : NoDup (map fst (decoded_function_parameters kA)).
Hypothesis AttachA : attach_arguments (decoded_function_parameters kA) aA = Returned argumentsA.
Hypothesis ContractA : input_contract_valid (source_contract_index target) (source_contract_memory target)
  (map snd (decoded_function_parameters kA)) (session_schema _ (pipeline_session _ cA)) aA mid.
Hypothesis RunA : eval_region_in_context fuelA (source_contract_index target) (source_contract_memory target)
  (PhysicalContext (baseline_launch (selected_contract target)) serial_launch_context) ReturnExit []
  (decoded_body (decoded_function_region kA)) (argument_environment argumentsA) M0 = Returned ([], finalA).

Definition window_memory (mO mF:byte_memory) : Prop :=
  memory_headers_match mO mF /\
  (forall id, id <> Tal -> allocation_agree mO mF id) /\
  allocation_agree mO finalA Tal /\
  allocation_agree mF M0 Tal /\
  (forall id, In id LAP -> allocation_agree mF M0 id).

Lemma window_memory_equiv : forall mO mF mO' mF',
  window_memory mO mF -> byte_memory_equiv mO mO' -> byte_memory_equiv mF mF' -> window_memory mO' mF'.
Proof.
  intros mO mF mO' mF' [H [O [T [F L]]]] EO EF; split; [|split; [|split; [|split]]].
  - eapply memory_headers_match_trans; [apply memory_headers_match_sym, memory_headers_match_of_equiv; exact EO|].
    eapply memory_headers_match_trans; [exact H|apply memory_headers_match_of_equiv; exact EF].
  - intros id D; eapply allocation_agree_trans; [apply allocation_agree_sym; exact (EO id)|].
    eapply allocation_agree_trans; [exact (O id D)|exact (EF id)].
  - eapply allocation_agree_trans; [apply allocation_agree_sym; exact (EO Tal)|exact T].
  - eapply allocation_agree_trans; [apply allocation_agree_sym; exact (EF Tal)|exact F].
  - intros id I; eapply allocation_agree_trans; [apply allocation_agree_sym; exact (EF id)|exact (L id I)].
Qed.

Lemma bind_view_T : argument_view aA pT = Some dT.
Proof.
  pose proof (bind_pipeline_arguments_nth _ _ _ _ _ BindA PosT) as N.
  cbn [pipeline_argument_value] in N; unfold argument_view in ViewT |- *; rewrite N; exact ViewT.
Qed.

Lemma protect_allocations : pipeline_arg_allocations values (k :: loadsA) = Tal :: LAP.
Proof. cbn; rewrite ViewT; reflexivity. Qed.

(** One consumer: [c] in the original pipeline, [f] in the rewritten one. *)
Lemma window_consumer : forall c f plan argsC argsF eO eF mF,
  guard_fusable target cA c f = Some plan -> gp_positionT plan = pT ->
  component_stores_separated_fromb target seps (k :: loadsA) f = true ->
  bind_pipeline_arguments (pipeline_arguments _ c) values = Some argsC ->
  bind_pipeline_arguments (pipeline_arguments _ f) values = Some argsF ->
  pipeline_component_callers target c argsC eO ->
  pipeline_component_callers target f argsF eF ->
  window_memory (listed_memory eO) (listed_memory eF) ->
  pipeline_component_outcome target false f argsF eF mF ->
  exists mO, pipeline_component_outcome target false c argsC eO mO /\ window_memory mO mF.
Proof.
  intros c f plan argsC argsF eO eF mF Fusable Pos Stores BindC BindF CallerC CallerF Inv OutF.
  unfold guard_fusable in Fusable.
  destruct (pipeline_arguments_eqb (pipeline_arguments _ f) (pipeline_arguments _ cA ++ pipeline_arguments _ c))
    eqn:Bindings; [|discriminate]; apply pipeline_arguments_eqb_sound in Bindings.
  assert (ArgsF : argsF = aA ++ argsC).
  { rewrite Bindings, bind_pipeline_arguments_app, BindA, BindC in BindF; injection BindF as <-; reflexivity. }
  subst argsF.
  destruct (source_stage_outcome_exists _ _ _ _ _ _ CallerC) as [mO OutC].
  exists mO; split; [exact OutC|].
  destruct (pipeline_component_run _ _ _ _ CallerC)
    as [argumentsC [fuelC [finalC [IdsC [AttachC [_ [Context [RunC [ExtC OutCF]]]]]]]]].
  destruct (pipeline_component_run _ _ _ _ CallerF)
    as [argumentsF [fuelF [finalF [IdsF [AttachF [ContractF [_ [RunF [ExtF OutFF]]]]]]]]].
  destruct ContractF as [_ [_ [_ [_ [_ [_ Separations]]]]]].
  assert (Linked : forall p q, pipeline_linked (pipeline_arguments _ cA) (pipeline_arguments _ c) p q = true ->
    nth_error aA p = nth_error argsC q).
  { intros p q Link; unfold pipeline_linked in Link.
    destruct (nth_error (pipeline_arguments _ cA) p) as [a|] eqn:BA; [|discriminate].
    destruct (nth_error (pipeline_arguments _ c) q) as [b|] eqn:BB; [|discriminate].
    apply pipeline_argument_eqb_sound in Link; subst b.
    rewrite (bind_pipeline_arguments_nth _ _ _ _ _ BindA BA), (bind_pipeline_arguments_nth _ _ _ _ _ BindC BB).
    reflexivity. }
  pose proof Fusable as Guard.
  (* the producer's loads *)
  assert (HL : forall view b d, In view (fusion_load_views (sl_body (gp_A plan))) ->
    argument_environment argumentsA view = Some b -> runtime_view_layout b = Some d ->
    allocation_agree (listed_memory eF) M0 (view_allocation d)).
  { intros view b d Member Env Layout.
    revert Fusable; unfold guard_check.
    destruct (guard_extract _ _ _ _ _ _ _) as [found|] eqn:Extract; [|discriminate].
    destruct (guard_checkb _ _ _ _ _ _ found); [|discriminate].
    intros E; injection E as <-.
    destruct (guard_extract_sound _ _ _ _ _ _ _ _ Extract) as [Desc _].
    apply describe_store_loop_sound in Desc.
    assert (InRegion : In view (ProgramSession.region_load_views (decoded_body (decoded_function_region kA)))).
    { unfold kA; rewrite Desc; apply fusion_load_views_flat; exact Member. }
    pose proof MemA as MemA'; unfold component_views_memrefb in MemA'; apply Bool.andb_true_iff in MemA' as [_ Hml].
    destruct (component_views_bound_to_allocs _ _ _ _ _ _ _ CallerA BindA LoadsA Hml argumentsA AttachA view InRegion)
      as [b' [d' [Env' [Layout' In']]]].
    rewrite Env in Env'; injection Env' as <-; rewrite Layout in Layout'; injection Layout' as <-.
    destruct Inv as [_ [_ [_ [_ L]]]]; exact (L _ In'). }
  assert (HB : forall d, argument_view aA (gp_positionT plan) = Some d ->
    (forall id, id <> view_allocation d -> allocation_agree (listed_memory eO) (listed_memory eF) id) /\
    allocation_agree (listed_memory eO) finalA (view_allocation d) /\ allocation_agree (listed_memory eF) M0 (view_allocation d)).
  { intros d Vd; rewrite Pos, bind_view_T in Vd; injection Vd as <-.
    destruct Inv as [_ [O [T [F _]]]]; split; [exact O|split; [exact T|exact F]]. }
  destruct (guard_kernel_fusion_at _ _ _ _ _ _ _ _ _ _ _ _ plan aA argsC argumentsA argumentsC argumentsF mid
    fuelA fuelC fuelF M0 (listed_memory eO) (listed_memory eF) [] [] [] finalA finalC finalF
    Context Guard Linked IdsA IdsC IdsF AttachA AttachC AttachF ContractA Separations HB HL RunA RunC RunF)
    as [view [View [Outside AgreeT]]].
  rewrite Pos, bind_view_T in View; injection View as <-.
  assert (EO : byte_memory_equiv finalC mO).
  { eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym, caller_result_extension; exact ExtC|exact (OutCF _ OutC)]. }
  assert (EF : byte_memory_equiv finalF mF).
  { eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym, caller_result_extension; exact ExtF|exact (OutFF _ OutF)]. }
  destruct (stores_separated_frame _ _ _ _ _ _ _ _ Seps Stores BindF CallerF OutF) as [_ FrameF].
  rewrite protect_allocations in FrameF.
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ CallerC OutC) as ExtO.
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ CallerF OutF) as ExtF'.
  destruct Inv as [H [_ [_ [F L]]]].
  split; [|split; [|split; [|split]]].
  - eapply memory_headers_match_trans; [apply memory_headers_match_sym, memory_headers_match_of_extension; exact ExtO|].
    eapply memory_headers_match_trans; [exact H|apply memory_headers_match_of_extension; exact ExtF'].
  - intros id D; eapply allocation_agree_trans; [apply allocation_agree_sym; exact (EO id)|].
    eapply allocation_agree_trans; [exact (Outside id D)|exact (EF id)].
  - eapply allocation_agree_trans; [apply allocation_agree_sym; exact (EO Tal)|exact AgreeT].
  - eapply allocation_agree_trans; [apply allocation_agree_sym; exact (FrameF Tal (or_introl eq_refl))|exact F].
  - intros id I; eapply allocation_agree_trans; [apply allocation_agree_sym; exact (FrameF id (or_intror I))|exact (L id I)].
Qed.

(** One ranged consumer: [f] is [c] with [A]'s body inlined, unguarded ([range_fusable]). *)
Lemma window_consumer_range : forall slots c f plan used argsC argsF eO eF mF,
  range_fusable target cA c f slots = Some (plan, used) -> scaled_slots_hold used values -> gp_positionT plan = pT ->
  component_stores_separated_fromb target seps (k :: loadsA) f = true ->
  bind_pipeline_arguments (pipeline_arguments _ c) values = Some argsC ->
  bind_pipeline_arguments (pipeline_arguments _ f) values = Some argsF ->
  pipeline_component_callers target c argsC eO ->
  pipeline_component_callers target f argsF eF ->
  window_memory (listed_memory eO) (listed_memory eF) ->
  pipeline_component_outcome target false f argsF eF mF ->
  exists mO, pipeline_component_outcome target false c argsC eO mO /\ window_memory mO mF.
Proof.
  intros slots c f plan used argsC argsF eO eF mF Fusable Hold Pos Stores BindC BindF CallerC CallerF Inv OutF.
  destruct (pipeline_component_run _ _ _ _ CallerC)
    as [argumentsC [fuelC [finalC [IdsC [AttachC [_ [Context [RunC [ExtC OutCF]]]]]]]]].
  destruct (range_fusable_instance _ _ _ _ _ _ _ values aA argsC argumentsC Fusable Hold BindA BindC IdsC AttachC)
    as [Bindings [U [v [PN [facts [Check [RV [Small [ValN Facts]]]]]]]]].
  assert (ArgsF : argsF = aA ++ argsC).
  { rewrite Bindings, bind_pipeline_arguments_app, BindA, BindC in BindF; injection BindF as <-; reflexivity. }
  subst argsF.
  destruct (source_stage_outcome_exists _ _ _ _ _ _ CallerC) as [mO OutC].
  exists mO; split; [exact OutC|].
  destruct (pipeline_component_run _ _ _ _ CallerF)
    as [argumentsF [fuelF [finalF [IdsF [AttachF [ContractF [_ [RunF [ExtF OutFF]]]]]]]]].
  destruct ContractF as [_ [_ [_ [_ [_ [_ Separations]]]]]].
  assert (Linked : forall p q, pipeline_linked (pipeline_arguments _ cA) (pipeline_arguments _ c) p q = true ->
    nth_error aA p = nth_error argsC q).
  { intros p q Link; unfold pipeline_linked in Link.
    destruct (nth_error (pipeline_arguments _ cA) p) as [a|] eqn:BA; [|discriminate].
    destruct (nth_error (pipeline_arguments _ c) q) as [b|] eqn:BB; [|discriminate].
    apply pipeline_argument_eqb_sound in Link; subst b.
    rewrite (bind_pipeline_arguments_nth _ _ _ _ _ BindA BA), (bind_pipeline_arguments_nth _ _ _ _ _ BindC BB).
    reflexivity. }
  pose proof Check as Ranged.
  (* the producer's loads *)
  assert (HL : forall view b d, In view (fusion_load_views (sl_body (gp_A plan))) ->
    argument_environment argumentsA view = Some b -> runtime_view_layout b = Some d ->
    allocation_agree (listed_memory eF) M0 (view_allocation d)).
  { intros view b d Member Env Layout.
    revert Check; unfold range_check.
    destruct (range_extract _ _ _ _ _ _ _) as [found|] eqn:Extract; [|discriminate].
    destruct (range_checkb _ _ _ _ _ _ _ _ _ _ found); [|discriminate].
    intros E; injection E as <-.
    destruct (range_extract_sound _ _ _ _ _ _ _ _ Extract) as [Desc _].
    apply describe_store_loop_sound in Desc.
    assert (InRegion : In view (ProgramSession.region_load_views (decoded_body (decoded_function_region kA)))).
    { unfold kA; rewrite Desc; apply fusion_load_views_flat; exact Member. }
    pose proof MemA as MemA'; unfold component_views_memrefb in MemA'; apply Bool.andb_true_iff in MemA' as [_ Hml].
    destruct (component_views_bound_to_allocs _ _ _ _ _ _ _ CallerA BindA LoadsA Hml argumentsA AttachA view InRegion)
      as [b' [d' [Env' [Layout' In']]]].
    rewrite Env in Env'; injection Env' as <-; rewrite Layout in Layout'; injection Layout' as <-.
    destruct Inv as [_ [_ [_ [_ L]]]]; exact (L _ In'). }
  assert (HB : forall d, argument_view aA (gp_positionT plan) = Some d ->
    (forall id, id <> view_allocation d -> allocation_agree (listed_memory eO) (listed_memory eF) id) /\
    allocation_agree (listed_memory eO) finalA (view_allocation d)).
  { intros d Vd; rewrite Pos, bind_view_T in Vd; injection Vd as <-.
    destruct Inv as [_ [O [T _]]]; split; [exact O|exact T]. }
  destruct (range_kernel_fusion_at _ _ _ _ _ _ _ _ _ _ _ _ U v PN facts plan aA argsC argumentsA argumentsC argumentsF mid
    fuelA fuelC fuelF M0 (listed_memory eO) (listed_memory eF) [] [] [] finalA finalC finalF
    Context Ranged RV Small ValN Facts Linked IdsA IdsC IdsF AttachA AttachC AttachF ContractA Separations HB HL RunA RunC RunF)
    as [view [View [Outside AgreeT]]].
  rewrite Pos, bind_view_T in View; injection View as <-.
  assert (EO : byte_memory_equiv finalC mO).
  { eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym, caller_result_extension; exact ExtC|exact (OutCF _ OutC)]. }
  assert (EF : byte_memory_equiv finalF mF).
  { eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym, caller_result_extension; exact ExtF|exact (OutFF _ OutF)]. }
  destruct (stores_separated_frame _ _ _ _ _ _ _ _ Seps Stores BindF CallerF OutF) as [_ FrameF].
  rewrite protect_allocations in FrameF.
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ CallerC OutC) as ExtO.
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ CallerF OutF) as ExtF'.
  destruct Inv as [H [_ [_ [F L]]]].
  split; [|split; [|split; [|split]]].
  - eapply memory_headers_match_trans; [apply memory_headers_match_sym, memory_headers_match_of_extension; exact ExtO|].
    eapply memory_headers_match_trans; [exact H|apply memory_headers_match_of_extension; exact ExtF'].
  - intros id D; eapply allocation_agree_trans; [apply allocation_agree_sym; exact (EO id)|].
    eapply allocation_agree_trans; [exact (Outside id D)|exact (EF id)].
  - eapply allocation_agree_trans; [apply allocation_agree_sym; exact (EO Tal)|exact AgreeT].
  - eapply allocation_agree_trans; [apply allocation_agree_sym; exact (FrameF Tal (or_introl eq_refl))|exact F].
  - intros id I; eapply allocation_agree_trans; [apply allocation_agree_sym; exact (FrameF id (or_intror I))|exact (L id I)].
Qed.

(** One kept stage: it does not load [T] and stores neither into [T] nor into [A]'s loads. *)
Lemma window_kept : forall c argsC eO eF mF,
  component_loads_separated_fromb target seps [k] c = true ->
  component_stores_separated_fromb target seps (k :: loadsA) c = true ->
  bind_pipeline_arguments (pipeline_arguments _ c) values = Some argsC ->
  pipeline_component_callers target c argsC eO ->
  pipeline_component_callers target c argsC eF ->
  entries_shape eO eF ->
  window_memory (listed_memory eO) (listed_memory eF) ->
  pipeline_component_outcome target false c argsC eF mF ->
  exists mO, pipeline_component_outcome target false c argsC eO mO /\ window_memory mO mF.
Proof.
  intros c argsC eO eF mF Loads Stores BindC CallerO CallerF Shape Inv OutF.
  assert (Avoid : stage_loads_avoid target c argsC (fun id => In id (pipeline_arg_allocations values [k]))).
  { assert (Args : source_pipeline_arguments target [c] values = Some [argsC]) by (cbn; rewrite BindC; reflexivity).
    pose proof (pipeline_loads_avoid_from_sep target [c] values [argsC] eF seps [k] Seps Args (conj CallerF I)
      ltac:(cbn; rewrite Loads; reflexivity)) as [A _]; exact A. }
  rewrite (pipeline_arg_allocations_single _ _ _ ViewT) in Avoid.
  destruct Inv as [H [O [T [F L]]]].
  assert (Equiv : entries_equiv_outside (fun id => In id [Tal]) eF eO).
  { split; [apply entries_shape_sym; exact Shape|split; [apply memory_headers_match_sym; exact H|]].
    intros id N; apply allocation_agree_sym, O; intro E; apply N; left; symmetry; exact E. }
  destruct (component_outcome_transport_outside _ _ _ _ _ _ _ CallerF CallerO Avoid Equiv OutF) as [mO [OutO [HM AG]]].
  exists mO; split; [exact OutO|].
  destruct (stores_separated_frame _ _ _ _ _ _ _ _ Seps Stores BindC CallerO OutO) as [_ FrameO].
  destruct (stores_separated_frame _ _ _ _ _ _ _ _ Seps Stores BindC CallerF OutF) as [_ FrameF].
  rewrite protect_allocations in FrameO, FrameF.
  split; [apply memory_headers_match_sym; exact HM|split; [|split; [|split]]].
  - intros id D; apply allocation_agree_sym, AG; intros [E|[]]; apply D; symmetry; exact E.
  - eapply allocation_agree_trans; [apply allocation_agree_sym; exact (FrameO Tal (or_introl eq_refl))|exact T].
  - eapply allocation_agree_trans; [apply allocation_agree_sym; exact (FrameF Tal (or_introl eq_refl))|exact F].
  - intros id I; eapply allocation_agree_trans; [apply allocation_agree_sym; exact (FrameF id (or_intror I))|exact (L id I)].
Qed.

Lemma window_refines : forall slots steps vo vf eO eF mF,
  forallb (inline_stepb target cA pT k loadsA seps slots) steps = true ->
  scaled_slots_hold (program_inline_multi_slots target cA slots steps) values ->
  source_pipeline_arguments target (map fst steps) values = Some vo ->
  source_pipeline_arguments target (map (inline_step_fused target) steps) values = Some vf ->
  source_pipeline_callers target (map fst steps) vo eO ->
  source_pipeline_callers target (map (inline_step_fused target) steps) vf eF ->
  entries_shape eO eF ->
  window_memory (listed_memory eO) (listed_memory eF) ->
  source_pipeline_outcome target false (map (inline_step_fused target) steps) vf eF mF ->
  exists mO, source_pipeline_outcome target false (map fst steps) vo eO mO /\ window_memory mO mF.
Proof.
  intros slots; induction steps as [|[c fo] rest IH]; intros vo vf eO eF mF Check Hold ArgsO ArgsF CallersO CallersF Shape Inv OutF.
  - cbn in ArgsO, ArgsF; injection ArgsO as <-; injection ArgsF as <-.
    inversion OutF as [? ? End|]; subst.
    exists (listed_memory eO); split; [apply SourcePipelineEnd, byte_memory_equiv_refl|].
    eapply window_memory_equiv; [exact Inv|apply byte_memory_equiv_refl|exact End].
  - cbn [forallb] in Check; apply Bool.andb_true_iff in Check as [Step Rest].
    unfold program_inline_multi_slots in Hold; cbn [flat_map] in Hold.
    apply scaled_slots_hold_app in Hold as [HoldStep HoldRest].
    cbn [map fst] in ArgsO, ArgsF.
    destruct (source_pipeline_arguments_cons_inv _ _ _ _ _ ArgsO) as [argsC [voR [BindC [ArgsOR ->]]]].
    destruct (source_pipeline_arguments_cons_inv _ _ _ _ _ ArgsF) as [argsF [vfR [BindF [ArgsFR ->]]]].
    cbn [map fst source_pipeline_callers] in CallersO, CallersF.
    destruct CallersO as [CO CORest]; destruct CallersF as [CF CFRest].
    cbn [map] in OutF; inversion OutF as [|? ? ? ? ? midF ? FirstF RestF]; subst.
    assert (StepRel : exists mO1, pipeline_component_outcome target false c argsC eO mO1 /\ window_memory mO1 midF).
    { destruct fo as [f|]; cbn [inline_step_fused fst snd] in BindF, CF, FirstF.
      - cbn [inline_stepb] in Step.
        cbn [inline_step_slots] in HoldStep.
        destruct (guard_fusable target cA c f) as [plan|] eqn:Fusable.
        + apply Bool.andb_true_iff in Step as [Pos Stores]; apply Nat.eqb_eq in Pos.
          exact (window_consumer c f plan argsC argsF eO eF midF Fusable Pos Stores BindC BindF CO CF Inv FirstF).
        + destruct (range_fusable target cA c f slots) as [[plan used]|] eqn:Ranged; [|discriminate].
          apply Bool.andb_true_iff in Step as [Pos Stores]; apply Nat.eqb_eq in Pos.
          exact (window_consumer_range slots c f plan used argsC argsF eO eF midF Ranged HoldStep Pos Stores
            BindC BindF CO CF Inv FirstF).
      - cbn [inline_stepb] in Step; apply Bool.andb_true_iff in Step as [Loads Stores].
        rewrite BindC in BindF; injection BindF as <-.
        exact (window_kept c argsC eO eF midF Loads Stores BindC CO CF Shape Inv FirstF). }
    destruct StepRel as [mO1 [FirstO Inv1]].
    pose proof (pipeline_original_initialized_extension _ _ _ _ _ CO FirstO) as ExtO.
    pose proof (pipeline_original_initialized_extension _ _ _ _ _ CF FirstF) as ExtF.
    destruct (IH voR vfR (refreshed_entries mO1 eO) (refreshed_entries midF eF) mF Rest HoldRest ArgsOR ArgsFR
      (pipeline_callers_refresh _ _ _ _ _ CORest ExtO) (pipeline_callers_refresh _ _ _ _ _ CFRest ExtF))
      as [mO [OutO InvO]].
    + eapply entries_shape_trans; [apply entries_shape_refresh|].
      eapply entries_shape_trans; [exact Shape|apply entries_shape_sym, entries_shape_refresh].
    + eapply window_memory_equiv; [exact Inv1| |];
        apply byte_memory_equiv_sym, refreshed_memory_equiv; assumption.
    + exact RestF.
    + exists mO; split; [cbn [map]; eapply SourcePipelineStep; eassumption|exact InvO].
Qed.
End Window.

(** ** The pipeline theorem *)
Theorem program_inline_multi_check_sound : forall target prefix cA steps suffix pT slots values vp aA vo vf vs
    internal_args seps entries m_fused,
  program_inline_multi_check target cA steps suffix internal_args seps pT slots = true ->
  scaled_slots_hold (program_inline_multi_slots target cA slots steps) values ->
  Forall (argument_separation values) seps ->
  List.length vp = List.length prefix ->
  bind_pipeline_arguments (pipeline_arguments _ cA) values = Some aA ->
  source_pipeline_arguments target (map fst steps) values = Some vo ->
  source_pipeline_arguments target (map (inline_step_fused target) steps) values = Some vf ->
  source_pipeline_arguments target suffix values = Some vs ->
  source_pipeline_callers target (prefix ++ cA :: map fst steps ++ suffix) (vp ++ aA :: vo ++ vs) entries ->
  source_pipeline_callers target (map (inline_step_fused target) steps) vf entries ->
  source_pipeline_outcome target false (prefix ++ map (inline_step_fused target) steps ++ suffix) (vp ++ vf ++ vs)
    entries m_fused ->
  exists m_orig,
    source_pipeline_outcome target false (prefix ++ cA :: map fst steps ++ suffix) (vp ++ aA :: vo ++ vs) entries m_orig /\
    byte_memory_equiv_outside_set (pipeline_arg_allocations values internal_args) m_orig m_fused.
Proof.
  intros target prefix cA steps suffix pT slots values vp aA vo vf vs internal_args seps entries m_fused
    Chk Hold Seps Hlen BindA ArgsO ArgsF ArgsS Callers CallersF OutFused.
  unfold program_inline_multi_check in Chk; apply Bool.andb_true_iff in Chk as [MemA Chk].
  destruct (nth_error (pipeline_arguments _ cA) pT) as [[k|z]|] eqn:PosT; try discriminate.
  destruct (component_load_pipeline_args target cA) as [loadsA|] eqn:LoadsA; [|discriminate].
  destruct (component_store_pipeline_args target cA) as [storesA|] eqn:StoresA; [|discriminate].
  repeat rewrite Bool.andb_true_iff in Chk; destruct Chk as [[[[Internal NonEmpty] StoresT] Steps] Later].
  pose proof (source_pipeline_arguments_length _ _ _ _ ArgsO) as LenO.
  pose proof (source_pipeline_arguments_length _ _ _ _ ArgsF) as LenF.
  destruct (source_pipeline_callers_app _ _ _ _ _ _ Hlen Callers) as [CPre [CA CRest]].
  destruct (source_pipeline_callers_app _ _ _ _ _ _ LenO CRest) as [CWinO CSuf].
  assert (CallersFused : source_pipeline_callers target (prefix ++ map (inline_step_fused target) steps ++ suffix)
    (vp ++ vf ++ vs) entries).
  { apply source_pipeline_callers_app_intro; [exact CPre|apply source_pipeline_callers_app_intro; assumption]. }
  destruct (source_pipeline_outcome_split _ _ _ _ _ _ _ Hlen CallersFused OutFused)
    as [mid [Shape [ExtPre [CTailF [OutPre OutTailF]]]]].
  destruct (source_pipeline_callers_app _ _ _ _ _ _ LenF CTailF) as [CWinFMid CSufMid].
  destruct (source_pipeline_outcome_split _ _ _ _ _ _ _ LenF CTailF OutTailF)
    as [mid2 [Shape2 [Ext2 [CSufMid2 [OutWinF OutSufF]]]]].
  (* the original stages' callers at [mid] *)
  assert (EqMid : entries_equiv (refreshed_entries (listed_memory mid) entries) mid)
    by (apply entries_shape_ext_equiv; assumption).
  assert (CAMid : pipeline_component_callers target cA aA mid).
  { pose proof (pipeline_callers_refresh target [cA] [aA] entries (listed_memory mid) (conj CA I) ExtPre) as [C' _].
    eapply component_callers_entries_equiv; [exact C'|exact EqMid]. }
  (* the producer at [mid] *)
  destruct (pipeline_component_run _ _ _ _ CAMid)
    as [argumentsA [fuelA [finalA [IdsA [AttachA [ContractA [_ [RunA [ExtA OutAF]]]]]]]]].
  destruct (source_stage_outcome_exists _ _ _ _ _ _ CAMid) as [mA OutA].
  pose proof (pipeline_original_initialized_extension _ _ _ _ _ CAMid OutA) as ExtAO.
  assert (EA : byte_memory_equiv finalA mA).
  { eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym, caller_result_extension; exact ExtA|exact (OutAF _ OutA)]. }
  (* the intermediate: [A]'s stores all bind [k] *)
  pose proof MemA as MemA'; unfold component_views_memrefb in MemA'; apply Bool.andb_true_iff in MemA' as [Hms _].
  assert (WritesA : stage_writes_within target cA aA (fun id => In id (pipeline_arg_allocations values storesA))).
  { intros att Hatt v Hv.
    eapply component_views_bound_to_allocs; [exact CAMid|exact BindA|exact StoresA|exact Hms|exact Hatt|exact Hv]. }
  assert (StoreK : forall id, In id (pipeline_arg_allocations values storesA) ->
    exists dT, argument_view values k = Some dT /\ view_allocation dT = id).
  { intros id I; destruct (pipeline_arg_allocations_spec _ _ _ I) as [k' [v [Ik [Vk Av]]]].
    rewrite forallb_forall in StoresT; specialize (StoresT k' Ik); apply Nat.eqb_eq in StoresT; subst k'.
    exists v; split; assumption. }
  destruct (argument_view values k) as [dT|] eqn:ViewT.
  2:{ (* [A] stores at least once, and every store binds [k]: [k] is a view *)
    exfalso.
    destruct storesA as [|s more]; [discriminate|].
    assert (Hv : exists v, In v (region_store_views (decoded_body (decoded_function_region
      (pipeline_component_kernel target cA))))).
    { pose proof StoresA as SA; unfold component_store_pipeline_args in SA; cbv zeta in SA.
      destruct (region_store_views _) as [|v more']; [cbn in SA; discriminate|exists v; left; reflexivity]. }
    destruct Hv as [v Hv].
    destruct (WritesA argumentsA AttachA v Hv) as [b [d [_ [_ I]]]].
    destruct (StoreK _ I) as [d' [V _]]; discriminate. }
  set (Tal := view_allocation dT).
  assert (FrameA : memory_agree_outside (fun id => id = Tal) (listed_memory mid) mA).
  { destruct (component_write_frame _ _ _ _ _ _ CAMid WritesA OutA) as [H Ag].
    split; [exact H|]; intros id N; apply Ag; intro I.
    destruct (StoreK id I) as [d [Vd Ad]]; injection Vd as <-; apply N; symmetry; exact Ad. }
  assert (TalInt : In Tal (pipeline_arg_allocations values internal_args)).
  { apply existsb_exists in Internal as [k' [Ik E]]; apply Nat.eqb_eq in E; subst k'.
    eapply pipeline_arg_allocations_in; eassumption. }
  (* the original window's callers *)
  assert (CWinOMid : source_pipeline_callers target (map fst steps) vo mid).
  { eapply source_pipeline_callers_equiv; [eapply pipeline_callers_refresh; [exact CWinO|exact ExtPre]|exact EqMid]. }
  assert (CSufO : source_pipeline_callers target suffix vs mid).
  { eapply source_pipeline_callers_equiv; [eapply pipeline_callers_refresh; [exact CSuf|exact ExtPre]|exact EqMid]. }
  set (eO0 := refreshed_entries mA mid).
  pose proof (pipeline_callers_refresh _ _ _ _ _ CWinOMid ExtAO) as CWinO0.
  assert (RefA : byte_memory_equiv (listed_memory eO0) mA) by (apply refreshed_memory_equiv; exact ExtAO).
  assert (Inv0 : window_memory loadsA values mid finalA dT (listed_memory eO0) (listed_memory mid)).
  { destruct FrameA as [HA AgA].
    split; [|split; [|split; [|split]]].
    - eapply memory_headers_match_trans; [apply memory_headers_match_of_equiv; exact RefA|apply memory_headers_match_sym; exact HA].
    - intros id D; eapply allocation_agree_trans; [exact (RefA id)|apply allocation_agree_sym, AgA; exact D].
    - eapply allocation_agree_trans; [exact (RefA Tal)|apply allocation_agree_sym; exact (EA Tal)].
    - apply allocation_agree_refl.
    - intros id _; apply allocation_agree_refl. }
  destruct (window_refines target cA pT k loadsA seps values aA mid argumentsA fuelA finalA dT
    Seps BindA PosT ViewT CAMid MemA LoadsA IdsA AttachA ContractA RunA
    slots steps vo vf eO0 mid (listed_memory mid2) Steps Hold ArgsO ArgsF CWinO0 CWinFMid (entries_shape_refresh _ _) Inv0 OutWinF)
    as [mWO [OutWinO InvW]].
  pose proof (source_pipeline_outcome_extension _ _ _ _ _ CWinO0 OutWinO) as ExtW.
  assert (ExtMidW : memory_initialized_extension (listed_memory mid) mWO).
  { eapply memory_initialized_extension_trans; [exact ExtAO|].
    eapply memory_initialized_extension_trans; [apply initialized_extension_equiv, byte_memory_equiv_sym; exact RefA|exact ExtW]. }
  (* the suffix *)
  pose proof (pipeline_loads_avoid_from_sep target suffix values vs mid2 seps [k] Seps ArgsS CSufMid2 Later) as AvoidSuf.
  rewrite (pipeline_arg_allocations_single _ _ _ ViewT) in AvoidSuf.
  assert (Tail : exists m, source_pipeline_outcome target false (cA :: map fst steps ++ suffix) (aA :: vo ++ vs) mid m /\
    memory_agree_outside (fun id => In id [Tal]) m_fused m).
  { destruct (pipeline_outcome_app target (map fst steps) vo eO0 mWO OutWinO suffix vs
      (fun m => memory_agree_outside (fun id => In id [Tal]) m_fused m)) as [m [OutWS P]].
    - intros e2 Shape2' Mem2.
      assert (CSufE2 : source_pipeline_callers target suffix vs e2).
      { eapply source_pipeline_callers_equiv; [eapply pipeline_callers_refresh; [exact CSufO|exact ExtMidW]|].
        split.
        - eapply entries_shape_trans; [apply entries_shape_refresh|].
          eapply entries_shape_trans; [apply entries_shape_sym, entries_shape_refresh|].
          apply entries_shape_sym; exact Shape2'.
        - eapply byte_memory_equiv_trans; [apply refreshed_memory_equiv; exact ExtMidW|apply byte_memory_equiv_sym; exact Mem2]. }
      assert (Equiv : entries_equiv_outside (fun id => In id [Tal]) mid2 e2).
      { destruct InvW as [HW [OW _]].
        split; [|split].
        - eapply entries_shape_trans; [exact Shape2|].
          eapply entries_shape_trans; [apply entries_shape_sym, entries_shape_refresh|apply entries_shape_sym; exact Shape2'].
        - eapply memory_headers_match_trans; [apply memory_headers_match_sym; exact HW|].
          apply memory_headers_match_sym, memory_headers_match_of_equiv; exact Mem2.
        - intros id N; eapply allocation_agree_trans; [apply allocation_agree_sym, OW|apply allocation_agree_sym; exact (Mem2 id)].
          intro E; apply N; left; symmetry; exact E. }
      exact (pipeline_outcome_transport_outside _ _ _ _ _ _ OutSufF CSufMid2 AvoidSuf e2 CSufE2 Equiv).
    - exists m; split; [eapply SourcePipelineStep; [exact OutA|exact OutWS]|exact P]. }
  destruct Tail as [m [OutTail AgTail]].
  eapply (pipeline_outcome_app _ prefix vp entries (listed_memory mid) OutPre (cA :: map fst steps ++ suffix) (aA :: vo ++ vs)
    (fun m' => byte_memory_equiv_outside_set (pipeline_arg_allocations values internal_args) m' m_fused)).
  intros e HeShape HeMem.
  assert (HeEquiv : entries_equiv mid e).
  { split; [eapply entries_shape_trans; [exact Shape|apply entries_shape_sym; exact HeShape]|apply byte_memory_equiv_sym; exact HeMem]. }
  assert (CTailO : source_pipeline_callers target (cA :: map fst steps ++ suffix) (aA :: vo ++ vs) mid).
  { split; [exact CAMid|apply source_pipeline_callers_app_intro; assumption]. }
  destruct (pipeline_outcome_transport _ _ _ mid m OutTail CTailO e HeEquiv) as [m' [Out' Eq']].
  exists m'; split; [exact Out'|].
  intros id NotInt.
  eapply allocation_agree_trans; [apply allocation_agree_sym; exact (Eq' id)|].
  apply allocation_agree_sym; destruct AgTail as [_ AgT]; apply AgT.
  intros [E|[]]; apply NotInt; rewrite <- E; exact TalInt.
Qed.
