(** * Dropping an unused stage parameter (#1638 part 2).

    The rewrite [[S1; ...; Sn] -> [S1'; ...; Sn']] removes every binding of one pipeline argument
    [k] (an internal buffer): each stage that binds [k] at some positions is replaced by a stage
    [Si'] with the same decoded body whose parameters and pipeline bindings are [Si]'s without those
    positions; every other stage is kept and must not bind [k]. The check
    [drop_componentb] requires the body to be equal, the dropped parameters' identities to occur
    nowhere in the body ([region_support]), and the body to be a scoped identity renaming of itself
    over that support ([certify_scoped_structured_region]).

    [program_drop_param_check_sound]: every serial outcome of the rewritten pipeline is byte-equal
    to an outcome of the original pipeline ([bitwise/v1]). After the rewrite no stage binds [k],
    so the launch glue no longer reserves its allocation. No premise, no numerical foundation:
    serial source semantics only. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StaticTypes NormalizedStructured
  NormalizedDeclarations StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref MemoryEquivalence MemoryTotality FiniteMemory KernelArguments
  LaunchContext SerialInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import memory.InitializedCallerTransport.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming StructuredFuelMonotonicity StructuredEquality.
From Kcert.Framework Require Import SourceApi SourceLaunch SourcePipeline SourcePipelineFusion SourcePipelineChain.
From Kcert.Core Require Import ProgramInlineMulti.
Import ListNotations.

(** ** Masks *)
Fixpoint mask {A} (keep:list bool) (l:list A) : list A :=
  match keep, l with
  | b :: ks, x :: xs => if b then x :: mask ks xs else mask ks xs
  | _, _ => []
  end.

Lemma mask_map : forall {A B} (f:A->B) keep l, mask keep (map f l) = map f (mask keep l).
Proof.
  intros A B f keep; induction keep as [|b ks IH]; intros [|x xs]; cbn; try reflexivity.
  destruct b; cbn; rewrite IH; reflexivity.
Qed.

Lemma bind_mask : forall keep bindings values args,
  length keep = length bindings ->
  bind_pipeline_arguments bindings values = Some args ->
  bind_pipeline_arguments (mask keep bindings) values = Some (mask keep args).
Proof.
  intros keep; induction keep as [|b ks IH]; intros [|x xs] values args Len Bind; cbn in Len; try discriminate.
  - injection Bind as <-; reflexivity.
  - cbn [bind_pipeline_arguments] in Bind.
    destruct (match x with PipelineArgument p => nth_error values p | PipelineIndex z => Some (ScalarBinding (Bits Index z)) end)
      as [v|] eqn:V; [|discriminate].
    destruct (bind_pipeline_arguments xs values) as [rest|] eqn:Rest; [|discriminate].
    injection Bind as <-.
    pose proof (IH xs values rest ltac:(lia) Rest) as M.
    destruct b; cbn [mask]; [cbn [bind_pipeline_arguments]; rewrite V, M; reflexivity|exact M].
Qed.

Lemma attach_mask : forall keep (params:list parameter) values args,
  length keep = length params ->
  attach_arguments params values = Returned args ->
  attach_arguments (mask keep params) (mask keep values) = Returned (mask keep args).
Proof.
  intros keep; induction keep as [|b ks IH]; intros [|[id ty] ps] values args Len Attach; cbn in Len; try discriminate.
  - destruct values; cbn in Attach; [injection Attach as <-; reflexivity|discriminate].
  - destruct values as [|v vs]; cbn in Attach; [discriminate|].
    destruct (attach_arguments ps vs) as [rest|r| |r|r] eqn:Rest; cbn [bind_execution] in Attach; try discriminate.
    injection Attach as <-.
    pose proof (IH ps vs rest ltac:(lia) Rest) as M.
    destruct b; cbn [mask]; [cbn [attach_arguments]; rewrite M; reflexivity|exact M].
Qed.

Lemma lookup_mask : forall keep arguments id,
  length keep = length arguments ->
  ~ In id (map argument_identity (mask (map negb keep) arguments)) ->
  lookup_argument (mask keep arguments) id = lookup_argument arguments id.
Proof.
  intros keep; induction keep as [|b ks IH]; intros [|a rest] id Len Out; cbn in Len; try discriminate; [reflexivity|].
  destruct b; cbn [mask map negb] in Out |- *.
  - cbn [lookup_argument]; destruct (Nat.eqb id (argument_identity a)); [reflexivity|].
    apply IH; [lia|exact Out].
  - cbn [lookup_argument]; destruct (Nat.eqb id (argument_identity a)) eqn:E.
    + exfalso; apply Out; left; apply Nat.eqb_eq in E; symmetry; exact E.
    + apply IH; [lia|intro I; apply Out; right; exact I].
Qed.

(** ** Every identity a region mentions *)
Fixpoint region_support (body:structured_region) : list nat :=
  match body with
  | RegionEnd _ ids => ids
  | RegionDo instruction following =>
      match instruction with
      | ForInstruction lower upper step induction arguments initial results _ nested =>
          lower :: upper :: step :: induction :: arguments ++ initial ++ results ++ region_support nested
      | IfInstruction condition results _ yes no => condition :: results ++ region_support yes ++ region_support no
      | _ => match elementwise_instruction_ids instruction with Some ids => ids | None => [] end
      end ++ region_support following
  end.

(** ** The check *)
Definition drop_keep (k:nat) (bindings:list source_pipeline_argument) : list bool :=
  map (fun b => negb (pipeline_argument_eqb b (PipelineArgument k))) bindings.

Definition parameter_eqb (a b:parameter) : bool := Nat.eqb (fst a) (fst b) && runtime_type_eqb (snd a) (snd b).
Fixpoint parameters_eqb (a b:list parameter) : bool :=
  match a, b with
  | [], [] => true
  | x :: xs, y :: ys => parameter_eqb x y && parameters_eqb xs ys
  | _, _ => false
  end.
Lemma parameters_eqb_sound : forall a b, parameters_eqb a b = true -> a = b.
Proof.
  induction a as [|[i t] xs IH]; intros [|[j u] ys] H; cbn in H; try discriminate; [reflexivity|].
  unfold parameter_eqb in H; cbn [fst snd] in H; repeat rewrite Bool.andb_true_iff in H.
  destruct H as [[I T] R]; apply Nat.eqb_eq in I; apply runtime_type_eqb_spec in T; subst.
  rewrite (IH ys R); reflexivity.
Qed.

Definition drop_componentb target (k:nat) (c c':source_pipeline_component target) : bool :=
  let kc := pipeline_component_kernel target c in
  let kf := pipeline_component_kernel target c' in
  let keep := drop_keep k (pipeline_arguments _ c) in
  let params := decoded_function_parameters kc in
  let body := decoded_body (decoded_function_region kc) in
  let support := region_support body in
  Nat.eqb (length keep) (length params) &&
  pipeline_arguments_eqb (pipeline_arguments _ c') (mask keep (pipeline_arguments _ c)) &&
  parameters_eqb (decoded_function_parameters kf) (mask keep params) &&
  structured_region_equalb (decoded_body (decoded_function_region kf)) body &&
  forallb (fun id => negb (existsb (Nat.eqb id) support)) (map fst (mask (map negb keep) params)) &&
  match certify_scoped_structured_region support (fun id => id) body body with Some _ => true | None => false end.

Definition drop_stepb target (k:nat)
    (step:source_pipeline_component target * option (source_pipeline_component target)) : bool :=
  match step with
  | (c, Some c') => drop_componentb target k c c'
  | (c, None) => forallb (fun b => negb (pipeline_argument_eqb b (PipelineArgument k))) (pipeline_arguments _ c)
  end.

(** [k] is an internal buffer, every stage binding it drops it, no kept stage binds it. *)
Definition program_drop_param_check target
    (steps:list (source_pipeline_component target * option (source_pipeline_component target)))
    (k:nat) (internal_args:list nat) : bool :=
  existsb (Nat.eqb k) internal_args && forallb (drop_stepb target k) steps.

(** ** One stage *)
Lemma drop_stage : forall target k (c c':source_pipeline_component target) values argsC argsF entries mF,
  drop_componentb target k c c' = true ->
  bind_pipeline_arguments (pipeline_arguments _ c) values = Some argsC ->
  bind_pipeline_arguments (pipeline_arguments _ c') values = Some argsF ->
  pipeline_component_callers target c argsC entries ->
  pipeline_component_callers target c' argsF entries ->
  pipeline_component_outcome target false c' argsF entries mF ->
  exists mO, pipeline_component_outcome target false c argsC entries mO /\ byte_memory_equiv mO mF.
Proof.
  intros target k c c' values argsC argsF entries mF Check BindC BindF CallerC CallerF OutF.
  unfold drop_componentb in Check; cbv zeta in Check.
  set (keep := drop_keep k (pipeline_arguments _ c)) in *.
  set (body := decoded_body (decoded_function_region (pipeline_component_kernel target c))) in *.
  repeat rewrite Bool.andb_true_iff in Check.
  destruct Check as [[[[[Len Args] Params] Body] Fresh] Cert].
  apply Nat.eqb_eq in Len; apply pipeline_arguments_eqb_sound in Args; apply parameters_eqb_sound in Params.
  apply structured_region_equalb_spec in Body.
  destruct (certify_scoped_structured_region (region_support body) (fun id => id) body body) as [Rel|]; [|discriminate].
  assert (LenB : length keep = length (pipeline_arguments _ c)) by (unfold keep, drop_keep; apply length_map).
  rewrite Args in BindF.
  rewrite (bind_mask _ _ _ _ LenB BindC) in BindF; injection BindF as BF; subst argsF.
  destruct (pipeline_component_run _ _ _ _ CallerC)
    as [aC [fuelC [finalC [IdsC [AttachC [_ [Context [RunC [ExtC OutCF]]]]]]]]].
  destruct (pipeline_component_run _ _ _ _ CallerF)
    as [aF [fuelF [finalF [IdsF [AttachF [_ [_ [RunF [ExtF OutFF]]]]]]]]].
  rewrite Params in AttachF.
  pose proof (attach_mask _ _ _ _ Len AttachC) as M.
  assert (Same : Returned (mask keep aC) = Returned aF :> execution_outcome (list kernel_argument))
    by (etransitivity; [symmetry; exact M|exact AttachF]).
  injection Same as AF; subst aF.
  rewrite Body in RunF.
  destruct (attach_arguments_exact _ _ _ AttachC) as [Signature _].
  assert (LenA : length keep = length aC).
  { rewrite Len, <- Signature; unfold argument_signature; rewrite length_map; reflexivity. }
  assert (Agree : scoped_renamed_environment (fun id => In id (region_support body)) (fun id => id)
    (argument_environment (mask keep aC)) (argument_environment aC)).
  { intros id Member; unfold argument_environment; apply lookup_mask; [exact LenA|].
    intro Dropped.
    assert (Ids : map argument_identity aC = map fst (decoded_function_parameters (pipeline_component_kernel target c))).
    { rewrite <- Signature; unfold argument_signature; rewrite map_map; reflexivity. }
    rewrite <- mask_map, Ids, mask_map in Dropped.
    rewrite forallb_forall in Fresh; specialize (Fresh id Dropped).
    apply Bool.negb_true_iff in Fresh.
    assert (E : existsb (Nat.eqb id) (region_support body) = true)
      by (apply existsb_exists; exists id; split; [exact Member|apply Nat.eqb_refl]).
    rewrite E in Fresh; discriminate. }
  pose proof (scoped_structured_region_execution _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Context (fun a b _ _ E => E) Agree Rel RunF) as RunC'.
  pose proof (region_complete_more_fuel _ (Nat.max fuelC fuelF) _ _ _ _ _ _ _ _ _ _ (Nat.le_max_r _ _) RunC') as R1.
  pose proof (region_complete_more_fuel _ (Nat.max fuelC fuelF) _ _ _ _ _ _ _ _ _ _ (Nat.le_max_l _ _) RunC) as R2.
  assert (SameRun : Returned ([], finalF) = Returned ([], finalC) :> execution_outcome (list runtime_binding * byte_memory))
    by (etransitivity; [symmetry; exact R1|exact R2]).
  injection SameRun as SR; subst finalC.
  destruct (source_stage_outcome_exists _ _ _ _ _ _ CallerC) as [mO OutC].
  exists mO; split; [exact OutC|].
  eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact (OutCF _ OutC)|].
  eapply byte_memory_equiv_trans; [apply caller_result_extension; exact ExtC|].
  eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym, caller_result_extension; exact ExtF|].
  exact (OutFF _ OutF).
Qed.

(** ** The pipeline theorem *)
Theorem program_drop_param_check_sound : forall target steps k internal_args values vo vf entries m_fused,
  program_drop_param_check target steps k internal_args = true ->
  source_pipeline_arguments target (map fst steps) values = Some vo ->
  source_pipeline_arguments target (map (inline_step_fused target) steps) values = Some vf ->
  source_pipeline_callers target (map fst steps) vo entries ->
  source_pipeline_callers target (map (inline_step_fused target) steps) vf entries ->
  source_pipeline_outcome target false (map (inline_step_fused target) steps) vf entries m_fused ->
  exists m_orig, source_pipeline_outcome target false (map fst steps) vo entries m_orig /\ byte_memory_equiv m_orig m_fused.
Proof.
  intros target steps k internal_args values vo vf entries m_fused Check.
  unfold program_drop_param_check in Check; apply Bool.andb_true_iff in Check as [_ Steps].
  revert vo vf entries m_fused.
  induction steps as [|[c fo] rest IH]; intros vo vf entries m_fused ArgsO ArgsF CallersO CallersF OutF.
  - cbn in ArgsO, ArgsF; injection ArgsO as <-; injection ArgsF as <-.
    inversion OutF as [? ? End|]; subst.
    exists (listed_memory entries); split; [apply SourcePipelineEnd, byte_memory_equiv_refl|exact End].
  - cbn [forallb] in Steps; apply Bool.andb_true_iff in Steps as [Step Rest].
    cbn [map fst] in ArgsO, ArgsF.
    destruct (source_pipeline_arguments_cons_inv _ _ _ _ _ ArgsO) as [argsC [voR [BindC [ArgsOR ->]]]].
    destruct (source_pipeline_arguments_cons_inv _ _ _ _ _ ArgsF) as [argsF [vfR [BindF [ArgsFR ->]]]].
    cbn [map fst source_pipeline_callers] in CallersO, CallersF.
    destruct CallersO as [CO CORest]; destruct CallersF as [CF CFRest].
    cbn [map] in OutF; inversion OutF as [|? ? ? ? ? midF ? FirstF RestF]; subst.
    assert (First : exists mO1, pipeline_component_outcome target false c argsC entries mO1 /\ byte_memory_equiv mO1 midF).
    { destruct fo as [c'|]; cbn [inline_step_fused fst snd] in BindF, CF, FirstF.
      - exact (drop_stage target k c c' values argsC argsF entries midF Step BindC BindF CO CF FirstF).
      - rewrite BindC in BindF; injection BindF as <-.
        exists midF; split; [exact FirstF|apply byte_memory_equiv_refl]. }
    destruct First as [mO1 [FirstO Equal1]].
    pose proof (pipeline_original_initialized_extension _ _ _ _ _ CO FirstO) as ExtO.
    pose proof (pipeline_original_initialized_extension _ _ _ _ _ CF FirstF) as ExtF.
    pose proof (pipeline_callers_refresh _ _ _ _ _ CFRest ExtF) as CFRestF.
    assert (Same : entries_equiv (refreshed_entries midF entries) (refreshed_entries mO1 entries)).
    { split; [eapply entries_shape_trans; [apply entries_shape_refresh|apply entries_shape_sym, entries_shape_refresh]|].
      eapply byte_memory_equiv_trans; [apply refreshed_memory_equiv; exact ExtF|].
      eapply byte_memory_equiv_trans; [apply byte_memory_equiv_sym; exact Equal1|].
      apply byte_memory_equiv_sym, refreshed_memory_equiv; exact ExtO. }
    destruct (pipeline_outcome_transport _ _ _ _ _ RestF CFRestF _ Same) as [m2 [RestF2 Equal2]].
    pose proof (pipeline_callers_refresh _ _ _ _ _ CORest ExtO) as CORestO.
    assert (ExtFO : memory_initialized_extension (listed_memory entries) mO1) by exact ExtO.
    pose proof (pipeline_callers_refresh _ _ _ _ _ CFRest ExtFO) as CFRestO.
    destruct (IH Rest voR vfR (refreshed_entries mO1 entries) m2 ArgsOR ArgsFR CORestO CFRestO RestF2)
      as [mO [OutO EqualO]].
    exists mO; split; [cbn [map]; eapply SourcePipelineStep; eassumption|].
    eapply byte_memory_equiv_trans; [exact EqualO|apply byte_memory_equiv_sym; exact Equal2].
Qed.
