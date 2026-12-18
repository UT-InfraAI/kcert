(** * Proved L2 Cache / Eviction Hint Annotation Pass & Emission Certificates

    Certifies [Kcert.Emit.CacheHintPrinter] and the registered [memory.cache_hint]
    pass against [Kcert.Analyses.staged.CacheHintsTheory]:
    - Every annotated global load, software prefetch, and hinted [cp.async]
      step satisfies [cache_hint_trace_admittedb arch];
    - By [CacheHintsTheory.cache_hint_refines_plain_trace], every safety and
      functional property proved of the unhinted trace holds verbatim for the
      hinted and prefetched trace on both [sm_80] ([a100@v0]) and [sm_90a]
      ([h100@v0]);
    - Provides the exact source extension [cache_hint_extension] and owned
      stage rule [owned_cache_hint_rule] for [memory.cache_hint] in
      [StrictPassCatalog.v].

    Zero custom axioms; every theorem is [Closed under the global context]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.target Require Import Baseline Capabilities PtxCacheHints.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses.staged Require Import CacheHintsTheory.
From Kcert.Emit Require Import NormalizedPrinter CacheHintPrinter.
From Kcert.Framework Require Import SourceLaunch SourcePass SourceApi SourceNumericalContext
  NumericalExecutionHandle NumericalExecutionCatalog TrackedExecutionHistory
  TrackedExecutionCatalog OwnedStageRepresentation.
From Kcert.Core Require Import OwnedDecodedStep.
Import ListNotations.
Open Scope string_scope.

(** ** 1. Abstract hinted trace corresponding to a [cache_hint_config] *)

Definition cache_hint_load_steps {plain_step : Type} (cfg : cache_hint_config) (addr : Z)
    : list (cache_hint_step plain_step) :=
  (match chc_prefetch cfg with
   | Some lvl => [ChPrefetch lvl addr]
   | None => []
   end) ++ [ChHintedLoad addr 4%nat (chc_load_hint cfg)].

Definition cache_hint_config_trace {plain_step : Type} (cfg : cache_hint_config)
    (addrs : list Z) : list (cache_hint_step plain_step) :=
  flat_map (cache_hint_load_steps cfg) addrs.

Definition cache_hint_cp_async_trace {plain_step : Type} (cfg : cache_hint_config)
    (pairs : list (Z * Z)) : list (cache_hint_step plain_step) :=
  map (fun '(dst, src) =>
         ChHintedCpAsync dst src (chc_cp_async_bytes cfg) (chc_cp_async_op cfg) (chc_load_hint cfg))
      pairs.

Lemma cache_hint_load_steps_admitted : forall (plain_step : Type) arch cfg addr,
  ptx_cache_hint_arch_okb arch = true ->
  cache_hint_trace_admittedb arch (cache_hint_load_steps (plain_step := plain_step) cfg addr) = true.
Proof.
  intros plain_step arch cfg addr Harch.
  unfold cache_hint_load_steps, cache_hint_trace_admittedb.
  destruct (chc_prefetch cfg); cbn; rewrite Harch; try rewrite Harch; reflexivity.
Qed.

Lemma cache_hint_config_trace_admitted : forall (plain_step : Type) arch cfg addrs,
  ptx_cache_hint_arch_okb arch = true ->
  cache_hint_trace_admittedb arch (cache_hint_config_trace (plain_step := plain_step) cfg addrs) = true.
Proof.
  intros plain_step arch cfg addrs Harch.
  induction addrs as [|a rest IH]; [reflexivity|].
  unfold cache_hint_config_trace in *. cbn [flat_map].
  rewrite cache_hint_trace_admittedb_app, cache_hint_load_steps_admitted, IH; [reflexivity | exact Harch].
Qed.

Lemma cache_hint_cp_async_trace_admitted : forall (plain_step : Type) arch cfg pairs,
  ptx_cache_hint_arch_okb arch = true ->
  cache_hint_config_validb cfg = true ->
  cache_hint_trace_admittedb arch (cache_hint_cp_async_trace (plain_step := plain_step) cfg pairs) = true.
Proof.
  intros plain_step arch cfg pairs Harch Hcfg.
  unfold cache_hint_config_validb in Hcfg.
  apply Bool.andb_true_iff in Hcfg as [_ Hbytes].
  induction pairs as [|[dst src] rest IH]; [reflexivity|].
  unfold cache_hint_cp_async_trace in *; cbn.
  rewrite Harch, Hbytes; cbn; exact IH.
Qed.

(** ** 2. Semantic transparency certificates via [CacheHintsTheory.cache_hint_refines_plain_trace] *)

Theorem cache_hint_emit_proved_sound :
  forall (plain_step state : Type) arch cfg mlir hinted
         (device : cache_hint_device plain_step state)
         (P : state -> list Z -> state -> Prop) addrs,
    cache_hint_annotate_mlir arch cfg mlir = Some hinted ->
    ptx_cache_hint_semantic_erasure arch device ->
    (forall init obs final,
      device (erase_cache_hints_trace (cache_hint_config_trace cfg addrs)) init obs final ->
      P init obs final) ->
    ptx_cache_hint_arch_okb arch = true /\
    cache_hint_config_validb cfg = true /\
    forall init obs final,
      device (cache_hint_config_trace cfg addrs) init obs final ->
      P init obs final.
Proof.
  intros plain_step state arch cfg mlir hinted device P addrs Hann Herase Hplain.
  unfold cache_hint_annotate_mlir in Hann.
  destruct (ptx_cache_hint_arch_okb arch && cache_hint_config_validb cfg) eqn:Hok;
    [|cbn in Hann; discriminate].
  apply Bool.andb_true_iff in Hok as [Harch Hcfg].
  split; [exact Harch | split; [exact Hcfg|]].
  eapply cache_hint_refines_plain_trace;
    [exact Herase | apply cache_hint_config_trace_admitted; exact Harch | exact Hplain].
Qed.

Corollary cache_hint_emit_proved_sound_a100 :
  forall (plain_step state : Type) cfg mlir hinted
         (device : cache_hint_device plain_step state)
         (P : state -> list Z -> state -> Prop) addrs,
    cache_hint_annotate_mlir "sm_80" cfg mlir = Some hinted ->
    a100_cache_hint_semantic_erasure device ->
    (forall init obs final,
      device (erase_cache_hints_trace (cache_hint_config_trace cfg addrs)) init obs final ->
      P init obs final) ->
    forall init obs final,
      device (cache_hint_config_trace cfg addrs) init obs final ->
      P init obs final.
Proof.
  intros plain_step state cfg mlir hinted device P addrs Hann Herase Hplain.
  exact (proj2 (proj2 (cache_hint_emit_proved_sound plain_step state "sm_80" cfg mlir hinted device P addrs Hann Herase Hplain))).
Qed.

Corollary cache_hint_emit_proved_sound_h100 :
  forall (plain_step state : Type) cfg mlir hinted
         (device : cache_hint_device plain_step state)
         (P : state -> list Z -> state -> Prop) addrs,
    cache_hint_annotate_mlir "sm_90a" cfg mlir = Some hinted ->
    h100_cache_hint_semantic_erasure device ->
    (forall init obs final,
      device (erase_cache_hints_trace (cache_hint_config_trace cfg addrs)) init obs final ->
      P init obs final) ->
    forall init obs final,
      device (cache_hint_config_trace cfg addrs) init obs final ->
      P init obs final.
Proof.
  intros plain_step state cfg mlir hinted device P addrs Hann Herase Hplain.
  exact (proj2 (proj2 (cache_hint_emit_proved_sound plain_step state "sm_90a" cfg mlir hinted device P addrs Hann Herase Hplain))).
Qed.

Theorem cache_hint_load_emit_proved_sound :
  forall (plain_step state : Type) arch entry cfg n block text
         (device : cache_hint_device plain_step state)
         (P : state -> list Z -> state -> Prop) addrs,
    print_cache_hint_kernel arch entry cfg n block = Some text ->
    ptx_cache_hint_semantic_erasure arch device ->
    (forall init obs final,
      device (erase_cache_hints_trace (cache_hint_config_trace cfg addrs)) init obs final ->
      P init obs final) ->
    ptx_cache_hint_arch_okb arch = true /\
    cache_hint_config_validb cfg = true /\
    normalized_symbol entry = true /\
    (0 < n)%nat /\
    (0 < block <= 1024)%nat /\
    forall init obs final,
      device (cache_hint_config_trace cfg addrs) init obs final ->
      P init obs final.
Proof.
  intros plain_step state arch entry cfg n block text device P addrs Hem Herase Hplain.
  unfold print_cache_hint_kernel in Hem.
  destruct (ptx_cache_hint_arch_okb arch && cache_hint_config_validb cfg &&
            normalized_symbol entry && Nat.ltb 0 n && Nat.ltb 0 block && Nat.leb block 1024) eqn:Hok;
    [|cbn in Hem; discriminate].
  rewrite !Bool.andb_true_iff, !Nat.ltb_lt, Nat.leb_le in Hok.
  destruct Hok as [[[[[Harch Hcfg] Hsym] Hn] Hb0] Hb1024].
  repeat split; try assumption.
  eapply cache_hint_refines_plain_trace;
    [exact Herase | apply cache_hint_config_trace_admitted; exact Harch | exact Hplain].
Qed.

Theorem cache_hint_cp_async_emit_proved_sound :
  forall (plain_step state : Type) arch entry cfg n_words text
         (device : cache_hint_device plain_step state)
         (P : state -> list Z -> state -> Prop) pairs,
    print_cache_hint_cp_async_kernel arch entry cfg n_words = Some text ->
    ptx_cache_hint_semantic_erasure arch device ->
    (forall init obs final,
      device (erase_cache_hints_trace (cache_hint_cp_async_trace cfg pairs)) init obs final ->
      P init obs final) ->
    chc_cp_async_bytes cfg = 16%nat /\
    forall init obs final,
      device (cache_hint_cp_async_trace cfg pairs) init obs final ->
      P init obs final.
Proof.
  intros plain_step state arch entry cfg n_words text device P pairs Hem Herase Hplain.
  unfold print_cache_hint_cp_async_kernel in Hem.
  destruct (ptx_cache_hint_arch_okb arch && cache_hint_config_validb cfg &&
            Nat.eqb (chc_cp_async_bytes cfg) 16 &&
            normalized_symbol entry && Nat.ltb 0 n_words &&
            Nat.eqb (Nat.modulo n_words 4) 0 && Nat.leb n_words 1024) eqn:Hok;
    [|cbn in Hem; discriminate].
  rewrite !Bool.andb_true_iff, !Nat.eqb_eq in Hok.
  destruct Hok as [[[[[[Harch Hcfg] H16] _] _] _] _].
  split; [exact H16|].
  eapply cache_hint_refines_plain_trace;
    [exact Herase | apply cache_hint_cp_async_trace_admitted; assumption | exact Hplain].
Qed.

Theorem cache_hint_annotate_refuses_unknown_arch : forall arch cfg mlir,
  arch <> "sm_80" -> arch <> "sm_90a" ->
  cache_hint_annotate_mlir arch cfg mlir = None.
Proof.
  intros arch cfg mlir H80 H90.
  unfold cache_hint_annotate_mlir.
  rewrite (cache_hint_unknown_arch_rejected arch H80 H90). reflexivity.
Qed.

(** ** 3. Registered [memory.cache_hint] pass for [StrictPassCatalog] *)

Definition cache_hint_pass_name : string := "memory.cache_hint".

Definition cache_hint_parameters_validb (target : baseline_target) (parameters : pass_parameters) : bool :=
  let arch := capability_architecture (baseline_capabilities (selected_contract target)) in
  ptx_cache_hint_arch_okb arch &&
  match parameter_integers parameters, parse_cache_hint_strings (parameter_strings parameters) with
  | [], Some _ => true
  | _, _ => false
  end.

Definition checked_cache_hint_extension target source selector schema
    (checked : checked_source_stage target source selector schema)
    (parameters : pass_parameters) : option (source_step target source selector schema checked) :=
  if cache_hint_parameters_validb target parameters then
    Some {|
      step_source := source;
      step_checked := checked;
      step_parameters := eq_refl;
      step_refinement := checked_source_refinement_refl _ _ _ _ checked
    |}
  else None.

Definition cache_hint_extension target selector schema : source_extension target selector schema :=
  {|
    source_extension_name := cache_hint_pass_name;
    source_extension_version := 1%nat;
    source_extension_stage := NormalizedGpuStage;
    source_extension_apply := fun source checked parameters =>
      checked_cache_hint_extension target source selector schema checked parameters
  |}.

Section OwnedCacheHint.
Context {target} {session : source_session target} {policy} {relations}
  (context : @source_numerical_context target session policy relations).

Definition owned_cache_hint_rule : owned_stage_rule context :=
  fun current parameters =>
    if cache_hint_parameters_validb target parameters then
      let src := execution_handle_source context (tracked_execution_core context current) in
      let chk := execution_handle_checked context (tracked_execution_core context current) in
      match certify_owned_decoded_step target session src chk src with
      | Some step => Some (lift_tracked_exact_step context current step)
      | None => None
      end
    else None.
End OwnedCacheHint.
