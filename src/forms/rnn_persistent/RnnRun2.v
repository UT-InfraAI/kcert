(** * Straight-line thread runs from an arbitrary environment (milestone 7, sub-phases 3-4, generic part)

    The step lemmas of [RnnRun] read their operands from the ids they bind themselves ([In a ids]). Sub-phases
    3 and 4 run inside a guard from whatever environment the earlier sub-phases left, so their operands are
    partly the thread's own new ids and partly ids of that outer environment. The lemmas here take every
    operand as a lookup in [senv V env0 ids] (for an outer id: [senv_out] and the outer binding), and the
    floating step uses the machine's evaluator [eval_floating_in (config_hardware cfg)] (the evaluator of
    [ThreadStep] and of M10's [rs_eval]), not the model-free [eval_floating]. The context is any checked
    thread context.

    Also: [load_word] (the FP32 word a flat load binds), the FP32 addition on words ([gt_binary_word], the
    word function of M10's [RnnStep]), and the conditional with results over an outer flag. *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingCompute FloatingOps
  ExecutionOutcome RuntimeTypes RuntimeBinding Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace OrderedTileGemm.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps ViewAccess WordMemory.
From Kcert.Analyses.software Require Import FloatingSoftwareExecution.
From Kcert.Forms.row_scan_stage Require Import StagedThread StagedControl.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnRun.
Import ListNotations.
Open Scope Z_scope.

(** ** Words *)
Definition word_valid (w : Z) := 0 <= w < 2^32.

Lemma word_validb : forall w, word_valid w -> floating_raw_validb Binary32 w = true.
Proof.
  intros w Valid; apply floating_raw_validb_spec; unfold floating_raw_valid; change (floating_capacity Binary32) with (2^32).
  unfold word_valid in Valid; lia.
Qed.

(** The FP32 word a flat load of [bytes] binds. *)
Definition load_word (cfg : byte_memory_config) (bytes : list Z) : Z :=
  normalize_bits Index64 (storage_type Store32) (decode_integer (config_byte_order cfg) bytes).
Lemma flat_load_word : forall cfg bytes, flat_load_binding Index64 cfg bytes = wordb (load_word cfg bytes).
Proof. reflexivity. Qed.
Lemma load_word_valid : forall cfg bytes, word_valid (load_word cfg bytes).
Proof.
  intros cfg bytes; unfold word_valid, load_word, normalize_bits.
  change (scalar_modulus Index64 (storage_type Store32)) with (2^32); apply Z.mod_pos_bound; lia.
Qed.

Lemma add_word_valid : forall a b, word_valid (gt_binary_word ComputeAdd a b).
Proof.
  intros a b; unfold word_valid, gt_binary_word.
  destruct (floating_compute_binary Binary32 NearestEven ComputeAdd a b) eqn:E; [|lia].
  apply floating_compute_binary_valid in E; unfold floating_raw_valid in E; change (floating_capacity Binary32) with (2^32) in E; lia.
Qed.
Lemma eval_add_word : forall hw a b, word_valid a -> word_valid b ->
  eval_floating_in hw Index64 (FloatBinary Binary32 NearestEven ComputeAdd) [wordb a; wordb b] =
    Returned (wordb (gt_binary_word ComputeAdd a b)).
Proof.
  intros hw a b Va Vb; floating_in_reduce.
  assert (Ra : floating_raw_valid Binary32 a) by (unfold floating_raw_valid; change (floating_capacity Binary32) with (2^32); unfold word_valid in Va; lia).
  assert (Rb : floating_raw_valid Binary32 b) by (unfold floating_raw_valid; change (floating_capacity Binary32) with (2^32); unfold word_valid in Vb; lia).
  destruct (floating_compute_binary_total Binary32 NearestEven ComputeAdd _ _ Ra Rb) as [result Computed].
  unfold wordb; rewrite (eval_floating_binary_bits Index64 Binary32 NearestEven ComputeAdd _ _ result Ra Rb Computed).
  unfold gt_binary_word; rewrite Computed; reflexivity.
Qed.

(** ** One instruction from [senv V env0 ids], operands by lookup *)
Section Steps.
Variable V : nat -> runtime_binding.
Variables (cfg : byte_memory_config) (context : thread_execution_context).
Hypothesis checked : check_execution_context Index64 context = Returned tt.
Variable env0 : runtime_environment.
Local Notation run := (code_run Index64 cfg context).
Local Notation E := (senv V env0).
Local Notation owner := (execution_access_context context).

Lemma run_bin_at : forall expected types M ids code r a b va vb v,
  E ids a = Some (idx va) -> E ids b = Some (idx vb) ->
  eval_scalar Index64 (index_binary code) [Bits Index va; Bits Index vb] = Returned (Bits Index v) -> V r = idx v ->
  ~ In r ids -> env0 r = None ->
  run expected types [i_bin code r a b] (E ids) M [None] (E (ids ++ [r])) M.
Proof.
  intros expected types M ids code r a b va vb v La Lb Eval Vr Out Fresh; apply code_run_single; intros rest.
  eapply segment_scalar; [exact checked|cbn [lookup_scalars]; rewrite La, Lb; reflexivity|exact Eval|].
  unfold idx in Vr; rewrite <- Vr; apply bind_senv; assumption.
Qed.

Lemma run_float_at : forall expected types M ids r op operands args,
  lookup_bindings (E ids) operands = Returned args -> eval_floating_in (config_hardware cfg) Index64 op args = Returned (V r) ->
  ~ In r ids -> env0 r = None ->
  run expected types [FloatingInstruction r op operands] (E ids) M [None] (E (ids ++ [r])) M.
Proof.
  intros expected types M ids r op operands args Lookup Eval Out Fresh; apply code_run_single; intros rest.
  apply segment_primitive; [reflexivity|exact checked| |intros; reflexivity].
  unfold eval_instruction_in_context; rewrite checked; cbn [bind_execution]; rewrite Lookup; cbn [bind_execution].
  rewrite Eval; cbn [bind_execution]; rewrite bind_senv by assumption; reflexivity.
Qed.

Lemma run_load_at : forall expected types M ids r view index descriptor extent domain base position bytes,
  view_at Index64 cfg owner ReadAccess M descriptor extent domain base -> 0 <= position < extent ->
  E ids view = Some (FloatingMemrefBinding Binary32 descriptor) -> E ids index = Some (idx position) ->
  word_at M (view_allocation descriptor) position bytes -> V r = flat_load_binding Index64 cfg bytes ->
  ~ In r ids -> env0 r = None ->
  run expected types [LoadInstruction r view [index]] (E ids) M
    [Some (word_event owner ReadAccess (view_allocation descriptor) domain base position (flat_load_value Index64 cfg bytes) bytes)]
    (E (ids ++ [r])) M.
Proof.
  intros expected types M ids r view index descriptor extent domain base position bytes Ready Range View Index Word Vr Out Fresh.
  apply code_run_single; intros rest.
  eapply segment_word_load; [exact checked|exact Ready|exact Range|exact View|exact Index|exact Word|].
  rewrite <- Vr; apply bind_senv; assumption.
Qed.

Lemma run_store_at : forall expected types M env view value index descriptor extent domain base position raw,
  view_at Index64 cfg owner WriteAccess M descriptor extent domain base -> 0 <= position < extent -> word_valid raw ->
  env view = Some (FloatingMemrefBinding Binary32 descriptor) -> env index = Some (idx position) -> env value = Some (wordb raw) ->
  run expected types [StoreInstruction view value [index]] env M
    [Some (word_event owner WriteAccess (view_allocation descriptor) domain base position (Bits (Integer W32) raw)
      (flat_store_bytes cfg raw))]
    env (store_word M (view_allocation descriptor) position (flat_store_bytes cfg raw)).
Proof.
  intros expected types M env view value index descriptor extent domain base position raw Ready Range Raw View Index Value.
  apply code_run_single; intros rest; eapply segment_word_store; eassumption.
Qed.

(** A conditional with results over a flag of the environment: the taken branch runs to its yield; the
    results are bound to their specified values. *)
Lemma run_choice_at : forall expected types M ids c (fc : bool) results branch_types yes no steps branch_env yielded final_memory,
  E ids c = Some (flagb fc) ->
  segment_run Index64 cfg context YieldExit branch_types (if fc then yes else no) (E ids) M steps
    (RegionEnd YieldExit yielded) branch_env final_memory ->
  lookup_bindings branch_env yielded = Returned (map V results) ->
  runtime_arguments_check Index64 branch_types (map V results) = true ->
  NoDup results -> (forall r, In r results -> ~ In r ids /\ env0 r = None) ->
  run expected types [IfInstruction c results branch_types yes no] (E ids) M (None :: steps ++ [None])
    (E (ids ++ results)) final_memory.
Proof.
  intros expected types M ids c fc results branch_types yes no steps branch_env yielded final_memory Lc Branch Lookup Typed
    Unique Fresh; apply code_run_single; intros rest.
  eapply segment_if; [exact checked| |apply (flag_branch_check fc)| |exact Lookup|exact Typed|].
  - unfold lookup_scalar; rewrite Lc; reflexivity.
  - rewrite flag_branch_select; exact Branch.
  - apply bind_values_senv; assumption.
Qed.

(** A guard on a flag of the environment. *)
Lemma run_guard_at : forall expected types M env c (fc : bool) code steps local final_memory,
  env c = Some (flagb fc) ->
  (fc = true -> code_run Index64 cfg context YieldExit [] code env M steps local final_memory) ->
  (fc = false -> steps = [] /\ final_memory = M) ->
  run expected types [guarded c code] env M (None :: steps ++ [None]) env final_memory.
Proof.
  intros expected types M env c fc code steps local final_memory Lc Yes No; apply code_run_single; intros rest.
  unfold guarded; destruct fc.
  - eapply segment_guard with (flag := true); [exact checked|exact Lc|]; unfold block; apply (Yes eq_refl).
  - destruct (No eq_refl) as [-> ->].
    eapply segment_guard with (flag := false); [exact checked|exact Lc|]; apply segment_refl.
Qed.
End Steps.

(** A code run of a block ending in [yield ids], as the segment run of its branch region. *)
Lemma code_block_run : forall iw cfg context types code env memory steps local final_memory ids,
  code_run iw cfg context YieldExit types code env memory steps local final_memory ->
  segment_run iw cfg context YieldExit types (block code (yield ids)) env memory steps (RegionEnd YieldExit ids) local final_memory.
Proof. intros; unfold block, yield; apply H. Qed.

(** Memory headers survive stores, so views stay ready. *)
Lemma view_at_store : forall iw cfg owner mode M descriptor extent domain base id position bytes,
  view_at iw cfg owner mode M descriptor extent domain base ->
  view_at iw cfg owner mode (store_word M id position bytes) descriptor extent domain base.
Proof. intros; eapply view_at_headers; [eassumption|apply store_word_headers]. Qed.

(** The silent enter/leave steps of a conditional. *)
Lemma run_events_wrap : forall steps, run_events (None :: steps ++ [None]) = run_events steps.
Proof. intros steps; cbn [run_events flat_map observation_list app]; fold (run_events (steps ++ [None])); rewrite run_events_app; cbn; apply app_nil_r. Qed.
