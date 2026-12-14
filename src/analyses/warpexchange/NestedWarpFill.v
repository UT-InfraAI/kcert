(** * Nested warp-exchange machine lemmas and loop-indexed oracle stepping (#1701 G1/G2)

    Proves the core soundness properties required by Review 049:
    - [resume_loop_restores_fresh]: [ResumeLoop] restores the outer environment on
      each iteration, so [bind_fresh] on an exchange result inside [scf.for] never
      collides across iterations.
    - [wxs_f32_binding_roundtrip] and [wxs_word_kind_strict]: [WpxF32] reads and
      binds [FloatingBinding (FloatBits Binary32 raw)] bit-exact (never [i32]),
      and rejects poison and type mismatches.
    - [wxs_partial_rejects_multiwarp_block]: partial mode [WpxPartial k] checks
      the entire block has size [2^k] covering [wx_thread_x] in [0 .. 2^k - 1],
      refusing blocks with other warps (e.g. a 36-thread block whose warp 1 has
      4 lanes).
    - [nwf_step_control] / [nwf_run]: per-thread dynamic-instance oracle semantics
      (indexed by [(spec, active_loop_indices k)]) matching [wxs_receive] under
      [ptx_shfl_sync_bfly] (full) and [ptx_shfl_sync_bfly_partial] (partial). *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingValue ExecutionOutcome
  StructuredIR RuntimeTypes RuntimeBinding Structured RuntimeStructured WarpProgram NestedWarpProgram.
From Kcert.Spec.target Require Import Launch Barrier PtxShflSync.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier
  AccessEvents Trace WarpExchange.
From Kcert.Analyses.phases Require Import PhaseRun.
Import ListNotations.
Open Scope list_scope.
Open Scope nat_scope.

(** ** Review 049 Fix #1: [ResumeLoop] restores outer [env] per iteration *)

Lemma bind_runtime_values_frame : forall env ids values next id,
  bind_runtime_values env ids values = Returned next ->
  ~ In id ids ->
  next id = env id.
Proof.
  intros env ids; revert env; induction ids as [|x xs IH]; intros env [|v vs] next id H Hnot; cbn in H; try discriminate.
  - injection H as <-; reflexivity.
  - destruct (bind_fresh env x v) as [mid|r| |r|r] eqn:Eb; cbn in H; try discriminate.
    rewrite (IH mid vs next id H ltac:(intro Hin; apply Hnot; right; exact Hin)).
    unfold bind_fresh in Eb; destruct (env x); try discriminate; injection Eb as <-.
    destruct (Nat.eqb_spec id x) as [->|]; [exfalso; apply Hnot; left; reflexivity | reflexivity].
Qed.

Theorem resume_loop_restores_fresh : forall iw l rest values expected types body env k id,
  resume_continuation iw (ResumeLoop l rest) values = Returned (ThreadRunning expected types body env k) ->
  resume_environment (loop_parent l) id = None ->
  id <> loop_induction l ->
  ~ In id (loop_arguments l) ->
  ~ In id (resume_results (loop_parent l)) ->
  env id = None.
Proof.
  intros iw l rest values expected types body env k id Hres Houter Hiv Hargs Hresults.
  cbn [resume_continuation] in Hres; unfold enter_loop in Hres.
  destruct (runtime_arguments_check iw (loop_types l) values); [|discriminate].
  destruct (Z.ltb (loop_next_index l) (loop_upper l)).
  - destruct (signed_index_rangeb iw (loop_next_index l + loop_step l)); [|discriminate].
    destruct (bind_runtime_values (resume_environment (loop_parent l))
                (loop_induction l :: loop_arguments l)
                (ScalarBinding (make_bits iw Index (loop_next_index l)) :: values))
      as [local|r| |r|r] eqn:Ebind; cbn in Hres; try discriminate.
    injection Hres as _ _ _ <- _.
    rewrite (bind_runtime_values_frame _ _ _ _ id Ebind); [exact Houter|].
    intros [Heq | Hin]; [exact (Hiv (eq_sym Heq)) | exact (Hargs Hin)].
  - unfold resume_parent in Hres.
    destruct (bind_runtime_values (resume_environment (loop_parent l))
                (resume_results (loop_parent l)) values) as [local|r| |r|r] eqn:Ebind;
      cbn in Hres; try discriminate.
    injection Hres as _ _ _ <- _.
    rewrite (bind_runtime_values_frame _ _ _ _ id Ebind Hresults); exact Houter.
Qed.

(** ** Review 049 Fix #2: [WpxF32] bit-exact [Binary32] runtime bindings *)

Theorem wxs_f32_binding_roundtrip : forall iw raw,
  floating_raw_valid Binary32 raw ->
  wxs_binding WpxF32 raw = Some (FloatingBinding (FloatBits Binary32 raw)) /\
  runtime_binding_check iw (FloatingType Binary32) (FloatingBinding (FloatBits Binary32 raw)) = true.
Proof.
  intros iw raw Hvalid; split.
  - unfold wxs_binding; rewrite (proj2 (floating_raw_validb_spec Binary32 raw) Hvalid); reflexivity.
  - apply runtime_floating_binding_spec; split; [reflexivity | exact Hvalid].
Qed.

Theorem wxs_i32_binding_typed : forall iw word,
  (0 <= word < 4294967296)%Z ->
  wxs_binding WpxI32 word = Some (ScalarBinding (Bits (Integer W32) word)) /\
  runtime_binding_check iw (ScalarType (Integer W32)) (ScalarBinding (Bits (Integer W32) word)) = true.
Proof.
  intros iw word Hrange; split; [reflexivity|].
  cbn [runtime_binding_check value_type scalar_type_eqb integer_width_eqb value_wfb];
    cbn [andb]; unfold value_wfb; destruct iw;
    apply Bool.andb_true_iff; split; [apply Z.leb_le | apply Z.ltb_lt | apply Z.leb_le | apply Z.ltb_lt];
    cbn; lia.
Qed.

Theorem wxs_word_f32_exact : forall specs t ex expected exit_types env next k word,
  wxs_at specs t = Some (ex, expected, exit_types, env, next, k) ->
  wxs_kind ex = WpxF32 ->
  (wxs_word specs t = Some word <-> env (wxs_word_id ex) = Some (FloatingBinding (FloatBits Binary32 word))).
Proof.
  intros specs t ex expected exit_types env next k word Hat Hkind.
  unfold wxs_word; rewrite Hat, Hkind.
  destruct (env (wxs_word_id ex)) as [[| | [fmt raw | fmt] |]|]; cbn;
    try (split; discriminate).
  destruct fmt; try (split; discriminate).
  split; [intros H; injection H as <-; reflexivity | intros H; injection H as <-; reflexivity].
Qed.

Theorem wxs_word_i32_exact : forall specs t ex expected exit_types env next k word,
  wxs_at specs t = Some (ex, expected, exit_types, env, next, k) ->
  wxs_kind ex = WpxI32 ->
  (wxs_word specs t = Some word <-> env (wxs_word_id ex) = Some (ScalarBinding (Bits (Integer W32) word))).
Proof.
  intros specs t ex expected exit_types env next k word Hat Hkind.
  unfold wxs_word; rewrite Hat, Hkind.
  destruct (env (wxs_word_id ex)) as [[[ty raw | ty] | | |]|]; cbn;
    try (split; discriminate).
  destruct ty as [[]|]; try (split; discriminate).
  split; [intros H; injection H as <-; reflexivity | intros H; injection H as <-; reflexivity].
Qed.

(** ** Review 049 Fix #3: Partial-warp full-block [2^k] width enforcement *)

Theorem wxs_partial_rejects_multiwarp_block : forall device specs index s leader ex expected exit_types env next k width_k,
  nth_error (collective_threads s) index = Some leader ->
  wxs_at specs leader = Some (ex, expected, exit_types, env, next, k) ->
  wxs_scope ex = WpxPartial width_k ->
  1 <= width_k <= 4 ->
  forallb wx_linearb (filter (wx_same_blockb leader) (collective_threads s)) = true ->
  List.length (filter (wx_same_blockb leader) (collective_threads s)) <> Nat.pow 2 width_k ->
  wxs_exchange_warp device specs index s = Unsupported "incomplete partial warp block".
Proof.
  intros device specs index s leader ex expected exit_types env next k width_k
    Hnth Hat Hscope Hk Hlin Hlen.
  unfold wxs_exchange_warp; rewrite Hnth, Hat, Hscope.
  assert (Hok : Nat.leb 1 width_k && Nat.leb width_k 4 = true)
    by (apply Bool.andb_true_iff; split; apply Nat.leb_le; lia).
  rewrite Hok; cbn [negb].
  rewrite Hlin; cbn [negb].
  replace (Nat.eqb (List.length (filter (wx_same_blockb leader) (collective_threads s))) (2 ^ width_k))
    with false by (symmetry; apply Nat.eqb_neq; exact Hlen).
  rewrite Bool.andb_false_r; reflexivity.
Qed.

(** ** Per-thread loop-indexed oracle stepping *)

Section OracleStep.
Variable specs : list wx_spec.

Definition wxs_at_control (control : thread_control)
    : option (wx_spec * region_exit * list runtime_type * runtime_environment * structured_region * thread_continuation) :=
  match control with
  | ThreadRunning expected exit_types (RegionDo (ScalarInstruction result _ _) next) env k =>
      match find (fun ex => Nat.eqb (wxs_result ex) result) specs with
      | Some ex => match wxs_kind ex with WpxI32 => Some (ex, expected, exit_types, env, next, k) | WpxF32 => None end
      | None => None
      end
  | ThreadRunning expected exit_types (RegionDo (FloatingInstruction result _ _) next) env k =>
      match find (fun ex => Nat.eqb (wxs_result ex) result) specs with
      | Some ex => match wxs_kind ex with WpxF32 => Some (ex, expected, exit_types, env, next, k) | WpxI32 => None end
      | None => None
      end
  | _ => None
  end.

Lemma wxs_at_eq_control : forall t,
  wxs_at specs t = match collective_wait t with
                   | None => wxs_at_control (thread_state (collective_thread t))
                   | Some _ => None
                   end.
Proof.
  intros t; unfold wxs_at, wxs_at_control; destruct (collective_wait t); reflexivity.
Qed.

Variable answer : wx_spec -> list Z -> Z.

Definition nwf_step_control (iw : index_width) (cfg : byte_memory_config) (context : thread_execution_context)
    (control : thread_control) (memory : byte_memory) : execution_outcome (thread_control * byte_memory) :=
  match wxs_at_control control with
  | Some (ex, expected, exit_types, env, next, k) =>
      match wxs_binding (wxs_kind ex) (answer ex (active_loop_indices k)) with
      | Some binding =>
          bind_execution (bind_fresh env (wxs_result ex) binding) (fun local =>
            Returned (ThreadRunning expected exit_types next local k, memory))
      | None => Undefined "shuffle floating bits"
      end
  | None => step_thread iw cfg context control memory
  end.

Definition nwf_access_control (iw : index_width) (cfg : byte_memory_config) (context : thread_execution_context)
    (control : thread_control) (memory : byte_memory) : execution_outcome (option byte_access_event) :=
  match wxs_at_control control with
  | Some _ => Returned None
  | None => thread_access iw cfg context control memory
  end.

Inductive nwf_run iw cfg context : thread_control -> byte_memory -> list (option byte_access_event) ->
    thread_control -> byte_memory -> Prop :=
  | NwfRunNil : forall control memory, nwf_run iw cfg context control memory [] control memory
  | NwfRunCons : forall control memory next next_memory observation rest final final_memory,
      nwf_step_control iw cfg context control memory = Returned (next, next_memory) ->
      nwf_access_control iw cfg context control memory = Returned observation ->
      nwf_run iw cfg context next next_memory rest final final_memory ->
      nwf_run iw cfg context control memory (observation :: rest) final final_memory.

Lemma nwf_step_memory_writes : forall iw cfg context control memory next next_memory observation,
  nwf_step_control iw cfg context control memory = Returned (next, next_memory) ->
  nwf_access_control iw cfg context control memory = Returned observation ->
  next_memory = apply_writes memory (observation_list observation).
Proof.
  intros iw cfg context control memory next next_memory observation Hstep Hacc.
  unfold nwf_step_control, nwf_access_control in Hstep, Hacc.
  destruct (wxs_at_control control) as [[[[[[ex expected] exit_types] env] next_r] k]|].
  - injection Hacc as <-; cbn [observation_list apply_writes fold_left].
    destruct (wxs_binding (wxs_kind ex) (answer ex (active_loop_indices k))); try discriminate.
    destruct (bind_fresh env (wxs_result ex) _); try discriminate.
    injection Hstep as _ <-; reflexivity.
  - exact (step_memory_writes iw cfg context control memory next next_memory observation Hstep Hacc).
Qed.

Theorem nwf_run_memory : forall iw cfg context control memory steps final final_memory,
  nwf_run iw cfg context control memory steps final final_memory ->
  final_memory = apply_writes memory (run_events steps).
Proof.
  intros iw cfg context control memory steps final final_memory Hrun; induction Hrun; [reflexivity|].
  cbn [run_events flat_map]; fold (run_events rest); rewrite apply_writes_app.
  rewrite <- (nwf_step_memory_writes _ _ _ _ _ _ _ _ H H0); exact IHHrun.
Qed.

Theorem nwf_run_deterministic : forall iw cfg context control memory steps a am b bm,
  nwf_run iw cfg context control memory steps a am ->
  nwf_run iw cfg context control memory steps b bm ->
  a = b /\ am = bm.
Proof.
  intros iw cfg context control memory steps a am b bm Ha; revert b bm; induction Ha; intros b bm Hb;
    inversion Hb; subst; [auto|].
  rewrite H in H3; injection H3 as <- <-; apply IHHa; exact H9.
Qed.

(** Equivalence between [wxs_receive] and [nwf_step_control] at any exchange site,
    under [ptx_shfl_sync_bfly] (full) or [ptx_shfl_sync_bfly_partial] (partial). *)
Theorem wxs_receive_matches_oracle_full : forall device iw cfg context t ex expected exit_types env next k words memory,
  ptx_shfl_sync_bfly device ->
  wxs_at specs t = Some (ex, expected, exit_types, env, next, k) ->
  wxs_scope ex = WpxFull ->
  In (wxs_delta ex) shfl_deltas ->
  words (Nat.lxor (wx_lane t) (wxs_delta ex)) = answer ex (active_loop_indices k) ->
  wxs_receive device specs ex words t =
    bind_execution (nwf_step_control iw cfg context (thread_state (collective_thread t)) memory)
      (fun '(next_ctrl, _) =>
        Returned {| collective_thread := {| thread_context := thread_context (collective_thread t);
                                            thread_state := next_ctrl |};
                    collective_generation := collective_generation t;
                    collective_wait := None |}).
Proof.
  intros device iw cfg context t ex expected exit_types env next k words memory Hprem Hat Hscope Hdelta Hword.
  assert (Hlane : wx_lane t < 32).
  { unfold wx_lane; pose proof (Z.mod_pos_bound (wx_thread_x t) 32 ltac:(lia)); lia. }
  unfold wxs_receive, nwf_step_control; rewrite Hat.
  rewrite wxs_at_eq_control in Hat; destruct (collective_wait t); [discriminate|].
  rewrite Hat; unfold wxs_call; rewrite Hscope.
  rewrite (Hprem (wxs_delta ex) words (wx_lane t) Hdelta Hlane), Hword.
  destruct (wxs_binding (wxs_kind ex) (answer ex (active_loop_indices k))) as [b|]; [|reflexivity].
  destruct (bind_fresh env (wxs_result ex) b) as [local|r| |r|r]; reflexivity.
Qed.

Theorem wxs_receive_matches_oracle_partial : forall device iw cfg context t ex expected exit_types env next k width_k words memory,
  ptx_shfl_sync_bfly_partial device ->
  wxs_at specs t = Some (ex, expected, exit_types, env, next, k) ->
  wxs_scope ex = WpxPartial width_k ->
  1 <= width_k <= 4 ->
  In (wxs_delta ex) (shfl_partial_deltas width_k) ->
  wx_lane t < 2 ^ width_k ->
  words (Nat.lxor (wx_lane t) (wxs_delta ex)) = answer ex (active_loop_indices k) ->
  wxs_receive device specs ex words t =
    bind_execution (nwf_step_control iw cfg context (thread_state (collective_thread t)) memory)
      (fun '(next_ctrl, _) =>
        Returned {| collective_thread := {| thread_context := thread_context (collective_thread t);
                                            thread_state := next_ctrl |};
                    collective_generation := collective_generation t;
                    collective_wait := None |}).
Proof.
  intros device iw cfg context t ex expected exit_types env next k width_k words memory
    Hprem Hat Hscope Hk Hdelta Hlane Hword.
  unfold wxs_receive, nwf_step_control; rewrite Hat.
  rewrite wxs_at_eq_control in Hat; destruct (collective_wait t); [discriminate|].
  rewrite Hat; unfold wxs_call; rewrite Hscope.
  rewrite (Hprem width_k (wxs_delta ex) words (wx_lane t) Hk Hdelta Hlane), Hword.
  destruct (wxs_binding (wxs_kind ex) (answer ex (active_loop_indices k))) as [b|]; [|reflexivity].
  destruct (bind_fresh env (wxs_result ex) b) as [local|r| |r|r]; reflexivity.
Qed.

Theorem wxs_non_exchange_step_exact : forall device index s thread,
  nth_error (collective_threads s) index = Some thread ->
  wxs_at specs thread = None ->
  wxs_action device specs (GeneralAction (AdvanceThread index)) s =
  traced_action (AdvanceThread index) s.
Proof.
  intros device index s thread Hnth Hat; cbn [wxs_action]; rewrite Hnth; cbn [option_map]; rewrite Hat; reflexivity.
Qed.

Theorem wxs_release_step_exact : forall device index s,
  wxs_action device specs (GeneralAction (ReleaseBlock index)) s =
  traced_action (ReleaseBlock index) s.
Proof. reflexivity. Qed.
End OracleStep.
