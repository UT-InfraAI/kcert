(** * Every run of a [redux.sync] warp program follows one valid plan

    Parallel to [Kcert.Analyses.warpexchange.WarpRuns], replacing butterfly
    shuffles ([ptx_shfl_sync_bfly]) with warp-wide [redux.sync] reductions
    ([redux_sync_conformance]). Reuses [WarpFill] and [WarpPending] directly
    via [wx_of_redux] so every run of [wxr_run] is phase-ordered, never
    undefined, and finishes with the exact planned memory. *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome StructuredIR RuntimeTypes RuntimeBinding Structured
  RuntimeStructured WarpProgram.
From Kcert.Spec.target Require Import Launch Barrier PtxReduxSync.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier AccessEvents Trace Ordering MemoryEquivalence
  Progress CollectiveRank PhaseAdmission WarpExchange.
From Kcert.Analyses Require Import phases.PhaseRun phases.PhasePlan phases.PhaseInvariant phases.PhaseCertificate
  warpexchange.WarpFill warpexchange.WarpPending.
Import ListNotations.
Open Scope list_scope.
Open Scope nat_scope.

Definition wx_of_redux (r : wp_redux) : wp_exchange :=
  {| wpx_result := wpr_result r; wpx_word := wpr_word r; wpx_delta := 0 |}.

Lemma redux_warp_eval_ext : forall op (w1 w2 : nat -> Z),
  (forall lane, lane < 32 -> w1 lane = w2 lane) ->
  redux_warp_eval op w1 = redux_warp_eval op w2.
Proof.
  intros op w1 w2 Hext. unfold redux_warp_eval.
  replace (seq 0 32) with (0 :: seq 1 31) by reflexivity.
  unfold redux_fold_lanes. rewrite (Hext 0 ltac:(lia)).
  assert (Hfold : forall ls init,
    (forall l, In l ls -> l < 32) ->
    fold_left (fun acc l => redux_binop op acc (w1 l)) ls init =
    fold_left (fun acc l => redux_binop op acc (w2 l)) ls init).
  { induction ls as [|l ls IH]; intros init Hin; [reflexivity|].
    cbn [fold_left]. rewrite (Hext l (Hin l (or_introl eq_refl))).
    apply IH. intros x Hx; apply Hin; right; exact Hx. }
  apply Hfold. intros l Hl; apply in_seq in Hl; lia.
Qed.

Lemma wrr_find_map : forall reduxes result,
  find (fun ex => Nat.eqb (wpx_result ex) result) (map wx_of_redux reduxes) =
  option_map wx_of_redux (find (fun r => Nat.eqb (wpr_result r) result) reduxes).
Proof.
  induction reduxes as [|r rest IH]; intros result; cbn; [reflexivity|].
  destruct (Nat.eqb (wpr_result r) result); [reflexivity|apply IH].
Qed.

Lemma wrr_at_eq : forall reduxes t,
  wx_at (map wx_of_redux reduxes) t =
  option_map (fun '(r, env, next) => (wx_of_redux r, env, next)) (wxr_at reduxes t).
Proof.
  intros reduxes t; unfold wx_at, wxr_at.
  destruct (collective_wait t); [reflexivity|].
  destruct (thread_state (collective_thread t)) as [expected types region env k|]; [|reflexivity].
  destruct expected; try reflexivity.
  destruct types; try reflexivity.
  destruct region as [|instr next]; try reflexivity.
  destruct instr; try reflexivity.
  destruct k; try reflexivity.
  rewrite wrr_find_map.
  destruct (find (fun r => Nat.eqb (wpr_result r) result) reduxes); reflexivity.
Qed.

Lemma wrr_replace_collective_middle : forall prefix index thread after rest,
  List.length prefix = index ->
  replace_collective index after (prefix ++ thread :: rest) = prefix ++ after :: rest.
Proof.
  induction prefix as [|head prefix IH]; intros index thread after rest <-; [reflexivity|].
  cbn; f_equal; apply IH; reflexivity.
Qed.

Section ReduxRuns.
Variable device : redux_device.
Hypothesis premise : redux_sync_conformance device.
Variable reduxes : list wp_redux.
Hypothesis distinct : NoDup (map wpr_result reduxes).
Variables (answer : nat -> wp_exchange -> Z) (word : nat -> wp_redux -> Z).
Hypothesis range : forall index exchange, (0 <= answer index exchange < 4294967296)%Z.
Variable initial : barrier_state.
Local Notation exchanges := (map wx_of_redux reduxes).
Local Notation threads := (collective_threads initial).
Local Notation filled := (wf_state exchanges answer).
Local Notation start := (filled initial).
Local Notation iw := (launch_index_width (settings_limits (collective_settings initial))).
Local Notation context thread := (PhysicalContext (settings_limits (collective_settings initial)) (thread_context (collective_thread thread))).
Variable plan : phase_plan.
Hypothesis valid : phase_plan_valid (collective_settings start) (collective_threads start) (collective_memory start) plan.
Hypothesis capable : barrier_capabilities_check (collective_capabilities start) = true.
Hypothesis unphased : forall block, plan_phases plan block = 0.
Hypothesis positive : collective_positive start.
Hypothesis pending : forall thread, In thread threads -> wf_pending exchanges (thread_state (collective_thread thread)) = exchanges.
Hypothesis warps : forall leader, In leader threads ->
  let members := filter (wx_same_warpb leader) threads in
  forallb wx_linearb members = true /\ List.length members = 32 /\
  forall lane, lane < 32 -> exists thread, In thread members /\ wx_lane thread = lane.
Hypothesis arrives : forall index thread r,
  nth_error threads index = Some thread -> In r reduxes ->
  exists steps rest control memory env next,
    plan_steps plan index 0 = steps ++ rest /\
    phase_run iw (settings_memory (collective_settings initial)) (context thread) (plan_start plan index 0) (collective_memory initial) steps control memory /\
    wf_at exchanges control = Some (wx_of_redux r, env, next) /\
    env (wpr_word r) = Some (ScalarBinding (Bits (Integer W32) (word index r))).
Hypothesis answers : forall index thread r,
  In r reduxes -> nth_error threads index = Some thread ->
  exists warp_words,
    (forall peer partner, nth_error threads peer = Some partner ->
      wx_same_warpb thread partner = true ->
      warp_words (wx_lane partner) = word peer r) /\
    answer index (wx_of_redux r) = redux_warp_eval (wpr_op r) warp_words.

Local Notation at_ := (wxr_at reduxes).
Local Notation state_of thread := (thread_state (collective_thread thread)).
Local Notation context_of thread := (thread_context (collective_thread thread)).

Lemma wrr_distinct_exchanges : NoDup (map wpx_result exchanges).
Proof. rewrite map_map. exact distinct. Qed.

Lemma wrr_by_result : forall first second,
  In first reduxes -> In second reduxes -> wpr_result first = wpr_result second -> first = second.
Proof.
  clear -distinct; induction reduxes as [|r rest IH]; intros first second First Second Same; [contradiction|].
  cbn [map] in distinct; apply NoDup_cons_iff in distinct as [Fresh Rest]; destruct First as [<-|First], Second as [<-|Second].
  - reflexivity.
  - exfalso; apply Fresh; rewrite Same; apply in_map; exact Second.
  - exfalso; apply Fresh; rewrite <- Same; apply in_map; exact First.
  - exact (IH Rest _ _ First Second Same).
Qed.

Lemma wrr_of_redux_inj : forall first second,
  In first reduxes -> In second reduxes -> wx_of_redux first = wx_of_redux second -> first = second.
Proof.
  intros first second F S Eq. apply wrr_by_result; [exact F|exact S|].
  exact (f_equal wpx_result Eq).
Qed.

Definition wrr_thread index thread := exists origin, nth_error threads index = Some origin /\
  context_of thread = context_of origin /\ collective_wait thread = None /\
  exists steps rest memory, plan_steps plan index 0 = steps ++ rest /\
    phase_run iw (settings_memory (collective_settings initial)) (context origin) (plan_start plan index 0) (collective_memory initial) steps
      (wf_control exchanges (answer index) (state_of thread)) memory.

Definition wrr_state s := List.length (collective_threads s) = List.length threads /\
  (forall index thread, nth_error (collective_threads s) index = Some thread -> wrr_thread index thread) /\
  collective_local_safety (filled s) /\
  (forall first second, In first (collective_threads s) -> In second (collective_threads s) -> wx_same_warpb first second = true ->
    wf_pending exchanges (state_of first) = wf_pending exchanges (state_of second)).

Definition wrr_followed count s events :=
  (exists schedule, run_trace schedule start = Returned (filled s, events) /\ count <= List.length schedule) /\
  (forall first second, In first (collective_threads s) -> In second (collective_threads s) -> wx_same_warpb first second = true ->
    wf_pending exchanges (state_of first) = wf_pending exchanges (state_of second)).

Lemma wrr_followed_state : forall count s events, wrr_followed count s events -> wrr_state s.
Proof.
  intros count s events [[schedule [Run _]] Pending]; destruct (initial_invariant start plan valid) as [Invariant Tagged].
  destruct (run_preserves start plan valid capable _ _ _ _ _ _ Invariant Tagged Run) as [progress [Reached _]].
  split; [|split; [|split; [|exact Pending]]].
  - pose proof (proj1 (proj2 (proj2 Reached))) as Length; cbn in Length; rewrite !wf_threads_length in Length; exact Length.
  - intros index thread Found.
    assert (Lookup : nth_error (collective_threads (filled s)) index = Some (wf_thread exchanges (answer index) thread))
      by (cbn [wf_state with_collective collective_threads]; rewrite wf_threads_nth, Found; reflexivity).
    destruct (thread_lookup start plan progress _ _ _ Reached Lookup) as [source [Source Progress]].
    cbn [wf_state with_collective collective_threads] in Source; rewrite wf_threads_nth in Source.
    destruct (nth_error threads index) as [origin|] eqn:Origin; [|discriminate]; injection Source as <-.
    exists origin; split; [exact Origin|].
    pose proof (proj1 (proj2 (proj2 (proj2 Reached)))) as Bounded.
    assert (Zero : progress_generation progress (block_of_thread (wf_thread exchanges (answer index) origin)) = 0).
    { pose proof (Bounded index _ ltac:(cbn [wf_state with_collective collective_threads]; rewrite wf_threads_nth, Origin; reflexivity)) as Low.
      cbn [Nat.add] in Low; rewrite unphased in Low; lia. }
    unfold thread_progress in Progress; cbn [Nat.add] in Progress; rewrite Zero in Progress.
    destruct Progress as [Context [_ [Within [[memory Prefix] Waiting]]]].
    split; [exact Context|]; split.
    + destruct Waiting as [None_|[_ [Less _]]]; [|rewrite unphased in Less; lia].
      cbn [wf_thread collective_wait] in None_; destruct (collective_wait thread); [discriminate|reflexivity].
    + exists (firstn (progress_done progress index) (plan_steps plan index 0)), (skipn (progress_done progress index) (plan_steps plan index 0)), memory.
      split; [symmetry; apply firstn_skipn|exact Prefix].
  - eapply (plan_local_safety start plan valid capable); eapply run_trace_reachable; [constructor|exact Run].
Qed.

Local Lemma wrr_same_warp_contexts : forall leader first second, context_of first = context_of second ->
  wx_same_warpb leader first = wx_same_warpb leader second.
Proof. intros leader first second Same; unfold wx_same_warpb, block_of_thread, wx_thread_x; rewrite Same; reflexivity. Qed.
Local Lemma wrr_same_leader_contexts : forall leader other thread, context_of leader = context_of other ->
  wx_same_warpb leader thread = wx_same_warpb other thread.
Proof. intros leader first second Same; unfold wx_same_warpb, block_of_thread, wx_thread_x; rewrite Same; reflexivity. Qed.
Local Lemma wrr_lane_contexts : forall first second, context_of first = context_of second -> wx_lane first = wx_lane second.
Proof. intros first second Same; unfold wx_lane, wx_thread_x; rewrite Same; reflexivity. Qed.
Local Lemma wrr_members_contexts : forall leader other first second, context_of leader = context_of other ->
  map (fun thread => context_of thread) first = map (fun thread => context_of thread) second ->
  map (fun thread => context_of thread) (filter (wx_same_warpb leader) first) =
  map (fun thread => context_of thread) (filter (wx_same_warpb other) second).
Proof.
  intros leader other first second Leader; revert second; induction first as [|a first IH]; intros [|b second] Same; try discriminate; [reflexivity|].
  cbn [map] in Same; injection Same as Head Tail; cbn [filter].
  rewrite (wrr_same_warp_contexts _ _ _ Head), (wrr_same_leader_contexts _ _ b Leader).
  destruct (wx_same_warpb other b); cbn [map]; rewrite ?Head, (IH _ Tail); reflexivity.
Qed.
Local Lemma wrr_linear_contexts : forall first second, map (fun thread => context_of thread) first = map (fun thread => context_of thread) second ->
  forallb wx_linearb first = forallb wx_linearb second.
Proof.
  induction first as [|a first IH]; intros [|b second] Same; try discriminate; [reflexivity|].
  cbn [map] in Same; injection Same as Head Tail; cbn [forallb]; rewrite (IH _ Tail); unfold wx_linearb; rewrite Head; reflexivity.
Qed.
Local Lemma wrr_same_warp_refl : forall thread, wx_same_warpb thread thread = true.
Proof. intros; unfold wx_same_warpb; rewrite N.eqb_refl, Z.eqb_refl; reflexivity. Qed.
Local Lemma wrr_same_warp_spec : forall first second, wx_same_warpb first second = true <->
  block_of_thread first = block_of_thread second /\ (wx_thread_x first / 32 = wx_thread_x second / 32)%Z.
Proof. intros; unfold wx_same_warpb; rewrite Bool.andb_true_iff, N.eqb_eq, Z.eqb_eq; reflexivity. Qed.
Local Lemma wrr_same_warp_sibling : forall leader first second, wx_same_warpb leader first = true -> wx_same_warpb leader second = true ->
  wx_same_warpb first second = true.
Proof. intros leader first second First Second; apply wrr_same_warp_spec in First, Second; apply wrr_same_warp_spec; destruct First, Second; split; congruence. Qed.
Local Lemma wrr_lane_bound : forall thread, wx_lane thread < 32.
Proof. intros; unfold wx_lane; pose proof (Z.mod_pos_bound (wx_thread_x thread) 32 ltac:(lia)); lia. Qed.

Section Reached.
Variable s : barrier_state.
Hypothesis reached : wrr_state s.

Lemma wrr_contexts : map (fun thread => context_of thread) (collective_threads s) = map (fun thread => context_of thread) threads.
Proof.
  apply nth_error_ext; intros index; rewrite !nth_error_map.
  destruct (nth_error (collective_threads s) index) as [thread|] eqn:Found.
  - destruct (proj1 (proj2 reached) _ _ Found) as [origin [-> [Context _]]]; cbn; rewrite Context; reflexivity.
  - apply nth_error_None in Found; rewrite (proj1 reached) in Found; apply nth_error_None in Found; rewrite Found; reflexivity.
Qed.

Lemma wrr_members : forall index leader, nth_error (collective_threads s) index = Some leader ->
  let members := filter (wx_same_warpb leader) (collective_threads s) in
  forallb wx_linearb members = true /\ List.length members = 32 /\
  forall lane, lane < 32 -> exists thread, In thread members /\ wx_lane thread = lane.
Proof.
  intros index leader Found members; destruct (proj1 (proj2 reached) _ _ Found) as [origin [Origin [Context _]]].
  pose proof (wrr_members_contexts leader origin _ _ Context wrr_contexts) as Same; fold members in Same.
  destruct (warps origin (nth_error_In _ _ Origin)) as [Linear [Length Lanes]].
  split; [rewrite (wrr_linear_contexts _ _ Same); exact Linear|].
  split; [apply (f_equal (@List.length _)) in Same; rewrite !length_map in Same; congruence|].
  intros lane Lane; destruct (Lanes lane Lane) as [thread [Member At]].
  apply (in_map (fun thread => context_of thread)) in Member; rewrite <- Same in Member; apply in_map_iff in Member as [other [Equal Member]].
  exists other; split; [exact Member|rewrite (wrr_lane_contexts _ _ Equal); exact At].
Qed.

Lemma wrr_at_member : forall thread r env next, at_ thread = Some (r, env, next) -> In r reduxes.
Proof.
  intros thread r env next At. unfold wxr_at in At.
  destruct (collective_wait thread); [discriminate|].
  destruct (thread_state (collective_thread thread)) as [expected types region lenv k|]; [|discriminate].
  destruct expected; try discriminate.
  destruct types; try discriminate.
  destruct region as [|instr rest]; try discriminate.
  destruct instr; try discriminate.
  destruct k; try discriminate.
  destruct (find (fun x => Nat.eqb (wpr_result x) result) reduxes) as [found|] eqn:F; [|discriminate].
  cbn in At; injection At as <- _ _. apply find_some in F as [Hin _]. exact Hin.
Qed.

Lemma wrr_word : forall index thread r env next, nth_error (collective_threads s) index = Some thread -> at_ thread = Some (r, env, next) ->
  In r reduxes /\ env (wpr_word r) = Some (ScalarBinding (Bits (Integer W32) (word index r))).
Proof.
  intros index thread r env next Found At.
  pose proof (wrr_at_member _ _ _ _ At) as Member. split; [exact Member|].
  assert (AtEx : wx_at exchanges thread = Some (wx_of_redux r, env, next))
    by (rewrite wrr_at_eq, At; reflexivity).
  rewrite wx_at_fill in AtEx.
  destruct (proj1 (proj2 reached) _ _ Found) as [origin [Origin [Context [Wait [steps [rest [memory [Split Run]]]]]]]]; rewrite Wait in AtEx.
  destruct (arrives index origin r Origin Member) as [steps' [rest' [control [memory' [local [following [Split' [Run' [At' Word]]]]]]]]].
  pose proof (wf_at_fill exchanges (answer index) (state_of thread)) as Fill; rewrite AtEx in Fill; cbn [option_map] in Fill.
  assert (Distinct : NoDup (wf_pending exchanges (plan_start plan index 0))).
  { assert (Lookup : nth_error (collective_threads start) index = Some (wf_thread exchanges (answer index) origin))
      by (cbn [wf_state with_collective collective_threads]; rewrite wf_threads_nth, Origin; reflexivity).
    rewrite (proj1 (plan_initial _ _ _ _ valid _ _ Lookup)); cbn [wf_thread collective_thread thread_state].
    rewrite wf_pending_fill, (pending _ (nth_error_In _ _ Origin)); exact (NoDup_map_inv _ _ wrr_distinct_exchanges). }
  rewrite Split in Split'; pose proof (wf_prefix_unique _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Distinct Split' Run Run' Fill At') as Same.
  rewrite <- Same, Fill in At'; injection At' as -> _; exact Word.
Qed.

Lemma wrr_receive : forall index thread r env next words, nth_error (collective_threads s) index = Some thread ->
  at_ thread = Some (r, env, next) -> redux_warp_eval (wpr_op r) words = answer index (wx_of_redux r) ->
  exists local, let after := {| collective_thread := {| thread_context := context_of thread; thread_state := ThreadRunning ReturnExit [] next local FinishThread |};
      collective_generation := collective_generation thread; collective_wait := None |} in
    wxr_receive device reduxes r words thread = Returned after /\
    step_collective_thread (collective_settings s) (collective_capabilities s) (wf_thread exchanges (answer index) thread) (collective_memory s) =
      Returned (wf_thread exchanges (answer index) after, collective_memory s).
Proof.
  intros index thread r env next words Found At EvalEq.
  assert (Lookup : nth_error (collective_threads (filled s)) index = Some (wf_thread exchanges (answer index) thread))
    by (cbn [wf_state with_collective collective_threads]; rewrite wf_threads_nth, Found; reflexivity).
  assert (Control : match collective_wait thread with None => wf_at exchanges (state_of thread) | Some _ => None end = Some (wx_of_redux r, env, next)).
  { rewrite <- wx_at_fill, wrr_at_eq, At; reflexivity. }
  destruct (proj1 (proj2 reached) _ _ Found) as [_ [_ [_ [Wait _]]]]; rewrite Wait in Control.
  destruct (wf_at_shape _ _ _ _ _ Control) as [result [operation [operands [State [Find [Result _]]]]]].
  destruct (proj1 (proj2 (proj2 reached)) index _ Lookup) as [after [memory Step]];
    [cbn [wf_thread collective_wait]; rewrite Wait; reflexivity|cbn [wf_thread collective_thread thread_state]; rewrite State; discriminate|].
  cbn [wf_state with_collective collective_settings collective_capabilities collective_memory] in Step.
  assert (Open : step_collective_thread (collective_settings s) (collective_capabilities s) (wf_thread exchanges (answer index) thread) (collective_memory s) =
    bind_execution (check_bound_launch_context (settings_limits (collective_settings s)) (settings_shape (collective_settings s)) (context_of thread)) (fun _ =>
    bind_execution (step_thread (launch_index_width (settings_limits (collective_settings s))) (settings_memory (collective_settings s))
      (PhysicalContext (settings_limits (collective_settings s)) (context_of thread)) (wf_control exchanges (answer index) (state_of thread))
      (collective_memory s)) (fun '(control, m) => Returned ({| collective_thread := {| thread_context := context_of thread; thread_state := control |};
        collective_generation := collective_generation thread; collective_wait := None |}, m)))).
  { unfold step_collective_thread; cbn [wf_thread collective_thread thread_context thread_state collective_wait collective_generation].
    rewrite Wait, State; cbn [option_map wf_control wf_top wf_region wf_instruction]; rewrite Find; reflexivity. }
  rewrite Open in Step |- *; destruct (check_bound_launch_context _ _ _) as [[]|r0| |r0|r0]; try discriminate; cbn [bind_execution] in Step |- *.
  destruct (check_execution_context (launch_index_width (settings_limits (collective_settings s)))
    (PhysicalContext (settings_limits (collective_settings s)) (context_of thread))) as [[]|r0| |r0|r0] eqn:Checked;
    try (unfold step_thread in Step; rewrite Checked in Step; discriminate).
  rewrite (wf_step_exchange _ _ _ _ _ _ _ _ _ _ (range index (wx_of_redux r)) Checked Control) in Step |- *.
  destruct (bind_fresh env (wpx_result (wx_of_redux r)) _) as [local|r0| |r0|r0] eqn:Bind; try discriminate.
  exists local; split; [|reflexivity].
  unfold wxr_receive; rewrite At, (premise (wpr_op r) words (wx_lane thread) (wrr_lane_bound thread)), EvalEq.
  cbn [wpx_result wx_of_redux] in Bind; rewrite Bind; reflexivity.
Qed.

Lemma wrr_receive_warp : forall settings capabilities memory publications r words leader pool first prefix,
  List.length prefix = first ->
  (forall offset thread, nth_error pool offset = Some thread -> wx_same_warpb leader thread = true ->
    exists next local,
      let after := {| collective_thread := {| thread_context := context_of thread; thread_state := ThreadRunning ReturnExit [] next local FinishThread |};
        collective_generation := collective_generation thread; collective_wait := None |} in
      wf_pending exchanges (state_of thread) = wx_of_redux r :: wf_pending exchanges (state_of after) /\
      wxr_receive device reduxes r words thread = Returned after /\
      thread_access (launch_index_width (settings_limits settings)) (settings_memory settings)
        (PhysicalContext (settings_limits settings) (context_of thread)) (wf_control exchanges (answer (first + offset)) (state_of thread)) memory = Returned None /\
      step_collective_thread settings capabilities (wf_thread exchanges (answer (first + offset)) thread) memory =
        Returned (wf_thread exchanges (answer (first + offset)) after, memory)) ->
  exists later schedule, wxr_receive_warp device reduxes r words leader pool = Returned later /\
    (existsb (wx_same_warpb leader) pool = true -> 1 <= List.length schedule) /\
    Forall2 (fun thread after => context_of after = context_of thread /\ (if wx_same_warpb leader thread
      then wf_pending exchanges (state_of thread) = wx_of_redux r :: wf_pending exchanges (state_of after) else after = thread)) pool later /\
    run_trace schedule {| collective_settings := settings; collective_capabilities := capabilities;
      collective_threads := prefix ++ wf_threads exchanges answer first pool; collective_memory := memory; collective_publications := publications |} =
    Returned ({| collective_settings := settings; collective_capabilities := capabilities;
      collective_threads := prefix ++ wf_threads exchanges answer first later; collective_memory := memory; collective_publications := publications |}, []).
Proof.
  intros settings capabilities memory publications r words leader pool.
  induction pool as [|thread pool IH]; intros first prefix Length Each.
  - exists [], []; split; [reflexivity|]; split; [discriminate|]; split; [constructor|reflexivity].
  - assert (Step : exists after schedule, (if wx_same_warpb leader thread then wxr_receive device reduxes r words thread else Returned thread) = Returned after /\
      (wx_same_warpb leader thread = true -> List.length schedule = 1) /\ context_of after = context_of thread /\
      (if wx_same_warpb leader thread then wf_pending exchanges (state_of thread) = wx_of_redux r :: wf_pending exchanges (state_of after) else after = thread) /\
      run_trace schedule {| collective_settings := settings; collective_capabilities := capabilities;
        collective_threads := prefix ++ wf_threads exchanges answer first (thread :: pool); collective_memory := memory; collective_publications := publications |} =
      Returned ({| collective_settings := settings; collective_capabilities := capabilities;
        collective_threads := prefix ++ wf_threads exchanges answer first (after :: pool); collective_memory := memory; collective_publications := publications |}, [])).
    { destruct (wx_same_warpb leader thread) eqn:Same; [|exists thread, []; repeat split; discriminate].
      destruct (Each 0 thread eq_refl Same) as [next [local [Pending [Receive [Access Step]]]]]; rewrite Nat.add_0_r in Access, Step.
      eexists; exists [AdvanceThread first]; split; [exact Receive|]; split; [reflexivity|]; split; [reflexivity|]; split; [exact Pending|].
      cbn [run_trace]; unfold traced_action, collective_action, advance_collective, action_events.
      cbn [collective_threads collective_settings collective_capabilities collective_memory collective_publications wf_threads].
      rewrite nth_error_app2 by lia; replace (first - List.length prefix) with 0 by lia; cbn [nth_error].
      rewrite Step; cbn [bind_execution wf_thread collective_thread thread_context thread_state]; rewrite Access; cbn [bind_execution app].
      unfold with_collective; cbn [collective_settings collective_capabilities collective_publications]; do 3 f_equal.
      apply wrr_replace_collective_middle; exact Length. }
    destruct Step as [after [schedule [Receive [One [Context [Pending Run]]]]]].
    destruct (IH (S first) (prefix ++ [wf_thread exchanges (answer first) after])) as [later [rest [Receives [Some_ [Related Rest]]]]].
    { rewrite length_app; cbn; lia. }
    { intros offset other Found Same; replace (S first + offset) with (first + S offset) by lia; exact (Each (S offset) other Found Same). }
    exists (after :: later), (schedule ++ rest); split; [cbn [wxr_receive_warp]; rewrite Receive; cbn [bind_execution]; rewrite Receives; reflexivity|].
    split; [cbn [existsb]; rewrite length_app; destruct (wx_same_warpb leader thread); [rewrite (One eq_refl); lia|intros Other; specialize (Some_ Other); lia]|].
    split; [constructor; [split; assumption|exact Related]|].
    rewrite run_trace_append, Run; cbn [bind_execution wf_threads].
    rewrite <- !app_assoc in Rest; cbn [app] in Rest; rewrite Rest; reflexivity.
Qed.

Lemma wrr_ready : forall r thread, In r reduxes -> wxr_ready reduxes r thread = true ->
  exists env next, at_ thread = Some (r, env, next).
Proof.
  intros r thread Member Ready; unfold wxr_ready in Ready; destruct (at_ thread) as [[[other env] next]|] eqn:At; [|discriminate].
  apply Nat.eqb_eq in Ready; exists env, next; replace r with other; [reflexivity|].
  apply wrr_by_result; [exact (wrr_at_member _ _ _ _ At)|exact Member|exact Ready].
Qed.

Lemma wrr_exchange_warp : forall index leader r env next, nth_error (collective_threads s) index = Some leader ->
  at_ leader = Some (r, env, next) -> forallb (wxr_ready reduxes r) (filter (wx_same_warpb leader) (collective_threads s)) = true ->
  exists later schedule, let after := with_collective s later (collective_memory s) (collective_publications s) in
    wxr_exchange_warp device reduxes index s = Returned after /\ 1 <= List.length schedule /\
    run_trace schedule (filled s) = Returned (filled after, []) /\
    forall first second, In first later -> In second later -> wx_same_warpb first second = true ->
      wf_pending exchanges (state_of first) = wf_pending exchanges (state_of second).
Proof.
  intros index leader r env next Found At Ready; pose proof (wrr_members index leader Found) as [Linear [Length Lanes]].
  destruct (wrr_word _ _ _ _ _ Found At) as [Member _].
  set (members := filter (wx_same_warpb leader) (collective_threads s)) in *; rewrite forallb_forall in Ready.
  assert (Word : forall thread, In thread members -> exists position, nth_error (collective_threads s) position = Some thread /\
    wxr_word reduxes thread = Some (word position r)).
  { intros thread In_; destruct (wrr_ready _ _ Member (Ready _ In_)) as [local [rest Here]].
    apply filter_In in In_ as [In_ _]; destruct (In_nth_error _ _ In_) as [position Position]; exists position; split; [exact Position|].
    unfold wxr_word; rewrite Here, (proj2 (wrr_word _ _ _ _ _ Position Here)); reflexivity. }
  assert (EvalMatch : forall position thread, nth_error (collective_threads s) position = Some thread -> wx_same_warpb leader thread = true ->
    redux_warp_eval (wpr_op r) (wxr_words reduxes members) = answer position (wx_of_redux r)).
  { intros position thread Position Same.
    destruct (proj1 (proj2 reached) _ _ Position) as [origin [Origin [Context _]]].
    destruct (answers position origin r Member Origin) as [warp_words [Hww Hans]].
    rewrite Hans. apply redux_warp_eval_ext. intros lane Hlane.
    destruct (Lanes lane Hlane) as [partner [Partner Hpl]].
    unfold wxr_words; destruct (find (fun t => Nat.eqb (wx_lane t) lane) members) as [found|] eqn:Find;
      [|pose proof (find_none _ _ Find _ Partner) as Wrong; cbn in Wrong; apply Nat.eqb_neq in Wrong; contradiction].
    apply find_some in Find as [In_ Lane']; apply Nat.eqb_eq in Lane'.
    destruct (Word found In_) as [peer [Peer ->]]; apply filter_In in In_ as [_ Same'].
    destruct (proj1 (proj2 reached) _ _ Peer) as [origin' [Origin' [Context' _]]].
    rewrite <- Lane', (wrr_lane_contexts _ _ Context').
    symmetry. apply (Hww peer origin' Origin').
    rewrite <- (wrr_same_warp_contexts _ _ _ Context'), <- (wrr_same_leader_contexts _ _ found Context).
    exact (wrr_same_warp_sibling _ _ _ Same Same'). }
  destruct (wrr_receive_warp (collective_settings s) (collective_capabilities s) (collective_memory s) (collective_publications s)
    r (wxr_words reduxes members) leader (collective_threads s) 0 [] eq_refl) as [later [schedule [Receive [Some_ [Related Run]]]]].
  { intros position thread Position Same; cbn [Nat.add].
    destruct (wrr_ready r thread Member (Ready _ ltac:(apply filter_In; split; [eapply nth_error_In; exact Position|exact Same]))) as [local [rest Here]].
    destruct (wrr_receive _ _ _ _ _ _ Position Here (EvalMatch _ _ Position Same)) as [bound [Receives Steps]].
    assert (HereEx : wx_at exchanges thread = Some (wx_of_redux r, local, rest))
      by (rewrite wrr_at_eq, Here; reflexivity).
    exists rest, bound; split; [|split; [exact Receives|split; [|exact Steps]]].
    - rewrite wx_at_fill in HereEx; destruct (collective_wait thread); [discriminate|]; exact (wf_pending_at _ _ _ _ _ HereEx).
    - rewrite wf_access, wx_at_fill in *; destruct (collective_wait thread); [discriminate|].
      destruct (wf_at_shape _ _ _ _ _ HereEx) as [result [operation [operands [-> _]]]]; reflexivity. }
  exists later, schedule; split; [|split; [|split; [exact Run|]]].
  - unfold wxr_exchange_warp; rewrite Found, At; fold members; rewrite Linear; cbn [negb].
    replace (forallb (fun lane => existsb (fun t => Nat.eqb (wx_lane t) lane) members) (seq 0 32)) with true.
    2:{ symmetry; apply forallb_forall; intros lane Lane; apply in_seq in Lane; destruct (Lanes lane ltac:(lia)) as [thread [In_ Equal]].
        apply existsb_exists; exists thread; split; [exact In_|apply Nat.eqb_eq; exact Equal]. }
    rewrite Length; cbn [Nat.eqb andb]; rewrite (proj2 (forallb_forall _ _) Ready).
    replace (forallb _ members) with true.
    2:{ symmetry; apply forallb_forall; intros thread In_; destruct (Word thread In_) as [position [_ ->]]; reflexivity. }
    rewrite Receive; reflexivity.
  - apply Some_, existsb_exists; exists leader; split; [eapply nth_error_In; exact Found|apply wrr_same_warp_refl].
  - intros first second First Second Same.
    assert (Back : forall after, In after later -> exists thread, In thread (collective_threads s) /\ context_of after = context_of thread /\
      (if wx_same_warpb leader thread then wf_pending exchanges (state_of thread) = wx_of_redux r :: wf_pending exchanges (state_of after) else after = thread)).
    { clear -Related; induction Related as [|thread after pool later Head Tail IH]; intros other In_; [contradiction|].
      destruct In_ as [<-|In_]; [exists thread; split; [left; reflexivity|exact Head]|destruct (IH _ In_) as [found [F Rest]]; exists found; split; [right; exact F|exact Rest]]. }
    destruct (Back _ First) as [a [A [Context Pa]]], (Back _ Second) as [b [B [Context' Pb]]].
    rewrite (wrr_same_leader_contexts _ _ _ Context), (wrr_same_warp_contexts _ _ _ Context') in Same.
    pose proof (proj2 (proj2 (proj2 reached)) a b A B Same) as Equal.
    replace (wx_same_warpb leader b) with (wx_same_warpb leader a) in Pb.
    2:{ apply wrr_same_warp_spec in Same as [Block X]; unfold wx_same_warpb; rewrite Block, X; reflexivity. }
    destruct (wx_same_warpb leader a); [rewrite Pa, Pb in Equal; injection Equal as Equal; exact Equal|subst; exact Equal].
Qed.
End Reached.

Local Notation action := (wxr_action device reduxes).
Lemma wrr_exchange_member : forall count s events index leader r env next, wrr_followed count s events ->
  nth_error (collective_threads s) index = Some leader -> at_ leader = Some (r, env, next) ->
  forallb (wxr_ready reduxes r) (filter (wx_same_warpb leader) (collective_threads s)) = true ->
  exists after, action (WarpExchangeAction index) s = Returned (after, []) /\ wrr_followed (S count) after events.
Proof.
  intros count s events index leader r env next Followed Found At Ready.
  destruct (wrr_exchange_warp s (wrr_followed_state _ _ _ Followed) _ _ _ _ _ Found At Ready) as [later [schedule [Exchange [Some_ [Run Pending]]]]].
  eexists; split; [cbn [wxr_action]; rewrite Exchange; reflexivity|].
  destruct Followed as [[before [Before Count]] _]; split; [|exact Pending].
  exists (before ++ schedule); split; [rewrite run_trace_append, Before; cbn [bind_execution]; rewrite Run; cbn [bind_execution]; rewrite app_nil_r; reflexivity|].
  rewrite length_app; lia.
Qed.

Lemma wrr_wait : forall s index thread, wrr_state s -> nth_error (collective_threads s) index = Some thread -> collective_wait thread = None.
Proof. intros s index thread Reached Found; destruct (proj1 (proj2 Reached) _ _ Found) as [_ [_ [_ [Wait _]]]]; exact Wait. Qed.

Lemma wrr_settings : forall count s events, wrr_followed count s events -> collective_settings s = collective_settings initial.
Proof.
  intros count s events [[schedule [Run _]] _]; destruct (initial_invariant start plan valid) as [Invariant Tagged].
  destruct (run_preserves start plan valid capable _ _ _ _ _ _ Invariant Tagged Run) as [progress [Reached _]]; exact (proj1 Reached).
Qed.
Lemma wrr_bound : forall s index thread, wrr_state s -> nth_error (collective_threads s) index = Some thread ->
  check_bound_launch_context (settings_limits (collective_settings initial)) (settings_shape (collective_settings initial)) (context_of thread) = Returned tt.
Proof.
  intros s index thread Reached Found; destruct (proj1 (proj2 Reached) _ _ Found) as [origin [Origin [-> _]]].
  apply (plan_bound_contexts _ _ _ _ valid (wf_thread exchanges (answer index) origin)); apply (nth_error_In _ index).
  cbn [wf_state with_collective collective_threads]; rewrite wf_threads_nth, Origin; reflexivity.
Qed.

Theorem wrr_action_preserves : forall count s events step next later, wrr_followed count s events ->
  action step s = Returned (next, later) -> wrr_followed (S count) next (events ++ later).
Proof.
  intros count s events step next later Followed Action; pose proof (wrr_followed_state _ _ _ Followed) as Reached.
  destruct step as [[index|index]|index]; cbn [wxr_action] in Action.
  - destruct (nth_error (collective_threads s) index) as [thread|] eqn:Found; cbn [option_map] in Action;
      [|unfold traced_action, collective_action, advance_collective in Action; rewrite Found in Action; discriminate].
    destruct (at_ thread) eqn:At; [discriminate|].
    assert (AtEx : wx_at exchanges thread = None) by (rewrite wrr_at_eq, At; reflexivity).
    pose proof (wf_advance exchanges answer _ _ _ Found AtEx) as Fill; rewrite Action in Fill; cbn [wf_map bind_execution fst snd] in Fill.
    destruct Followed as [[before [Before Count]] Pending]; split.
    + exists (before ++ [AdvanceThread index]); split; [|rewrite length_app; cbn; lia].
      rewrite run_trace_append, Before; cbn [bind_execution run_trace]; rewrite Fill; cbn [bind_execution]; rewrite app_nil_r; reflexivity.
    + unfold traced_action, collective_action, advance_collective in Action; rewrite Found in Action.
      destruct (step_collective_thread _ _ _ _) as [[after memory]|r0| |r0|r0] eqn:Step; try discriminate; cbn [bind_execution] in Action.
      destruct (action_events _ _ _); try discriminate; injection Action as <- _.
      assert (Same : context_of after = context_of thread /\ wf_pending exchanges (state_of after) = wf_pending exchanges (state_of thread)).
      { split; [exact (step_collective_context _ _ _ _ _ _ Step)|].
        pose proof (wrr_wait _ _ _ Reached Found) as Wait; rewrite wx_at_fill, Wait in AtEx; unfold step_collective_thread in Step.
        destruct (check_bound_launch_context _ _ _) as [[]|r0| |r0|r0]; try discriminate; cbn [bind_execution] in Step; rewrite Wait in Step.
        destruct (state_of thread) as [expected types region env k|] eqn:State;
          [destruct region as [kind ids|instruction following]; [|destruct instruction]|].
        all: try (destruct (step_thread _ _ _ _ _) as [[control m]|r0| |r0|r0] eqn:Run; try discriminate; injection Step as <- _;
          exact (wf_pending_step _ _ _ _ _ _ _ _ AtEx Run)).
        destruct (_ && _); [|discriminate]; destruct operands; [injection Step as <- _; cbn [collective_thread]; rewrite State; reflexivity|discriminate]. }
      assert (Back : forall other, In other (replace_collective index after (collective_threads s)) -> exists origin,
        In origin (collective_threads s) /\ context_of other = context_of origin /\ wf_pending exchanges (state_of other) = wf_pending exchanges (state_of origin)).
      { intros other In_; destruct (In_nth_error _ _ In_) as [position Position]; destruct (Nat.eq_dec position index) as [->|Other].
        - assert (other = after).
          { clear -Position Found; revert index Position Found; induction (collective_threads s) as [|head pool IH]; intros [|index] Position Found;
              cbn in Position, Found; try discriminate; [congruence|eapply IH; eassumption]. }
          subst other; exists thread; split; [eapply nth_error_In; exact Found|exact Same].
        - rewrite replace_collective_frame in Position by exact Other; exists other; split; [eapply nth_error_In; exact Position|auto]. }
      cbn [with_collective collective_threads]; intros first second First Second Warp.
      destruct (Back _ First) as [a [A [Ca Pa]]], (Back _ Second) as [b [B [Cb Pb]]]; rewrite Pa, Pb; apply Pending; [exact A|exact B|].
      rewrite <- (wrr_same_leader_contexts _ _ _ Ca), <- (wrr_same_warp_contexts _ _ _ Cb); exact Warp.
  - unfold traced_action, collective_action, release_block in Action; destruct (nth_error (collective_threads s) index) as [thread|] eqn:Found; [|discriminate].
    rewrite (wrr_wait _ _ _ Reached Found) in Action; discriminate.
  - destruct (nth_error (collective_threads s) index) as [leader|] eqn:Found; [|unfold wxr_exchange_warp in Action; rewrite Found in Action; discriminate].
    destruct (at_ leader) as [[[r env] following]|] eqn:At; [|unfold wxr_exchange_warp in Action; rewrite Found, At in Action; discriminate].
    destruct (forallb (wxr_ready reduxes r) (filter (wx_same_warpb leader) (collective_threads s))) eqn:Ready.
    + destruct (wrr_exchange_member _ _ _ _ _ _ _ _ Followed Found At Ready) as [after [Exchange After]].
      cbn [wxr_action] in Exchange; rewrite Exchange in Action; injection Action as <- <-; rewrite app_nil_r; exact After.
    + unfold wxr_exchange_warp in Action; rewrite Found, At, Ready in Action.
      destruct (negb _); [discriminate|]; destruct (_ && _); discriminate.
Qed.

Theorem wrr_defined : forall count s events step reason, wrr_followed count s events -> action step s <> Undefined reason.
Proof.
  intros count s events step reason Followed Action; pose proof (wrr_followed_state _ _ _ Followed) as Reached.
  destruct step as [[index|index]|index]; cbn [wxr_action] in Action.
  - destruct (nth_error (collective_threads s) index) as [thread|] eqn:Found; cbn [option_map] in Action;
      [|unfold traced_action, collective_action, advance_collective in Action; rewrite Found in Action; discriminate].
    destruct (at_ thread) eqn:At; [discriminate|].
    assert (AtEx : wx_at exchanges thread = None) by (rewrite wrr_at_eq, At; reflexivity).
    pose proof (wf_step_thread exchanges (answer index) (collective_settings s) (collective_capabilities s) _ (collective_memory s) AtEx) as Fill.
    destruct (state_of thread) as [expected types region env k|] eqn:State.
    + destruct (proj1 (proj2 (proj2 Reached)) index (wf_thread exchanges (answer index) thread)) as [next [memory Step]].
      * cbn [wf_state with_collective collective_threads]; rewrite wf_threads_nth, Found; reflexivity.
      * cbn [wf_thread collective_wait]; rewrite (wrr_wait _ _ _ Reached Found); reflexivity.
      * cbn [wf_thread collective_thread thread_state]; rewrite State, wf_control_running; discriminate.
      * cbn [wf_state with_collective collective_settings collective_capabilities collective_memory] in Step; rewrite Step in Fill.
        unfold traced_action, collective_action, advance_collective in Action; rewrite Found in Action.
        destruct (step_collective_thread _ _ thread _) as [[after final]|r0| |r0|r0] eqn:Real; try discriminate.
        cbn [bind_execution] in Action; unfold action_events in Action; rewrite Found in Action.
        destruct (collective_access_exists _ _ _ _ _ _ Real) as [event Event]; rewrite Event in Action; discriminate.
    + unfold traced_action, collective_action, advance_collective, step_collective_thread in Action; rewrite Found, (wrr_wait _ _ _ Reached Found), State in Action.
      rewrite (wrr_settings _ _ _ Followed), (wrr_bound _ _ _ Reached Found) in Action; cbn [bind_execution] in Action.
      unfold step_thread, check_execution_context in Action.
      pose proof (wrr_bound _ _ _ Reached Found) as Bound; unfold check_bound_launch_context in Bound.
      destruct (launch_shape_eqb _ _); [rewrite Bound in Action|discriminate]; destruct (index_width_eqb _ _); discriminate.
  - unfold traced_action, collective_action, release_block in Action; destruct (nth_error (collective_threads s) index) as [thread|] eqn:Found; [|discriminate].
    rewrite (wrr_wait _ _ _ Reached Found) in Action; discriminate.
  - destruct (nth_error (collective_threads s) index) as [leader|] eqn:Found; [|unfold wxr_exchange_warp in Action; rewrite Found in Action; discriminate].
    destruct (at_ leader) as [[[r env] following]|] eqn:At; [|unfold wxr_exchange_warp in Action; rewrite Found, At in Action; discriminate].
    destruct (forallb (wxr_ready reduxes r) (filter (wx_same_warpb leader) (collective_threads s))) eqn:Ready.
    + destruct (wrr_exchange_member _ _ _ _ _ _ _ _ Followed Found At Ready) as [after [Exchange _]]; cbn [wxr_action] in Exchange; congruence.
    + unfold wxr_exchange_warp in Action; rewrite Found, At, Ready in Action; destruct (negb _); [discriminate|]; destruct (_ && _); discriminate.
Qed.

Theorem wrr_progress : forall count s events, wrr_followed count s events ->
  collective_finished s \/ exists step next, action step s = Returned next.
Proof.
  intros count s events Followed; pose proof (wrr_followed_state _ _ _ Followed) as Reached.
  destruct (existsb (fun thread => negb (thread_finishedb (collective_thread thread)) && match at_ thread with None => true | _ => false end)
    (collective_threads s)) eqn:Free.
  { right; apply existsb_exists in Free as [thread [In_ Free]]; apply Bool.andb_true_iff in Free as [Unfinished At].
    destruct (at_ thread) eqn:Here; [discriminate|]; destruct (In_nth_error _ _ In_) as [index Found].
    assert (HereEx : wx_at exchanges thread = None) by (rewrite wrr_at_eq, Here; reflexivity).
    destruct (proj1 (proj2 (proj2 Reached)) index (wf_thread exchanges (answer index) thread)) as [next [memory Step]].
    - cbn [wf_state with_collective collective_threads]; rewrite wf_threads_nth, Found; reflexivity.
    - cbn [wf_thread collective_wait]; rewrite (wrr_wait _ _ _ Reached Found); reflexivity.
    - unfold thread_finishedb in Unfinished; cbn [wf_thread collective_thread thread_state].
      destruct (state_of thread); [rewrite wf_control_running; discriminate|discriminate].
    - pose proof (wf_step_thread exchanges (answer index) (collective_settings s) (collective_capabilities s) _ (collective_memory s) HereEx) as Fill.
      cbn [wf_state with_collective collective_settings collective_capabilities collective_memory] in Step; rewrite Step in Fill.
      destruct (step_collective_thread _ _ thread _) as [[after final]|r0| |r0|r0] eqn:Real; try discriminate.
      destruct (collective_access_exists _ _ _ _ _ _ Real) as [event Event].
      exists (GeneralAction (AdvanceThread index)); eexists; cbn [wxr_action]; rewrite Found; cbn [option_map]; rewrite Here.
      unfold traced_action, collective_action, advance_collective, action_events; rewrite Found, Real; cbn [bind_execution]; rewrite Event; reflexivity. }
  destruct (collective_finishedb s) eqn:Finished; [left; apply collective_finishedb_spec; exact Finished|right].
  assert (Every : forall thread, In thread (collective_threads s) -> state_of thread = ThreadFinished \/ exists r env next, at_ thread = Some (r, env, next)).
  { intros thread In_; destruct (at_ thread) as [[[r env] next]|] eqn:At; [right; eauto|left].
    destruct (state_of thread) eqn:State; [exfalso|reflexivity].
    assert (Wrong : existsb (fun thread => negb (thread_finishedb (collective_thread thread)) && match at_ thread with None => true | _ => false end)
      (collective_threads s) = true) by (apply existsb_exists; exists thread; split; [exact In_|unfold thread_finishedb; rewrite State, At; reflexivity]).
    congruence. }
  assert (Open : exists leader, In leader (collective_threads s) /\ state_of leader <> ThreadFinished).
  { unfold collective_finishedb in Finished; destruct (existsb (fun thread => negb (thread_finishedb (collective_thread thread))) (collective_threads s)) eqn:Some_.
    - apply existsb_exists in Some_ as [leader [In_ Open]]; exists leader; split; [exact In_|intros State; unfold thread_finishedb in Open; rewrite State in Open; discriminate].
    - exfalso; rewrite <- Bool.not_true_iff_false in Finished; apply Finished; apply forallb_forall; intros thread In_.
      destruct (In_nth_error _ _ In_) as [index Found]; rewrite (wrr_wait _ _ _ Reached Found), Bool.andb_true_r.
      destruct (thread_finishedb (collective_thread thread)) eqn:Done; [reflexivity|].
      assert (Wrong : existsb (fun thread => negb (thread_finishedb (collective_thread thread))) (collective_threads s) = true)
        by (apply existsb_exists; exists thread; rewrite Done; auto).
      congruence. }
  destruct Open as [leader [In_ Open]]; destruct (Every _ In_) as [Done|[r [env [next At]]]]; [contradiction|].
  destruct (In_nth_error _ _ In_) as [index Found].
  destruct (wrr_exchange_member _ _ _ _ _ _ _ _ Followed Found At) as [after [Exchange _]]; [|eauto].
  apply forallb_forall; intros thread Member; apply filter_In in Member as [Member Same].
  pose proof (proj2 (proj2 (proj2 Reached)) _ _ In_ Member Same) as Pending.
  assert (AtEx : wx_at exchanges leader = Some (wx_of_redux r, env, next)) by (rewrite wrr_at_eq, At; reflexivity).
  assert (Head : wf_pending exchanges (state_of leader) = wx_of_redux r :: wf_region_pending exchanges next)
    by (rewrite wx_at_fill in AtEx; destruct (collective_wait leader); [discriminate|exact (wf_pending_at _ _ _ _ _ AtEx)]).
  destruct (Every _ Member) as [Done|[other [local [rest Here]]]]; [rewrite Done, Head in Pending; discriminate|].
  unfold wxr_ready; rewrite Here.
  assert (HereEx : wx_at exchanges thread = Some (wx_of_redux other, local, rest)) by (rewrite wrr_at_eq, Here; reflexivity).
  rewrite wx_at_fill in HereEx; destruct (collective_wait thread); [discriminate|].
  rewrite Head, (wf_pending_at _ _ _ _ _ HereEx) in Pending; injection Pending as Eq _.
  rewrite Eq; apply Nat.eqb_refl.
Qed.

Lemma wrr_initial : wrr_followed 0 initial [].
Proof.
  split; [exists []; split; [reflexivity|apply Nat.le_0_l]|].
  intros first second First Second _; rewrite (pending _ First), (pending _ Second); reflexivity.
Qed.

Lemma wrr_run_followed : forall schedule count s events next later, wrr_followed count s events ->
  wxr_run device reduxes schedule s = Returned (next, later) -> wrr_followed (List.length schedule + count) next (events ++ later).
Proof.
  induction schedule as [|step schedule IH]; intros count s events next later Followed Run; cbn [wxr_run] in Run.
  - injection Run as <- <-; rewrite app_nil_r; exact Followed.
  - destruct (action step s) as [[middle first]|r0| |r0|r0] eqn:Action; try discriminate; cbn [bind_execution] in Run.
    destruct (wxr_run device reduxes schedule middle) as [[final rest]|r0| |r0|r0] eqn:Rest; try discriminate; injection Run as <- <-.
    rewrite app_assoc; replace (List.length (step :: schedule) + count) with (List.length schedule + S count) by (cbn; lia).
    exact (IH _ _ _ _ _ (wrr_action_preserves _ _ _ _ _ _ Followed Action) Rest).
Qed.

Lemma wrr_finished_memory : forall count s events, wrr_followed count s events -> collective_finished s ->
  byte_memory_equiv (collective_memory s) (apply_writes (collective_memory initial) (plan_sequence start plan)).
Proof.
  intros count s events [[schedule [Run _]] _] Finished.
  apply (finished_memory start plan valid capable schedule (filled s) events Run).
  unfold collective_finished in *; rewrite Forall_forall in *; intros thread Member; cbn [wf_state with_collective collective_threads] in Member.
  destruct (In_nth_error _ _ Member) as [index Found]; rewrite wf_threads_nth in Found.
  destruct (nth_error (collective_threads s) index) as [origin|] eqn:Origin; [|discriminate]; injection Found as <-.
  destruct (Finished _ (nth_error_In _ _ Origin)) as [State Wait]; cbn [wf_thread collective_thread thread_state collective_wait].
  rewrite State, Wait; split; reflexivity.
Qed.

Theorem warp_redux_runs :
  (exists schedule state events, wxr_run device reduxes schedule initial = Returned (state, events) /\ collective_finished state) /\
  forall schedule state events, wxr_run device reduxes schedule initial = Returned (state, events) ->
    phase_ordered_trace events /\ (forall step reason, action step state <> Undefined reason) /\
    ((forall step next, action step state <> Returned next) -> collective_finished state /\
      byte_memory_equiv (collective_memory state) (apply_writes (collective_memory initial) (plan_sequence start plan))).
Proof.
  split.
  - assert (Finish : forall fuel count s events, wrr_followed count s events -> collective_variant start <= count + fuel ->
      exists schedule state later, wxr_run device reduxes schedule s = Returned (state, later) /\ collective_finished state).
    { induction fuel as [|fuel IH]; intros count s events Followed Enough;
        (destruct (wrr_progress _ _ _ Followed) as [Done|[step [[next later] Action]]]; [exists [], s, []; split; [reflexivity|exact Done]|]);
        pose proof (wrr_action_preserves _ _ _ _ _ _ Followed Action) as After.
      - destruct After as [[schedule [Run Count]] _]; pose proof (run_trace_structural_bound _ _ _ _ positive Run); lia.
      - destruct (IH _ _ _ After ltac:(lia)) as [schedule [state [rest [Run Done]]]].
        exists (step :: schedule), state, (later ++ rest); split; [cbn [wxr_run]; rewrite Action; cbn [bind_execution]; rewrite Run; reflexivity|exact Done]. }
    exact (Finish _ 0 initial [] wrr_initial (Nat.le_refl _)).
  - intros schedule state events Run; pose proof (wrr_run_followed _ _ _ _ _ _ wrr_initial Run) as Followed; cbn [app] in Followed.
    split; [destruct Followed as [[plain [Plain _]] _]; exact (plan_order start plan valid capable _ _ _ Plain)|].
    split; [intros step reason; exact (wrr_defined _ _ _ _ _ Followed)|].
    intros Stuck; destruct (wrr_progress _ _ _ Followed) as [Done|[step [next Action]]]; [|destruct (Stuck step next Action)].
    split; [exact Done|exact (wrr_finished_memory _ _ _ Followed Done)].
Qed.
End ReduxRuns.
