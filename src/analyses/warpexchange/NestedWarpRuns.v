(** * Soundness and memory-effect theorems for nested warp-exchange runs (#1701 G1/G2/G6)

    Establishes the execution infrastructure used by nested-shuffle kernel
    families (CtaRowReduce, OnlineSoftmax, CompactVolumeChannel):
    - [wxs_run_app]: schedule composition for [wxs_run].
    - [wxs_run_memory_exact]: every valid [wxs_run] updates byte memory solely
      by applying its recorded [MemoryEvent] writes in order (exchanges and
      barriers publish no writes and leave memory unchanged).
    - [wxs_run_preserves_contexts]: thread pool length and every thread's
      [thread_context] (and therefore block/warp/lane membership) are invariant
      across every [wxs_run].
    - [wxs_exchange_warp_full_sound]: under [ptx_shfl_sync_bfly], a full warp
      whose 32 lanes reach the same dynamic instance [(ex, loops)] at arbitrary
      nesting depth [(expected, exit_types, k)] advances all 32 lanes in
      lockstep, binding each lane's XOR-partner word (for both [WpxI32] and
      [WpxF32]) while preserving all other threads, memory, and publications.
    - [wxs_exchange_warp_partial_sound]: under [ptx_shfl_sync_bfly_partial],
      a 1D block of exact size [2^k] ([1 <= k <= 4], no other warps in the
      block) reaching [(ex, loops)] advances all [2^k] lanes in lockstep with
      exact XOR-partner words.
    - [wxs_divergent_advance]: advances one thread through arbitrarily many
      non-exchange steps (modeling G6 divergent loop trip counts before a
      reconverging shuffle) while framing all other threads. *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingValue ExecutionOutcome StructuredIR
  RuntimeTypes RuntimeBinding RuntimeStructured WarpProgram NestedWarpProgram.
From Kcert.Spec.target Require Import Launch Barrier PtxShflSync.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier
  AccessEvents Trace Ordering MemoryEquivalence WarpExchange.
From Kcert.Analyses.phases Require Import PhaseRun.
From Kcert.Analyses.warpexchange Require Import NestedWarpFill.
Import ListNotations.
Open Scope list_scope.
Open Scope nat_scope.

(** ** Schedule composition *)

Theorem wxs_run_app : forall device specs s1 s2 st,
  wxs_run device specs (s1 ++ s2) st =
  bind_execution (wxs_run device specs s1 st) (fun '(mid, e1) =>
    bind_execution (wxs_run device specs s2 mid) (fun '(fin, e2) =>
      Returned (fin, e1 ++ e2))).
Proof.
  intros device specs s1; induction s1 as [|a s1 IH]; intros s2 st; cbn [app wxs_run].
  - cbn [bind_execution]; destruct (wxs_run device specs s2 st) as [[fin e2]|r| |r|r]; reflexivity.
  - destruct (wxs_action device specs a st) as [[next ev]|r| |r|r]; cbn [bind_execution]; try reflexivity.
    rewrite IH; destruct (wxs_run device specs s1 next) as [[mid e1]|r| |r|r]; cbn [bind_execution]; try reflexivity.
    destruct (wxs_run device specs s2 mid) as [[fin e2]|r| |r|r]; cbn [bind_execution]; try reflexivity.
    rewrite app_assoc; reflexivity.
Qed.

(** ** Exact memory effect of every [wxs_run] *)

Fixpoint trace_memory_events (trace : list machine_event) : list byte_access_event :=
  match trace with
  | [] => []
  | MemoryEvent ev :: rest => ev :: trace_memory_events rest
  | PublicationEvent _ :: rest => trace_memory_events rest
  end.

Lemma trace_memory_events_app : forall a b,
  trace_memory_events (a ++ b) = trace_memory_events a ++ trace_memory_events b.
Proof.
  induction a as [|[ev|pub] a IH]; intros b; cbn; [reflexivity | f_equal; apply IH | apply IH].
Qed.

Lemma traced_action_memory_exact : forall act s next evs,
  traced_action act s = Returned (next, evs) ->
  collective_memory next = apply_writes (collective_memory s) (trace_memory_events evs).
Proof.
  intros [index | index] s next evs H; unfold traced_action, collective_action in H.
  - unfold advance_collective, action_events in H.
    destruct (nth_error (collective_threads s) index) as [t|] eqn:Ef; try discriminate.
    destruct (step_collective_thread (collective_settings s) (collective_capabilities s) t (collective_memory s))
      as [[t' m']|r| |r|r] eqn:Estep; cbn [bind_execution] in H; try discriminate.
    destruct (thread_access (launch_index_width (settings_limits (collective_settings s)))
                (settings_memory (collective_settings s))
                (PhysicalContext (settings_limits (collective_settings s)) (thread_context (collective_thread t)))
                (thread_state (collective_thread t)) (collective_memory s))
      as [obs|r| |r|r] eqn:Eacc; cbn [bind_execution] in H; try discriminate.
    injection H as <- <-; cbn [with_collective collective_memory].
    unfold step_collective_thread in Estep.
    destruct (check_bound_launch_context _ _ _) as [[]|r| |r|r]; cbn in Estep; try discriminate.
    destruct (collective_wait t); [discriminate|].
    destruct (thread_state (collective_thread t)) as [expected types region env k|] eqn:Est.
    + destruct region as [kind ids | instr rest].
      * destruct (step_thread _ _ _ _ _) as [[c' m'']|r| |r|r] eqn:Eraw; cbn in Estep; try discriminate.
        injection Estep as _ <-.
        pose proof (step_memory_writes _ _ _ _ _ _ _ _ Eraw Eacc) as Hm.
        destruct obs as [ev|]; cbn in *; exact Hm.
      * destruct instr;
          try (destruct (step_thread _ _ _ _ _) as [[c' m'']|r| |r|r] eqn:Eraw; cbn in Estep; try discriminate;
               injection Estep as _ <-; pose proof (step_memory_writes _ _ _ _ _ _ _ _ Eraw Eacc) as Hm;
               destruct obs as [ev|]; cbn in *; exact Hm).
        destruct (barrier_capabilities_check _ && _); [|discriminate].
        destruct operands; [|discriminate].
        injection Estep as _ <-; cbn [thread_access] in Eacc; injection Eacc as <-; reflexivity.
    + unfold step_thread in Estep; destruct (check_execution_context _ _); discriminate.
  - unfold release_block, action_events in H.
    destruct (nth_error (collective_threads s) index) as [t|] eqn:Ef; try discriminate.
    destruct (collective_wait t) as [w|]; try discriminate.
    repeat match goal with H : context [if ?c then _ else _] |- _ => destruct c; try discriminate end.
    cbn [bind_execution] in H; injection H as <- <-; reflexivity.
Qed.

Theorem wxs_action_memory_exact : forall device specs act s next evs,
  wxs_action device specs act s = Returned (next, evs) ->
  collective_memory next = apply_writes (collective_memory s) (trace_memory_events evs).
Proof.
  intros device specs [[index | index] | index] s next evs H; cbn [wxs_action] in H.
  - destruct (nth_error (collective_threads s) index) as [t|] eqn:Ef; cbn [option_map] in H.
    + destruct (wxs_at specs t); [discriminate | exact (traced_action_memory_exact _ _ _ _ H)].
    + exact (traced_action_memory_exact _ _ _ _ H).
  - exact (traced_action_memory_exact _ _ _ _ H).
  - destruct (wxs_exchange_warp device specs index s) as [after|r| |r|r] eqn:Eex; cbn in H; try discriminate.
    injection H as <- <-; cbn [trace_memory_events apply_writes fold_left].
    unfold wxs_exchange_warp in Eex.
    destruct (nth_error (collective_threads s) index) as [leader|]; try discriminate.
    destruct (wxs_at specs leader) as [[[[[[ex ?] ?] ?] ?] ?]|]; try discriminate.
    destruct (wxs_scope ex) as [|wk];
      repeat match goal with
      | H : (if ?c then _ else _) = Returned _ |- _ => destruct c; try discriminate
      end;
      destruct (wxs_receive_warp _ _ _ _ _ _) as [ts|err| |err|err]; cbn in Eex; try discriminate;
      injection Eex as <-; reflexivity.
Qed.

Theorem wxs_run_memory_exact : forall device specs schedule s final evs,
  wxs_run device specs schedule s = Returned (final, evs) ->
  collective_memory final = apply_writes (collective_memory s) (trace_memory_events evs).
Proof.
  intros device specs schedule; induction schedule as [|act rest IH]; intros s final evs H; cbn [wxs_run] in H.
  - injection H as <- <-; reflexivity.
  - destruct (wxs_action device specs act s) as [[mid e1]|r| |r|r] eqn:E1; cbn in H; try discriminate.
    destruct (wxs_run device specs rest mid) as [[fin e2]|r| |r|r] eqn:E2; cbn in H; try discriminate.
    injection H as <- <-.
    rewrite trace_memory_events_app, apply_writes_app.
    rewrite <- (wxs_action_memory_exact _ _ _ _ _ _ E1); exact (IH _ _ _ E2).
Qed.

(** ** Context preservation across every [wxs_run] *)

Lemma wxs_receive_context : forall device specs ex words t t',
  wxs_receive device specs ex words t = Returned t' ->
  thread_context (collective_thread t') = thread_context (collective_thread t).
Proof.
  intros device specs ex words t t' H; unfold wxs_receive in H.
  destruct (wxs_at specs t) as [[[[[[? ?] ?] ?] ?] ?]|]; try discriminate.
  destruct (device _ _); try discriminate.
  destruct (wxs_binding _ _); try discriminate.
  destruct (bind_fresh _ _ _); cbn in H; try discriminate.
  injection H as <-; reflexivity.
Qed.

Lemma wxs_receive_warp_contexts : forall device specs ex words same pool pool',
  wxs_receive_warp device specs ex words same pool = Returned pool' ->
  map (fun t => thread_context (collective_thread t)) pool' =
  map (fun t => thread_context (collective_thread t)) pool.
Proof.
  intros device specs ex words same pool; induction pool as [|t rest IH]; intros pool' H; cbn in H.
  - injection H as <-; reflexivity.
  - destruct (if same t then wxs_receive device specs ex words t else Returned t) as [t'|r| |r|r] eqn:Et;
      cbn in H; try discriminate.
    destruct (wxs_receive_warp device specs ex words same rest) as [rest'|r| |r|r] eqn:Er;
      cbn in H; try discriminate.
    injection H as <-; cbn; f_equal; [|exact (IH _ eq_refl)].
    destruct (same t); [exact (wxs_receive_context _ _ _ _ _ _ Et) | injection Et as <-; reflexivity].
Qed.

Lemma replace_collective_contexts : forall index t pool,
  (forall orig, nth_error pool index = Some orig ->
    thread_context (collective_thread t) = thread_context (collective_thread orig)) ->
  map (fun u => thread_context (collective_thread u)) (replace_collective index t pool) =
  map (fun u => thread_context (collective_thread u)) pool.
Proof.
  induction index as [|index IH]; intros t [|u rest] H; cbn in *; try reflexivity.
  - f_equal; exact (H u eq_refl).
  - f_equal; apply IH; exact H.
Qed.

Lemma wxs_action_preserves_contexts : forall device specs act s next evs,
  wxs_action device specs act s = Returned (next, evs) ->
  map (fun t => thread_context (collective_thread t)) (collective_threads next) =
  map (fun t => thread_context (collective_thread t)) (collective_threads s).
Proof.
  intros device specs [[index | index] | index] s next evs H; cbn [wxs_action] in H.
  - destruct (nth_error (collective_threads s) index) as [t|] eqn:Ef; cbn [option_map] in H.
    + destruct (wxs_at specs t); [discriminate|].
      unfold traced_action, collective_action, advance_collective, action_events in H; rewrite Ef in H.
      destruct (step_collective_thread _ _ _ _) as [[t' m']|r| |r|r] eqn:Estep; cbn in H; try discriminate.
      destruct (thread_access _ _ _ _ _); cbn in H; try discriminate; injection H as <- _; cbn.
      apply replace_collective_contexts; intros orig Eorig; rewrite Ef in Eorig; injection Eorig as <-.
      exact (step_collective_context _ _ _ _ _ _ Estep).
    + unfold traced_action, collective_action, advance_collective in H; rewrite Ef in H; discriminate.
  - unfold traced_action, collective_action, release_block, action_events in H.
    destruct (nth_error (collective_threads s) index) as [t|] eqn:Ef; try discriminate.
    destruct (collective_wait t) as [w|]; try discriminate.
    repeat match goal with H : context [if ?c then _ else _] |- _ => destruct c; try discriminate end.
    cbn [bind_execution] in H; injection H as <- _; cbn.
    rewrite map_map; apply map_ext; intros u.
    unfold release_thread; destruct (N.eqb (block_of_thread u) _); [destruct (collective_wait u)|]; reflexivity.
  - destruct (wxs_exchange_warp device specs index s) as [after|r| |r|r] eqn:Eex; cbn in H; try discriminate.
    injection H as <- _; unfold wxs_exchange_warp in Eex.
    destruct (nth_error (collective_threads s) index) as [leader|]; try discriminate.
    destruct (wxs_at specs leader) as [[[[[[ex ?] ?] ?] ?] ?]|]; try discriminate.
    destruct (wxs_scope ex) as [|wk];
      repeat match goal with
      | H : (if ?c then _ else _) = Returned _ |- _ => destruct c; try discriminate
      end;
      destruct (wxs_receive_warp _ _ _ _ _ _) as [ts|err| |err|err] eqn:Erw; cbn in Eex; try discriminate;
      injection Eex as <-; cbn; exact (wxs_receive_warp_contexts _ _ _ _ _ _ _ Erw).
Qed.

Theorem wxs_run_preserves_contexts : forall device specs schedule s final evs,
  wxs_run device specs schedule s = Returned (final, evs) ->
  map (fun t => thread_context (collective_thread t)) (collective_threads final) =
  map (fun t => thread_context (collective_thread t)) (collective_threads s).
Proof.
  intros device specs schedule; induction schedule as [|act rest IH]; intros s final evs H; cbn [wxs_run] in H.
  - injection H as <- _; reflexivity.
  - destruct (wxs_action device specs act s) as [[mid e1]|r| |r|r] eqn:E1; cbn in H; try discriminate.
    destruct (wxs_run device specs rest mid) as [[fin e2]|r| |r|r] eqn:E2; cbn in H; try discriminate.
    injection H as <- _; rewrite (IH _ _ _ E2); exact (wxs_action_preserves_contexts _ _ _ _ _ _ E1).
Qed.

(** ** Full-warp and partial-warp exchange soundness at arbitrary nesting depth *)

Lemma wxs_lane_bound : forall t, wx_lane t < 32.
Proof.
  intros t; unfold wx_lane; pose proof (Z.mod_pos_bound (wx_thread_x t) 32 ltac:(lia)); lia.
Qed.

Lemma wxs_find_spec_unique : forall specs ex1 ex2,
  NoDup (map wxs_result specs) ->
  In ex1 specs -> In ex2 specs ->
  wxs_result ex1 = wxs_result ex2 ->
  ex1 = ex2.
Proof.
  induction specs as [|x xs IH]; intros ex1 ex2 Hnd H1 H2 Heq; [contradiction|].
  cbn [map] in Hnd; apply NoDup_cons_iff in Hnd as [Hfresh Hrest].
  destruct H1 as [<- | H1], H2 as [<- | H2]; try reflexivity.
  - exfalso; apply Hfresh; rewrite Heq; apply in_map; exact H2.
  - exfalso; apply Hfresh; rewrite <- Heq; apply in_map; exact H1.
  - exact (IH _ _ Hrest H1 H2 Heq).
Qed.

Lemma wxs_at_in_specs : forall specs t ex expected exit_types env next k,
  wxs_at specs t = Some (ex, expected, exit_types, env, next, k) ->
  In ex specs.
Proof.
  intros specs t ex expected exit_types env next k Hat; unfold wxs_at in Hat.
  destruct (collective_wait t); [discriminate|].
  destruct (thread_state (collective_thread t)) as [? ? [|instr ?] ? ?|]; try discriminate.
  destruct instr; try discriminate;
    destruct (find (fun e => Nat.eqb (wxs_result e) result) specs) as [found|] eqn:Ef; try discriminate;
    destruct (wxs_kind found); try discriminate; injection Hat as <- _ _ _ _ _;
    exact (proj1 (find_some _ _ Ef)).
Qed.

Lemma wxs_ready_same_spec : forall specs ex loops t,
  NoDup (map wxs_result specs) ->
  In ex specs ->
  wxs_ready specs ex loops t = true ->
  exists expected exit_types env next k,
    wxs_at specs t = Some (ex, expected, exit_types, env, next, k) /\
    active_loop_indices k = loops.
Proof.
  intros specs ex loops t Hnd Hin Hready; unfold wxs_ready in Hready.
  destruct (wxs_at specs t) as [[[[[[other expected] exit_types] env] next] k]|] eqn:Hat; [|discriminate].
  apply Bool.andb_true_iff in Hready as [Hres Hloops].
  apply Nat.eqb_eq in Hres; apply integers_eqb_spec in Hloops.
  pose proof (wxs_at_in_specs _ _ _ _ _ _ _ _ Hat) as Hin_other.
  assert (Eeq : other = ex) by (exact (wxs_find_spec_unique _ _ _ Hnd Hin_other Hin Hres)); subst other.
  exists expected, exit_types, env, next, k; split; [reflexivity | exact Hloops].
Qed.

(** Full-warp exchange step ([WpxFull]) under [ptx_shfl_sync_bfly]:
    works at arbitrary nesting depth [(expected, exit_types, k)] for both [WpxI32] and [WpxF32]. *)
Theorem wxs_exchange_warp_full_sound :
  forall device specs index s leader ex l_exp l_tys l_env l_next l_k word_of,
  ptx_shfl_sync_bfly device ->
  NoDup (map wxs_result specs) ->
  nth_error (collective_threads s) index = Some leader ->
  wxs_at specs leader = Some (ex, l_exp, l_tys, l_env, l_next, l_k) ->
  wxs_scope ex = WpxFull ->
  In (wxs_delta ex) shfl_deltas ->
  let members := filter (wx_same_warpb leader) (collective_threads s) in
  forallb wx_linearb members = true ->
  List.length members = 32 ->
  (forall lane, lane < 32 -> exists t, In t members /\ wx_lane t = lane) ->
  forallb (wxs_ready specs ex (active_loop_indices l_k)) members = true ->
  (forall t, In t members -> wxs_word specs t = Some (word_of (wx_lane t))) ->
  (forall t expected exit_types env next k,
    In t members ->
    wxs_at specs t = Some (ex, expected, exit_types, env, next, k) ->
    exists binding local,
      wxs_binding (wxs_kind ex) (word_of (Nat.lxor (wx_lane t) (wxs_delta ex))) = Some binding /\
      bind_fresh env (wxs_result ex) binding = Returned local) ->
  exists after_threads,
    let after := with_collective s after_threads (collective_memory s) (collective_publications s) in
    wxs_exchange_warp device specs index s = Returned after /\
    Forall2 (fun t t' =>
      if wx_same_warpb leader t then
        exists expected exit_types env next k binding local,
          wxs_at specs t = Some (ex, expected, exit_types, env, next, k) /\
          wxs_binding (wxs_kind ex) (word_of (Nat.lxor (wx_lane t) (wxs_delta ex))) = Some binding /\
          bind_fresh env (wxs_result ex) binding = Returned local /\
          t' = {| collective_thread := {| thread_context := thread_context (collective_thread t);
                                          thread_state := ThreadRunning expected exit_types next local k |};
                  collective_generation := collective_generation t;
                  collective_wait := None |}
      else t' = t) (collective_threads s) after_threads.
Proof.
  intros device specs index s leader ex l_exp l_tys l_env l_next l_k word_of
    Hprem Hnd Hnth Hat Hscope Hdelta members Hlin Hlen Hlanes Hready Hwords Hfresh.
  pose proof (wxs_at_in_specs _ _ _ _ _ _ _ _ Hat) as Hin_ex.
  assert (Hwords_fn : forall lane, lane < 32 -> wxs_words specs members lane = word_of lane).
  { intros lane Hlt; unfold wxs_words.
    destruct (find (fun t => Nat.eqb (wx_lane t) lane) members) as [t|] eqn:Ef.
    - apply find_some in Ef as [Hmem Htl]; apply Nat.eqb_eq in Htl.
      rewrite (Hwords t Hmem), Htl; reflexivity.
    - destruct (Hlanes lane Hlt) as [t [Hmem Htl]].
      pose proof (find_none _ _ Ef t Hmem) as Hne; apply Nat.eqb_neq in Hne; contradiction. }
  assert (Hxor_lt : forall lane, lane < 32 -> Nat.lxor lane (wxs_delta ex) < 32).
  { intros lane Hlt.
    assert (Check : forallb (fun l => forallb (fun d => Nat.ltb (Nat.lxor l d) 32) shfl_deltas) (seq 0 32) = true)
      by (vm_compute; reflexivity).
    rewrite forallb_forall in Check; specialize (Check lane ltac:(apply in_seq; lia)).
    rewrite forallb_forall in Check; apply Nat.ltb_lt, Check, Hdelta. }
  assert (Hrecv_pool : forall pool,
    (forall t, In t pool -> wx_same_warpb leader t = true -> In t members) ->
    exists out,
      wxs_receive_warp device specs ex (wxs_words specs members) (wx_same_warpb leader) pool = Returned out /\
      Forall2 (fun t t' =>
        if wx_same_warpb leader t then
          exists expected exit_types env next k binding local,
            wxs_at specs t = Some (ex, expected, exit_types, env, next, k) /\
            wxs_binding (wxs_kind ex) (word_of (Nat.lxor (wx_lane t) (wxs_delta ex))) = Some binding /\
            bind_fresh env (wxs_result ex) binding = Returned local /\
            t' = {| collective_thread := {| thread_context := thread_context (collective_thread t);
                                            thread_state := ThreadRunning expected exit_types next local k |};
                    collective_generation := collective_generation t;
                    collective_wait := None |}
        else t' = t) pool out).
  { induction pool as [|t rest IH]; intros Hsub.
    - exists []; split; [reflexivity | constructor].
    - destruct (IH (fun u Hu Hw => Hsub u (or_intror Hu) Hw)) as [out_rest [Hrec_rest Hfor_rest]].
      destruct (wx_same_warpb leader t) eqn:Esame.
      + pose proof (Hsub t (or_introl eq_refl) Esame) as Hmem.
        rewrite forallb_forall in Hready; specialize (Hready t Hmem).
        destruct (wxs_ready_same_spec _ _ _ _ Hnd Hin_ex Hready) as [expected [exit_types [env [next [k [Hat_t _]]]]]].
        destruct (Hfresh t expected exit_types env next k Hmem Hat_t) as [binding [local [Hbind Hbf]]].
        set (t' := {| collective_thread := {| thread_context := thread_context (collective_thread t);
                                              thread_state := ThreadRunning expected exit_types next local k |};
                      collective_generation := collective_generation t;
                      collective_wait := None |}).
        exists (t' :: out_rest); split.
        * cbn [wxs_receive_warp]; rewrite Esame; unfold wxs_receive; rewrite Hat_t.
          unfold wxs_call; rewrite Hscope.
          rewrite (Hprem (wxs_delta ex) (wxs_words specs members) (wx_lane t) Hdelta (wxs_lane_bound t)).
          rewrite (Hwords_fn _ (Hxor_lt _ (wxs_lane_bound t))), Hbind, Hbf; cbn [bind_execution].
          rewrite Hrec_rest; reflexivity.
        * constructor; [rewrite Esame; exists expected, exit_types, env, next, k, binding, local; repeat split; assumption | exact Hfor_rest].
      + exists (t :: out_rest); split.
        * cbn [wxs_receive_warp]; rewrite Esame; cbn [bind_execution]; rewrite Hrec_rest; reflexivity.
        * constructor; [rewrite Esame; reflexivity | exact Hfor_rest]. }
  destruct (Hrecv_pool (collective_threads s) (fun t Hin Hs => proj2 (filter_In _ _ _) (conj Hin Hs)))
    as [after_threads [Hrec Hfor]].
  exists after_threads; split; [|exact Hfor].
  unfold wxs_exchange_warp; rewrite Hnth, Hat, Hscope; fold members; rewrite Hlin; cbn [negb].
  replace (forallb (fun lane => existsb (fun t => Nat.eqb (wx_lane t) lane) members) (seq 0 32)) with true.
  2:{ symmetry; apply forallb_forall; intros lane Hseq; apply in_seq in Hseq.
      destruct (Hlanes lane ltac:(lia)) as [t [Hmem Htl]].
      apply existsb_exists; exists t; split; [exact Hmem | apply Nat.eqb_eq; exact Htl]. }
  rewrite Hlen, Nat.eqb_refl; cbn [andb]; rewrite Hready.
  replace (forallb (fun t => match wxs_word specs t with Some _ => true | None => false end) members) with true.
  2:{ symmetry; apply forallb_forall; intros t Hmem; rewrite (Hwords t Hmem); reflexivity. }
  rewrite Hrec; reflexivity.
Qed.

(** Partial-warp exchange step ([WpxPartial width_k]) under [ptx_shfl_sync_bfly_partial]:
    checks the ENTIRE block has length [2 ^ width_k] covering [wx_thread_x] in [0 .. 2^width_k - 1]
    (Review 049 Fix #3), and advances all [2 ^ width_k] lanes in lockstep with exact partner words. *)
Theorem wxs_exchange_warp_partial_sound :
  forall device specs index s leader ex l_exp l_tys l_env l_next l_k width_k word_of,
  ptx_shfl_sync_bfly_partial device ->
  NoDup (map wxs_result specs) ->
  nth_error (collective_threads s) index = Some leader ->
  wxs_at specs leader = Some (ex, l_exp, l_tys, l_env, l_next, l_k) ->
  wxs_scope ex = WpxPartial width_k ->
  1 <= width_k <= 4 ->
  In (wxs_delta ex) (shfl_partial_deltas width_k) ->
  let block_members := filter (wx_same_blockb leader) (collective_threads s) in
  forallb wx_linearb block_members = true ->
  List.length block_members = Nat.pow 2 width_k ->
  (forall x, x < Nat.pow 2 width_k -> exists t, In t block_members /\ wx_thread_x t = Z.of_nat x) ->
  (forall t, In t block_members -> (0 <= wx_thread_x t < Z.of_nat (Nat.pow 2 width_k))%Z) ->
  forallb (wxs_ready specs ex (active_loop_indices l_k)) block_members = true ->
  (forall t, In t block_members -> wxs_word specs t = Some (word_of (wx_lane t))) ->
  (forall t expected exit_types env next k,
    In t block_members ->
    wxs_at specs t = Some (ex, expected, exit_types, env, next, k) ->
    exists binding local,
      wxs_binding (wxs_kind ex) (word_of (Nat.lxor (wx_lane t) (wxs_delta ex))) = Some binding /\
      bind_fresh env (wxs_result ex) binding = Returned local) ->
  exists after_threads,
    let after := with_collective s after_threads (collective_memory s) (collective_publications s) in
    wxs_exchange_warp device specs index s = Returned after /\
    Forall2 (fun t t' =>
      if wx_same_blockb leader t then
        exists expected exit_types env next k binding local,
          wxs_at specs t = Some (ex, expected, exit_types, env, next, k) /\
          wxs_binding (wxs_kind ex) (word_of (Nat.lxor (wx_lane t) (wxs_delta ex))) = Some binding /\
          bind_fresh env (wxs_result ex) binding = Returned local /\
          t' = {| collective_thread := {| thread_context := thread_context (collective_thread t);
                                          thread_state := ThreadRunning expected exit_types next local k |};
                  collective_generation := collective_generation t;
                  collective_wait := None |}
      else t' = t) (collective_threads s) after_threads.
Proof.
  intros device specs index s leader ex l_exp l_tys l_env l_next l_k width_k word_of
    Hprem Hnd Hnth Hat Hscope Hk Hdelta block_members Hlin Hlen Hcover Hxrange Hready Hwords Hfresh.
  pose proof (wxs_at_in_specs _ _ _ _ _ _ _ _ Hat) as Hin_ex.
  assert (Hpow_le : Nat.pow 2 width_k <= 16).
  { assert (Kin : width_k = 1 \/ width_k = 2 \/ width_k = 3 \/ width_k = 4) by lia.
    destruct Kin as [-> | [-> | [-> | ->]]]; cbn; lia. }
  assert (Hlane_small : forall t, In t block_members -> wx_lane t < Nat.pow 2 width_k).
  { intros t Hmem; specialize (Hxrange t Hmem); unfold wx_lane.
    rewrite Z.mod_small by lia; lia. }
  assert (Hwords_fn : forall lane, lane < Nat.pow 2 width_k -> wxs_words specs block_members lane = word_of lane).
  { intros lane Hlt; unfold wxs_words.
    destruct (find (fun t => Nat.eqb (wx_lane t) lane) block_members) as [t|] eqn:Ef.
    - apply find_some in Ef as [Hmem Htl]; apply Nat.eqb_eq in Htl.
      rewrite (Hwords t Hmem), Htl; reflexivity.
    - destruct (Hcover lane Hlt) as [t [Hmem Htx]].
      assert (Htl : wx_lane t = lane).
      { unfold wx_lane; rewrite Htx, Z.mod_small by lia; apply Nat2Z.id. }
      pose proof (find_none _ _ Ef t Hmem) as Hne; apply Nat.eqb_neq in Hne; contradiction. }
  assert (Hrecv_pool : forall pool,
    (forall t, In t pool -> wx_same_blockb leader t = true -> In t block_members) ->
    exists out,
      wxs_receive_warp device specs ex (wxs_words specs block_members) (wx_same_blockb leader) pool = Returned out /\
      Forall2 (fun t t' =>
        if wx_same_blockb leader t then
          exists expected exit_types env next k binding local,
            wxs_at specs t = Some (ex, expected, exit_types, env, next, k) /\
            wxs_binding (wxs_kind ex) (word_of (Nat.lxor (wx_lane t) (wxs_delta ex))) = Some binding /\
            bind_fresh env (wxs_result ex) binding = Returned local /\
            t' = {| collective_thread := {| thread_context := thread_context (collective_thread t);
                                            thread_state := ThreadRunning expected exit_types next local k |};
                    collective_generation := collective_generation t;
                    collective_wait := None |}
        else t' = t) pool out).
  { induction pool as [|t rest IH]; intros Hsub.
    - exists []; split; [reflexivity | constructor].
    - destruct (IH (fun u Hu Hw => Hsub u (or_intror Hu) Hw)) as [out_rest [Hrec_rest Hfor_rest]].
      destruct (wx_same_blockb leader t) eqn:Esame.
      + pose proof (Hsub t (or_introl eq_refl) Esame) as Hmem.
        rewrite forallb_forall in Hready; specialize (Hready t Hmem).
        destruct (wxs_ready_same_spec _ _ _ _ Hnd Hin_ex Hready) as [expected [exit_types [env [next [k [Hat_t _]]]]]].
        destruct (Hfresh t expected exit_types env next k Hmem Hat_t) as [binding [local [Hbind Hbf]]].
        pose proof (Hlane_small t Hmem) as Hlt_t.
        pose proof (shfl_partial_lane_xor width_k (wxs_delta ex) (wx_lane t) Hk Hdelta Hlt_t) as Hxor_lt.
        set (t' := {| collective_thread := {| thread_context := thread_context (collective_thread t);
                                              thread_state := ThreadRunning expected exit_types next local k |};
                      collective_generation := collective_generation t;
                      collective_wait := None |}).
        exists (t' :: out_rest); split.
        * cbn [wxs_receive_warp]; rewrite Esame; unfold wxs_receive; rewrite Hat_t.
          unfold wxs_call; rewrite Hscope.
          rewrite (Hprem width_k (wxs_delta ex) (wxs_words specs block_members) (wx_lane t) Hk Hdelta Hlt_t).
          rewrite (Hwords_fn _ Hxor_lt), Hbind, Hbf; cbn [bind_execution].
          rewrite Hrec_rest; reflexivity.
        * constructor; [rewrite Esame; exists expected, exit_types, env, next, k, binding, local; repeat split; assumption | exact Hfor_rest].
      + exists (t :: out_rest); split.
        * cbn [wxs_receive_warp]; rewrite Esame; cbn [bind_execution]; rewrite Hrec_rest; reflexivity.
        * constructor; [rewrite Esame; reflexivity | exact Hfor_rest]. }
  destruct (Hrecv_pool (collective_threads s) (fun t Hin Hs => proj2 (filter_In _ _ _) (conj Hin Hs)))
    as [after_threads [Hrec Hfor]].
  exists after_threads; split; [|exact Hfor].
  unfold wxs_exchange_warp; rewrite Hnth, Hat, Hscope.
  assert (Hk_ok : Nat.leb 1 width_k && Nat.leb width_k 4 = true)
    by (apply Bool.andb_true_iff; split; apply Nat.leb_le; lia).
  rewrite Hk_ok; cbn [negb]; fold block_members; rewrite Hlin; cbn [negb].
  replace (forallb (fun x => existsb (fun t => Z.eqb (wx_thread_x t) (Z.of_nat x)) block_members) (seq 0 (2 ^ width_k))) with true.
  2:{ symmetry; apply forallb_forall; intros x Hseq; apply in_seq in Hseq.
      destruct (Hcover x ltac:(lia)) as [t [Hmem Htx]].
      apply existsb_exists; exists t; split; [exact Hmem | apply Z.eqb_eq; exact Htx]. }
  rewrite Hlen, Nat.eqb_refl; cbn [andb]; rewrite Hready.
  replace (forallb (fun t => match wxs_word specs t with Some _ => true | None => false end) block_members) with true.
  2:{ symmetry; apply forallb_forall; intros t Hmem; rewrite (Hwords t Hmem); reflexivity. }
  rewrite Hrec; reflexivity.
Qed.

(** ** G6 helper: advancing one thread through arbitrary non-exchange steps *)

Inductive wxs_thread_segment (specs : list wx_spec) (settings : interleaving_settings)
    (capabilities : barrier_capabilities)
    : barrier_thread -> byte_memory -> nat -> barrier_thread -> byte_memory -> list machine_event -> Prop :=
  | WxsSegNil : forall t m, wxs_thread_segment specs settings capabilities t m 0 t m []
  | WxsSegCons : forall t m mid m1 ev1 n t' m' evs,
      wxs_at specs t = None ->
      step_collective_thread settings capabilities t m = Returned (mid, m1) ->
      thread_access (launch_index_width (settings_limits settings)) (settings_memory settings)
        (PhysicalContext (settings_limits settings) (thread_context (collective_thread t)))
        (thread_state (collective_thread t)) m = Returned ev1 ->
      wxs_thread_segment specs settings capabilities mid m1 n t' m' evs ->
      wxs_thread_segment specs settings capabilities t m (S n) t' m'
        (match ev1 with Some e => MemoryEvent e :: evs | None => evs end).

Lemma replace_collective_same : forall index t pool,
  nth_error pool index = Some t ->
  replace_collective index t pool = pool.
Proof.
  induction index as [|i IH]; intros t [|u us] H; cbn in *; try discriminate.
  - injection H as <-; reflexivity.
  - f_equal; apply IH; exact H.
Qed.

Lemma replace_collective_overwrite : forall index t1 t2 pool,
  replace_collective index t2 (replace_collective index t1 pool) =
  replace_collective index t2 pool.
Proof.
  induction index as [|i IH]; intros t1 t2 [|u us]; cbn; [reflexivity | reflexivity | reflexivity | f_equal; apply IH].
Qed.

Lemma nth_error_replace_same : forall index t pool orig,
  nth_error pool index = Some orig ->
  nth_error (replace_collective index t pool) index = Some t.
Proof.
  induction index as [|i IH]; intros t [|u us] orig H; cbn in *; try discriminate; [reflexivity | eapply IH; exact H].
Qed.

Lemma wxs_advance_thread_steps_aux : forall device specs index settings capabilities n t m t' mem' evs,
  wxs_thread_segment specs settings capabilities t m n t' mem' evs ->
  forall s,
  collective_settings s = settings ->
  collective_capabilities s = capabilities ->
  collective_memory s = m ->
  nth_error (collective_threads s) index = Some t ->
  wxs_run device specs (repeat (GeneralAction (AdvanceThread index)) n) s =
  Returned (with_collective s (replace_collective index t' (collective_threads s)) mem' (collective_publications s), evs).
Proof.
  intros device specs index settings capabilities n t m t' mem' evs Hseg.
  induction Hseg; intros s Hset Hcap Hmem Hnth; cbn [repeat wxs_run].
  - subst; f_equal; f_equal; unfold with_collective; destruct s; cbn in *; f_equal; symmetry; apply replace_collective_same; exact Hnth.
  - subst.
    set (s1 := with_collective s (replace_collective index mid (collective_threads s)) m1 (collective_publications s)).
    assert (Hact : wxs_action device specs (GeneralAction (AdvanceThread index)) s =
                   Returned (s1, match ev1 with Some e => [MemoryEvent e] | None => [] end)).
    { rewrite (wxs_non_exchange_step_exact _ _ _ _ _ Hnth H).
      unfold traced_action, collective_action, advance_collective, action_events; rewrite Hnth, H0; cbn [bind_execution].
      rewrite H1; cbn [bind_execution]; destruct ev1; reflexivity. }
    rewrite Hact; cbn [bind_execution].
    assert (Hnth1 : nth_error (collective_threads s1) index = Some mid)
      by (cbn [s1 with_collective collective_threads]; eapply nth_error_replace_same; exact Hnth).
    rewrite (IHHseg s1 eq_refl eq_refl eq_refl Hnth1); cbn [bind_execution s1 with_collective collective_threads collective_publications].
    rewrite replace_collective_overwrite; destruct ev1; reflexivity.
Qed.

Theorem wxs_advance_thread_steps : forall device specs index n s t t' mem' evs,
  nth_error (collective_threads s) index = Some t ->
  wxs_thread_segment specs (collective_settings s) (collective_capabilities s) t (collective_memory s) n t' mem' evs ->
  wxs_run device specs (repeat (GeneralAction (AdvanceThread index)) n) s =
  Returned (with_collective s (replace_collective index t' (collective_threads s)) mem' (collective_publications s), evs).
Proof.
  intros device specs index n s t t' mem' evs Hnth Hseg.
  eapply wxs_advance_thread_steps_aux; [exact Hseg | reflexivity | reflexivity | reflexivity | exact Hnth].
Qed.

