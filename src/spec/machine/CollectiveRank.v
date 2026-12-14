(** * Syntax-derived collective measure with arrival and release credit *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadRank Interleaving Barrier Trace Progress.
Import ListNotations.
Open Scope Z_scope.
Definition barrier_thread_weight iw thread := match collective_wait thread with
  | None=>control_weight iw (thread_state (collective_thread thread))
  | Some wait=>control_weight iw (wait_resume wait)+1 end.
Definition barrier_thread_positive thread := match collective_wait thread with
  | None=>control_positive (thread_state (collective_thread thread))
  | Some wait=>control_positive (wait_resume wait) end.
Fixpoint pool_weight iw threads := match threads with
  | []=>0 | thread::rest=>barrier_thread_weight iw thread+pool_weight iw rest end.
Definition collective_weight state := pool_weight (launch_index_width (settings_limits (collective_settings state))) (collective_threads state).
Definition collective_positive state := Forall barrier_thread_positive (collective_threads state).
Lemma barrier_thread_weight_nonnegative : forall iw thread, 0<=barrier_thread_weight iw thread.
Proof.
  intros. unfold barrier_thread_weight. destruct (collective_wait thread) as [wait|];
  [pose proof (control_weight_nonnegative iw (wait_resume wait))|pose proof (control_weight_nonnegative iw (thread_state (collective_thread thread)))];lia.
Qed.
Lemma pool_weight_nonnegative : forall iw threads, 0<=pool_weight iw threads.
Proof. intros iw threads. induction threads;cbn -[Z.add];[lia|pose proof (barrier_thread_weight_nonnegative iw a);lia]. Qed.
Theorem step_collective_thread_rank : forall settings capabilities thread memory next next_memory,
  barrier_thread_positive thread -> step_collective_thread settings capabilities thread memory=Returned (next,next_memory) ->
  barrier_thread_positive next /\ barrier_thread_weight (launch_index_width (settings_limits settings)) next<
    barrier_thread_weight (launch_index_width (settings_limits settings)) thread.
Proof.
  intros settings capabilities [[context control] generation wait] memory next next_memory Hp H.
  unfold step_collective_thread in H;cbn -[check_bound_launch_context step_thread] in H.
  destruct (check_bound_launch_context _ _ _) as [[]|r| |r|r];cbn -[step_thread] in H;try discriminate.
  destruct wait as [wait|];[discriminate|].
  cbn [barrier_thread_positive collective_wait collective_thread thread_state] in Hp.
  destruct control as [expected types region env continuation|].
  - destruct region as [kind ids|instruction following];cbn -[step_thread] in H.
    + destruct (step_thread _ _ _ _ _) as [[active final_memory]|r| |r|r] eqn:E;cbn in H;try discriminate.
      inversion H;subst. split;[eapply step_thread_positive;[exact Hp|exact E]|eapply step_thread_weight_decreases;[exact Hp|exact E]].
    + destruct instruction as [id op operands|id view indices|view value indices|id view dimension|id source ty|id source offsets sizes steps ty|
        id op operands|op operands|condition results nested_types yes no|lower upper step induction arguments initial results nested_types body|id op operands|name].
      all: cbn -[step_thread] in H.
      all: try (destruct (step_thread _ _ _ _ _) as [[active final_memory]|r| |r|r] eqn:E;cbn in H;try discriminate;
        inversion H;subst;split;[eapply step_thread_positive;[exact Hp|exact E]|eapply step_thread_weight_decreases;[exact Hp|exact E]]).
      destruct (barrier_capabilities_check capabilities && barrier_declaration_check op);[|discriminate].
      destruct operands;[|discriminate]. inversion H;subst.
      cbn -[Z.add Z.mul Z.sub Z.max]. split;[exact Hp|lia].
  - unfold step_thread in H. destruct (check_execution_context _ _) as [[]|r| |r|r];cbn in H;discriminate.
Qed.
Lemma replace_collective_weight_lt : forall iw threads index old next,
  nth_error threads index=Some old -> barrier_thread_weight iw next<barrier_thread_weight iw old ->
  pool_weight iw (replace_collective index next threads)<pool_weight iw threads.
Proof.
  intros iw threads. induction threads as [|thread rest IH];intros [|index] old next E Hlt;cbn in E;try discriminate.
  - inversion E;subst. cbn -[Z.add]. lia.
  - cbn -[Z.add]. specialize (IH index old next E Hlt). lia.
Qed.
Lemma replace_collective_positive : forall threads index next,
  Forall barrier_thread_positive threads -> barrier_thread_positive next ->
  Forall barrier_thread_positive (replace_collective index next threads).
Proof.
  intros threads. induction threads as [|thread rest IH];intros [|index] next H Hp;cbn;[constructor|constructor| |].
  - inversion H;subst. constructor;assumption.
  - inversion H;subst. constructor;[assumption|apply IH;assumption].
Qed.
Theorem advance_collective_rank : forall index s next,
  collective_positive s -> advance_collective index s=Returned next ->
  collective_positive next /\ collective_weight next<collective_weight s.
Proof.
  intros index s next Hp H. unfold advance_collective in H.
  destruct (nth_error _ _) as [thread|] eqn:E;[|discriminate].
  destruct (step_collective_thread _ _ _ _) as [[after memory]|r| |r|r] eqn:Estep;cbn in H;try discriminate.
  assert (Hthread : barrier_thread_positive thread).
  { unfold collective_positive in Hp. rewrite Forall_forall in Hp. apply Hp. eapply nth_error_In;exact E. }
  destruct (step_collective_thread_rank _ _ _ _ _ _ Hthread Estep) as [Hafter Hlt].
  inversion H;subst next. split.
  - unfold collective_positive;cbn. apply replace_collective_positive;assumption.
  - unfold collective_weight;cbn. eapply replace_collective_weight_lt;eassumption.
Qed.
Lemma release_thread_weight_le : forall iw block thread,
  barrier_thread_weight iw (release_thread block thread)<=barrier_thread_weight iw thread.
Proof.
  intros. unfold release_thread. destruct (N.eqb _ _) eqn:E;[|lia].
  destruct (collective_wait thread) as [wait|] eqn:Ew;[|lia].
  unfold barrier_thread_weight;cbn -[Z.add]. rewrite Ew. lia.
Qed.
Lemma release_thread_weight_lt : forall iw block thread wait,
  block_of_thread thread=block -> collective_wait thread=Some wait ->
  barrier_thread_weight iw (release_thread block thread)<barrier_thread_weight iw thread.
Proof.
  intros. unfold release_thread. rewrite H,N.eqb_refl,H0.
  unfold barrier_thread_weight;cbn -[Z.add]. rewrite H0. lia.
Qed.
Lemma release_thread_positive : forall block thread,
  barrier_thread_positive thread -> barrier_thread_positive (release_thread block thread).
Proof.
  intros. unfold release_thread. destruct (N.eqb _ _);[|exact H].
  destruct (collective_wait thread) as [wait|] eqn:E;[|exact H].
  unfold barrier_thread_positive in *. rewrite E in H. exact H.
Qed.
Lemma release_pool_weight_le : forall iw block threads,
  pool_weight iw (map (release_thread block) threads)<=pool_weight iw threads.
Proof.
  intros iw block threads. induction threads;cbn -[Z.add];[lia|].
  pose proof (release_thread_weight_le iw block a). lia.
Qed.
Lemma release_pool_weight_lt : forall iw block threads thread wait,
  In thread threads -> block_of_thread thread=block -> collective_wait thread=Some wait ->
  pool_weight iw (map (release_thread block) threads)<pool_weight iw threads.
Proof.
  intros iw block threads. induction threads as [|first rest IH];intros thread wait Hin Hb Hw;[contradiction|].
  cbn -[Z.add]. destruct Hin as [E|Hin].
  - subst first. pose proof (release_thread_weight_lt iw block thread wait Hb Hw).
    pose proof (release_pool_weight_le iw block rest). lia.
  - pose proof (release_thread_weight_le iw block first). specialize (IH thread wait Hin Hb Hw). lia.
Qed.
Theorem release_block_rank : forall index s next,
  collective_positive s -> release_block index s=Returned next ->
  collective_positive next /\ collective_weight next<collective_weight s.
Proof.
  intros index s next Hp H. unfold release_block in H.
  destruct (nth_error _ _) as [thread|] eqn:E;[|discriminate].
  destruct (collective_wait thread) as [wait|] eqn:Ew;[|discriminate].
  destruct (_ && _) eqn:Eg;[|discriminate]. destruct (forallb _ _) eqn:Er;[|discriminate].
  inversion H;subst next. split.
  - unfold collective_positive in *. cbn. apply Forall_map. eapply Forall_impl;[|exact Hp].
    intros. apply release_thread_positive. exact H0.
  - unfold collective_weight;cbn. eapply release_pool_weight_lt;[eapply nth_error_In;exact E|reflexivity|exact Ew].
Qed.
Theorem collective_action_rank : forall action s next,
  collective_positive s -> collective_action action s=Returned next ->
  collective_positive next /\ collective_weight next<collective_weight s.
Proof. intros [index|index] s next Hp H;[eapply advance_collective_rank|eapply release_block_rank];eassumption. Qed.
Theorem traced_action_rank : forall action s next events,
  collective_positive s -> traced_action action s=Returned (next,events) ->
  collective_positive next /\ collective_weight next<collective_weight s.
Proof.
  intros. apply collective_action_rank with action;[exact H|].
  pose proof (traced_action_erasure action s) as E. rewrite H0 in E. exact (eq_sym E).
Qed.
Theorem reachable_collective_positive : forall initial s,
  collective_positive initial -> reachable_collective initial s -> collective_positive s.
Proof. intros initial s Hp Hr. induction Hr;[exact Hp|eapply (proj1 (traced_action_rank action s next events IHHr H))]. Qed.
Theorem initialize_barriers_positive : forall settings capabilities body participants memory initial,
  initialize_barriers settings capabilities body participants memory=Returned initial -> collective_positive initial.
Proof.
  intros. unfold initialize_barriers in H. destruct (_ && _ && _);[|discriminate].
  unfold initialize_interleaving in H. destruct (check_launch _ _) as [[]|r| |r|r];cbn -[full_blocksb pool_owners] in H;try discriminate.
  destruct (check_pool _ _) as [[]|r| |r|r];cbn -[full_blocksb pool_owners] in H;try discriminate.
  destruct (owners_distinctb _) eqn:E;cbn -[full_blocksb pool_owners] in H;try discriminate.
  destruct (full_blocksb _ _);[|discriminate]. inversion H;subst initial.
  unfold collective_positive;cbn. repeat rewrite Forall_map. apply Forall_forall. intros p Hin. apply initial_thread_positive.
Qed.
Definition collective_variant s := Z.to_nat (collective_weight s).
Theorem traced_action_variant_decreases : forall action s next events,
  collective_positive s -> traced_action action s=Returned (next,events) ->
  (collective_variant next<collective_variant s)%nat.
Proof.
  intros. destruct (traced_action_rank _ _ _ _ H H0) as [_ Hlt].
  unfold collective_variant. apply Z2Nat.inj_lt;[apply pool_weight_nonnegative|apply pool_weight_nonnegative|exact Hlt].
Qed.
Definition runnable_threadb thread := match collective_wait thread with
  | None=>negb (thread_finishedb (collective_thread thread)) | Some _=>false end.
Definition pending_threadb thread := match collective_wait thread with Some _=>true | None=>false end.
Lemma runnable_threadb_spec : forall thread,
  runnable_threadb thread=true <-> collective_wait thread=None /\ thread_state (collective_thread thread)<>ThreadFinished.
Proof.
  intros. unfold runnable_threadb,thread_finishedb. destruct (collective_wait thread) as [wait|] eqn:E.
  - split;[discriminate|intros [H _];discriminate].
  - destruct (thread_state (collective_thread thread)) eqn:Ec;cbn;split;intros H.
    + split;[reflexivity|discriminate].
    + reflexivity.
    + discriminate.
    + destruct H as [_ H]. contradiction H. reflexivity.
Qed.
Lemma pending_threadb_spec : forall thread, pending_threadb thread=true <-> exists wait,collective_wait thread=Some wait.
Proof. intros. unfold pending_threadb. destruct (collective_wait thread) as [wait|];split;intros H;try discriminate;try (destruct H;congruence);eauto. Qed.
Definition collective_local_safety s : Prop := forall index thread,
  nth_error (collective_threads s) index=Some thread -> collective_wait thread=None ->
  thread_state (collective_thread thread)<>ThreadFinished -> exists next memory,
  step_collective_thread (collective_settings s) (collective_capabilities s) thread (collective_memory s)=Returned (next,memory).
Definition collective_uniform s : Prop := forall thread wait,
  In thread (collective_threads s) -> collective_wait thread=Some wait -> forall peer,
  In peer (block_participants (block_of_thread thread) (collective_threads s)) ->
  waiting_matches (wait_occurrence wait) peer=true \/
  (collective_wait peer=None /\ thread_state (collective_thread peer)<>ThreadFinished).
Lemma collective_success_has_trace : forall action s next,
  collective_action action s=Returned next -> exists events,traced_action action s=Returned (next,events).
Proof.
  intros. pose proof (traced_action_erasure action s) as E.
  destruct (traced_action action s) as [[after events]|r| |r|r] eqn:Et;cbn in E;rewrite H in E;try discriminate.
  inversion E;subst. exists events. reflexivity.
Qed.
Lemma collective_valid_block_complete : forall s thread,
  collective_valid s -> In thread (collective_threads s) ->
  block_completeb (settings_shape (collective_settings s)) (block_of_thread thread) (collective_owners (collective_threads s))=true.
Proof.
  intros s thread [_ [Hb Hc]] Hin. unfold full_blocksb in Hb.
  apply forallb_forall with (x:=block_of_thread thread) in Hb;[exact Hb|].
  apply nodup_In. unfold collective_owners,pool_owners,block_of_thread. rewrite !map_map.
  apply in_map_iff. exists thread. split;[reflexivity|exact Hin].
Qed.
Theorem collective_runnable_enabled : forall s,
  collective_local_safety s -> existsb runnable_threadb (collective_threads s)=true -> enabled_action s.
Proof.
  intros s Hsafe Hrun. apply existsb_exists in Hrun as [thread [Hin Hr]].
  apply runnable_threadb_spec in Hr as [Hw Hf]. apply In_nth_error in Hin as [index E].
  destruct (Hsafe index thread E Hw Hf) as [after [memory Estep]].
  assert (Ea : collective_action (AdvanceThread index) s=Returned
    (with_collective s (replace_collective index after (collective_threads s)) memory (collective_publications s))).
  { cbn. unfold advance_collective. rewrite E,Estep. reflexivity. }
  destruct (collective_success_has_trace _ _ _ Ea) as [events Et]. eexists _,_,events. exact Et.
Qed.
Theorem collective_pending_enabled : forall s,
  collective_valid s -> collective_uniform s -> existsb runnable_threadb (collective_threads s)=false ->
  existsb pending_threadb (collective_threads s)=true -> enabled_action s.
Proof.
  intros s Hv Hu Hrun Hpending. apply existsb_exists in Hpending as [thread [Hin Hp]].
  apply pending_threadb_spec in Hp as [wait Hw].
  assert (Hready : forallb (waiting_matches (wait_occurrence wait)) (block_participants (block_of_thread thread) (collective_threads s))=true).
  { apply forallb_forall. intros peer Hpeer. destruct (Hu thread wait Hin Hw peer Hpeer) as [Hmatch|Hr];[exact Hmatch|].
    assert (E : existsb runnable_threadb (collective_threads s)=true).
    { apply existsb_exists. exists peer. split;[apply filter_In in Hpeer;exact (proj1 Hpeer)|apply runnable_threadb_spec;exact Hr]. } congruence. }
  assert (Hb := collective_valid_block_complete s thread Hv Hin).
  apply In_nth_error in Hin as [index E].
  destruct (release_enabled_when_uniform index s thread wait E Hw (proj2 (proj2 Hv)) Hb Hready) as [after Ea].
  destruct (collective_success_has_trace (ReleaseBlock index) s after Ea) as [events Et].
  exists (ReleaseBlock index),after,events. exact Et.
Qed.
Lemma no_runnable_or_pending_finished : forall s,
  existsb runnable_threadb (collective_threads s)=false -> existsb pending_threadb (collective_threads s)=false ->
  collective_finished s.
Proof.
  intros s Hr Hp. apply collective_finishedb_spec. unfold collective_finishedb. apply forallb_forall. intros thread Hin.
  assert (Er : runnable_threadb thread=false).
  { destruct (runnable_threadb thread) eqn:E;[|reflexivity].
    assert (existsb runnable_threadb (collective_threads s)=true) by (apply existsb_exists;exists thread;auto). congruence. }
  assert (Ep : pending_threadb thread=false).
  { destruct (pending_threadb thread) eqn:E;[|reflexivity].
    assert (existsb pending_threadb (collective_threads s)=true) by (apply existsb_exists;exists thread;auto). congruence. }
  unfold pending_threadb in Ep. unfold runnable_threadb in Er. destruct (collective_wait thread);[discriminate|].
  unfold thread_finishedb in *. destruct (thread_state (collective_thread thread));[discriminate|reflexivity].
Qed.
Theorem collective_conditions_enabled : forall s,
  collective_valid s -> collective_local_safety s -> collective_uniform s -> ~collective_finished s -> enabled_action s.
Proof.
  intros. destruct (existsb runnable_threadb (collective_threads s)) eqn:Er.
  - apply collective_runnable_enabled;assumption.
  - destruct (existsb pending_threadb (collective_threads s)) eqn:Ep.
    + apply collective_pending_enabled;assumption.
    + exfalso. apply H2. apply no_runnable_or_pending_finished;assumption.
Qed.
Theorem reachable_collective_valid : forall initial s,
  collective_valid initial -> reachable_collective initial s -> collective_valid s.
Proof.
  intros initial s Hv Hr. induction Hr;[exact Hv|]. eapply (collective_action_valid action s next);[exact IHHr|].
  pose proof (traced_action_erasure action s) as E. rewrite H in E. exact (eq_sym E).
Qed.
Definition structural_progress_certificate initial
  (Hp : collective_positive initial) (Hv : collective_valid initial)
  (Hsafe : forall s,reachable_collective initial s -> collective_local_safety s)
  (Hu : forall s,reachable_collective initial s -> collective_uniform s) : progress_certificate initial.
Proof.
  refine {|progress_variant:=collective_variant|}.
  - intros s Hr Hunfinished. apply collective_conditions_enabled;[eapply reachable_collective_valid;eassumption|apply Hsafe;exact Hr|apply Hu;exact Hr|exact Hunfinished].
  - intros s action next events Hr Hstep. apply traced_action_variant_decreases with action events;[eapply reachable_collective_positive;eassumption|exact Hstep].
Defined.
Definition initialized_structural_progress_certificate settings capabilities body participants memory initial
  (Hinit : initialize_barriers settings capabilities body participants memory=Returned initial)
  (Hsafe : forall s,reachable_collective initial s -> collective_local_safety s)
  (Hu : forall s,reachable_collective initial s -> collective_uniform s) : progress_certificate initial :=
  structural_progress_certificate initial (initialize_barriers_positive _ _ _ _ _ _ Hinit)
    (initialize_barriers_valid _ _ _ _ _ _ Hinit) Hsafe Hu.
Theorem structural_maximal_execution_finished : forall initial (Hp : collective_positive initial) (Hv : collective_valid initial)
  (Hsafe : forall s,reachable_collective initial s -> collective_local_safety s)
  (Hu : forall s,reachable_collective initial s -> collective_uniform s) schedule next events,
  maximal_finite_execution initial schedule next events -> collective_finished next.
Proof. intros. exact (maximal_execution_finished initial (structural_progress_certificate initial Hp Hv Hsafe Hu) schedule next events H). Qed.
Theorem structural_no_infinite_execution : forall initial (Hp : collective_positive initial) (Hv : collective_valid initial)
  (Hsafe : forall s,reachable_collective initial s -> collective_local_safety s)
  (Hu : forall s,reachable_collective initial s -> collective_uniform s) states actions events,
  ~infinite_execution initial states actions events.
Proof. intros. exact (progress_no_infinite_execution initial (structural_progress_certificate initial Hp Hv Hsafe Hu) states actions events). Qed.
Theorem structural_fair_stuttering_finishes : forall initial (Hp : collective_positive initial) (Hv : collective_valid initial)
  (Hsafe : forall s,reachable_collective initial s -> collective_local_safety s)
  (Hu : forall s,reachable_collective initial s -> collective_uniform s) states choices events,
  stuttering_execution initial states choices events -> transition_fair states choices ->
  forall n,exists k,(n<=k)%nat /\ collective_finished (states k).
Proof. intros. exact (fair_stuttering_execution_finishes initial (structural_progress_certificate initial Hp Hv Hsafe Hu) states choices events H H0 n). Qed.
Theorem run_trace_structural_bound : forall schedule s next events,
  collective_positive s -> run_trace schedule s=Returned (next,events) ->
  (length schedule+collective_variant next<=collective_variant s)%nat.
Proof.
  intros schedule. induction schedule as [|action rest IH];intros s next events Hp H;cbn in H.
  - inversion H;subst;cbn;lia.
  - destruct (traced_action _ _) as [[middle first]|r| |r|r] eqn:E;cbn in H;try discriminate.
    destruct (run_trace rest middle) as [[after later]|r| |r|r] eqn:Et;cbn in H;try discriminate.
    inversion H;subst. pose proof (traced_action_variant_decreases action s middle first Hp E) as Hd.
    pose proof (proj1 (traced_action_rank action s middle first Hp E)) as Hpositive.
    pose proof (IH middle next later Hpositive Et) as Hbound. cbn;lia.
Qed.
Theorem collective_positive_no_infinite_execution : forall initial states actions events,
  collective_positive initial -> ~infinite_execution initial states actions events.
Proof.
  intros initial states actions events Hp Hrun.
  assert (Hbound : forall n,(collective_variant (states n)+n<=collective_variant initial)%nat).
  { intros n. induction n as [|n IH];[rewrite (proj1 Hrun);lia|].
    pose proof (reachable_collective_positive initial (states n) Hp (infinite_execution_reachable _ _ _ _ Hrun n)) as Hpositive.
    pose proof (traced_action_variant_decreases (actions n) (states n) (states (S n)) (events n) Hpositive ((proj2 Hrun) n)) as Hd. lia. }
  specialize (Hbound (S (collective_variant initial))). lia.
Qed.
