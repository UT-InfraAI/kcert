(** * Finite schedules over checked physical thread participants
    Participant coverage, fairness, races, barriers, and hardware visibility are separate obligations. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
Import ListNotations.
Open Scope string_scope.

Record thread_seed := {
  seed_context : launch_context;
  seed_body : structured_region;
  seed_environment : runtime_environment;
}.
Record physical_thread := {
  thread_context : launch_context;
  thread_state : thread_control;
}.
Definition start_thread (s : thread_seed) : physical_thread :=
  {| thread_context := seed_context s; thread_state := initial_thread_control (seed_body s) (seed_environment s) |}.

Definition owner_eqb (a b : access_context) : bool :=
  N.eqb (context_block a) (context_block b) && N.eqb (context_thread a) (context_thread b).
Lemma owner_eqb_spec : forall a b, owner_eqb a b = true <-> a = b.
Proof.
  intros [a b] [c d]. unfold owner_eqb; cbn. rewrite Bool.andb_true_iff, !N.eqb_eq.
  split; [intros [E F]; subst; reflexivity|intros E; inversion E; auto].
Qed.

Fixpoint owners_distinctb (owners : list access_context) : bool :=
  match owners with
  | [] => true
  | owner :: rest => negb (existsb (owner_eqb owner) rest) && owners_distinctb rest
  end.

Theorem owners_distinctb_spec : forall owners, owners_distinctb owners = true <-> NoDup owners.
Proof.
  induction owners as [|o owners IH]; cbn.
  - split; intros; constructor.
  - rewrite Bool.andb_true_iff, Bool.negb_true_iff, IH.
    assert (E : existsb (owner_eqb o) owners = false <-> ~ In o owners).
    { split.
      - intros H Hin. assert (existsb (owner_eqb o) owners = true).
        { apply existsb_exists. exists o. split; [exact Hin|apply owner_eqb_spec; reflexivity]. }
        congruence.
      - intros H. destruct (existsb (owner_eqb o) owners) eqn:Eb; [|reflexivity].
        apply existsb_exists in Eb as [x [Hin He]]. apply owner_eqb_spec in He. subst. contradiction. }
    rewrite E. split; [intros [Hn Hd]; constructor; assumption|intros H; inversion H; auto].
Qed.

Record interleaving_settings := {
  settings_limits : launch_limits;
  settings_shape : launch_shape;
  settings_memory : byte_memory_config;
}.
Record interleaved_state := {
  machine_settings : interleaving_settings;
  machine_threads : list physical_thread;
  machine_memory : byte_memory;
}.
Definition with_threads_memory (s : interleaved_state) (threads : list physical_thread) (m : byte_memory) :=
  {| machine_settings := machine_settings s; machine_threads := threads; machine_memory := m |}.

Definition pool_bound (settings : interleaving_settings) (pool : list physical_thread) : Prop :=
  Forall (fun t => context_launch (thread_context t) = settings_shape settings /\
    launch_context_valid (settings_limits settings) (thread_context t)) pool.
Definition pool_owners (pool : list physical_thread) := map (fun t => physical_access_context (thread_context t)) pool.
Definition interleaved_valid (s : interleaved_state) : Prop :=
  launch_limits_well_formed (settings_limits (machine_settings s)) /\
  launch_valid (settings_limits (machine_settings s)) (settings_shape (machine_settings s)) /\
  pool_bound (machine_settings s) (machine_threads s) /\ NoDup (pool_owners (machine_threads s)).

Fixpoint check_pool (settings : interleaving_settings) (pool : list physical_thread) : execution_outcome unit :=
  match pool with
  | [] => Returned tt
  | t :: rest => bind_execution (check_bound_launch_context (settings_limits settings) (settings_shape settings)
      (thread_context t)) (fun _ => check_pool settings rest)
  end.

Theorem check_pool_sound : forall settings pool, check_pool settings pool = Returned tt -> pool_bound settings pool.
Proof.
  intros settings pool. induction pool as [|t pool IH]; intros H; cbn in H; unfold pool_bound; constructor.
  - destruct (check_bound_launch_context _ _ _) as [[]|r| |r|r] eqn:E; cbn in H; try discriminate.
    eapply check_bound_launch_context_sound. exact E.
  - destruct (check_bound_launch_context _ _ _) as [[]|r| |r|r] eqn:E; cbn in H; try discriminate.
    apply IH. exact H.
Qed.

Definition initialize_interleaving (settings : interleaving_settings) (seeds : list thread_seed) (memory : byte_memory)
    : execution_outcome interleaved_state :=
  bind_execution (check_launch (settings_limits settings) (settings_shape settings)) (fun _ =>
    let pool := map start_thread seeds in
    bind_execution (check_pool settings pool) (fun _ =>
      if owners_distinctb (pool_owners pool) then
        Returned {| machine_settings := settings; machine_threads := pool; machine_memory := memory |}
      else Unsupported "duplicate physical participant")).

Theorem initialize_interleaving_valid : forall settings seeds memory s,
  initialize_interleaving settings seeds memory = Returned s -> interleaved_valid s.
Proof.
  intros. unfold initialize_interleaving in H.
  destruct (check_launch _ _) as [[]|r| |r|r] eqn:El; cbn in H; try discriminate.
  destruct (check_pool _ _) as [[]|r| |r|r] eqn:Ep; cbn in H; try discriminate.
  destruct (owners_distinctb _) eqn:Eo; [|discriminate]. inversion H; subst.
  pose proof (check_launch_sound _ _ El) as [Hl Hs].
  unfold interleaved_valid; cbn. split; [exact Hl|]. split; [exact Hs|]. split.
  - apply check_pool_sound. exact Ep.
  - apply owners_distinctb_spec. exact Eo.
Qed.

Fixpoint replace_thread (index : nat) (t : physical_thread) (pool : list physical_thread) : list physical_thread :=
  match index, pool with
  | O, _ :: rest => t :: rest
  | S n, first :: rest => first :: replace_thread n t rest
  | _, [] => []
  end.

Lemma replace_thread_length : forall pool index t,
  length (replace_thread index t pool) = length pool.
Proof. induction pool; intros [|i] t; cbn; auto. Qed.

Lemma replace_thread_selected : forall pool index old t,
  nth_error pool index = Some old -> nth_error (replace_thread index t pool) index = Some t.
Proof.
  induction pool as [|first pool IH]; intros [|i] old t H; cbn in *; try discriminate; [reflexivity|].
  eapply IH. exact H.
Qed.

Theorem replace_thread_frame : forall pool index t other,
  other <> index -> nth_error (replace_thread index t pool) other = nth_error pool other.
Proof.
  induction pool as [|first pool IH]; intros [|index] t [|other] H; cbn in *; try reflexivity; try contradiction.
  apply IH. congruence.
Qed.

Lemma replace_thread_contexts : forall pool index old t,
  nth_error pool index = Some old -> thread_context t = thread_context old ->
  map thread_context (replace_thread index t pool) = map thread_context pool.
Proof.
  induction pool as [|first pool IH]; intros [|index] old t E H; cbn in *; try discriminate.
  - inversion E; subst. rewrite H. reflexivity.
  - f_equal. eapply IH; eassumption.
Qed.

Definition schedule_step (index : nat) (s : interleaved_state) : execution_outcome interleaved_state :=
  match nth_error (machine_threads s) index with
  | None => Unsupported "schedule participant out of range"
  | Some t =>
      let settings := machine_settings s in
      bind_execution (check_bound_launch_context (settings_limits settings) (settings_shape settings) (thread_context t))
        (fun _ => bind_execution (step_thread (launch_index_width (settings_limits settings)) (settings_memory settings)
          (PhysicalContext (settings_limits settings) (thread_context t)) (thread_state t) (machine_memory s))
          (fun '(next, memory) => Returned (with_threads_memory s
            (replace_thread index {| thread_context := thread_context t; thread_state := next |} (machine_threads s)) memory)))
  end.

Theorem schedule_step_local : forall index s next,
  schedule_step index s = Returned next ->
  machine_settings next = machine_settings s /\
  length (machine_threads next) = length (machine_threads s) /\
  map thread_context (machine_threads next) = map thread_context (machine_threads s) /\
  forall other, other <> index -> nth_error (machine_threads next) other = nth_error (machine_threads s) other.
Proof.
  intros index s next H. unfold schedule_step in H.
  destruct (nth_error (machine_threads s) index) as [t|] eqn:E; [|discriminate].
  destruct (check_bound_launch_context _ _ _) as [[]|r| |r|r]; cbn in H; try discriminate.
  destruct (step_thread _ _ _ _ _) as [[control m]|r| |r|r]; cbn in H; try discriminate.
  inversion H; subst. cbn. split; [reflexivity|]. split; [apply replace_thread_length|].
  split; [eapply replace_thread_contexts; [exact E|reflexivity]|]. intros. apply replace_thread_frame. assumption.
Qed.

Theorem schedule_step_valid : forall index s next,
  interleaved_valid s -> schedule_step index s = Returned next -> interleaved_valid next.
Proof.
  intros index s next [Hl [Hs [Hp Ho]]] H.
  pose proof (schedule_step_local _ _ _ H) as [Es [_ [Ec _]]].
  unfold interleaved_valid. rewrite Es. split; [exact Hl|]. split; [exact Hs|]. split.
  - unfold pool_bound in *. rewrite Forall_forall in *.
    intros t Hin. assert (In (thread_context t) (map thread_context (machine_threads s))).
    { rewrite <- Ec. apply in_map. exact Hin. }
    apply in_map_iff in H0 as [old [E Hinold]]. rewrite <- E. apply Hp. exact Hinold.
  - pose proof (f_equal (fun contexts => map physical_access_context contexts) Ec) as Eo.
    rewrite !map_map in Eo. unfold pool_owners in *. rewrite Eo. exact Ho.
Qed.

Fixpoint run_schedule (schedule : list nat) (s : interleaved_state) : execution_outcome interleaved_state :=
  match schedule with
  | [] => Returned s
  | index :: rest => bind_execution (schedule_step index s) (run_schedule rest)
  end.

Theorem run_schedule_append : forall first second s,
  run_schedule (first ++ second) s = bind_execution (run_schedule first s) (run_schedule second).
Proof.
  induction first as [|index first IH]; intros second s; cbn; [reflexivity|].
  rewrite bind_execution_associative. destruct (schedule_step index s); cbn; auto.
Qed.

Theorem run_schedule_valid : forall schedule s next,
  interleaved_valid s -> run_schedule schedule s = Returned next -> interleaved_valid next.
Proof.
  induction schedule as [|index rest IH]; intros s next Hv H; cbn in H.
  - inversion H; subst. exact Hv.
  - destruct (schedule_step index s) as [middle|r| |r|r] eqn:E; cbn in H; try discriminate.
    eapply IH; [eapply schedule_step_valid; eassumption|exact H].
Qed.

Theorem run_schedule_contexts : forall schedule s next,
  run_schedule schedule s = Returned next -> machine_settings next = machine_settings s /\
    map thread_context (machine_threads next) = map thread_context (machine_threads s).
Proof.
  induction schedule as [|index rest IH]; intros s next H; cbn in H.
  - inversion H; subst. auto.
  - destruct (schedule_step index s) as [middle|r| |r|r] eqn:E; cbn in H; try discriminate.
    pose proof (schedule_step_local _ _ _ E) as [Es [_ [Ec _]]].
    destruct (IH _ _ H) as [Hs Hc]. split; congruence.
Qed.

Definition thread_finishedb (t : physical_thread) : bool :=
  match thread_state t with ThreadFinished => true | _ => false end.
Definition all_threads_finished (s : interleaved_state) : Prop :=
  Forall (fun t => thread_state t = ThreadFinished) (machine_threads s).
Lemma all_threads_finishedb_spec : forall pool,
  forallb thread_finishedb pool = true <-> Forall (fun t => thread_state t = ThreadFinished) pool.
Proof.
  induction pool as [|t pool IH]; cbn; [split; intros; constructor|].
  rewrite Bool.andb_true_iff, IH.
  assert (Ht : thread_finishedb t = true <-> thread_state t = ThreadFinished).
  { unfold thread_finishedb. destruct (thread_state t); split; intros; congruence. }
  rewrite Ht. split; [intros [H Hd]; constructor; assumption|intros H; inversion H; auto].
Qed.

Definition execute_schedule (schedule : list nat) (s : interleaved_state) : execution_outcome interleaved_state :=
  bind_execution (run_schedule schedule s) (fun next =>
    if forallb thread_finishedb (machine_threads next) then Returned next else Exhausted).
Definition execute_threads (settings : interleaving_settings) (seeds : list thread_seed)
    (memory : byte_memory) (schedule : list nat) :=
  bind_execution (initialize_interleaving settings seeds memory) (execute_schedule schedule).

Theorem execute_schedule_complete : forall schedule s next,
  execute_schedule schedule s = Returned next -> run_schedule schedule s = Returned next /\ all_threads_finished next.
Proof.
  intros. unfold execute_schedule in H.
  destruct (run_schedule schedule s) as [out|r| |r|r] eqn:E; cbn in H; try discriminate.
  destruct (forallb thread_finishedb (machine_threads out)) eqn:Ef; [|discriminate].
  inversion H; subst. split; [reflexivity|apply all_threads_finishedb_spec; exact Ef].
Qed.

Theorem execute_threads_valid_complete : forall settings seeds memory schedule next,
  execute_threads settings seeds memory schedule = Returned next -> interleaved_valid next /\ all_threads_finished next.
Proof.
  intros. unfold execute_threads in H.
  destruct (initialize_interleaving settings seeds memory) as [initial|r| |r|r] eqn:E; cbn in H; try discriminate.
  pose proof (initialize_interleaving_valid _ _ _ _ E) as Hv.
  destruct (execute_schedule_complete _ _ _ H) as [Hr Hf]. split; [eapply run_schedule_valid; eassumption|exact Hf].
Qed.
