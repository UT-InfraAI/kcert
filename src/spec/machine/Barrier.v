(** * Full-block arrivals and dynamic barrier release
    Release publishes a synchronization event in the reference memory model.
    Hardware visibility, fair progress, and phase reduction are separate obligations. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving.
Import ListNotations.
Open Scope string_scope.

Record barrier_occurrence := {
  occurrence_site : N;
  occurrence_loops : list Z;
  occurrence_generation : N;
}.
Fixpoint integers_eqb (a b : list Z) : bool :=
  match a, b with [], [] => true | x :: xs, y :: ys => Z.eqb x y && integers_eqb xs ys | _, _ => false end.
Lemma integers_eqb_spec : forall a b, integers_eqb a b = true <-> a = b.
Proof.
  induction a as [|x xs IH]; intros [|y ys]; cbn; try (split; intros; congruence).
  rewrite Bool.andb_true_iff, Z.eqb_eq, IH. split; [intros [E F]; subst; reflexivity|intros E; inversion E; auto].
Qed.
Definition occurrence_eqb (a b : barrier_occurrence) :=
  N.eqb (occurrence_site a) (occurrence_site b) && integers_eqb (occurrence_loops a) (occurrence_loops b) &&
  N.eqb (occurrence_generation a) (occurrence_generation b).
Lemma occurrence_eqb_spec : forall a b, occurrence_eqb a b = true <-> a = b.
Proof.
  intros [s l g] [t m h]. unfold occurrence_eqb; cbn.
  rewrite !Bool.andb_true_iff, !N.eqb_eq, integers_eqb_spec.
  split; [intros [[E F] G]; subst; reflexivity|intros E; inversion E; auto].
Qed.
Fixpoint active_loop_indices (k : thread_continuation) : list Z :=
  match k with FinishThread => [] | ResumeBranch _ rest => active_loop_indices rest
  | ResumeLoop l rest => (loop_next_index l - loop_step l)%Z :: active_loop_indices rest end.

Fixpoint region_barrier_sites (r : structured_region) : list N :=
  match r with RegionEnd _ _ => [] | RegionDo i next => instruction_barrier_sites i ++ region_barrier_sites next end
with instruction_barrier_sites (i : structured_instruction) : list N :=
  match i with BarrierInstruction o _ => [barrier_site o]
  | IfInstruction _ _ _ yes no => region_barrier_sites yes ++ region_barrier_sites no
  | ForInstruction _ _ _ _ _ _ _ _ body => region_barrier_sites body | _ => [] end.
Fixpoint region_barriers_check (r : structured_region) : bool :=
  match r with RegionEnd _ _ => true | RegionDo i next => instruction_barriers_check i && region_barriers_check next end
with instruction_barriers_check (i : structured_instruction) : bool :=
  match i with BarrierInstruction o operands => barrier_declaration_check o &&
    match operands with [] => true | _ => false end
  | IfInstruction _ _ _ yes no => region_barriers_check yes && region_barriers_check no
  | ForInstruction _ _ _ _ _ _ _ _ body => region_barriers_check body | _ => true end.
Fixpoint sites_distinctb (sites : list N) : bool :=
  match sites with [] => true | site :: rest => negb (existsb (N.eqb site) rest) && sites_distinctb rest end.
Lemma sites_distinctb_spec : forall sites, sites_distinctb sites = true <-> NoDup sites.
Proof.
  induction sites as [|site sites IH]; cbn.
  - split; intros; constructor.
  - rewrite Bool.andb_true_iff, Bool.negb_true_iff, IH.
    assert (E : existsb (N.eqb site) sites = false <-> ~ In site sites).
    { split.
      - intros H Hin. assert (existsb (N.eqb site) sites = true).
        { apply existsb_exists. exists site. split; [exact Hin|apply N.eqb_refl]. } congruence.
      - intros H. destruct (existsb (N.eqb site) sites) eqn:Eb; [|reflexivity].
        apply existsb_exists in Eb as [x [Hin He]]. apply N.eqb_eq in He. subst. contradiction. }
    rewrite E. split; [intros [Hn Hd]; constructor; assumption|intros H; inversion H; auto].
Qed.
Definition unique_barrier_sitesb (body : structured_region) : bool := sites_distinctb (region_barrier_sites body).
Lemma unique_barrier_sitesb_spec : forall body,
  unique_barrier_sitesb body = true <-> NoDup (region_barrier_sites body).
Proof. intros. apply sites_distinctb_spec. Qed.

Definition local_owners (block : N) (owners : list access_context) :=
  map context_thread (filter (fun o => N.eqb (context_block o) block) owners).
Definition block_completeb (shape : launch_shape) (block : N) (owners : list access_context) :=
  let locals := local_owners block owners in
  Z.eqb (Z.of_nat (length locals)) (dimensions_volume (launch_block shape)) &&
  forallb (fun n => existsb (N.eqb (N.of_nat n)) locals) (seq 0 (length locals)).
Definition block_complete (shape : launch_shape) (block : N) (owners : list access_context) : Prop :=
  Z.of_nat (length (local_owners block owners)) = dimensions_volume (launch_block shape) /\
  forall local, (Z.of_nat local < dimensions_volume (launch_block shape))%Z ->
    In {| context_block := block; context_thread := N.of_nat local |} owners.
Theorem block_completeb_sound : forall shape block owners,
  block_completeb shape block owners = true -> block_complete shape block owners.
Proof.
  intros shape block owners H. unfold block_completeb in H. apply Bool.andb_true_iff in H as [Hl Hr].
  apply Z.eqb_eq in Hl. unfold block_complete. split; [exact Hl|].
  intros local Hlocal. assert (Hin : In local (seq 0 (length (local_owners block owners)))).
  { apply in_seq. split; [lia|]. apply Nat2Z.inj_lt. lia. }
  apply forallb_forall with (x := local) in Hr; [|exact Hin].
  apply existsb_exists in Hr as [owner [Ho He]]. apply N.eqb_eq in He. subst owner.
  unfold local_owners in Ho. apply in_map_iff in Ho as [[b t] [Et Hinowner]]. cbn in Et. subst t.
  apply filter_In in Hinowner as [Hinowner Eb]. cbn in Eb. apply N.eqb_eq in Eb. subst b. exact Hinowner.
Qed.
Definition full_blocksb (shape : launch_shape) (owners : list access_context) :=
  forallb (fun b => block_completeb shape b owners) (nodup N.eq_dec (map context_block owners)).
Theorem full_blocksb_sound : forall shape owners block,
  full_blocksb shape owners = true -> In block (map context_block owners) -> block_complete shape block owners.
Proof.
  intros. apply block_completeb_sound. unfold full_blocksb in H.
  apply forallb_forall with (x := block) in H; [exact H|]. apply nodup_In. exact H0.
Qed.

Record barrier_wait := { wait_occurrence : barrier_occurrence; wait_resume : thread_control }.
Record barrier_thread := {
  collective_thread : physical_thread;
  collective_generation : N;
  collective_wait : option barrier_wait;
}.
Record barrier_publication := {
  publication_block : N;
  publication_occurrence : barrier_occurrence;
  publication_participants : list access_context;
}.
Record barrier_state := {
  collective_settings : interleaving_settings;
  collective_capabilities : barrier_capabilities;
  collective_threads : list barrier_thread;
  collective_memory : byte_memory;
  collective_publications : list barrier_publication;
}.
Definition project_collective (s : barrier_state) : interleaved_state :=
  {| machine_settings := collective_settings s; machine_threads := map collective_thread (collective_threads s);
     machine_memory := collective_memory s |}.
Definition collective_owners (threads : list barrier_thread) := pool_owners (map collective_thread threads).
Definition collective_valid (s : barrier_state) : Prop :=
  interleaved_valid (project_collective s) /\
  full_blocksb (settings_shape (collective_settings s)) (collective_owners (collective_threads s)) = true /\
  barrier_capabilities_check (collective_capabilities s) = true.
Definition with_collective (s : barrier_state) (threads : list barrier_thread) (memory : byte_memory)
    (publications : list barrier_publication) :=
  {| collective_settings := collective_settings s; collective_capabilities := collective_capabilities s;
     collective_threads := threads; collective_memory := memory; collective_publications := publications |}.
Definition start_collective (t : physical_thread) : barrier_thread :=
  {| collective_thread := t; collective_generation := 0; collective_wait := None |}.
Record kernel_participant := { participant_context : launch_context; participant_environment : runtime_environment }.
Definition initialize_barriers (settings : interleaving_settings) (capabilities : barrier_capabilities)
    (body : structured_region) (participants : list kernel_participant) (memory : byte_memory)
    : execution_outcome barrier_state :=
  if barrier_capabilities_check capabilities && region_barriers_check body && unique_barrier_sitesb body then
    bind_execution (initialize_interleaving settings (map (fun p =>
      {| seed_context := participant_context p; seed_body := body; seed_environment := participant_environment p |}) participants) memory)
      (fun initial => if full_blocksb (settings_shape settings) (pool_owners (machine_threads initial)) then
        Returned {| collective_settings := settings; collective_capabilities := capabilities;
          collective_threads := map start_collective (machine_threads initial); collective_memory := memory;
          collective_publications := [] |}
      else Unsupported "incomplete block participants")
  else Unsupported "barrier capability, schema, or static site".

Definition block_of_thread (t : barrier_thread) := context_block (physical_access_context (thread_context (collective_thread t))).
Definition block_participants (block : N) (threads : list barrier_thread) :=
  filter (fun t => N.eqb (block_of_thread t) block) threads.
Definition waiting_matches (token : barrier_occurrence) (t : barrier_thread) : bool :=
  match collective_wait t with
  | Some w => occurrence_eqb (wait_occurrence w) token && N.eqb (collective_generation t) (occurrence_generation token)
  | None => false end.
Lemma waiting_matches_sound : forall token t,
  waiting_matches token t = true -> exists w, collective_wait t = Some w /\
    wait_occurrence w = token /\ collective_generation t = occurrence_generation token.
Proof.
  intros. unfold waiting_matches in H. destruct (collective_wait t) as [w|] eqn:E; [|discriminate].
  apply Bool.andb_true_iff in H as [Ho Hg]. apply occurrence_eqb_spec in Ho. apply N.eqb_eq in Hg.
  exists w. auto.
Qed.

Definition step_collective_thread (settings : interleaving_settings) (capabilities : barrier_capabilities)
    (t : barrier_thread) (memory : byte_memory) : execution_outcome (barrier_thread * byte_memory) :=
  bind_execution (check_bound_launch_context (settings_limits settings) (settings_shape settings)
    (thread_context (collective_thread t))) (fun _ =>
    match collective_wait t with
    | Some _ => Blocked "thread waiting at barrier"
    | None =>
        match thread_state (collective_thread t) with
        | ThreadRunning expected types (RegionDo (BarrierInstruction o operands) next) env k =>
            if barrier_capabilities_check capabilities && barrier_declaration_check o then
              match operands with
              | [] => Returned ({| collective_thread := collective_thread t; collective_generation := collective_generation t;
                  collective_wait := Some {| wait_occurrence := {| occurrence_site := barrier_site o;
                    occurrence_loops := active_loop_indices k; occurrence_generation := collective_generation t |};
                    wait_resume := ThreadRunning expected types next env k |} |}, memory)
              | _ => Unsupported "barrier runtime operands" end
            else Unsupported "barrier capability or declaration"
        | _ => bind_execution (step_thread (launch_index_width (settings_limits settings)) (settings_memory settings)
            (PhysicalContext (settings_limits settings) (thread_context (collective_thread t)))
            (thread_state (collective_thread t)) memory) (fun '(next, m) => Returned
              ({| collective_thread := {| thread_context := thread_context (collective_thread t); thread_state := next |};
                  collective_generation := collective_generation t; collective_wait := None |}, m))
        end
    end).

Fixpoint replace_collective (index : nat) (t : barrier_thread) (threads : list barrier_thread) :=
  match index, threads with O, _ :: rest => t :: rest
  | S n, first :: rest => first :: replace_collective n t rest | _, [] => [] end.
Definition advance_collective (index : nat) (s : barrier_state) : execution_outcome barrier_state :=
  match nth_error (collective_threads s) index with
  | None => Unsupported "schedule participant out of range"
  | Some t => bind_execution (step_collective_thread (collective_settings s) (collective_capabilities s) t (collective_memory s))
      (fun '(next, memory) => Returned (with_collective s (replace_collective index next (collective_threads s))
        memory (collective_publications s))) end.

Definition release_thread (block : N) (t : barrier_thread) :=
  if N.eqb (block_of_thread t) block then
    match collective_wait t with
    | Some w => {| collective_thread := {| thread_context := thread_context (collective_thread t); thread_state := wait_resume w |};
        collective_generation := N.succ (collective_generation t); collective_wait := None |}
    | None => t end
  else t.
Definition release_block (index : nat) (s : barrier_state) : execution_outcome barrier_state :=
  match nth_error (collective_threads s) index with
  | None => Unsupported "release participant out of range"
  | Some t =>
      match collective_wait t with
      | None => Unsupported "release participant not waiting"
      | Some w =>
          let block := block_of_thread t in
          let participants := block_participants block (collective_threads s) in
          if barrier_capabilities_check (collective_capabilities s) &&
             block_completeb (settings_shape (collective_settings s)) block (collective_owners (collective_threads s)) then
            if forallb (waiting_matches (wait_occurrence w)) participants then
              Returned (with_collective s (map (release_thread block) (collective_threads s)) (collective_memory s)
                ({| publication_block := block; publication_occurrence := wait_occurrence w;
                    publication_participants := collective_owners participants |} :: collective_publications s))
            else Blocked "barrier participants not ready"
          else Unsupported "barrier capability or block coverage"
      end
  end.

Inductive barrier_action := AdvanceThread (index : nat) | ReleaseBlock (index : nat).
Definition collective_action (action : barrier_action) (s : barrier_state) :=
  match action with AdvanceThread index => advance_collective index s | ReleaseBlock index => release_block index s end.
Fixpoint run_barrier_schedule (schedule : list barrier_action) (s : barrier_state) : execution_outcome barrier_state :=
  match schedule with [] => Returned s | action :: rest => bind_execution (collective_action action s) (run_barrier_schedule rest) end.
Definition execute_barrier_schedule (schedule : list barrier_action) (s : barrier_state) :=
  bind_execution (run_barrier_schedule schedule s) (fun next =>
    if forallb (fun t => thread_finishedb (collective_thread t) &&
      match collective_wait t with None => true | _ => false end) (collective_threads next) then Returned next else Exhausted).
Definition execute_barriers settings capabilities body participants memory schedule :=
  bind_execution (initialize_barriers settings capabilities body participants memory) (execute_barrier_schedule schedule).

Lemma initialize_interleaving_settings : forall settings seeds memory s,
  initialize_interleaving settings seeds memory = Returned s -> machine_settings s = settings.
Proof.
  intros. unfold initialize_interleaving in H.
  destruct (check_launch _ _) as [[]|r| |r|r]; cbn in H; try discriminate.
  destruct (check_pool _ _) as [[]|r| |r|r]; cbn in H; try discriminate.
  destruct (owners_distinctb _); [|discriminate]. inversion H. reflexivity.
Qed.
Lemma start_collective_projection : forall pool, map collective_thread (map start_collective pool) = pool.
Proof. intros. rewrite map_map. cbn. apply map_id. Qed.

Theorem initialize_barriers_valid : forall settings capabilities body participants memory s,
  initialize_barriers settings capabilities body participants memory = Returned s -> collective_valid s.
Proof.
  intros. unfold initialize_barriers in H.
  destruct (barrier_capabilities_check capabilities && region_barriers_check body && unique_barrier_sitesb body) eqn:Ec;
    [|discriminate]. apply Bool.andb_true_iff in Ec as [Ec _]. apply Bool.andb_true_iff in Ec as [Ec _].
  destruct (initialize_interleaving _ _ _) as [initial|r| |r|r] eqn:Ei; cbn in H; try discriminate.
  destruct (full_blocksb _ _) eqn:Eb; [|discriminate]. inversion H; subst.
  pose proof (initialize_interleaving_valid _ _ _ _ Ei) as Hv.
  pose proof (initialize_interleaving_settings _ _ _ _ Ei) as Es.
  unfold collective_valid, project_collective, collective_owners; cbn. rewrite start_collective_projection.
  split.
  - unfold interleaved_valid in *. cbn in *. rewrite Es in Hv. exact Hv.
  - split; assumption.
Qed.

Theorem initialize_barriers_static : forall settings capabilities body participants memory s,
  initialize_barriers settings capabilities body participants memory = Returned s ->
  region_barriers_check body = true /\ NoDup (region_barrier_sites body).
Proof.
  intros. unfold initialize_barriers in H.
  destruct (barrier_capabilities_check _ && region_barriers_check body && unique_barrier_sitesb body) eqn:E; [|discriminate].
  apply Bool.andb_true_iff in E as [Ec Es]. apply Bool.andb_true_iff in Ec as [_ Eb].
  split; [exact Eb|apply unique_barrier_sitesb_spec; exact Es].
Qed.

Lemma step_collective_waiting_blocked : forall settings capabilities t memory w,
  check_bound_launch_context (settings_limits settings) (settings_shape settings) (thread_context (collective_thread t)) = Returned tt ->
  collective_wait t = Some w -> step_collective_thread settings capabilities t memory = Blocked "thread waiting at barrier".
Proof. intros. unfold step_collective_thread. rewrite H. cbn. rewrite H0. reflexivity. Qed.

Theorem step_collective_arrival : forall settings capabilities t memory expected types o following env k,
  check_bound_launch_context (settings_limits settings) (settings_shape settings) (thread_context (collective_thread t)) = Returned tt ->
  collective_wait t = None ->
  thread_state (collective_thread t) = ThreadRunning expected types (RegionDo (BarrierInstruction o []) following) env k ->
  barrier_capabilities_check capabilities = true -> barrier_declaration_check o = true ->
  step_collective_thread settings capabilities t memory = Returned
    ({| collective_thread := collective_thread t; collective_generation := collective_generation t;
        collective_wait := Some {| wait_occurrence :=
          {| occurrence_site := barrier_site o; occurrence_loops := active_loop_indices k;
             occurrence_generation := collective_generation t |};
          wait_resume := ThreadRunning expected types following env k |} |}, memory).
Proof. intros. unfold step_collective_thread. rewrite H. cbn. rewrite H0, H1, H2, H3. reflexivity. Qed.

Theorem step_collective_context : forall settings capabilities t memory next m',
  step_collective_thread settings capabilities t memory = Returned (next, m') ->
  thread_context (collective_thread next) = thread_context (collective_thread t).
Proof.
  intros settings capabilities t memory next m' H. unfold step_collective_thread in H.
  destruct (check_bound_launch_context _ _ _) as [[]|r| |r|r]; cbn in H; try discriminate.
  destruct (collective_wait t); [discriminate|].
  destruct (thread_state (collective_thread t)) as [expected types region env k|];
    [destruct region as [kind ids|i following]; [|destruct i]|]; cbn -[step_thread] in H.
  all: try (match type of H with context [step_thread ?iw ?cfg ?ctx ?c ?m] =>
      destruct (step_thread iw cfg ctx c m) as [[control mem]|r| |r|r]; cbn in H;
      try discriminate; inversion H; reflexivity end).
  destruct (barrier_capabilities_check capabilities && barrier_declaration_check operation); [|discriminate].
  destruct operands; [|discriminate]. inversion H. reflexivity.
Qed.

Lemma replace_collective_contexts : forall threads index old next,
  nth_error threads index = Some old -> thread_context (collective_thread next) = thread_context (collective_thread old) ->
  map (fun t => thread_context (collective_thread t)) (replace_collective index next threads) =
  map (fun t => thread_context (collective_thread t)) threads.
Proof.
  induction threads as [|t threads IH]; intros [|index] old next E H; cbn in *; try discriminate.
  - inversion E; subst. rewrite H. reflexivity.
  - f_equal. eapply IH; eassumption.
Qed.
Lemma replace_collective_frame : forall threads index next other,
  other <> index -> nth_error (replace_collective index next threads) other = nth_error threads other.
Proof.
  induction threads as [|t threads IH]; intros [|index] next [|other] H; cbn in *; try reflexivity; try contradiction.
  apply IH. congruence.
Qed.

Theorem advance_collective_local : forall index s next,
  advance_collective index s = Returned next ->
  collective_settings next = collective_settings s /\ collective_capabilities next = collective_capabilities s /\
  map (fun t => thread_context (collective_thread t)) (collective_threads next) =
    map (fun t => thread_context (collective_thread t)) (collective_threads s) /\
  collective_publications next = collective_publications s /\
  forall other, other <> index -> nth_error (collective_threads next) other = nth_error (collective_threads s) other.
Proof.
  intros index s next H. unfold advance_collective in H.
  destruct (nth_error (collective_threads s) index) as [t|] eqn:E; [|discriminate].
  destruct (step_collective_thread _ _ _ _) as [[thread memory]|r| |r|r] eqn:Et; cbn in H; try discriminate.
  inversion H; subst. cbn. split; [reflexivity|]. split; [reflexivity|]. split.
  - eapply replace_collective_contexts; [exact E|eapply step_collective_context; exact Et].
  - split; [reflexivity|]. intros. apply replace_collective_frame. assumption.
Qed.

Lemma release_thread_context : forall block t,
  thread_context (collective_thread (release_thread block t)) = thread_context (collective_thread t).
Proof. intros. unfold release_thread. destruct (N.eqb _ _); [destruct (collective_wait t)|]; reflexivity. Qed.
Theorem release_thread_other_block : forall block t,
  block_of_thread t <> block -> release_thread block t = t.
Proof. intros. unfold release_thread. apply N.eqb_neq in H. rewrite H. reflexivity. Qed.
Theorem release_thread_resumes : forall block token t,
  block_of_thread t = block -> waiting_matches token t = true ->
  exists w, collective_wait t = Some w /\ wait_occurrence w = token /\
    collective_wait (release_thread block t) = None /\
    collective_generation (release_thread block t) = N.succ (occurrence_generation token) /\
    thread_state (collective_thread (release_thread block t)) = wait_resume w.
Proof.
  intros. destruct (waiting_matches_sound _ _ H0) as [w [E [Et Eg]]].
  exists w. split; [exact E|]. split; [exact Et|].
  unfold release_thread. rewrite H, N.eqb_refl, E. cbn. repeat split; try reflexivity. rewrite Eg. reflexivity.
Qed.

Theorem release_block_guards : forall index s next,
  release_block index s = Returned next -> exists t w,
  nth_error (collective_threads s) index = Some t /\ collective_wait t = Some w /\
  barrier_capabilities_satisfy (collective_capabilities s) /\
  block_complete (settings_shape (collective_settings s)) (block_of_thread t) (collective_owners (collective_threads s)) /\
  forall participant, In participant (block_participants (block_of_thread t) (collective_threads s)) ->
    exists arrival, collective_wait participant = Some arrival /\ wait_occurrence arrival = wait_occurrence w /\
      collective_generation participant = occurrence_generation (wait_occurrence w).
Proof.
  intros. unfold release_block in H. destruct (nth_error _ _) as [t|] eqn:E; [|discriminate].
  destruct (collective_wait t) as [w|] eqn:Ew; [|discriminate].
  destruct (barrier_capabilities_check _ && block_completeb _ _ _) eqn:Eg; [|discriminate].
  apply Bool.andb_true_iff in Eg as [Ec Eb].
  destruct (forallb _ _) eqn:Er; [|discriminate]. exists t, w.
  split; [reflexivity|]. split; [exact Ew|]. split; [apply barrier_capabilities_check_spec; exact Ec|].
  split; [apply block_completeb_sound; exact Eb|]. intros participant Hin.
  apply waiting_matches_sound. apply forallb_forall with (x := participant) in Er; assumption.
Qed.

Theorem release_block_contexts_memory : forall index s next,
  release_block index s = Returned next ->
  collective_settings next = collective_settings s /\ collective_capabilities next = collective_capabilities s /\
  map (fun t => thread_context (collective_thread t)) (collective_threads next) =
    map (fun t => thread_context (collective_thread t)) (collective_threads s) /\ collective_memory next = collective_memory s.
Proof.
  intros. unfold release_block in H. destruct (nth_error _ _) as [t|]; [|discriminate].
  destruct (collective_wait t) as [w|]; [|discriminate].
  destruct (barrier_capabilities_check _ && block_completeb _ _ _); [|discriminate].
  destruct (forallb _ _); [|discriminate]. inversion H; subst. cbn.
  split; [reflexivity|]. split; [reflexivity|]. split; [|reflexivity].
  rewrite map_map. apply map_ext. intros. apply release_thread_context.
Qed.

Theorem release_block_publication : forall index s next,
  release_block index s = Returned next -> exists publication,
    collective_publications next = publication :: collective_publications s /\
    forall owner, In owner (publication_participants publication) -> context_block owner = publication_block publication.
Proof.
  intros. unfold release_block in H. destruct (nth_error _ _) as [t|]; [|discriminate].
  destruct (collective_wait t) as [w|]; [|discriminate].
  destruct (barrier_capabilities_check _ && block_completeb _ _ _); [|discriminate].
  destruct (forallb _ _); [|discriminate]. inversion H; subst. cbn.
  eexists. split; [reflexivity|]. intros owner Hin.
  unfold collective_owners, pool_owners in Hin. rewrite map_map in Hin.
  apply in_map_iff in Hin as [participant [E Hin]]. subst owner.
  unfold block_participants in Hin. apply filter_In in Hin as [_ Eb]. apply N.eqb_eq in Eb. exact Eb.
Qed.

Theorem release_enabled_when_uniform : forall index s t w,
  nth_error (collective_threads s) index = Some t -> collective_wait t = Some w ->
  barrier_capabilities_check (collective_capabilities s) = true ->
  block_completeb (settings_shape (collective_settings s)) (block_of_thread t) (collective_owners (collective_threads s)) = true ->
  forallb (waiting_matches (wait_occurrence w)) (block_participants (block_of_thread t) (collective_threads s)) = true ->
  exists next, release_block index s = Returned next.
Proof. intros. unfold release_block. rewrite H, H0, H1, H2, H3. cbn. eexists. reflexivity. Qed.

Theorem release_block_nonempty : forall index s next,
  release_block index s = Returned next -> exists publication,
    collective_publications next = publication :: collective_publications s /\
    publication_participants publication <> [].
Proof.
  intros. unfold release_block in H. destruct (nth_error _ _) as [t|] eqn:E; [|discriminate].
  destruct (collective_wait t) as [w|]; [|discriminate].
  destruct (barrier_capabilities_check _ && block_completeb _ _ _); [|discriminate].
  destruct (forallb _ _); [|discriminate]. inversion H; subst. cbn.
  eexists. split; [reflexivity|].
  assert (Ht : In t (block_participants (block_of_thread t) (collective_threads s))).
  { unfold block_participants. apply filter_In. split; [eapply nth_error_In; exact E|apply N.eqb_refl]. }
  assert (Ho : In (physical_access_context (thread_context (collective_thread t)))
    (collective_owners (block_participants (block_of_thread t) (collective_threads s)))).
  { unfold collective_owners, pool_owners. rewrite map_map. apply in_map_iff. exists t. split; [reflexivity|exact Ht]. }
  intros He. change (collective_owners (block_participants (block_of_thread t) (collective_threads s)) = []) in He.
  rewrite He in Ho. inversion Ho.
Qed.

Lemma collective_owner_contexts : forall a b,
  map (fun t => thread_context (collective_thread t)) a = map (fun t => thread_context (collective_thread t)) b ->
  collective_owners a = collective_owners b.
Proof.
  intros. pose proof (f_equal (map physical_access_context) H) as E.
  unfold collective_owners, pool_owners. rewrite !map_map in *. exact E.
Qed.
Theorem collective_contexts_preserve_valid : forall s next,
  collective_valid s -> collective_settings next = collective_settings s ->
  collective_capabilities next = collective_capabilities s ->
  map (fun t => thread_context (collective_thread t)) (collective_threads next) =
    map (fun t => thread_context (collective_thread t)) (collective_threads s) -> collective_valid next.
Proof.
  intros s next [Hv [Hb Hc]] Es Ec Et. pose proof (collective_owner_contexts _ _ Et) as Eo.
  unfold collective_valid. rewrite Es, Ec, Eo. split; [|split; assumption].
  unfold interleaved_valid, project_collective in *; cbn -[pool_bound pool_owners] in *. rewrite Es.
  fold (collective_owners (collective_threads next)). rewrite Eo.
  destruct Hv as [Hl [Hs [Hp Ho]]]. split; [exact Hl|]. split; [exact Hs|]. split; [|exact Ho].
  unfold pool_bound in *. rewrite Forall_forall in *.
  intros t Hin. assert (In (thread_context t) (map (fun t => thread_context (collective_thread t)) (collective_threads s))).
  { rewrite <- Et. rewrite <- map_map. apply in_map. exact Hin. }
  apply in_map_iff in H as [old [E Hinold]]. rewrite <- E. apply Hp. apply in_map. exact Hinold.
Qed.

Theorem collective_action_valid : forall action s next,
  collective_valid s -> collective_action action s = Returned next -> collective_valid next.
Proof.
  intros [index|index] s next Hv H; cbn in H.
  - destruct (advance_collective_local _ _ _ H) as [Es [Ec [Et _]]]. eapply collective_contexts_preserve_valid; eassumption.
  - destruct (release_block_contexts_memory _ _ _ H) as [Es [Ec [Et _]]]. eapply collective_contexts_preserve_valid; eassumption.
Qed.
Theorem run_barrier_schedule_valid : forall schedule s next,
  collective_valid s -> run_barrier_schedule schedule s = Returned next -> collective_valid next.
Proof.
  induction schedule as [|action rest IH]; intros s next Hv H; cbn in H.
  - inversion H; subst. exact Hv.
  - destruct (collective_action action s) as [middle|r| |r|r] eqn:E; cbn in H; try discriminate.
    eapply IH; [eapply collective_action_valid; eassumption|exact H].
Qed.
Theorem run_barrier_schedule_append : forall first second s,
  run_barrier_schedule (first ++ second) s = bind_execution (run_barrier_schedule first s) (run_barrier_schedule second).
Proof.
  induction first as [|action first IH]; intros second s; cbn; [reflexivity|].
  rewrite bind_execution_associative. destruct (collective_action action s); cbn; auto.
Qed.
Theorem execute_barrier_schedule_complete : forall schedule s next,
  execute_barrier_schedule schedule s = Returned next -> run_barrier_schedule schedule s = Returned next /\
  Forall (fun t => thread_state (collective_thread t) = ThreadFinished /\ collective_wait t = None) (collective_threads next).
Proof.
  intros. unfold execute_barrier_schedule in H.
  destruct (run_barrier_schedule schedule s) as [out|r| |r|r] eqn:E; cbn in H; try discriminate.
  destruct (forallb _ _) eqn:Ef; [|discriminate]. inversion H; subst. split; [reflexivity|].
  apply Forall_forall. intros t Hin. apply forallb_forall with (x := t) in Ef; [|exact Hin].
  apply Bool.andb_true_iff in Ef as [Et Ew]. unfold thread_finishedb in Et.
  destruct (thread_state (collective_thread t)); [discriminate|]. split; [reflexivity|].
  destruct (collective_wait t); [discriminate|reflexivity].
Qed.
Theorem execute_barriers_valid_complete : forall settings capabilities body participants memory schedule next,
  execute_barriers settings capabilities body participants memory schedule = Returned next -> collective_valid next /\
  Forall (fun t => thread_state (collective_thread t) = ThreadFinished /\ collective_wait t = None) (collective_threads next).
Proof.
  intros. unfold execute_barriers in H.
  destruct (initialize_barriers _ _ _ _ _) as [initial|r| |r|r] eqn:E; cbn in H; try discriminate.
  destruct (execute_barrier_schedule_complete _ _ _ H) as [Hr Hf]. split; [|exact Hf].
  eapply run_barrier_schedule_valid; [eapply initialize_barriers_valid; exact E|exact Hr].
Qed.
