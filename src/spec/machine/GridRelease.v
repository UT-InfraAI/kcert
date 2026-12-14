(** * The reference collective machine extended with a grid release
    A grid barrier is a [BarrierInstruction] whose only property is ["grid"]. A thread that reaches one waits,
    exactly as at a block barrier, recording the occurrence (site, active loop indices, generation). The block
    actions of [spec/machine/Barrier.v] are unchanged, except that [ReleaseBlock] never releases a thread that
    waits at a grid site. The new action [ReleaseGrid] is enabled when every thread of the launch, in every block,
    waits at the same grid occurrence; it resumes them all and records a grid publication whose participants are
    all owners. No memory changes at a release.
    This module is machine semantics only. Whether a device run of a printed grid barrier is a run of this
    machine is the hardware hypothesis [grid_barrier_conformance] of [spec/target/GridBarrier.v]; it is never an
    axiom. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier.
Import ListNotations.
Open Scope string_scope.

Definition grid_barrier_property : string := "grid".
Definition grid_barrier_declaration_check (o : barrier_operation) : bool :=
  match barrier_operand_types o, barrier_result_types o, barrier_properties o with
  | [], [], [p] => String.eqb p grid_barrier_property | _, _, _ => false end.
Lemma grid_barrier_not_block : forall o,
  grid_barrier_declaration_check o = true -> barrier_declaration_check o = false.
Proof.
  intros [s operands results properties]; unfold grid_barrier_declaration_check, barrier_declaration_check; cbn.
  destruct operands, results, properties as [|p [|q rest]]; intros H; try discriminate; reflexivity.
Qed.

(** Every barrier is a block barrier or a grid barrier, without runtime operands. *)
Fixpoint region_grid_barriers_check (r : structured_region) : bool :=
  match r with RegionEnd _ _ => true
  | RegionDo i next => instruction_grid_barriers_check i && region_grid_barriers_check next end
with instruction_grid_barriers_check (i : structured_instruction) : bool :=
  match i with
  | BarrierInstruction o operands => (barrier_declaration_check o || grid_barrier_declaration_check o) &&
      match operands with [] => true | _ => false end
  | IfInstruction _ _ _ yes no => region_grid_barriers_check yes && region_grid_barriers_check no
  | ForInstruction _ _ _ _ _ _ _ _ body => region_grid_barriers_check body | _ => true end.
Fixpoint region_grid_sites (r : structured_region) : list N :=
  match r with RegionEnd _ _ => [] | RegionDo i next => instruction_grid_sites i ++ region_grid_sites next end
with instruction_grid_sites (i : structured_instruction) : list N :=
  match i with
  | BarrierInstruction o _ => if grid_barrier_declaration_check o then [barrier_site o] else []
  | IfInstruction _ _ _ yes no => region_grid_sites yes ++ region_grid_sites no
  | ForInstruction _ _ _ _ _ _ _ _ body => region_grid_sites body | _ => [] end.

Record grid_publication := {
  grid_publication_occurrence : barrier_occurrence;
  grid_publication_participants : list access_context;
}.
Record grid_state := {
  grid_collective : barrier_state;
  grid_sites : list N;
  grid_publications : list grid_publication;
}.
Definition with_grid_collective (s : grid_state) (c : barrier_state) :=
  {| grid_collective := c; grid_sites := grid_sites s; grid_publications := grid_publications s |}.
Definition grid_siteb (sites : list N) (site : N) : bool := existsb (N.eqb site) sites.
Definition grid_waitingb (sites : list N) (t : barrier_thread) : bool :=
  match collective_wait t with Some w => grid_siteb sites (occurrence_site (wait_occurrence w)) | None => false end.

Definition initialize_grid (settings : interleaving_settings) (capabilities : barrier_capabilities)
    (body : structured_region) (participants : list kernel_participant) (memory : byte_memory)
    : execution_outcome grid_state :=
  if barrier_capabilities_check capabilities && region_grid_barriers_check body && unique_barrier_sitesb body then
    bind_execution (initialize_interleaving settings (map (fun p =>
      {| seed_context := participant_context p; seed_body := body; seed_environment := participant_environment p |})
      participants) memory)
      (fun initial => if full_blocksb (settings_shape settings) (pool_owners (machine_threads initial)) then
        Returned {| grid_collective := {| collective_settings := settings; collective_capabilities := capabilities;
            collective_threads := map start_collective (machine_threads initial); collective_memory := memory;
            collective_publications := [] |};
          grid_sites := region_grid_sites body; grid_publications := [] |}
      else Unsupported "incomplete block participants")
  else Unsupported "barrier capability, schema, or static site".

(** A thread at a grid barrier waits; every other thread step is the collective machine's. *)
Definition grid_arrive (settings : interleaving_settings) (t : barrier_thread) : option barrier_thread :=
  match collective_wait t with
  | Some _ => None
  | None =>
      match thread_state (collective_thread t) with
      | ThreadRunning expected types (RegionDo (BarrierInstruction o []) next) env k =>
          if grid_barrier_declaration_check o then
            match check_bound_launch_context (settings_limits settings) (settings_shape settings)
              (thread_context (collective_thread t)) with
            | Returned _ => Some {| collective_thread := collective_thread t;
                collective_generation := collective_generation t;
                collective_wait := Some {| wait_occurrence := {| occurrence_site := barrier_site o;
                  occurrence_loops := active_loop_indices k; occurrence_generation := collective_generation t |};
                  wait_resume := ThreadRunning expected types next env k |} |}
            | _ => None end
          else None
      | _ => None end end.
Definition advance_grid (index : nat) (s : grid_state) : execution_outcome grid_state :=
  let c := grid_collective s in
  match nth_error (collective_threads c) index with
  | None => Unsupported "schedule participant out of range"
  | Some t =>
      match grid_arrive (collective_settings c) t with
      | Some next => Returned (with_grid_collective s (with_collective c
          (replace_collective index next (collective_threads c)) (collective_memory c) (collective_publications c)))
      | None => bind_execution (advance_collective index c) (fun next => Returned (with_grid_collective s next))
      end end.
(** A block release never resumes a grid waiter. *)
Definition release_block_grid (index : nat) (s : grid_state) : execution_outcome grid_state :=
  let c := grid_collective s in
  match nth_error (collective_threads c) index with
  | None => Unsupported "release participant out of range"
  | Some t => if grid_waitingb (grid_sites s) t then Blocked "grid waiter at a block release"
      else bind_execution (release_block index c) (fun next => Returned (with_grid_collective s next)) end.
Definition grid_release_thread (t : barrier_thread) : barrier_thread :=
  match collective_wait t with
  | Some w => {| collective_thread := {| thread_context := thread_context (collective_thread t);
        thread_state := wait_resume w |};
      collective_generation := N.succ (collective_generation t); collective_wait := None |}
  | None => t end.
(** The grid release: every thread of every block waits at the same grid occurrence. *)
Definition release_grid (s : grid_state) : execution_outcome grid_state :=
  let c := grid_collective s in
  match collective_threads c with
  | [] => Unsupported "empty grid"
  | first :: _ =>
      match collective_wait first with
      | None => Blocked "grid participants not ready"
      | Some w =>
          if grid_siteb (grid_sites s) (occurrence_site (wait_occurrence w)) then
            if forallb (waiting_matches (wait_occurrence w)) (collective_threads c) then
              Returned {| grid_collective := with_collective c (map grid_release_thread (collective_threads c))
                  (collective_memory c) (collective_publications c);
                grid_sites := grid_sites s;
                grid_publications := {| grid_publication_occurrence := wait_occurrence w;
                  grid_publication_participants := collective_owners (collective_threads c) |}
                  :: grid_publications s |}
            else Blocked "grid participants not ready"
          else Blocked "not a grid occurrence"
      end end.

Inductive grid_action := GridAdvance (index : nat) | GridReleaseBlock (index : nat) | ReleaseGrid.
Definition grid_step (action : grid_action) (s : grid_state) : execution_outcome grid_state :=
  match action with
  | GridAdvance index => advance_grid index s
  | GridReleaseBlock index => release_block_grid index s
  | ReleaseGrid => release_grid s end.
Fixpoint run_grid_schedule (schedule : list grid_action) (s : grid_state) : execution_outcome grid_state :=
  match schedule with [] => Returned s | action :: rest => bind_execution (grid_step action s) (run_grid_schedule rest) end.
Definition grid_finishedb (s : grid_state) : bool :=
  forallb (fun t => thread_finishedb (collective_thread t) && match collective_wait t with None => true | _ => false end)
    (collective_threads (grid_collective s)).
Definition execute_grid_schedule (schedule : list grid_action) (s : grid_state) :=
  bind_execution (run_grid_schedule schedule s) (fun next => if grid_finishedb next then Returned next else Exhausted).
Definition execute_grid settings capabilities body participants memory schedule :=
  bind_execution (initialize_grid settings capabilities body participants memory) (execute_grid_schedule schedule).
Definition reachable_grid (initial state : grid_state) : Prop :=
  exists schedule, run_grid_schedule schedule initial = Returned state.

(** ** Facts of the machine *)
(** A grid release needs every thread of the launch waiting at one grid occurrence, and changes no memory. *)
Theorem release_grid_all_waiting : forall s next, release_grid s = Returned next ->
  exists token, grid_siteb (grid_sites s) (occurrence_site token) = true /\
    (forall t, In t (collective_threads (grid_collective s)) -> waiting_matches token t = true) /\
    collective_memory (grid_collective next) = collective_memory (grid_collective s) /\
    collective_threads (grid_collective next) = map grid_release_thread (collective_threads (grid_collective s)) /\
    grid_publications next = {| grid_publication_occurrence := token;
      grid_publication_participants := collective_owners (collective_threads (grid_collective s)) |}
      :: grid_publications s.
Proof.
  intros s next H; unfold release_grid in H.
  destruct (collective_threads (grid_collective s)) as [|first rest] eqn:Threads; [discriminate|].
  destruct (collective_wait first) as [w|]; [|discriminate].
  destruct (grid_siteb _ _) eqn:Site; [|discriminate].
  destruct (forallb _ _) eqn:All; [|discriminate]. inversion H; subst; clear H.
  exists (wait_occurrence w); split; [exact Site|]. split.
  - intros t Member; exact (proj1 (forallb_forall _ _) All t Member).
  - cbn; repeat split; reflexivity.
Qed.

(** After a grid release no thread waits: every waiter resumed at its recorded continuation. *)
Theorem release_grid_resumes : forall s next, release_grid s = Returned next ->
  forall t, In t (collective_threads (grid_collective next)) -> collective_wait t = None.
Proof.
  intros s next H t Member.
  destruct (release_grid_all_waiting s next H) as (token & _ & All & _ & Threads & _).
  rewrite Threads in Member; apply in_map_iff in Member as (u & <- & Member).
  pose proof (All u Member) as Waiting; unfold waiting_matches in Waiting; unfold grid_release_thread.
  destruct (collective_wait u); [reflexivity|discriminate].
Qed.

Lemma grid_arrive_none_when_waiting : forall settings t w, collective_wait t = Some w -> grid_arrive settings t = None.
Proof. intros settings t w H; unfold grid_arrive; rewrite H; reflexivity. Qed.
Lemma step_collective_thread_waiting : forall settings capabilities t memory w,
  collective_wait t = Some w -> exists reason,
    step_collective_thread settings capabilities t memory = Blocked reason \/
    step_collective_thread settings capabilities t memory = Unsupported reason \/
    step_collective_thread settings capabilities t memory = Undefined reason \/
    step_collective_thread settings capabilities t memory = Exhausted.
Proof.
  intros settings capabilities t memory w H; unfold step_collective_thread.
  destruct (check_bound_launch_context _ _ _) as [v|r| |r|r]; cbn.
  - rewrite H; exists "thread waiting at barrier"; left; reflexivity.
  - exists r; right; left; reflexivity.
  - exists ""; right; right; right; reflexivity.
  - exists r; right; right; left; reflexivity.
  - exists r; left; reflexivity.
Qed.

(** A waiting thread does not advance: only a release resumes it. *)
Theorem advance_grid_waiting : forall index s next t w,
  nth_error (collective_threads (grid_collective s)) index = Some t -> collective_wait t = Some w ->
  advance_grid index s <> Returned next.
Proof.
  intros index s next t w Nth Wait Step; unfold advance_grid in Step; rewrite Nth in Step.
  rewrite (grid_arrive_none_when_waiting _ _ _ Wait) in Step.
  unfold advance_collective in Step; rewrite Nth in Step.
  destruct (step_collective_thread_waiting (collective_settings (grid_collective s))
    (collective_capabilities (grid_collective s)) t (collective_memory (grid_collective s)) w Wait)
    as (reason & [E|[E|[E|E]]]); rewrite E in Step; discriminate.
Qed.

(** A block release never applies to a thread that waits at a grid site. *)
Theorem release_block_grid_not_grid_waiter : forall index s next t,
  nth_error (collective_threads (grid_collective s)) index = Some t ->
  release_block_grid index s = Returned next -> grid_waitingb (grid_sites s) t = false.
Proof.
  intros index s next t Nth Step; unfold release_block_grid in Step; rewrite Nth in Step.
  destruct (grid_waitingb _ t); [discriminate|reflexivity].
Qed.

Lemma run_grid_schedule_app : forall first second s,
  run_grid_schedule (first ++ second) s = bind_execution (run_grid_schedule first s) (run_grid_schedule second).
Proof.
  induction first as [|action rest IH]; intros second s; cbn; [reflexivity|].
  destruct (grid_step action s) as [v|r| |r|r]; cbn; try reflexivity. apply IH.
Qed.

(** Grid sites never change along a run. *)
Lemma grid_step_sites : forall action s next, grid_step action s = Returned next -> grid_sites next = grid_sites s.
Proof.
  intros [index|index|] s next H; cbn in H.
  - unfold advance_grid in H. destruct (nth_error _ _) as [t|]; [|discriminate].
    destruct (grid_arrive _ t); [inversion H; reflexivity|].
    destruct (advance_collective _ _); cbn in H; inversion H; reflexivity.
  - unfold release_block_grid in H. destruct (nth_error _ _) as [t|]; [|discriminate].
    destruct (grid_waitingb _ t); [discriminate|]. destruct (release_block _ _); cbn in H; inversion H; reflexivity.
  - destruct (release_grid_all_waiting s next H) as (token & _ & _ & _ & _ & _).
    unfold release_grid in H. destruct (collective_threads _) as [|first rest]; [discriminate|].
    destruct (collective_wait first); [|discriminate]. destruct (grid_siteb _ _); [|discriminate].
    destruct (forallb _ _); [|discriminate]. inversion H; reflexivity.
Qed.
Lemma run_grid_schedule_sites : forall schedule s next,
  run_grid_schedule schedule s = Returned next -> grid_sites next = grid_sites s.
Proof.
  induction schedule as [|action rest IH]; intros s next H; cbn in H; [inversion H; reflexivity|].
  destruct (grid_step action s) as [mid|r| |r|r] eqn:E; cbn in H; try discriminate.
  rewrite (IH _ _ H); exact (grid_step_sites _ _ _ E).
Qed.

(** Grid releases of a run: the number of [ReleaseGrid] actions of a schedule. *)
Definition grid_release_count (schedule : list grid_action) : nat :=
  length (filter (fun a => match a with ReleaseGrid => true | _ => false end) schedule).
(** Every successful [ReleaseGrid] of a run adds exactly one grid publication; the other actions add none. *)
Lemma grid_step_publications : forall action s next, grid_step action s = Returned next ->
  length (grid_publications next) =
    (match action with ReleaseGrid => 1 | _ => 0 end + length (grid_publications s))%nat.
Proof.
  intros [index|index|] s next H; cbn in H.
  - unfold advance_grid in H. destruct (nth_error _ _) as [t|]; [|discriminate].
    destruct (grid_arrive _ t); [inversion H; reflexivity|].
    destruct (advance_collective _ _); cbn in H; inversion H; reflexivity.
  - unfold release_block_grid in H. destruct (nth_error _ _) as [t|]; [|discriminate].
    destruct (grid_waitingb _ t); [discriminate|]. destruct (release_block _ _); cbn in H; inversion H; reflexivity.
  - destruct (release_grid_all_waiting s next H) as (token & _ & _ & _ & _ & Pub). rewrite Pub; reflexivity.
Qed.
Theorem run_grid_schedule_publications : forall schedule s next,
  run_grid_schedule schedule s = Returned next ->
  length (grid_publications next) = (grid_release_count schedule + length (grid_publications s))%nat.
Proof.
  induction schedule as [|action rest IH]; intros s next H; cbn in H; [inversion H; reflexivity|].
  destruct (grid_step action s) as [mid|r| |r|r] eqn:E; cbn in H; try discriminate.
  rewrite (IH _ _ H), (grid_step_publications _ _ _ E). unfold grid_release_count; cbn.
  destruct action; cbn; lia.
Qed.
