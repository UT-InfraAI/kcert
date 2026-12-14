(** * The threads of [initialize_barriers] and one-dimensional launches

    [init_threads] / [init_participants] / [init_settings]: the threads created by [initialize_barriers] are the
    participants, in order, started at the body with no wait and generation 0. Under [launch_ready] and a
    one-dimensional grid and block, a participant's physical owner is its (block, thread) identity on axis x
    ([participant_block_x]), the identities are unique ([participants_unique]) and, given the full grid of the
    runtime contract, cover every (block, thread) pair ([participants_cover]). [threads_block], [threads_cover],
    [threads_unique] and [threads_contexts] lift these to the threads of the initial barrier state. *)

From Stdlib Require Import Lists.List NArith.NArith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier GridBarrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep Interleaving Barrier.
From Kcert.Analyses Require Import grid.GridInit.
Import ListNotations.
Open Scope Z_scope.

(** ** Threads of [initialize_barriers] *)
Lemma initialize_barriers_threads : forall settings capabilities body participants memory c0,
  initialize_barriers settings capabilities body participants memory = Returned c0 ->
  collective_threads c0 = map start_collective (map start_thread (participant_seeds body participants)).
Proof.
  intros settings capabilities body participants memory c0 Init; unfold initialize_barriers in Init.
  destruct (barrier_capabilities_check capabilities && region_barriers_check body && unique_barrier_sitesb body);
    [|discriminate].
  destruct (initialize_interleaving _ _ _) as [initial| | | |] eqn:E; cbn in Init; try discriminate.
  destruct (full_blocksb _ _); [|discriminate].
  injection Init as <-; cbn [collective_threads].
  unfold initialize_interleaving in E.
  destruct (check_launch _ _) as [[]| | | |]; cbn in E; try discriminate.
  destruct (check_pool _ _) as [[]| | | |]; cbn in E; try discriminate.
  destruct (owners_distinctb _); [|discriminate].
  injection E as <-; reflexivity.
Qed.

Theorem init_settings : forall settings capabilities body participants memory c0,
  initialize_barriers settings capabilities body participants memory = Returned c0 ->
  collective_settings c0 = settings /\ collective_memory c0 = memory.
Proof.
  intros settings capabilities body participants memory c0 Init; unfold initialize_barriers in Init.
  destruct (barrier_capabilities_check capabilities && region_barriers_check body && unique_barrier_sitesb body);
    [|discriminate].
  destruct (initialize_interleaving _ _ _) as [initial| | | |]; cbn in Init; try discriminate.
  destruct (full_blocksb _ _); [|discriminate].
  injection Init as <-; split; reflexivity.
Qed.

Theorem init_threads : forall settings capabilities body participants memory c0,
  initialize_barriers settings capabilities body participants memory = Returned c0 ->
  forall i th, nth_error (collective_threads c0) i = Some th ->
  exists p, nth_error participants i = Some p /\
    thread_context (collective_thread th) = participant_context p /\
    thread_state (collective_thread th) = initial_thread_control body (participant_environment p) /\
    collective_wait th = None /\ collective_generation th = 0%N.
Proof.
  intros settings capabilities body participants memory c0 Init i th Nth.
  rewrite (initialize_barriers_threads _ _ _ _ _ _ Init) in Nth; unfold participant_seeds in Nth.
  rewrite !nth_error_map in Nth.
  destruct (nth_error participants i) as [p|]; cbn in Nth; [|discriminate].
  injection Nth as <-; exists p; repeat split.
Qed.

Theorem init_participants : forall settings capabilities body participants memory c0,
  initialize_barriers settings capabilities body participants memory = Returned c0 ->
  forall i p, nth_error participants i = Some p ->
  exists th, nth_error (collective_threads c0) i = Some th /\ thread_context (collective_thread th) = participant_context p.
Proof.
  intros settings capabilities body participants memory c0 Init i p Nth.
  rewrite (initialize_barriers_threads _ _ _ _ _ _ Init); unfold participant_seeds.
  rewrite !nth_error_map, Nth; cbn; eexists; split; reflexivity.
Qed.

(** ** One-dimensional launches *)
Section OneD.
Variables (settings : interleaving_settings) (capabilities : barrier_capabilities) (participants : list kernel_participant).
Hypothesis Ready : launch_ready settings capabilities participants.
Local Notation shape := (settings_shape settings).
Hypothesis BlockY : dim_y (launch_block shape) = 1.
Hypothesis BlockZ : dim_z (launch_block shape) = 1.
Hypothesis GridY : dim_y (launch_grid shape) = 1.
Hypothesis GridZ : dim_z (launch_grid shape) = 1.
Local Notation blk c := (gpu_identity_value c GpuBlockId AxisX).
Local Notation tid c := (gpu_identity_value c GpuThreadId AxisX).

Lemma context_x : forall c,
  check_bound_launch_context (settings_limits settings) shape c = Returned tt ->
  physical_access_context c = {| context_block := Z.to_N (blk c); context_thread := Z.to_N (tid c) |} /\
  0 <= blk c < dim_x (launch_grid shape) /\ 0 <= tid c < dim_x (launch_block shape).
Proof.
  intros c Ok; apply check_bound_launch_context_sound in Ok as [Shape [_ [_ [Hb Ht]]]].
  unfold physical_access_context, gpu_identity_value, linearize_coordinates, coordinates_in_bounds in *; cbn.
  rewrite Shape in *.
  rewrite GridY, GridZ in Hb; rewrite BlockY, BlockZ in Ht.
  assert (dim_y (context_block_coordinates c) = 0) as -> by lia.
  assert (dim_z (context_block_coordinates c) = 0) as -> by lia.
  assert (dim_y (context_thread_coordinates c) = 0) as -> by lia.
  assert (dim_z (context_thread_coordinates c) = 0) as -> by lia.
  split; [f_equal; f_equal; ring|lia].
Qed.

Lemma participant_ok : forall p, In p participants ->
  check_bound_launch_context (settings_limits settings) shape (participant_context p) = Returned tt.
Proof. intros p Hin; exact (proj1 (Forall_forall _ _) (ready_contexts _ _ _ Ready) p Hin). Qed.

Theorem participant_block_x : forall p, In p participants ->
  context_block (physical_access_context (participant_context p)) = Z.to_N (blk (participant_context p)) /\
  context_thread (physical_access_context (participant_context p)) = Z.to_N (tid (participant_context p)) /\
  0 <= blk (participant_context p) < dim_x (launch_grid shape) /\
  0 <= tid (participant_context p) < dim_x (launch_block shape).
Proof.
  intros p Hin; destruct (context_x _ (participant_ok p Hin)) as [E R]; rewrite E; cbn; tauto.
Qed.

Theorem participants_unique : forall i j p p',
  nth_error participants i = Some p -> nth_error participants j = Some p' ->
  blk (participant_context p) = blk (participant_context p') ->
  tid (participant_context p) = tid (participant_context p') -> i = j.
Proof.
  intros i j p p' Ni Nj Eb Et.
  pose proof (proj1 (owners_distinctb_spec _) (ready_distinct _ _ _ Ready)) as ND.
  apply (proj1 (NoDup_nth_error _) ND).
  - unfold participant_owners; rewrite length_map; apply nth_error_Some; congruence.
  - unfold participant_owners; rewrite !nth_error_map, Ni, Nj; cbn; f_equal.
    rewrite (proj1 (context_x _ (participant_ok p (nth_error_In _ _ Ni)))),
      (proj1 (context_x _ (participant_ok p' (nth_error_In _ _ Nj)))), Eb, Et; reflexivity.
Qed.

Theorem participants_cover :
  (forall b, 0 <= b < dim_x (launch_grid shape) -> In (Z.to_N b) (map participant_block participants)) ->
  forall b t, 0 <= b < dim_x (launch_grid shape) -> 0 <= t < dim_x (launch_block shape) ->
  exists i p, nth_error participants i = Some p /\ blk (participant_context p) = b /\ tid (participant_context p) = t.
Proof.
  intros Full b t Rb Rt.
  assert (Hin : In (Z.to_N b) (map context_block (participant_owners participants))).
  { unfold participant_owners; rewrite map_map; exact (Full b Rb). }
  destruct (full_blocksb_sound _ _ _ (ready_full _ _ _ Ready) Hin) as [_ Complete].
  assert (Ht : Z.of_nat (Z.to_nat t) < dimensions_volume (launch_block shape)).
  { unfold dimensions_volume; rewrite BlockY, BlockZ; lia. }
  specialize (Complete _ Ht); unfold participant_owners in Complete.
  apply in_map_iff in Complete as [p [Ep Inp]].
  destruct (context_x _ (participant_ok p Inp)) as [E [Rbp Rtp]]; rewrite E in Ep; injection Ep as Eb Et.
  apply In_nth_error in Inp as [i Ni]; exists i, p; split; [exact Ni|].
  unfold gpu_identity_value in *; cbn [axis_component] in *.
  apply (f_equal Z.of_N) in Eb; rewrite !Z2N.id in Eb by lia.
  split; [exact Eb|].
  apply (f_equal Z.of_N) in Et; rewrite Z2N.id in Et by lia; rewrite nat_N_Z, Z2Nat.id in Et by lia; exact Et.
Qed.

(** ** The threads of the initial barrier state *)
Variables (body : structured_region) (memory : byte_memory) (c0 : barrier_state).
Hypothesis Init : initialize_barriers settings capabilities body participants memory = Returned c0.
Local Notation launch th := (thread_context (collective_thread th)).

Lemma thread_participant : forall th, In th (collective_threads c0) ->
  exists p, In p participants /\ launch th = participant_context p.
Proof.
  intros th Hin; apply In_nth_error in Hin as [i Ni].
  destruct (init_threads _ _ _ _ _ _ Init i th Ni) as [p [Np [E _]]].
  exists p; split; [exact (nth_error_In _ _ Np)|exact E].
Qed.

Theorem threads_contexts : forall th, In th (collective_threads c0) ->
  check_bound_launch_context (settings_limits settings) shape (launch th) = Returned tt.
Proof.
  intros th Hin; destruct (thread_participant th Hin) as [p [Inp E]]; rewrite E; exact (participant_ok p Inp).
Qed.

Theorem threads_block : forall th, In th (collective_threads c0) ->
  block_of_thread th = Z.to_N (blk (launch th)).
Proof.
  intros th Hin; unfold block_of_thread; rewrite (proj1 (context_x _ (threads_contexts th Hin))); reflexivity.
Qed.

Theorem threads_cover :
  (forall b, 0 <= b < dim_x (launch_grid shape) -> In (Z.to_N b) (map participant_block participants)) ->
  forall b t, 0 <= b < dim_x (launch_grid shape) -> 0 <= t < dim_x (launch_block shape) ->
  exists i th, nth_error (collective_threads c0) i = Some th /\ blk (launch th) = b /\ tid (launch th) = t.
Proof.
  intros Full b t Rb Rt; destruct (participants_cover Full b t Rb Rt) as [i [p [Np [Eb Et]]]].
  destruct (init_participants _ _ _ _ _ _ Init i p Np) as [th [Nth E]].
  exists i, th; rewrite E; auto.
Qed.

Theorem threads_unique : forall i j th th',
  nth_error (collective_threads c0) i = Some th -> nth_error (collective_threads c0) j = Some th' ->
  blk (launch th) = blk (launch th') -> tid (launch th) = tid (launch th') -> i = j.
Proof.
  intros i j th th' Ni Nj Eb Et.
  destruct (init_threads _ _ _ _ _ _ Init i th Ni) as [p [Np [Ep _]]].
  destruct (init_threads _ _ _ _ _ _ Init j th' Nj) as [p' [Np' [Ep' _]]].
  rewrite Ep, Ep' in *; exact (participants_unique i j p p' Np Np' Eb Et).
Qed.
End OneD.
