(** * The grid-barrier ordering premise of a100@v0 (P1; adopted 2026-11-17, validated by the November 2026 runs)

    The premise P1 of study/compiler_requests/rnn-persistent/REQUEST.md, as the user approved it:

    Let a kernel be launched with [cuLaunchCooperativeKernel] on an a100@v0 device with a one-dimensional grid of
    n blocks, 1 <= n < 2^31, and a one-dimensional block (dim_y = 1, dim_z = 1, so only thread 0 of each block has
    %tid.x = 0), the launch returning [CUDA_SUCCESS]. Let [ctr] be a 32-bit global word of a
    launch-private argument: it holds 0 at launch, and no instruction of the launch accesses it except the ones
    below. Let every thread of the kernel execute the same number of grid-barrier occurrences, each printed as the
    fixed sequence

        bar.sync 0;
        (thread 0 of each block only:)
           inc = (%ctaid.x == 0) ? 0x80000001 - n : 1;
           old = atom.add.release.gpu.global.u32 [ctr], inc;
           loop: ld.acquire.gpu.global.u32 v, [ctr];  if ((v xor old) and 0x80000000) == 0 goto loop;
        bar.sync 0;

    Then every final global memory of the launch, if the launch finishes, is the final memory of some run of the
    reference collective machine extended with the grid release. In such a run, for every g >= 0, every global
    access a thread makes after its g-th occurrence comes after every global access every thread of every block
    made before its own g-th occurrence.

    Model reading.
    - The launch is the reference collective machine's input ([grid_launch]): settings, capabilities, the kernel
      body (a grid barrier is the [BarrierInstruction] of [GridRelease.grid_barrier_declaration_check]), the
      participants, and the counter: its byte address and its value at launch. The counter is in its own
      allocation, outside the model memory: no model access reaches it, which is "no instruction accesses it
      except the barrier sequence". The runtime gives it its own 128-byte-aligned allocation.
    - [device launch init final] is the device's behaviour: a cooperative launch of the printed kernel that
      returns [CUDA_SUCCESS] and finishes from the model memory [init] may leave the model memory [final]. It is a
      parameter of the theorems that use the premise, never an axiom.
    - "Every thread executes the same number of grid-barrier occurrences" is read on the model
      ([grid_occurrences_aligned]): in every reachable state, two threads that wait at grid occurrences wait at
      the same one, and no thread has finished while another waits at a grid occurrence.
    - "The final memory of some run": a finished run of [GridRelease.execute_grid] whose global allocations are
      equivalent to [final]'s ([global_memory_equiv]); shared and private allocations are not compared.
    - The second sentence is a fact of the machine, not a further premise: [ReleaseGrid] is enabled only when
      every thread of the launch waits at one grid occurrence ([GridRelease.release_grid_all_waiting]), and a
      waiting thread takes no step until a release resumes it ([GridRelease.advance_grid_waiting]).

    Why the printed sequence is a barrier is integer arithmetic of the counter, proved below without any premise
    ([grid_round_sum], [grid_generation_prefix], [grid_generation_round]). Co-residency (P2) is liveness only and
    occurs in no statement: a launch that is not co-resident can hang, it cannot finish with other memory. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence LaunchContext Interleaving Barrier GridRelease.
Import ListNotations.

Record grid_launch := {
  grid_launch_settings : interleaving_settings;
  grid_launch_capabilities : barrier_capabilities;
  grid_launch_body : structured_region;
  grid_launch_participants : list kernel_participant;
  grid_counter_address : Z;
  grid_counter_at_launch : Z;
}.
Definition grid_launch_blocks (l : grid_launch) : Z := dim_x (launch_grid (settings_shape (grid_launch_settings l))).
Definition grid_launch_initial (l : grid_launch) (init : byte_memory) :=
  initialize_grid (grid_launch_settings l) (grid_launch_capabilities l) (grid_launch_body l)
    (grid_launch_participants l) init.
Definition participant_block (p : kernel_participant) : N :=
  context_block (physical_access_context (participant_context p)).

(** Every two grid waiters wait at the same occurrence, and no thread finishes while another waits at one. *)
Definition grid_occurrences_aligned_at (s : grid_state) : Prop :=
  forall t u, In t (collective_threads (grid_collective s)) -> In u (collective_threads (grid_collective s)) ->
    grid_waitingb (grid_sites s) t = true ->
    (grid_waitingb (grid_sites s) u = true ->
       option_map wait_occurrence (collective_wait t) = option_map wait_occurrence (collective_wait u)) /\
    thread_finishedb (collective_thread u) = false.
Definition grid_occurrences_aligned (l : grid_launch) (init : byte_memory) : Prop :=
  forall initial, grid_launch_initial l init = Returned initial ->
    forall state, reachable_grid initial state -> grid_occurrences_aligned_at state.
(** The counter's own allocation: no global allocation of the model memory contains its four bytes. *)
Definition grid_counter_separated (l : grid_launch) (init : byte_memory) : Prop :=
  forall id a, init id = Some a -> allocation_domain a = GlobalDomain ->
    (grid_counter_address l + 4 <= allocation_base a \/
     allocation_base a + allocation_size a <= grid_counter_address l)%Z.
Definition grid_barrier_launch_ok (l : grid_launch) (init : byte_memory) : Prop :=
  dim_y (launch_grid (settings_shape (grid_launch_settings l))) = 1%Z /\
  dim_z (launch_grid (settings_shape (grid_launch_settings l))) = 1%Z /\
  dim_y (launch_block (settings_shape (grid_launch_settings l))) = 1%Z /\
  dim_z (launch_block (settings_shape (grid_launch_settings l))) = 1%Z /\
  (1 <= grid_launch_blocks l < 2 ^ 31)%Z /\
  (forall b, (0 <= b < grid_launch_blocks l)%Z -> In (Z.to_N b) (map participant_block (grid_launch_participants l))) /\
  grid_counter_at_launch l = 0%Z /\
  (grid_counter_address l mod 128 = 0)%Z /\
  grid_counter_separated l init /\
  grid_occurrences_aligned l init.

(** Global allocations agree; other allocations are not compared. *)
Definition global_memory_equiv (m n : byte_memory) : Prop :=
  forall id, match m id, n id with
  | Some a, Some b => allocation_domain a = GlobalDomain \/ allocation_domain b = GlobalDomain -> allocation_equiv a b
  | Some a, None => allocation_domain a <> GlobalDomain
  | None, Some b => allocation_domain b <> GlobalDomain
  | None, None => True end.
Lemma byte_memory_equiv_global : forall m n, byte_memory_equiv m n -> global_memory_equiv m n.
Proof.
  intros m n H id; specialize (H id); destruct (m id), (n id); try contradiction; auto.
Qed.

(** ** The premise *)
Definition grid_barrier_conformance (device : grid_launch -> byte_memory -> byte_memory -> Prop) : Prop :=
  forall l init final, grid_barrier_launch_ok l init -> device l init final ->
    exists schedule s,
      execute_grid (grid_launch_settings l) (grid_launch_capabilities l) (grid_launch_body l)
        (grid_launch_participants l) init schedule = Returned s /\
      global_memory_equiv (collective_memory (grid_collective s)) final.
(** The a100@v0 instance: adopted 2026-11-17 (profile a100-grid-barrier/v1), validated by the November 2026 runs of
    test/native/check_a100_grid_barrier.py (docs/validation/grid_barrier/). The 2026-11-18 run tested the exact
    [grid_barrier_asm] text printed today: 780,000 rounds at 1 to 432 blocks, 0 mismatches; the control with
    [bar.sync] only mismatched at every grid of 2 or more blocks. Limits: the GPU UUID and driver were not recorded,
    and the relaxed-atomics diagnostic showed no mismatch, so the probe does not show that it can detect a missing
    release or acquire. *)
Definition a100_grid_barrier_conformance device : Prop := grid_barrier_conformance device.
(** The h100@v0 instance: adopted 2026-11-23 (profile h100-grid-barrier/v1; D1 of #1062), after the litmus
    test/native/check_a100_grid_barrier.py --target gh200 passed on the GH200 (2026-11-22, #1031). *)
Definition h100_grid_barrier_conformance device : Prop := grid_barrier_conformance device.

(** ** Facts of the counter (no premise)
    Block [b] adds [grid_increment n b] modulo 2^32: [0x80000001 - n] for block 0, 1 for the others. The
    generation bit is bit 31 of the counter. *)
Definition grid_modulus : Z := 2 ^ 32.
Definition grid_half : Z := 2 ^ 31.
Definition grid_increment (n : Z) (b : nat) : Z := if Nat.eqb b 0 then (grid_half + 1 - n)%Z else 1%Z.
Definition grid_arrivals_sum (n : Z) (arrivals : list nat) : Z :=
  fold_right (fun b acc => (grid_increment n b + acc)%Z) 0%Z arrivals.
Definition grid_generation (v : Z) : bool := Z.leb grid_half (v mod grid_modulus).
(** The waiter's test [((v xor old) and 0x80000000) != 0] on 32-bit words is a change of the generation bit. *)
Definition grid_waiter_released (old v : Z) : bool := negb (Bool.eqb (grid_generation old) (grid_generation v)).

Lemma grid_arrivals_sum_without_zero : forall n arrivals, ~ In 0%nat arrivals ->
  grid_arrivals_sum n arrivals = Z.of_nat (length arrivals).
Proof.
  intros n arrivals; induction arrivals as [|b rest IH]; intros Out; [reflexivity|].
  change (grid_arrivals_sum n (b :: rest)) with (grid_increment n b + grid_arrivals_sum n rest)%Z.
  cbn [length]; unfold grid_increment; destruct (Nat.eqb_spec b 0) as [->|Ne]; [exfalso; apply Out; left; reflexivity|].
  rewrite IH by (intros In'; apply Out; right; exact In'); lia.
Qed.
Lemma grid_arrivals_sum_with_zero : forall n arrivals, NoDup arrivals -> In 0%nat arrivals ->
  grid_arrivals_sum n arrivals = (Z.of_nat (length arrivals) - 1 + grid_half + 1 - n)%Z.
Proof.
  intros n arrivals; induction arrivals as [|b rest IH]; intros Distinct Member; [destruct Member|].
  inversion Distinct as [|? ? Out Rest]; subst.
  change (grid_arrivals_sum n (b :: rest)) with (grid_increment n b + grid_arrivals_sum n rest)%Z.
  cbn [length]; unfold grid_increment; destruct (Nat.eqb_spec b 0) as [->|Ne].
  - rewrite grid_arrivals_sum_without_zero by exact Out. lia.
  - destruct Member as [E|Member]; [congruence|]. rewrite (IH Rest Member); lia.
Qed.
Lemma grid_arrivals_length : forall n arrivals, NoDup arrivals -> (forall b, In b arrivals -> (b < n)%nat) ->
  (length arrivals <= n)%nat.
Proof.
  intros n arrivals Distinct Bound.
  replace n with (length (seq 0 n)) by apply length_seq.
  apply NoDup_incl_length; [exact Distinct|]. intros b Member; apply in_seq; specialize (Bound b Member); lia.
Qed.
Lemma grid_arrivals_full_has_zero : forall n arrivals, NoDup arrivals -> (forall b, In b arrivals -> (b < n)%nat) ->
  length arrivals = n -> (0 < n)%nat -> In 0%nat arrivals.
Proof.
  intros n arrivals Distinct Bound Full Positive.
  destruct (in_dec Nat.eq_dec 0%nat arrivals) as [Yes|No]; [exact Yes|exfalso].
  assert (Short : (length arrivals <= length (seq 1 (n - 1)))%nat).
  { apply NoDup_incl_length; [exact Distinct|]. intros b Member; apply in_seq.
    specialize (Bound b Member); assert (b <> 0)%nat by (intros ->; contradiction); lia. }
  rewrite length_seq in Short; lia.
Qed.

(** One round adds exactly 2^31: the n arrivals, in any order, sum to 2^31. *)
Theorem grid_round_sum : forall n arrivals, NoDup arrivals -> (forall b, In b arrivals -> (b < n)%nat) ->
  length arrivals = n -> (0 < n)%nat -> grid_arrivals_sum (Z.of_nat n) arrivals = grid_half.
Proof.
  intros n arrivals Distinct Bound Full Positive.
  rewrite (grid_arrivals_sum_with_zero _ _ Distinct (grid_arrivals_full_has_zero n arrivals Distinct Bound Full Positive)).
  rewrite Full; lia.
Qed.

Lemma grid_generation_shift : forall c x, (c = 0 \/ c = grid_half)%Z -> (0 <= x < grid_half)%Z ->
  grid_generation (c + x) = grid_generation c.
Proof.
  intros c x Hc Hx; unfold grid_generation, grid_half, grid_modulus in *.
  destruct Hc as [->| ->]; rewrite !Z.mod_small by lia; apply Bool.eq_iff_eq_true; rewrite !Z.leb_le; lia.
Qed.

(** Before the round's n-th arrival the generation bit has not changed: a strict prefix of the arrivals (distinct
    blocks below n) leaves bits 0..30 below 2^31, from a counter whose bits 0..30 are 0. Here n < 2^31 is used. *)
Theorem grid_generation_prefix : forall n c arrivals, (0 < n)%nat -> (Z.of_nat n < grid_half)%Z ->
  (c = 0 \/ c = grid_half)%Z -> NoDup arrivals -> (forall b, In b arrivals -> (b < n)%nat) ->
  (length arrivals < n)%nat -> grid_generation (c + grid_arrivals_sum (Z.of_nat n) arrivals) = grid_generation c.
Proof.
  intros n c arrivals Positive Small Hc Distinct Bound Short.
  destruct (in_dec Nat.eq_dec 0%nat arrivals) as [Zero|NoZero].
  - rewrite (grid_arrivals_sum_with_zero _ _ Distinct Zero).
    assert (1 <= length arrivals)%nat by (destruct arrivals; [destruct Zero|cbn; lia]).
    apply grid_generation_shift; [exact Hc|unfold grid_half in *; lia].
  - rewrite (grid_arrivals_sum_without_zero _ _ NoZero).
    apply grid_generation_shift; [exact Hc|unfold grid_half in *; lia].
Qed.

(** At the n-th arrival the generation bit toggles and bits 0..30 are 0 again: the counter is periodic, so no
    bound on the number of rounds is needed. *)
Theorem grid_generation_round : forall n c arrivals, (0 < n)%nat ->
  (c = 0 \/ c = grid_half)%Z -> NoDup arrivals -> (forall b, In b arrivals -> (b < n)%nat) -> length arrivals = n ->
  grid_generation (c + grid_arrivals_sum (Z.of_nat n) arrivals) = negb (grid_generation c) /\
  ((c + grid_arrivals_sum (Z.of_nat n) arrivals) mod grid_modulus = 0 \/
   (c + grid_arrivals_sum (Z.of_nat n) arrivals) mod grid_modulus = grid_half)%Z.
Proof.
  intros n c arrivals Positive Hc Distinct Bound Full.
  rewrite (grid_round_sum n arrivals Distinct Bound Full Positive).
  unfold grid_generation, grid_half, grid_modulus.
  destruct Hc as [->| ->]; (split; [reflexivity|]); [right|left]; reflexivity.
Qed.

(** The waiter's test: [old] carries the round's starting generation, so the waiter leaves its loop exactly
    when the value it loads has the toggled generation, that is after the round's n-th arrival. *)
Theorem grid_waiter_released_spec : forall old v,
  grid_waiter_released old v = true <-> grid_generation v = negb (grid_generation old).
Proof.
  intros old v; unfold grid_waiter_released.
  destruct (grid_generation old), (grid_generation v); cbn; split; intros H; congruence.
Qed.

(** The runtime contract of a cooperative launch (runtime/launch/cooperative.py): a one-dimensional grid of
    1 <= n < 2^31 blocks and a one-dimensional block (dim_y = 1, dim_z = 1), all blocks present (the driver
    launches the whole grid or refuses), and the counter: its own 128-byte-aligned allocation, outside every global
    allocation of the model memory, zeroed before the launch. None of it is a hypothesis of the premise beyond P1's
    own. (Moved here from analyses/grid/GridStructure.v, which re-exports it.) *)
Record grid_runtime_contract (l : grid_launch) (init : byte_memory) : Prop := {
  contract_grid_y : dim_y (launch_grid (settings_shape (grid_launch_settings l))) = 1%Z;
  contract_grid_z : dim_z (launch_grid (settings_shape (grid_launch_settings l))) = 1%Z;
  contract_block_y : dim_y (launch_block (settings_shape (grid_launch_settings l))) = 1%Z;
  contract_block_z : dim_z (launch_block (settings_shape (grid_launch_settings l))) = 1%Z;
  contract_blocks : (1 <= grid_launch_blocks l < 2 ^ 31)%Z;
  contract_full_grid : forall b, (0 <= b < grid_launch_blocks l)%Z ->
    In (Z.to_N b) (map participant_block (grid_launch_participants l));
  contract_counter_zero : grid_counter_at_launch l = 0%Z;
  contract_counter_aligned : (grid_counter_address l mod 128 = 0)%Z;
  contract_counter_separated : grid_counter_separated l init;
}.
