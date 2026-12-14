(** * The gpu.barrier lowering premise (KCert #1649 PR C, P2; APPROVED 2026-12-07)

    The claim. In a one-dimensional thread block of [bdim] threads, [0 < bdim <= 1024], [bdim] a multiple of 32,
    every occurrence of the MLIR [gpu.barrier] executes as a generation of the hardware named barrier 0 whose count
    is the whole block: it is [bar.sync 0] ([barrier.sync.aligned 0] without a count, which counts all threads of
    the CTA), as the pinned MLIR / NVVM / ptxas pipeline lowers it ([gpu.barrier] -> [nvvm.barrier0] ->
    [bar.sync 0]). Its release and ordering are then those of [ptx_bar_sync_warp_granular]
    (spec/target/PtxBarSync.v): the block's [bdim] threads are its only possible arrivals.

    The staged machine's protocol checker (analyses/staged/AsyncProtocolChecker.v, [exec_barrier_opt]) lowers a
    full-CTA [gpu.barrier] to [ActBarSync 0 (seq 0 n_roles) (role_threads_sum st (seq 0 n_roles))], whatever its
    site number. [ptx_gpu_barrier_step_sound] below shows that is sound under P1 and P2: a [gpu.barrier]
    generation of a block whose size is the machine's layout total has id 0 and that count, and once all the
    machine's role threads are waiting in it, it is released and orders shared memory between every two of them.
    That the block size is the layout total is [ptx_launch_shape] (spec/target/PtxLaunchShape.v).

    [lowered bdim g] is the observation "an occurrence of [gpu.barrier] in a block of [bdim] threads executed as the
    barrier generation [g]". It is a parameter of the theorems that use the premise, never an axiom.

    Status: APPROVED by the maintainer, 2026-12-07 (#1649). Validated on A100 and GH200 (bar.sync 0 litmus; PTX and
    SASS lowering checked on four builds). Record: docs/validation/async_ptx_premises. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Sorting.Permutation Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxRoleLayout PtxBarSync.
Import ListNotations.

(** The scope: a one-dimensional block of a positive multiple of 32 threads, at most 1024. *)
Definition gpu_barrier_block_admitted (bdim : nat) : Prop := 0 < bdim /\ bdim <= 1024 /\ bdim mod 32 = 0.

(** ** The premise *)
Definition ptx_gpu_barrier_is_bar0 (lowered : nat -> bar_generation -> Prop) : Prop :=
  forall bdim g, gpu_barrier_block_admitted bdim -> lowered bdim g -> bg_id g = 0 /\ bg_count g = bdim.
(** The h100@v0 instance: APPROVED 2026-12-07 (#1649). *)
Definition h100_ptx_gpu_barrier_is_bar0 (lowered : nat -> bar_generation -> Prop) : Prop :=
  ptx_gpu_barrier_is_bar0 lowered.
(** The a100@v0 instance: APPROVED 2026-12-07 (#1649). *)
Definition a100_ptx_gpu_barrier_is_bar0 (lowered : nat -> bar_generation -> Prop) : Prop :=
  ptx_gpu_barrier_is_bar0 lowered.

(** ** Facts of the model
    The machine's full-CTA barrier-0 step is sound for a [gpu.barrier] generation of a block whose size is the
    layout total. *)
Theorem ptx_gpu_barrier_step_sound : forall device lowered,
  ptx_bar_sync_warp_granular device -> ptx_gpu_barrier_is_bar0 lowered ->
  forall st st' g,
  epoch_step st (ActBarSync 0 (seq 0 (es_n_roles st)) (role_threads_sum st (seq 0 (es_n_roles st)))) = Some st' ->
  role_threads_sum st (seq 0 (es_n_roles st)) <= 1024 ->
  lowered (role_threads_sum st (seq 0 (es_n_roles st))) g ->
  Permutation (bar_thread_ids st (seq 0 (es_n_roles st))) (bg_arrived g) -> bsd_waiting device g ->
  bg_id g = 0 /\ bg_count g = role_threads_sum st (seq 0 (es_n_roles st)) /\
  bsd_releases device g /\
  (forall t u, In t (bar_thread_ids st (seq 0 (es_n_roles st))) -> In u (bar_thread_ids st (seq 0 (es_n_roles st))) ->
     bsd_ordered device g t u).
Proof.
  intros device lowered P1 P2 st st' g Hstep Hle Hg Harr Hwait.
  destruct (bar_sync_step_threads _ _ _ _ _ Hstep) as (_ & _ & _ & Hpos & Hmod & _).
  destruct (P2 _ g (conj Hpos (conj Hle Hmod)) Hg) as [Hid Hcount].
  destruct (ptx_bar_sync_step_sound device P1 st 0 _ _ st' g Hstep Hid Hcount Harr Hwait) as (Hrel & Hord & _).
  split; [exact Hid|]. split; [exact Hcount|]. split; [exact Hrel|exact Hord].
Qed.
