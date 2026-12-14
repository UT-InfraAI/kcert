(** * The launch-shape premise of the staged role layout (KCert #1649 PR C, P5; APPROVED 2026-12-07)

    The claim. The staged machine lays out [n] user roles of [threads r] threads consecutively in role-id order
    (spec/machine/EpochStep.v, [role_start]; spec/target/PtxRoleLayout.v), and the printer's role predicates are
    computed from [%tid.x] against those ranges (analyses/staged/AsyncOpConsistency.v,
    [async_cfg_consistent_role_sound]). The premise states that every launch of such a kernel has a
    one-dimensional block whose [blockDim.x] is the layout total [layout_start threads n], at most 1024 (for
    the wgmma composite 3 x 128 = 384, for the cp.async ring 2 x 64 = 128; analyses/staged/AsyncWgmmaTwoRingBase.v, [wgmma_threads],
    and AsyncCpAsyncRing.v, [cp_async_threads]), [blockDim.y = blockDim.z = 1], and that its threads read the
    distinct [%tid.x] values [0 .. blockDim.x - 1]. Then the role ranges partition the launch's threads exactly as
    the layout says ([ptx_launch_role_partition]): every thread is in exactly one role's range, and every thread of
    every role's range is a thread of the launch.

    It is a premise on the launch (the runtime glue that chooses the block shape) and on [%tid.x] of a
    one-dimensional block. [launch o] is the observation "a launch of the kernel had the block shape and the
    [%tid.x] values of [o]". It is a parameter of the theorems that use the premise, never an axiom.

    Status: APPROVED by the maintainer, 2026-12-07 (#1649). The thread ids are validated by litmus on A100 and GH200
    (blocks of 32 to 1024 threads); the block size of a launch stays an unchecked launch precondition until the
    launch glue exists. Record: docs/validation/async_ptx_premises. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxRoleLayout.
Import ListNotations.

(** The block shape of a launch and the [%tid.x] values of its threads. *)
Record launch_shape_observation := mk_launch_shape_observation {
  lo_block_x : nat; lo_block_y : nat; lo_block_z : nat; lo_tids : list nat
}.

(** ** The premise *)
Definition ptx_launch_shape (n : nat) (threads : role_id -> nat) (launch : launch_shape_observation -> Prop) : Prop :=
  forall o, launch o ->
    lo_block_x o = layout_start threads n /\ lo_block_x o <= 1024 /\ lo_block_y o = 1 /\ lo_block_z o = 1 /\
    NoDup (lo_tids o) /\ (forall t, In t (lo_tids o) <-> t < lo_block_x o).
(** The h100@v0 instance (the wgmma composite): APPROVED 2026-12-07 (#1649). *)
Definition h100_ptx_launch_shape (n : nat) (threads : role_id -> nat) (launch : launch_shape_observation -> Prop)
  : Prop := ptx_launch_shape n threads launch.
(** The a100@v0 instance (the cp.async ring): APPROVED 2026-12-07 (#1649). *)
Definition a100_ptx_launch_shape (n : nat) (threads : role_id -> nat) (launch : launch_shape_observation -> Prop)
  : Prop := ptx_launch_shape n threads launch.

(** ** Facts of the model *)
(** The role ranges partition the launch's threads as the layout says. *)
Theorem ptx_launch_role_partition : forall n threads launch, ptx_launch_shape n threads launch ->
  forall o, launch o ->
  (forall t, In t (lo_tids o) -> exists r, r < n /\ In t (role_thread_ids threads r) /\
     forall r', In t (role_thread_ids threads r') -> r' = r) /\
  (forall r t, r < n -> In t (role_thread_ids threads r) -> In t (lo_tids o)).
Proof.
  intros n threads launch Premise o Ho. destruct (Premise o Ho) as (Hx & _ & _ & _ & _ & Htids).
  split.
  - intros t Ht. apply Htids in Ht. rewrite Hx in Ht. exact (layout_role_of_thread threads n t Ht).
  - intros r t Hr Ht. apply Htids. rewrite Hx. unfold role_thread_ids in Ht. apply in_seq in Ht.
    pose proof (layout_start_after threads r n Hr). lia.
Qed.

(** For a machine state with this layout, [blockDim.x] is the thread count of the full-CTA barrier
    ([gpu.barrier]'s [ActBarSync 0 (seq 0 n) (role_threads_sum st (seq 0 n))]). *)
Theorem ptx_launch_block_threads : forall n threads launch, ptx_launch_shape n threads launch ->
  forall o st, launch o -> es_n_roles st = n -> es_role_threads st = threads ->
  lo_block_x o = role_threads_sum st (seq 0 (es_n_roles st)).
Proof.
  intros n threads launch Premise o st Ho Hn Ht. destruct (Premise o Ho) as (Hx & _).
  rewrite Hx, role_threads_sum_layout, Hn, Ht. reflexivity.
Qed.
