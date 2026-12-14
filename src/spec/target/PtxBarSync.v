(** * The warp-granular named-barrier premise of bar.sync (KCert #1649 PR C, P1; APPROVED 2026-12-07)

    The claim. In a one-dimensional thread block, warp [w] is the threads [%tid.x = 32 w .. 32 w + 31]. A named
    barrier [bar.sync id, count] (PTX [barrier.sync.aligned id, count]), [id < 16], [count] a positive multiple of
    32, is used in generations. The premise has three parts, each about generations the device really executed:
    - safety: a released generation had exactly [count] distinct arrived threads, and they are whole warps (all 32
      threads of an arriving warp arrive together); which roles they belong to does not matter;
    - ordering: the release orders every arrived thread's shared-memory accesses before its arrival before every
      arrived thread's shared-memory accesses after the release;
    - progress: when the threads waiting at [id] are exactly [count] distinct threads in whole warps, the
      generation is released.
    It says nothing about a set of threads that never arrived.

    This is what the staged epoch machine's [ActBarSync b ps n] rule models (spec/machine/EpochStep.v): it joins
    the vector clocks of the participant roles only, and it binds the id to one participant set and count
    ([bar_bind] / [bar_ok]), because the device would release the id on ANY [count] arrivals.
    [ptx_bar_sync_step_sound] below shows that rule is sound under the premise: when the machine accepts
    [ActBarSync b ps n] and the threads of the roles [ps] (as the machine lays them out,
    spec/target/PtxRoleLayout.v) are the ones waiting at [b], the device releases that generation, orders every two
    of them, and the id stays bound to that role set and count. That those threads do arrive is a hypothesis of the
    theorem: the machine's action is atomic and has no state in which only some of them have arrived. That the
    machine's role layout is the launch's [%tid.x] layout is [ptx_launch_shape] (spec/target/PtxLaunchShape.v).

    The device observations are parameters of the theorems that use the premise, never axioms.

    Status: APPROVED by the maintainer, 2026-12-07 (#1649). Validated by litmus on A100 and GH200 (ordering, release
    count, and a control that skips a barrier). Record: docs/validation/async_ptx_premises. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Sorting.Permutation Lia.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxRoleLayout.
Import ListNotations.

(** ** Observations of a named barrier *)
(** A generation of a named barrier: its id, its count operand, and the threads ([%tid.x]) that have arrived. *)
Record bar_generation := mk_bar_generation { bg_id : nat; bg_count : nat; bg_arrived : list nat }.
(** [bsd_waiting g]: in some execution, exactly the threads [bg_arrived g] of the block had arrived at [bg_id g] with
    count [bg_count g] since its last release, and no other thread arrives there before they are released.
    [bsd_releases g]: the device released generation [g] with exactly [bg_arrived g] arrived.
    [bsd_ordered g t u]: every shared-memory access thread [t] made before arriving at [g] is ordered before
    (visible to) every shared-memory access thread [u] makes after [g] released. *)
Record bar_sync_device := mk_bar_sync_device {
  bsd_waiting : bar_generation -> Prop;
  bsd_releases : bar_generation -> Prop;
  bsd_ordered : bar_generation -> nat -> nat -> Prop
}.

(** The scope: 16 named barriers per CTA, a count that is a positive multiple of the warp size. *)
Definition bar_generation_admitted (g : bar_generation) : Prop :=
  bg_id g < 16 /\ 0 < bg_count g /\ bg_count g mod 32 = 0.

(** ** The premise *)
Definition bar_arrivals_complete (g : bar_generation) : Prop :=
  NoDup (bg_arrived g) /\ warp_closed (bg_arrived g) /\ length (bg_arrived g) = bg_count g.
Definition ptx_bar_sync_warp_granular (device : bar_sync_device) : Prop :=
  forall g, bar_generation_admitted g ->
    (bsd_releases device g ->
       bar_arrivals_complete g /\
       forall t u, In t (bg_arrived g) -> In u (bg_arrived g) -> bsd_ordered device g t u) /\
    (bsd_waiting device g -> bar_arrivals_complete g -> bsd_releases device g).
(** The h100@v0 instance: APPROVED 2026-12-07 (#1649). *)
Definition h100_ptx_bar_sync_warp_granular (device : bar_sync_device) : Prop := ptx_bar_sync_warp_granular device.
(** The a100@v0 instance: APPROVED 2026-12-07 (#1649). *)
Definition a100_ptx_bar_sync_warp_granular (device : bar_sync_device) : Prop := ptx_bar_sync_warp_granular device.

(** ** Facts of the machine (no premise) *)
(** The threads of an [ActBarSync] participant set, in the machine's layout. *)
Definition bar_thread_ids (st : epoch_state) (ps : list role_id) : list nat :=
  roles_thread_ids (es_role_threads st) ps.

Lemma nodupb_NoDup : forall xs, nodupb xs = true -> NoDup xs.
Proof.
  intros xs; induction xs as [|x rest IH]; intros H; [constructor|].
  cbn [nodupb] in H. apply andb_prop in H as [Hx Hrest]. constructor; [|exact (IH Hrest)].
  intros Hin. apply nat_in_list_true_iff in Hin. rewrite Hin in Hx. discriminate.
Qed.

(** An accepted barrier action names [n] distinct threads of whole warps: the participant roles' threads. *)
Theorem bar_sync_step_threads : forall st b ps n st',
  epoch_step st (ActBarSync b ps n) = Some st' ->
  NoDup (bar_thread_ids st ps) /\ warp_closed (bar_thread_ids st ps) /\
  length (bar_thread_ids st ps) = n /\ 0 < n /\ n mod 32 = 0 /\ b < 16.
Proof.
  intros st b ps n st' Hstep. pose proof (epoch_step_wf _ _ _ Hstep) as Hwf.
  apply act_wf_split in Hwf as [Hl Hs]. cbn [act_shape_ok] in Hs.
  apply andb_prop in Hs as [Hs Hb]. apply Nat.ltb_lt in Hb. apply andb_prop in Hs as [Hs Hsum]. apply andb_prop in Hs as [Hs Hnd].
  apply andb_prop in Hs as [Hne Hok]. apply Nat.eqb_eq in Hsum.
  assert (Hlen : length (bar_thread_ids st ps) = n).
  { unfold bar_thread_ids. rewrite roles_thread_ids_length, <- role_threads_sum_layout. exact Hsum. }
  assert (Hroles : forall r, In r ps -> r < es_n_roles st).
  { intros r Hr. rewrite forallb_forall in Hok. specialize (Hok r Hr). unfold role_ok in Hok.
    apply Nat.ltb_lt. exact Hok. }
  split; [apply roles_thread_ids_nodup, nodupb_NoDup, Hnd|].
  split.
  { apply warp_closed_flat_map. intros r Hr. unfold role_thread_ids. apply seq_warp_closed.
    - rewrite <- role_start_layout. apply role_start_warp_aligned; [exact Hl|]. specialize (Hroles r Hr). lia.
    - exact (proj2 (layout_okb_role _ _ r Hl (Hroles r Hr))). }
  split; [exact Hlen|].
  rewrite <- Hsum. rewrite (role_threads_sum_warp_exact st ps Hl Hok).
  split; [|split; [rewrite Nat.mul_comm; apply Nat.Div0.mod_mul|exact Hb]].
  destruct ps as [|p rest]; [discriminate|].
  destruct (layout_okb_role _ _ p Hl (Hroles p (or_introl eq_refl))) as [Hp Hm].
  unfold role_warps_sum. cbn [fold_right].
  pose proof (Nat.div_mod (es_role_threads st p) 32 ltac:(lia)) as D. rewrite Hm in D. lia.
Qed.

Lemma warp_closed_permutation : forall xs ys, Permutation xs ys -> warp_closed xs -> warp_closed ys.
Proof.
  intros xs ys P H t Ht l Hl. apply (Permutation_in _ P), H; [|exact Hl].
  exact (Permutation_in _ (Permutation_sym P) Ht).
Qed.

(** ** Facts of the model
    Under the premise, the machine's [ActBarSync] rule is sound: if the participant roles' threads are the ones
    waiting in generation [g] of [b], in any order, then [g] is released, it orders shared memory between every two
    of them, and [b] stays bound to the participant set (up to order) and the count. *)
Theorem ptx_bar_sync_step_sound : forall device, ptx_bar_sync_warp_granular device ->
  forall st b ps n st' g,
  epoch_step st (ActBarSync b ps n) = Some st' ->
  bg_id g = b -> bg_count g = n -> Permutation (bar_thread_ids st ps) (bg_arrived g) -> bsd_waiting device g ->
  bsd_releases device g /\
  (forall t u, In t (bar_thread_ids st ps) -> In u (bar_thread_ids st ps) -> bsd_ordered device g t u) /\
  exists ps0, es_bars st' b = Some (ps0, n) /\ role_set_eqb ps0 ps = true.
Proof.
  intros device Premise st b ps n st' g Hstep Hid Hcount Harr Hwait.
  destruct (bar_sync_step_threads _ _ _ _ _ Hstep) as (Hnd & Hwc & Hlen & Hpos & Hmod & Hb).
  destruct (Premise g) as [Safe Progress];
    [unfold bar_generation_admitted; rewrite Hid, Hcount; repeat split; assumption|].
  assert (Hrel : bsd_releases device g).
  { apply Progress; [exact Hwait|]. split; [exact (Permutation_NoDup Harr Hnd)|].
    split; [exact (warp_closed_permutation _ _ Harr Hwc)|].
    rewrite <- (Permutation_length Harr), Hcount. exact Hlen. }
  split; [exact Hrel|]. split.
  { intros t u Ht Hu. apply (proj2 (Safe Hrel)); apply (Permutation_in _ Harr); assumption. }
  destruct (epoch_step_bar_inv _ _ _ _ _ Hstep) as [Hok _].
  rewrite (epoch_step_bars _ _ _ Hstep), bar_bind_bars, Nat.eqb_refl.
  unfold bar_ok in Hok. destruct (es_bars st b) as [[ps0 n0]|].
  - exists ps0. unfold bar_rec_matches in Hok. cbn [fst snd] in Hok.
    apply andb_prop in Hok as [Hset Hn]. apply Nat.eqb_eq in Hn. subst n0. split; [reflexivity|exact Hset].
  - exists ps. split; [reflexivity|apply role_set_eqb_refl].
Qed.
