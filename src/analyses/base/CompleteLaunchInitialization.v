(** * Complete-launch initialization by construction.
    The constructor checks the shape and body. Shared proofs supply context
    validity, distinct physical owners, and complete block and grid coverage.
    The explicit-list certificate and execution semantics remain unchanged. *)
From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext CompactParticipants Interleaving Barrier LaunchCoverage.
From Kcert.Analyses Require Import base.LaunchInitialization.
Import ListNotations.
Open Scope Z_scope.

Lemma check_launch_contexts_complete : forall settings contexts,
  Forall (fun context=>check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt) contexts ->
  check_launch_contexts settings contexts=Returned tt.
Proof.
  intros settings contexts H;induction H;[reflexivity|].
  cbn [check_launch_contexts];rewrite H;cbn [bind_execution];exact IHForall.
Qed.

Theorem complete_launch_contexts_checked : forall settings,
  check_launch (settings_limits settings) (settings_shape settings)=Returned tt ->
  check_launch_contexts settings (materialize_participants (settings_shape settings) CompleteLaunchParticipants)=Returned tt.
Proof.
  intros settings Hlaunch;apply check_launch_contexts_complete;apply Forall_forall.
  intros context Hin.
  apply (materialized_complete_participants _ _ _ Hlaunch) in Hin as [Hvalid Hshape].
  destruct Hvalid as [_ [_ [Hblock Hthread]]].
  unfold check_bound_launch_context.
  rewrite (proj2 (launch_shape_eqb_spec _ _) Hshape).
  unfold check_launch_context;rewrite Hshape,Hlaunch;cbn [bind_execution].
  rewrite Hshape in Hblock,Hthread.
  rewrite (proj2 (coordinates_check_spec _ _) Hblock),
    (proj2 (coordinates_check_spec _ _) Hthread);reflexivity.
Qed.

Theorem complete_launch_owners_distinct : forall limits shape,
  check_launch limits shape=Returned tt ->
  NoDup (map physical_access_context (materialize_participants shape CompleteLaunchParticipants)).
Proof.
  intros limits shape Hlaunch.
  destruct (check_launch_sound _ _ Hlaunch) as [_ [Hg [Hb _]]].
  apply nodup_map_on;[apply materialized_participants_unique;assumption|].
  intros first second Hfirst Hsecond Eowner.
  apply (materialized_complete_participants _ _ _ Hlaunch) in Hfirst as [Hvfirst Efirst].
  apply (materialized_complete_participants _ _ _ Hlaunch) in Hsecond as [Hvsecond Esecond].
  destruct (physical_owner_coordinates_unique _ _ _ Hvfirst Hvsecond (eq_trans Efirst (eq_sym Esecond)) Eowner)
    as [Eblock Ethread].
  destruct first,second;cbn in *;subst;reflexivity.
Qed.

Theorem complete_launch_owner_membership : forall limits shape owner,
  check_launch limits shape=Returned tt ->
  (In owner (map physical_access_context (materialize_participants shape CompleteLaunchParticipants)) <->
    Z.of_N (context_block owner)<dimensions_volume (launch_grid shape) /\
    Z.of_N (context_thread owner)<dimensions_volume (launch_block shape)).
Proof.
  intros limits shape owner Hlaunch;split.
  - intros Hin;apply in_map_iff in Hin as [context [<- Hin]].
    apply (materialized_complete_participants _ _ _ Hlaunch) in Hin as [Hv Eshape].
    destruct (physical_owner_bounds _ _ Hv) as [Hb Ht];rewrite Eshape in Hb,Ht;lia.
  - intros [Hb Ht].
    destruct (check_launch_sound _ _ Hlaunch) as [Hl [Hg [Hblock Hrest]]].
    pose (context:={|context_launch:=shape;
      context_block_coordinates:=delinearize_coordinates (Z.of_N (context_block owner)) (launch_grid shape);
      context_thread_coordinates:=delinearize_coordinates (Z.of_N (context_thread owner)) (launch_block shape)|}).
    apply in_map_iff;exists context;split.
    + unfold context,physical_access_context;cbn.
      rewrite !delinearize_coordinates_roundtrip by assumption.
      rewrite !N2Z.id;destruct owner;reflexivity.
    + apply (materialized_complete_participants _ _ _ Hlaunch);split;[|reflexivity].
      unfold launch_context_valid,context;cbn;split;[exact Hl|];split;[exact (conj Hg (conj Hblock Hrest))|].
      split;apply delinearize_coordinates_bounds;try assumption;split;try apply N2Z.is_nonneg;assumption.
Qed.

Lemma local_owners_distinct : forall owners block,
  NoDup owners -> NoDup (local_owners block owners).
Proof.
  intros owners block Howners;unfold local_owners.
  apply nodup_map_on;[apply NoDup_filter;exact Howners|].
  intros first second Hfirst Hsecond Ethread.
  apply filter_In in Hfirst as [_ Hfirst];apply filter_In in Hsecond as [_ Hsecond].
  apply N.eqb_eq in Hfirst,Hsecond.
  destruct first,second;cbn in *;subst;reflexivity.
Qed.

Theorem complete_launch_block_complete : forall limits shape block,
  check_launch limits shape=Returned tt ->
  Z.of_N block<dimensions_volume (launch_grid shape) ->
  block_complete shape block (map physical_access_context (materialize_participants shape CompleteLaunchParticipants)).
Proof.
  intros limits shape block Hlaunch Hb.
  pose (owners:=map physical_access_context (materialize_participants shape CompleteLaunchParticipants)).
  pose (threads:=map N.of_nat (seq 0 (Z.to_nat (dimensions_volume (launch_block shape))))).
  destruct (check_launch_sound _ _ Hlaunch) as [_ [_ [Hpositive _]]].
  pose proof (positive_dimensions_volume _ Hpositive) as Hvolume.
  assert (Hmembers:forall thread,In thread (local_owners block owners) <-> In thread threads).
  { intros thread;unfold local_owners,threads;rewrite !in_map_iff;split.
    - intros [owner [Ethread Hin]];apply filter_In in Hin as [Hin Eblock].
      apply N.eqb_eq in Eblock.
      apply (complete_launch_owner_membership _ _ _ Hlaunch) in Hin as [_ Ht].
      exists (N.to_nat thread);split;[apply N2Nat.id|].
      apply in_seq;cbn;split;[lia|].
      apply Nat2Z.inj_lt;rewrite Z2Nat.id by lia.
      rewrite N_nat_Z,<-Ethread;exact Ht.
    - intros [ordinal [Ethread Hin]];apply in_seq in Hin as [_ Hordinal];cbn in Hordinal.
      exists {|context_block:=block;context_thread:=thread|};split;[reflexivity|].
      apply filter_In;split;[|cbn;apply N.eqb_refl].
      apply (complete_launch_owner_membership _ _ _ Hlaunch);cbn;split;[exact Hb|].
      rewrite <-Ethread,<-N_nat_Z,Nat2N.id.
      apply Nat2Z.inj_lt in Hordinal;rewrite Z2Nat.id in Hordinal by lia;exact Hordinal. }
  assert (Hlocals:NoDup (local_owners block owners)).
  { apply local_owners_distinct;apply (complete_launch_owners_distinct _ _ Hlaunch). }
  assert (Hthreads:NoDup threads).
  { unfold threads;apply nodup_map_on;[apply seq_NoDup|].
    intros x y _ _ E;apply Nat2N.inj;exact E. }
  pose proof (Permutation_length (NoDup_Permutation Hlocals Hthreads Hmembers)) as Hlength.
  unfold block_complete;fold owners;split.
  - rewrite Hlength;unfold threads;rewrite length_map,length_seq,Z2Nat.id by lia;reflexivity.
  - intros local Hlocal;apply (complete_launch_owner_membership _ _ _ Hlaunch);cbn.
    split;[exact Hb|];rewrite <-N_nat_Z,Nat2N.id;exact Hlocal.
Qed.

Theorem complete_launch_full_grid : forall limits shape,
  check_launch limits shape=Returned tt ->
  full_grid shape (map physical_access_context (materialize_participants shape CompleteLaunchParticipants)).
Proof.
  intros limits shape Hlaunch;split.
  - destruct (check_launch_sound _ _ Hlaunch) as [_ [Hg _]].
    apply positive_dimensions_volume;exact Hg.
  - intros block Hb;apply (complete_launch_block_complete _ _ _ Hlaunch).
    rewrite <-N_nat_Z,Nat2N.id;exact Hb.
Qed.

Theorem complete_launch_full_blocks : forall limits shape,
  check_launch limits shape=Returned tt ->
  full_blocksb shape (map physical_access_context (materialize_participants shape CompleteLaunchParticipants))=true.
Proof.
  intros limits shape Hlaunch;unfold full_blocksb;apply forallb_forall.
  intros block Hin;apply nodup_In in Hin;apply in_map_iff in Hin as [owner [<- Hin]].
  apply block_completeb_complete;apply (complete_launch_block_complete _ _ _ Hlaunch).
  apply (complete_launch_owner_membership _ _ _ Hlaunch) in Hin;exact (proj1 Hin).
Qed.

Definition complete_launch_initialization settings capabilities body
  (Hlaunch:check_launch (settings_limits settings) (settings_shape settings)=Returned tt)
  (Hbody:barrier_capabilities_check capabilities && region_barriers_check body && unique_barrier_sitesb body=true)
  : checked_launch_initialization settings capabilities body
      (materialize_participants (settings_shape settings) CompleteLaunchParticipants).
Proof.
  refine {|initialization_shape_checked:=Hlaunch;initialization_body_checked:=Hbody;
    initialization_contexts_checked:=complete_launch_contexts_checked _ Hlaunch;
    initialization_owners_distinct:=_;
    initialization_blocks_checked:=complete_launch_full_blocks _ _ Hlaunch;
    initialization_grid_checked:=_|}.
  - apply owners_distinctb_spec;apply (complete_launch_owners_distinct _ _ Hlaunch).
  - apply full_gridb_spec;apply (complete_launch_full_grid _ _ Hlaunch).
Qed.

Definition check_complete_launch_initialization settings capabilities body
  : option (checked_launch_initialization settings capabilities body
      (materialize_participants (settings_shape settings) CompleteLaunchParticipants)).
Proof.
  destruct (check_launch (settings_limits settings) (settings_shape settings)) as [[]|r| |r|r] eqn:Hlaunch;
    [|exact None|exact None|exact None|exact None].
  destruct (barrier_capabilities_check capabilities && region_barriers_check body && unique_barrier_sitesb body) eqn:Hbody;
    [|exact None].
  exact (Some (complete_launch_initialization _ _ _ Hlaunch Hbody)).
Defined.

Theorem complete_launch_initialization_premises_exact : forall settings capabilities body,
  (check_launch (settings_limits settings) (settings_shape settings)=Returned tt /\
    barrier_capabilities_check capabilities && region_barriers_check body && unique_barrier_sitesb body=true) <->
  inhabited (checked_launch_initialization settings capabilities body
    (materialize_participants (settings_shape settings) CompleteLaunchParticipants)).
Proof.
  intros settings capabilities body;split.
  - intros [Hlaunch Hbody];constructor;exact (complete_launch_initialization _ _ _ Hlaunch Hbody).
  - intros [certificate];split.
    + exact (initialization_shape_checked _ _ _ _ certificate).
    + exact (initialization_body_checked _ _ _ _ certificate).
Qed.
