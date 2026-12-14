(** * Complete launched grids, independent of represented-block coverage *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith NArith.Nnat Bool.Bool Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Interleaving Barrier Trace.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Lemma block_completeb_complete : forall shape block owners,
  block_complete shape block owners -> block_completeb shape block owners=true.
Proof.
  intros shape block owners [Hlength Hcomplete]. unfold block_completeb.
  apply Bool.andb_true_iff. split; [apply Z.eqb_eq;exact Hlength|].
  apply forallb_forall. intros n Hin. apply in_seq in Hin as [_ Hn].
  apply existsb_exists. exists (N.of_nat n). split; [|apply N.eqb_refl].
  unfold local_owners. apply in_map_iff.
  exists {|context_block:=block;context_thread:=N.of_nat n|}. split; [reflexivity|].
  apply filter_In. split; [apply Hcomplete;apply Nat2Z.inj_lt in Hn;lia|cbn;apply N.eqb_refl].
Qed.
Definition full_grid (shape : launch_shape) (owners : list access_context) : Prop :=
  0 < dimensions_volume (launch_grid shape) /\
  forall block, Z.of_nat block < dimensions_volume (launch_grid shape) ->
    block_complete shape (N.of_nat block) owners.
Definition full_gridb (shape : launch_shape) (owners : list access_context) :=
  (0 <? dimensions_volume (launch_grid shape)) &&
  forallb (fun block => block_completeb shape (N.of_nat block) owners)
    (seq 0 (Z.to_nat (dimensions_volume (launch_grid shape)))).
Theorem full_gridb_spec : forall shape owners, full_gridb shape owners=true <-> full_grid shape owners.
Proof.
  intros shape owners. unfold full_gridb,full_grid.
  rewrite Bool.andb_true_iff,Z.ltb_lt,forallb_forall. split.
  - intros [Hpositive Hblocks]. split; [exact Hpositive|]. intros block Hb.
    apply block_completeb_sound. apply Hblocks. apply in_seq. split; [lia|]. cbn.
    apply Nat2Z.inj_lt. rewrite Z2Nat.id by lia. exact Hb.
  - intros [Hpositive Hblocks]. split; [exact Hpositive|]. intros block Hin.
    apply in_seq in Hin as [_ Hblock]. cbn in Hblock. apply block_completeb_complete. apply Hblocks.
    apply Nat2Z.inj_lt in Hblock. rewrite Z2Nat.id in Hblock by lia. exact Hblock.
Qed.
Theorem full_grid_owner_coverage : forall shape owners block thread,
  full_grid shape owners -> Z.of_nat block < dimensions_volume (launch_grid shape) ->
  Z.of_nat thread < dimensions_volume (launch_block shape) ->
  In {|context_block:=N.of_nat block;context_thread:=N.of_nat thread|} owners.
Proof. intros shape owners block thread [_ Hblocks] Hb Ht. destruct (Hblocks block Hb) as [_ Howners]. apply Howners. exact Ht. Qed.
Definition launch_pool_complete (s : barrier_state) : Prop :=
  collective_valid s /\ full_grid (settings_shape (collective_settings s)) (collective_owners (collective_threads s)).
Definition initialize_full_launch settings capabilities body participants memory : execution_outcome barrier_state :=
  bind_execution (initialize_barriers settings capabilities body participants memory) (fun s =>
    if full_gridb (settings_shape (collective_settings s)) (collective_owners (collective_threads s))
    then Returned s else Unsupported "incomplete launched grid").
Theorem initialize_full_launch_sound : forall settings capabilities body participants memory s,
  initialize_full_launch settings capabilities body participants memory=Returned s -> launch_pool_complete s.
Proof.
  intros settings capabilities body participants memory s H. unfold initialize_full_launch in H.
  destruct (initialize_barriers _ _ _ _ _) as [initial|r| |r|r] eqn:E; cbn in H;try discriminate.
  destruct (full_gridb _ _) eqn:Eg; [|discriminate]. inversion H;subst s.
  split; [eapply initialize_barriers_valid;exact E|apply full_gridb_spec;exact Eg].
Qed.
Lemma collective_contexts_preserve_full_grid : forall s next,
  collective_settings next=collective_settings s ->
  map (fun t => thread_context (collective_thread t)) (collective_threads next)=
    map (fun t => thread_context (collective_thread t)) (collective_threads s) ->
  full_grid (settings_shape (collective_settings s)) (collective_owners (collective_threads s)) ->
  full_grid (settings_shape (collective_settings next)) (collective_owners (collective_threads next)).
Proof.
  intros s next Es Ec H. unfold collective_owners,pool_owners in *. rewrite !map_map in *.
  pose proof (f_equal (map physical_access_context) Ec) as Eowners.
  rewrite !map_map in Eowners. rewrite Es,Eowners. exact H.
Qed.
Theorem collective_action_preserves_full_launch : forall action s next,
  launch_pool_complete s -> collective_action action s=Returned next -> launch_pool_complete next.
Proof.
  intros action s next [Hv Hg] H.
  split; [eapply collective_action_valid;eassumption|]. destruct action as [index|index];cbn in H.
  -
    destruct (advance_collective_local _ _ _ H) as [Es [_ [Ec _]]]. eapply collective_contexts_preserve_full_grid;eassumption.
  -
    destruct (release_block_contexts_memory _ _ _ H) as [Es [_ [Ec _]]]. eapply collective_contexts_preserve_full_grid;eassumption.
Qed.
Theorem run_trace_preserves_full_launch : forall schedule s next events,
  launch_pool_complete s -> run_trace schedule s=Returned (next,events) -> launch_pool_complete next.
Proof.
  induction schedule as [|action rest IH];intros s next events Hv H;cbn in H.
  - inversion H;subst;exact Hv.
  - destruct (traced_action _ _) as [[middle first]|r| |r|r] eqn:E;cbn in H;try discriminate.
    destruct (run_trace rest middle) as [[final later]|r| |r|r] eqn:Er;cbn in H;try discriminate.
    inversion H;subst. eapply IH; [|exact Er]. eapply collective_action_preserves_full_launch; [exact Hv|].
    pose proof (traced_action_erasure action s) as Ee. rewrite E in Ee. exact (eq_sym Ee).
Qed.
Theorem physical_owner_bounds : forall limits context,
  launch_context_valid limits context ->
  0 <= Z.of_N (context_block (physical_access_context context)) < dimensions_volume (launch_grid (context_launch context)) /\
  0 <= Z.of_N (context_thread (physical_access_context context)) < dimensions_volume (launch_block (context_launch context)).
Proof.
  intros limits context [_ [[Pg [Pb _]] [Hb Ht]]].
  pose proof (linearize_coordinates_bounds _ _ Pg Hb) as Eb.
  pose proof (linearize_coordinates_bounds _ _ Pb Ht) as Et.
  cbn. rewrite !Z2N.id by lia. auto.
Qed.
Theorem full_grid_covers_context : forall limits shape owners context,
  full_grid shape owners -> launch_context_valid limits context -> context_launch context=shape ->
  In (physical_access_context context) owners.
Proof.
  intros limits shape owners context Hg Hc Es.
  destruct (physical_owner_bounds _ _ Hc) as [Hb Ht]. rewrite Es in Hb,Ht.
  pose proof (full_grid_owner_coverage shape owners
    (N.to_nat (context_block (physical_access_context context)))
    (N.to_nat (context_thread (physical_access_context context))) Hg) as H.
  rewrite !N2Nat.id in H. destruct (physical_access_context context) as [block thread] eqn:E;cbn in *.
  apply H;rewrite N_nat_Z;lia.
Qed.
Lemma initialize_barriers_binding : forall settings capabilities body participants memory s,
  initialize_barriers settings capabilities body participants memory=Returned s ->
  collective_settings s=settings /\ collective_memory s=memory.
Proof.
  intros settings capabilities body participants memory s H. unfold initialize_barriers in H.
  destruct (barrier_capabilities_check _ && region_barriers_check _ && unique_barrier_sitesb _);[|discriminate].
  destruct (initialize_interleaving _ _ _) as [initial|r| |r|r];cbn in H;try discriminate.
  destruct (full_blocksb _ _);[|discriminate]. inversion H;subst. auto.
Qed.
Theorem initialize_full_launch_origin : forall settings capabilities body participants memory s,
  initialize_full_launch settings capabilities body participants memory=Returned s ->
  initialize_barriers settings capabilities body participants memory=Returned s /\
  collective_settings s=settings /\ collective_memory s=memory /\
  region_barriers_check body=true /\ NoDup (region_barrier_sites body).
Proof.
  intros settings capabilities body participants memory s H. unfold initialize_full_launch in H.
  destruct (initialize_barriers _ _ _ _ _) as [initial|r| |r|r] eqn:E;cbn in H;try discriminate.
  destruct (full_gridb _ _);[|discriminate]. inversion H;subst.
  destruct (initialize_barriers_binding _ _ _ _ _ _ E) as [Es Em].
  destruct (initialize_barriers_static _ _ _ _ _ _ E) as [Eb Eu]. auto.
Qed.
