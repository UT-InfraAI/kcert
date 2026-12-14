(** * Warps of a complete launch with blocks of [size] threads, a multiple of 32 (generalises SubgroupGeometry.v)
    The order of the launch pool is arbitrary. Every thread has one block
    index and one x index, and every pair of indices occurs once. *)
From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Sorting.Permutation Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Interleaving Barrier LaunchCoverage WarpExchange.
Import ListNotations.
Open Scope Z_scope.

Definition sgm_block (thread:barrier_thread) := dim_x (context_block_coordinates (thread_context (collective_thread thread))).
Local Notation owner thread:=(physical_access_context (thread_context (collective_thread thread))).

Section Geometry.
Variable initial:barrier_state.
Local Notation threads:=(collective_threads initial).
Local Notation settings:=(collective_settings initial).
Hypothesis complete:launch_pool_complete initial.
Variable grid:Z.
Variable size:Z.
Hypothesis size_range:0<size.
Hypothesis size_warps:size mod 32=0.
Hypothesis shape:settings_shape settings={|launch_grid:={|dim_x:=grid;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=size;dim_y:=1;dim_z:=1|}|}.

Record sgm_placed thread : Prop := {
  placed_context:launch_context_valid (settings_limits settings) (thread_context (collective_thread thread));
  placed_launch:context_launch (thread_context (collective_thread thread))=settings_shape settings;
  placed_x:0<=wx_thread_x thread<size;
  placed_block:0<=sgm_block thread<grid;
  placed_linear:wx_linearb thread=true;
  placed_owner:owner thread={|context_block:=Z.to_N (sgm_block thread);context_thread:=Z.to_N (wx_thread_x thread)|};
}.
Lemma sgm_thread : forall thread,In thread threads -> sgm_placed thread.
Proof.
  intros thread Member;destruct complete as [[[_ [_ [Bound _]]] _] _];unfold pool_bound in Bound;rewrite Forall_forall in Bound.
  destruct (Bound (collective_thread thread) (in_map collective_thread _ _ Member)) as [Launch Valid];cbn in Launch,Valid.
  pose proof Valid as Whole;destruct Valid as [_ [_ [Block Thread]]];rewrite Launch,shape in Block,Thread;cbn in Block,Thread.
  unfold coordinates_in_bounds in Block,Thread;cbn in Block,Thread.
  constructor;[exact Whole|exact Launch|unfold wx_thread_x;lia|unfold sgm_block;lia| |].
  - unfold wx_linearb;apply Bool.andb_true_iff;split;apply Z.eqb_eq;lia.
  - unfold physical_access_context,linearize_coordinates,sgm_block,wx_thread_x;rewrite Launch,shape;cbn [launch_grid launch_block dim_x dim_y dim_z];f_equal;f_equal;nia.
Qed.
Lemma sgm_block_of : forall thread,In thread threads -> block_of_thread thread=Z.to_N (sgm_block thread).
Proof. intros thread Member;unfold block_of_thread;rewrite (placed_owner _ (sgm_thread _ Member));reflexivity. Qed.
Lemma sgm_owners : NoDup (map (fun thread=>owner thread) threads).
Proof.
  destruct complete as [[[_ [_ [_ Owners]]] _] _];unfold project_collective,pool_owners in Owners;cbn in Owners;rewrite map_map in Owners;exact Owners.
Qed.
Lemma sgm_unique : forall first second left right,nth_error threads first=Some left -> nth_error threads second=Some right ->
  sgm_block left=sgm_block right -> wx_thread_x left=wx_thread_x right -> first=second.
Proof.
  intros first second left right Left Right Block Thread;apply (proj1 (NoDup_nth_error _) sgm_owners).
  - rewrite length_map;apply nth_error_Some;congruence.
  - rewrite !nth_error_map,Left,Right;cbn [option_map].
    rewrite (placed_owner _ (sgm_thread _ (nth_error_In _ _ Left))),(placed_owner _ (sgm_thread _ (nth_error_In _ _ Right))),Block,Thread;reflexivity.
Qed.
Lemma sgm_cover : forall block x,0<=block<grid -> 0<=x<size -> exists thread,In thread threads /\ sgm_block thread=block /\ wx_thread_x thread=x.
Proof.
  intros block x Block X;destruct complete as [_ Full].
  pose proof (full_grid_owner_coverage _ _ (Z.to_nat block) (Z.to_nat x) Full) as Covered;rewrite shape in Covered.
  unfold dimensions_volume in Covered;cbn [launch_grid launch_block dim_x dim_y dim_z] in Covered;rewrite !Z2Nat.id in Covered by lia.
  specialize (Covered ltac:(lia) ltac:(lia));unfold collective_owners,pool_owners in Covered;rewrite map_map in Covered.
  apply in_map_iff in Covered as [thread [Same Member]];exists thread;split;[exact Member|].
  pose proof (sgm_thread _ Member) as Placed;rewrite (placed_owner _ Placed) in Same;injection Same as B T.
  pose proof (placed_x _ Placed);pose proof (placed_block _ Placed);lia.
Qed.
Lemma sgm_same_warp : forall first second,In first threads -> In second threads ->
  (wx_same_warpb first second=true <-> sgm_block first=sgm_block second /\ wx_thread_x first/32=wx_thread_x second/32).
Proof.
  intros first second First Second;unfold wx_same_warpb;rewrite Bool.andb_true_iff,N.eqb_eq,Z.eqb_eq,(sgm_block_of _ First),(sgm_block_of _ Second).
  pose proof (placed_block _ (sgm_thread _ First));pose proof (placed_block _ (sgm_thread _ Second));split;intros [Block Warp];(split;[|exact Warp]);[lia|congruence].
Qed.

Theorem sgm_warps : forall leader,In leader threads -> let members:=filter (wx_same_warpb leader) threads in
  forallb wx_linearb members=true /\ List.length members=32%nat /\
  forall lane,(lane<32)%nat -> exists thread,In thread members /\ wx_lane thread=lane.
Proof.
  intros leader Leader members;pose proof (sgm_thread _ Leader) as Placed;pose proof (placed_x _ Placed) as X.
  assert (Cover:forall lane,(lane<32)%nat -> exists thread,In thread members /\ wx_lane thread=lane).
  { intros lane Lane;pose proof (Z.div_mod size 32 ltac:(lia)) as SizeSplit;pose proof (Z.div_mod (wx_thread_x leader) 32 ltac:(lia)) as XSplit;
    pose proof (Z.mod_pos_bound (wx_thread_x leader) 32 ltac:(lia)) as XLow;assert (Warp:0<=wx_thread_x leader/32<size/32) by (split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
    destruct (sgm_cover (sgm_block leader) (wx_thread_x leader/32*32+Z.of_nat lane) (placed_block _ Placed) ltac:(lia)) as [thread [Member [Block Place]]].
    exists thread;split.
    - apply filter_In;split;[exact Member|apply sgm_same_warp;[exact Leader|exact Member|split;[symmetry;exact Block|rewrite Place]]].
      apply Z.div_unique with (Z.of_nat lane);lia.
    - unfold wx_lane;rewrite Place,Z.add_comm,Z.mod_add,Z.mod_small by lia;apply Nat2Z.id. }
  split;[|split;[|exact Cover]].
  - apply forallb_forall;intros thread Member;apply filter_In in Member as [Member _];exact (placed_linear _ (sgm_thread _ Member)).
  - assert (Lanes:NoDup (map wx_lane members)).
    { apply (NoDup_map_inv (fun lane=>{|context_block:=Z.to_N (sgm_block leader);context_thread:=Z.to_N (wx_thread_x leader/32*32+Z.of_nat lane)|})).
      rewrite map_map;rewrite (map_ext_in _ (fun thread=>owner thread)).
      - clear Cover;unfold members;pose proof sgm_owners as Owners;revert Owners;clear;induction threads as [|thread pool IH];intros Owners;[constructor|].
        cbn [map] in Owners;apply NoDup_cons_iff in Owners as [New Owners];cbn [filter];destruct (wx_same_warpb leader thread);[|exact (IH Owners)].
        cbn [map];constructor;[|exact (IH Owners)].
        intros Bad;apply New;apply in_map_iff in Bad as [other [Same Member]];apply filter_In in Member as [Member _].
        apply in_map_iff;exists other;auto.
      - intros thread Member;apply filter_In in Member as [Member Same];apply sgm_same_warp in Same as [Block Warp];[|exact Leader|exact Member].
        rewrite (placed_owner _ (sgm_thread _ Member)),Block,Warp;unfold wx_lane.
        rewrite Z2Nat.id by (apply Z.mod_pos_bound;lia);rewrite (Z.mul_comm (wx_thread_x thread/32)),<-Z.div_mod by lia;reflexivity. }
    rewrite <-(length_map wx_lane),<-(length_seq 32 0);apply Permutation_length,NoDup_Permutation;[exact Lanes|apply seq_NoDup|].
    intros lane;rewrite in_seq;split.
    + intros Member;apply in_map_iff in Member as [thread [<- _]];unfold wx_lane;pose proof (Z.mod_pos_bound (wx_thread_x thread) 32 ltac:(lia));lia.
    + intros Range;destruct (Cover lane ltac:(lia)) as [thread [Member <-]];apply in_map;exact Member.
Qed.
End Geometry.
