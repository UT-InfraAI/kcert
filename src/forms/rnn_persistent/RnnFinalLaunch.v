(** * The launch of the persistent LSTM kernel: its condition and its threads (assembly)

    [rnn_ext]: the view extents (exactly M10's layout for the inputs and outputs, the kernel's scratch sizes).
    [rnn_launch_ok]: the condition on a launch that the pass and the runtime establish (M11): a checked 1-D
    launch with [NT] lanes per block and [dirs * (H/U)] blocks, every participant's environment binding exactly
    the eleven views (ids 0-7 global, 120-122 shared) to flat FP32 descriptors [vd blk k] of its block (the
    global ones the same for every block), every view ready in the launch memory at the block's region
    ([dom], [base]: global views in [GlobalDomain], at the same place for every block), the regions pairwise
    disjoint ([Apart] of [RnnFootPairs]).

    [launch_threads]: in every phase launch started from a memory [M] with [rnn_ok G M], every thread of
    [initialize_barriers] is a lane of the kernel ([rnn_thread]), the lanes cover every (block, lane) once,
    and the contexts are checked: the per-thread part of the [Launch] hypothesis of [rnn_plans_ok]. *)

From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits ExecutionOutcome RuntimeTypes RuntimeBinding
  Structured StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier HardwareArithmetic GridBarrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents
  Trace MemoryEquivalence.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan WordMemory WordCells ViewAccess.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases grid.GridCountedLoop grid.GridInit grid.RnnStep.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnRun2 RnnBody RnnIndex RnnEnv RnnSeg1 RnnCheck
  RnnPhaseLayout RnnPhaseThread RnnFootPairs RnnPhasePlan RnnLinkCell RnnValue RnnValueIndex RnnPrologue4 RnnLaunchInit.
From Kcert.Forms.rnn_persistent Require Import RnnSlotAccess.
Import ListNotations.
Open Scope Z_scope.

Definition rnn_ext (dims : rnn_dims) (dirs : nat) (k : nat) : Z :=
  if Nat.eqb k id_whh then z dirs * z (r_gates dims * rd_hidden dims * rd_hidden dims)
  else if Nat.eqb k id_bhh then z dirs * z (r_gates dims * rd_hidden dims)
  else if Nat.eqb k id_gx then z (rd_steps dims) * z (rd_gx_t dims)
  else if Nat.eqb k id_out then z (rd_steps dims) * z (rd_out_t dims)
  else if Nat.eqb k id_hs then z (rd_batch dims) * z (r_slab dims)
  else if Nat.eqb k id_part then z (r_gates dims) * z (rd_units dims) * z (rd_batch dims) * z (rd_slices dims)
  else if Nat.eqb k id_act then z (r_gates dims) * z (rd_units dims) * z (rd_batch dims)
  else z dirs * z (rd_batch dims) * z (rd_hidden dims).

Section Launch.
Variable dims : rnn_dims.
Variable dirs : nat.
Variables (settings : interleaving_settings) (capabilities : barrier_capabilities) (participants : list kernel_participant).
Local Notation limits := (settings_limits settings).
Local Notation cfg := (settings_memory settings).
Local Notation shape := (settings_shape settings).
Local Notation pblk p := (gpu_identity_value (participant_context p) GpuBlockId AxisX).
Local Notation powner p := (execution_access_context (PhysicalContext limits (participant_context p))).
Local Notation D := (z dirs).
Local Notation HU := (z (rd_hidden dims / rd_units dims)).
Local Notation ext := (rnn_ext dims dirs).

Record rnn_launch_ok (M0 : byte_memory) (vd : Z -> nat -> memref_descriptor) (dom : Z -> nat -> memory_domain)
    (base : Z -> nat -> Z) : Prop := {
  lo_ready : launch_ready settings capabilities participants;
  lo_width : launch_index_width limits = Index64;
  lo_block : dim_x (launch_block shape) = z (rd_threads dims) /\ dim_y (launch_block shape) = 1 /\ dim_z (launch_block shape) = 1;
  lo_grid : dim_x (launch_grid shape) = D * HU /\ dim_y (launch_grid shape) = 1 /\ dim_z (launch_grid shape) = 1;
  lo_env : forall p, In p participants -> launch_fresh (participant_environment p) /\
    forall k, In k view_ids -> participant_environment p k = Some (FloatingMemrefBinding Binary32 (vd (pblk p) k));
  lo_global : forall b1 b2 k, In k global_ids -> vd b1 k = vd b2 k;
  lo_placement : forall p, In p participants -> forall k, In k view_ids ->
    rnn_view_placement M0 (vd (pblk p) k) (ext k) (dom (pblk p) k) (base (pblk p) k);
  lo_readyR : forall p, In p participants -> forall k, In k view_ids -> rnn_read_slot (rd_lstm dims) k=true ->
    view_at Index64 cfg (powner p) ReadAccess M0 (vd (pblk p) k) (ext k) (dom (pblk p) k) (base (pblk p) k);
  lo_readyW : forall p, In p participants -> forall k, In k written_ids -> rnn_write_slot (rd_lstm dims) k=true ->
    view_at Index64 cfg (powner p) WriteAccess M0 (vd (pblk p) k) (ext k) (dom (pblk p) k) (base (pblk p) k);
  lo_apart : forall b1 b2 k1 k2 p1 p2, 0 <= b1 < D * HU -> 0 <= b2 < D * HU -> In k1 view_ids -> In k2 view_ids ->
    0 <= p1 < ext k1 -> 0 <= p2 < ext k2 -> (k1 <> k2 \/ (In k1 shared_ids /\ b1 <> b2)) -> dom b1 k1 = dom b2 k2 ->
    base b1 k1 + 4 * p1 + 4 <= base b2 k2 + 4 * p2 \/ base b2 k2 + 4 * p2 + 4 <= base b1 k1 + 4 * p1;
  lo_place : forall b1 b2 k, In k global_ids -> dom b1 k = dom b2 k /\ base b1 k = base b2 k;
  lo_domain : forall b k, In k global_ids -> dom b k = GlobalDomain;
}.
End Launch.

(** ** The threads of a phase launch *)
Section Threads.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_dims_ok dims.
Variable dirs : nat.
Hypothesis Dirs : (dirs <= 2)%nat.
Variables (settings : interleaving_settings) (capabilities : barrier_capabilities) (participants : list kernel_participant).
Local Notation limits := (settings_limits settings).
Local Notation cfg := (settings_memory settings).
Local Notation shape := (settings_shape settings).
Local Notation hw := (config_hardware cfg).
Local Notation D := (z dirs).
Local Notation HU := (z (rd_hidden dims / rd_units dims)).
Local Notation ext := (rnn_ext dims dirs).
Variables (M0 : byte_memory) (vd : Z -> nat -> memref_descriptor) (dom : Z -> nat -> memory_domain) (base : Z -> nat -> Z).
Hypothesis L : rnn_launch_ok dims dirs settings capabilities participants M0 vd dom base.
Variable sd : RnnStep.rnn_dims.
Hypothesis Lay : rnn_layout dims sd.
Hypothesis SdDirs : rn_dirs sd = dirs.
Variable cell : rnn_cell.
Variables w bias gx h0w c0w : nat -> Z.
Definition ga (k : nat) : nat := view_allocation (vd 0 k).
Local Notation Inv := (rnn_ok hw sd cell w bias gx h0w c0w cfg (ga id_whh) (ga id_bhh) (ga id_gx) (ga id_h0) (ga id_c0)
  (ga id_out) (ga id_cn) M0).
Local Notation launch th := (thread_context (collective_thread th)).
Local Notation tid_of th := (gpu_identity_value (launch th) GpuThreadId AxisX).
Local Notation blk_of th := (gpu_identity_value (launch th) GpuBlockId AxisX).

Definition tenv (th : barrier_thread) : runtime_environment :=
  match thread_state (collective_thread th) with ThreadRunning _ _ _ e _ => e | ThreadFinished => fun _ => None end.
Definition tdesc (th : barrier_thread) (k : nat) : memref_descriptor := vd (blk_of th) k.
Definition valloc (b : Z) (k : nat) : nat := view_allocation (vd b k).

Variables (G : nat) (M : byte_memory) (c0 : barrier_state).
Hypothesis HG : (G < rd_steps dims)%nat.
Hypothesis OkM : Inv G M.
Hypothesis Init : initialize_barriers settings capabilities (phase_body (rnn_spec dims) (counted_phase_op Index64) G)
  participants M = Returned c0.
Local Notation threads := (collective_threads c0).

Ltac ids := unfold view_ids, global_ids, shared_ids, written_ids in *; cbn [In] in *; unfold_names; lia.

Lemma thread_part : forall i th, nth_error threads i = Some th -> exists p, nth_error participants i = Some p /\
  launch th = participant_context p /\ tenv th = participant_environment p /\
  thread_state (collective_thread th) = start0 dims G (participant_environment p) /\
  collective_wait th = None /\ collective_generation th = 0%N.
Proof.
  intros i th Found; destruct (init_threads _ _ _ _ _ _ Init i th Found) as [p [Fp [Ec [Es Ew]]]].
  exists p; split; [exact Fp|split; [exact Ec|split; [unfold tenv; rewrite Es; reflexivity|split; [exact Es|exact Ew]]]].
Qed.

Lemma global_desc : forall th k, In k global_ids -> view_allocation (tdesc th k) = ga k.
Proof. intros th k Hk; unfold tdesc, ga; rewrite (lo_global _ _ _ _ _ _ _ _ _ L (blk_of th) 0 k Hk); reflexivity. Qed.

Lemma ok_readable : forall a extent x pos, words_at cfg M a extent x -> 0 <= pos -> (Z.to_nat pos < extent)%nat -> readable M a pos.
Proof.
  intros a extent x pos W P Lt; exists (flat_store_bytes cfg (x (Z.to_nat pos))).
  pose proof (W _ Lt) as Wp; rewrite (Z2Nat.id pos P) in Wp; exact Wp.
Qed.

Lemma first_false : v_first G = false -> (0 < G)%nat.
Proof. intros F; destruct G; [discriminate F|lia]. Qed.

Theorem launch_thread : forall i th, nth_error threads i = Some th ->
  rnn_thread dims dirs G settings M tenv tdesc ext dom base valloc th.
Proof.
  intros i th Found.
  destruct (thread_part i th Found) as [p [Fp [Ec [Ee [Es Ew]]]]].
  pose proof (nth_error_In _ _ Fp) as Pin.
  destruct (lo_block _ _ _ _ _ _ _ _ _ L) as [BX [BY BZ]]; destruct (lo_grid _ _ _ _ _ _ _ _ _ L) as [GX [GY GZ]].
  destruct (participant_context_ok dims settings capabilities participants (lo_ready _ _ _ _ _ _ _ _ _ L)
    (lo_width _ _ _ _ _ _ _ _ _ L) dirs BX GX i p Fp) as [Ck [Tid Blk]].
  rewrite <- Ec in Ck, Tid, Blk.
  destruct (lo_env _ _ _ _ _ _ _ _ _ L p Pin) as [Fresh Env].
  destruct OkM as [Out [Cn [Ww [Wb [Wg [Wh [Wc Hdr]]]]]]].
  pose proof (ly_gates _ _ Lay) as Gt; pose proof (ly_hidden _ _ Lay) as Hh; pose proof (ly_batch _ _ Lay) as Hb.
  pose proof (ly_gx_t _ _ Lay) as Gxt; pose proof (ly_gx_b _ _ Lay) as Gxb; pose proof (ly_steps _ _ Lay) as Hs.
  assert (G4 : r_gates dims = 4%nat) by (unfold r_gates; rewrite (dk_lstm _ Ok); reflexivity).
  split.
  - exact Ck.
  - exact Tid.
  - exact Blk.
  - exact (threads_block settings capabilities participants (lo_ready _ _ _ _ _ _ _ _ _ L) BY BZ GY GZ _ _ c0 Init th
      (nth_error_In _ _ Found)).
  - rewrite Ee; exact Es.
  - rewrite Ee; exact Fresh.
  - intros k Hk; rewrite Ee; unfold tdesc; rewrite Ec; exact (Env k Hk).
  - intros k Hk; reflexivity.
  - intros k Hk; unfold tdesc, ext; rewrite Ec.
    eapply rnn_placement_headers;[eapply lo_placement;eassumption|exact Hdr].
  - intros k Hk Can; unfold tdesc, ext; rewrite Ec.
    exact (view_at_headers _ _ _ _ _ _ _ _ _ _ (lo_readyR _ _ _ _ _ _ _ _ _ L p Pin k Hk ltac:(rewrite (dk_lstm _ Ok);exact Can)) Hdr).
  - intros k Hk Can; unfold tdesc, ext; rewrite Ec.
    exact (view_at_headers _ _ _ _ _ _ _ _ _ _ (lo_readyW _ _ _ _ _ _ _ _ _ L p Pin k Hk ltac:(rewrite (dk_lstm _ Ok);exact Can)) Hdr).
  - intros k pos Hk Pos; rewrite global_desc by (destruct Hk as [<-|[<-|[<-|[<-|[<-|[]]]]]]; ids).
    unfold rn_rows in *; rewrite Gt, Hh, Hb, Hs, SdDirs in *.
    destruct Hk as [<-|[<-|[<-|[<-|[<-|[]]]]]]; unfold ext, rnn_ext in Pos; cbn [Nat.eqb id_whh id_bhh id_gx id_h0 id_c0 id_out id_hs id_part id_act] in Pos;
      [eapply ok_readable; [exact Ww|lia|]|eapply ok_readable; [exact Wb|lia|]|eapply ok_readable; [exact Wg|lia|]
      |eapply ok_readable; [exact Wh|lia|]|eapply ok_readable; [exact Wc|lia|]];
      rewrite ?G4, ?Gxt, ?Gxb in Pos; unfold z in Pos; rewrite ?Nat2Z.inj_mul in Pos; lia.
  - intros Pb First; rewrite global_desc by ids.
    destruct (blk_split dims Ok dirs Dirs _ _ Tid Blk) as [_ [Dd _]].
    destruct (pb_split dims Ok dirs Dirs G HG _ _ Tid Blk Pb) as [_ [Bu Bb]].
    destruct (j0_range dims Ok dirs Dirs _ _ Tid Blk) as [J0 J1].
    rewrite (idx_cn dims sd Lay (tid_of th) (blk_of th) G HG (Z.to_nat (v_d dims (blk_of th))) ltac:(unfold z in *; lia) ltac:(unfold z in *; lia)
      (Z.to_nat (v_bb dims (tid_of th))) (Z.to_nat (v_bj dims (tid_of th) (blk_of th))) ltac:(unfold z in *; lia)
      ltac:(unfold z, v_bj in *; lia)).
    eexists; apply (Cn (first_false First)); rewrite ?SdDirs, ?Hb, ?Hh; unfold v_bj, z in *; lia.
  - intros r l Hr Hl Okr First; rewrite global_desc by ids.
    pose proof (first_false First) as Pos.
    destruct (blk_split dims Ok dirs Dirs _ _ Tid Blk) as [_ [Dd _]].
    destruct (hk_range dims Ok dirs Dirs G HG _ _ Tid Blk r l Okr Hl) as [Hk Hbr].
    destruct (hk_range dims Ok dirs Dirs G HG _ _ Tid Blk r 0 Okr ltac:(lia)) as [Hk0 _].
    rewrite (idx_hout dims sd Lay Ok (tid_of th) (blk_of th) G HG (Z.to_nat (v_d dims (blk_of th))) ltac:(unfold z in *; lia) ltac:(unfold z in *; lia) 0 0 0 r l
      (Z.to_nat (v_hb dims (tid_of th) r)) (Z.to_nat (v_hk dims (tid_of th) r)) Pos ltac:(unfold z in *; lia) ltac:(unfold z in *; lia)).
    eexists; apply (Out (G - 1)%nat); rewrite ?SdDirs, ?Hb, ?Hh; unfold z in *; lia.
  - exact Ew.
Qed.
End Threads.
