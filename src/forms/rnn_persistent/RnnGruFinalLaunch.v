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
From Kcert.Forms.rnn_persistent Require Import RnnFinalLaunch RnnGruPhaseThread RnnGruPhasePlan RnnGruFinalWords.
From Kcert.Forms.rnn_persistent Require Import RnnSlotAccess.
Import ListNotations.
Open Scope Z_scope.

Section Threads.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_geometry_ok dims.
Hypothesis Gru:rd_lstm dims=false.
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
Hypothesis Lay : rnn_layout_for 3 dims sd.
Hypothesis SdDirs : rn_dirs sd = dirs.
Variable cell : rnn_cell.
Variables w bias gx h0w c0w : nat -> Z.
Local Notation ga := (RnnFinalLaunch.ga vd).
Local Notation Inv := (gru_memory_ok hw sd cell w bias gx h0w c0w cfg (ga id_whh) (ga id_bhh) (ga id_gx) (ga id_h0) (ga id_out) M0).
Local Notation launch th := (thread_context (collective_thread th)).
Local Notation tid_of th := (gpu_identity_value (launch th) GpuThreadId AxisX).
Local Notation blk_of th := (gpu_identity_value (launch th) GpuBlockId AxisX).

Local Notation tdesc := (RnnFinalLaunch.tdesc vd).
Local Notation valloc := (RnnFinalLaunch.valloc vd).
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
  destruct OkM as [Out [Ww [Wb [Wg [Wh Hdr]]]]].
  pose proof (ly_gates _ _ Lay) as Gt; pose proof (ly_hidden _ _ Lay) as Hh; pose proof (ly_batch _ _ Lay) as Hb.
  pose proof (ly_gx_t _ _ Lay) as Gxt; pose proof (ly_gx_b _ _ Lay) as Gxb; pose proof (ly_steps _ _ Lay) as Hs.
  assert (G4 : r_gates dims = 3%nat) by (unfold r_gates; rewrite Gru; reflexivity).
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
    exact (view_at_headers _ _ _ _ _ _ _ _ _ _ (lo_readyR _ _ _ _ _ _ _ _ _ L p Pin k Hk ltac:(rewrite Gru;exact Can)) Hdr).
  - intros k Hk Can; unfold tdesc, ext; rewrite Ec.
    exact (view_at_headers _ _ _ _ _ _ _ _ _ _ (lo_readyW _ _ _ _ _ _ _ _ _ L p Pin k Hk ltac:(rewrite Gru;exact Can)) Hdr).
  - intros k pos Hk Pos; rewrite global_desc by (destruct Hk as [<-|[<-|[<-|[<-|[]]]]]; ids).
    unfold rn_rows in *; rewrite Gt, Hh, Hb, Hs, SdDirs in *.
    destruct Hk as [<-|[<-|[<-|[<-|[]]]]]; unfold ext, rnn_ext in Pos; cbn [Nat.eqb id_whh id_bhh id_gx id_h0 id_c0 id_out id_hs id_part id_act] in Pos;
      [eapply ok_readable; [exact Ww|lia|]|eapply ok_readable; [exact Wb|lia|]|eapply ok_readable; [exact Wg|lia|]
      |eapply ok_readable; [exact Wh|lia|]];
      rewrite ?G4, ?Gxt, ?Gxb in Pos; unfold z in Pos; rewrite ?Nat2Z.inj_mul in Pos; lia.
  - intros r l Hr Hl Okr First; rewrite global_desc by ids.
    pose proof (first_false First) as Pos.
    destruct (blk_split dims Ok dirs Dirs _ _ Tid Blk) as [_ [Dd _]].
    destruct (hk_range dims Ok dirs Dirs G HG _ _ Tid Blk r l Okr Hl) as [Hk Hbr].
    destruct (hk_range dims Ok dirs Dirs G HG _ _ Tid Blk r 0 Okr ltac:(lia)) as [Hk0 _].
    rewrite (idx_hout_general 3 dims sd Lay Ok (tid_of th) (blk_of th) G HG (Z.to_nat (v_d dims (blk_of th))) ltac:(unfold z in *; lia) ltac:(unfold z in *; lia) G4 0 0 0 r l
      (Z.to_nat (v_hb dims (tid_of th) r)) (Z.to_nat (v_hk dims (tid_of th) r)) Pos ltac:(unfold z in *; lia) ltac:(unfold z in *; lia)).
    eexists; apply (Out (G - 1)%nat); rewrite ?SdDirs, ?Hb, ?Hh; unfold z in *; lia.
  - exact Ew.
Qed.
End Threads.
