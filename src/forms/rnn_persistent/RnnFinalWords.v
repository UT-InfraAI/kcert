(** * The words of one phase launch, in M10's coordinates (assembly, LSTM)

    For the phase launch [G] started from a memory [M] with [rnn_ok G M] (M9), the words each block phase
    reads from its block's frozen memory ([tf p b] of [RnnPhasePlan]) are M10's words of step [G]:
    - the [hs] words a dot lane reads in block phase 1 are [h = fst (rn_run G)] (stored in block phase 0 by
      the unique transfer lane, [writer0] / [hsi_owner], from the [h0] / previous [out] words of [M]);
    - the [part] words a gate lane reads in block phase 2 are [part_f] (the split-K chains over [h]);
    - the [act] words a cell lane reads in block phase 3 are [act_f];
    and so the out / cn words the cell lanes write in block phase 3 are [hout_f] / [cout_f] ([phase3_writes],
    [phase3_writers]), which [phase_chain] identifies with [rn_run (S G)]. *)

From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingCompute FloatingOps ExecutionOutcome RuntimeTypes
  RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier HardwareArithmetic.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents
  Trace OrderedTileGemm.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan WordMemory WordCells ViewAccess.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases grid.GridCountedLoop grid.RnnStep.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnRun1 RnnRun2 RnnBody RnnIndex RnnEnv RnnSeg1 RnnSeg2
  RnnSeg3 RnnSeg4 RnnCheck RnnPhaseLayout RnnPhaseThread RnnPhaseCells RnnFootSlots RnnFootPairs RnnPhasePlan
  RnnLinkBody RnnLinkCell RnnValue RnnValueIndex RnnFinalCells RnnFinalWords1 RnnFinalWords2.
Import ListNotations.
Open Scope Z_scope.

(** ** M10's words of step [G] *)
Section Formulas.
Variable hw : fp32_hardware_functions.
Variable kd : RnnKernel.rnn_dims.
Variable sd : RnnStep.rnn_dims.
Variable cell : rnn_cell.
Variables w bias gx h0w c0w : nat -> Z.
Variable G : nat.
Local Notation NH := (rn_hidden sd).
Local Notation NS := (rn_slices sd).
Local Notation KS := (rn_ks sd).
Definition h_f : rn_state := fst (rn_run hw sd cell w bias gx G (rn_initial sd h0w) (rn_initial sd c0w)).
Definition c_f : rn_state := snd (rn_run hw sd cell w bias gx G (rn_initial sd h0w) (rn_initial sd c0w)).
Definition part_f (d n b q : nat) : Z :=
  fold_left (fun acc k => gt_fma_word (w (rn_w_index sd d n (q*KS+k)%nat)) (h_f d b (q*KS+k)%nat) acc) (seq 0 KS) 0%Z.
Definition act_f (d gate b j : nat) : Z :=
  bd_body_word hw (rd_act kd (Nat.eqb gate 2))
    (combine [id_gh; id_agx]
      [gt_binary_word ComputeAdd (fold_left (fun acc q => gt_binary_word ComputeAdd acc (part_f d (gate*NH+j)%nat b q)) (seq 0 NS) 0%Z)
         (bias (rn_bias_index sd d (gate*NH+j)%nat));
       gx (rn_gx_index sd (rn_time sd d G) b d (gate*NH+j)%nat)])
    (rd_act_out kd (Nat.eqb gate 2)).
Definition hout_f (d b j : nat) : Z :=
  bd_body_word hw (rd_cell kd) (combine cell_inputs (map (fun gate => act_f d gate b j) (seq 0 4) ++ [c_f d b j])) (rd_cell_h kd).
Definition cout_f (d b j : nat) : Z :=
  bd_body_word hw (rd_cell kd) (combine cell_inputs (map (fun gate => act_f d gate b j) (seq 0 4) ++ [c_f d b j])) (rd_cell_c kd).
End Formulas.

(** ** The launch *)
Section Words.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_dims_ok dims.
Hypothesis Bodies : rnn_bodies_ok dims = true.
Variable dirs : nat.
Hypothesis Dirs : (dirs <= 2)%nat.
Local Notation H := (z (rd_hidden dims)).
Local Notation B := (z (rd_batch dims)).
Local Notation U := (z (rd_units dims)).
Local Notation SL := (z (rd_slices dims)).
Local Notation NT := (z (rd_threads dims)).
Local Notation T := (z (rd_steps dims)).
Local Notation HU := (z (rd_hidden dims / rd_units dims)).
Local Notation D := (z dirs).
Hypothesis GXB : z (rd_gx_b dims) = D * (4 * H).
Hypothesis GXT : z (rd_gx_t dims) = B * z (rd_gx_b dims).
Hypothesis OUTB : z (rd_out_b dims) = D * H.
Hypothesis OUTT : z (rd_out_t dims) = B * z (rd_out_b dims).
Variable G : nat.
Hypothesis HG : (G < rd_steps dims)%nat.
Variable settings : interleaving_settings.
Local Notation limits := (settings_limits settings).
Local Notation cfg := (settings_memory settings).
Hypothesis width : launch_index_width limits = Index64.
Variable threads : list barrier_thread.
Variable M : byte_memory.
Local Notation launch th := (thread_context (collective_thread th)).
Local Notation tid_of th := (gpu_identity_value (launch th) GpuThreadId AxisX).
Local Notation blk_of th := (gpu_identity_value (launch th) GpuBlockId AxisX).
Local Notation owner th := (execution_access_context (PhysicalContext limits (launch th))).
Local Notation bN th := (block_of_thread th).
Variables (env : barrier_thread -> runtime_environment) (desc : barrier_thread -> nat -> memref_descriptor).
Variables (ext : nat -> Z) (dom : Z -> nat -> memory_domain) (base : Z -> nat -> Z) (valloc : Z -> nat -> nat).
Hypothesis ExtW : D * z (r_gates dims * rd_hidden dims * rd_hidden dims) <= ext id_whh.
Hypothesis ExtB : D * z (r_gates dims * rd_hidden dims) <= ext id_bhh.
Hypothesis ExtGX : T * z (rd_gx_t dims) <= ext id_gx.
Hypothesis ExtH0 : D * B * H <= ext id_h0.
Hypothesis ExtC0 : D * B * H <= ext id_c0.
Hypothesis ExtOUT : T * z (rd_out_t dims) <= ext id_out.
Hypothesis ExtCN : D * B * H <= ext id_cn.
Hypothesis ExtHN : D * B * H <= ext id_hn.
Hypothesis ExtHS : B * z (r_slab dims) <= ext id_hs.
Hypothesis ExtPART : ext id_part = 4 * U * B * SL.
Hypothesis ExtACT : ext id_act = 4 * U * B.
Local Notation hw := (config_hardware cfg).
Hypothesis BodyT : body_ok hw (rd_act dims true) [id_gh; id_agx] [rd_act_out dims true].
Hypothesis BodyF : body_ok hw (rd_act dims false) [id_gh; id_agx] [rd_act_out dims false].
Hypothesis BodyC : body_ok hw (rd_cell dims) cell_ins [rd_cell_h dims; rd_cell_c dims].
Local Notation thr := (rnn_thread dims dirs G settings M env desc ext dom base valloc).
Hypothesis Pool : forall i th, nth_error threads i = Some th -> thr th.
Hypothesis Cover : forall b t, 0 <= b < D * HU -> 0 <= t < NT ->
  exists i th, nth_error threads i = Some th /\ blk_of th = b /\ tid_of th = t.
Hypothesis Unique : forall i j th th', nth_error threads i = Some th -> nth_error threads j = Some th' ->
  blk_of th = blk_of th' -> tid_of th = tid_of th' -> i = j.
Hypothesis ExtPos : forall k, In k view_ids -> 0 < ext k.
Hypothesis Apart : forall b1 b2 k1 k2 p1 p2, 0 <= b1 < D * HU -> 0 <= b2 < D * HU -> In k1 view_ids -> In k2 view_ids ->
  0 <= p1 < ext k1 -> 0 <= p2 < ext k2 -> (k1 <> k2 \/ (In k1 shared_ids /\ b1 <> b2)) -> dom b1 k1 = dom b2 k2 ->
  base b1 k1 + 4 * p1 + 4 <= base b2 k2 + 4 * p2 \/ base b2 k2 + 4 * p2 + 4 <= base b1 k1 + 4 * p1.

(** M10's side: the layout, the cell record, the caller words, and the invariant at [M]. *)
Variable sd : RnnStep.rnn_dims.
Hypothesis Lay : rnn_layout dims sd.
Hypothesis SdDirs : rn_dirs sd = dirs.
Variable cell : rnn_cell.
Hypothesis Link : rnn_link dims cell.
Hypothesis Checks : rnn_body_checks dims = true.
Variables w bias gx h0w c0w : nat -> Z.
Hypothesis Valid : forall i, word_valid (w i) /\ word_valid (bias i) /\ word_valid (gx i) /\ word_valid (h0w i) /\ word_valid (c0w i).
Variable ga : nat -> nat.
Hypothesis GA : forall i th k, nth_error threads i = Some th -> In k global_ids -> view_allocation (desc th k) = ga k.
Variable M0 : byte_memory.
Hypothesis OkM : rnn_ok hw sd cell w bias gx h0w c0w cfg (ga id_whh) (ga id_bhh) (ga id_gx) (ga id_h0) (ga id_c0) (ga id_out)
  (ga id_cn) M0 G M.

Local Notation tf p b := (tf dims G settings threads M desc dom base p b).
Local Notation tev th p := (thread_events dims G settings threads M desc dom base th p (tf p (bN th))).
Local Notation houtF := (hout_f hw dims sd cell w bias gx h0w c0w G).
Local Notation coutF := (cout_f hw dims sd cell w bias gx h0w c0w G).

(** The writes of a cell lane in block phase 3, with their words. *)
Theorem phase3_writes : forall i th e, nth_error threads i = Some th -> In e (tev th 3) -> event_mode e = WriteAccess ->
  v_pb dims (tid_of th) = true /\ exists k pos raw,
    e = word_event (owner th) WriteAccess (view_allocation (desc th k)) (dom (blk_of th) k) (base (blk_of th) k) pos
      (Bits (Integer W32) raw) (flat_store_bytes cfg raw) /\
    ((k = id_out /\ pos = v_trow dims (blk_of th) G + v_ocol dims (tid_of th) (blk_of th) /\
        raw = houtF (Z.to_nat (v_d dims (blk_of th))) (Z.to_nat (v_bb dims (tid_of th))) (Z.to_nat (v_bj dims (tid_of th) (blk_of th)))) \/
     (k = id_cn /\ pos = v_cidx dims (tid_of th) (blk_of th) /\
        raw = coutF (Z.to_nat (v_d dims (blk_of th))) (Z.to_nat (v_bb dims (tid_of th))) (Z.to_nat (v_bj dims (tid_of th) (blk_of th)))) \/
     (k = id_hn /\ pos = v_cidx dims (tid_of th) (blk_of th) /\
        raw = houtF (Z.to_nat (v_d dims (blk_of th))) (Z.to_nat (v_bb dims (tid_of th))) (Z.to_nat (v_bj dims (tid_of th) (blk_of th))))).
Proof.
  intros i th e Found In_e Mode.
  exact (phase3_writes_w dims Ok dirs Dirs GXB GXT G HG settings threads M env desc ext dom base valloc ExtB ExtW ExtGX ExtH0 ExtC0
    Pool Cover sd Lay SdDirs cell Link Checks w bias gx h0w c0w Valid ga GA M0 OkM i th e Found In_e Mode).
Qed.

Theorem phase3_writers : forall i th, nth_error threads i = Some th -> v_pb dims (tid_of th) = true ->
  let d := Z.to_nat (v_d dims (blk_of th)) in let b := Z.to_nat (v_bb dims (tid_of th)) in
  let j := Z.to_nat (v_bj dims (tid_of th) (blk_of th)) in
  In (word_event (owner th) WriteAccess (view_allocation (desc th id_out)) (dom (blk_of th) id_out) (base (blk_of th) id_out)
      (v_trow dims (blk_of th) G + v_ocol dims (tid_of th) (blk_of th)) (Bits (Integer W32) (houtF d b j))
      (flat_store_bytes cfg (houtF d b j))) (tev th 3) /\
  In (word_event (owner th) WriteAccess (view_allocation (desc th id_cn)) (dom (blk_of th) id_cn) (base (blk_of th) id_cn)
      (v_cidx dims (tid_of th) (blk_of th)) (Bits (Integer W32) (coutF d b j))
      (flat_store_bytes cfg (coutF d b j))) (tev th 3).
Proof.
  intros i th Found Pb; cbv zeta.
  exact (phase3_writers_w dims Ok dirs Dirs GXB GXT G HG settings threads M env desc ext dom base valloc ExtB ExtW ExtGX ExtH0 ExtC0
    Pool Cover sd Lay SdDirs cell Link Checks w bias gx h0w c0w Valid ga GA M0 OkM i th Found Pb).
Qed.

(** At the last step the cell lane writes [houtF] into hn (M11, B3). *)
Theorem phase3_writer_hn : forall i th, nth_error threads i = Some th -> v_pb dims (tid_of th) = true -> v_last dims G = true ->
  let d := Z.to_nat (v_d dims (blk_of th)) in let b := Z.to_nat (v_bb dims (tid_of th)) in
  let j := Z.to_nat (v_bj dims (tid_of th) (blk_of th)) in
  In (word_event (owner th) WriteAccess (view_allocation (desc th id_hn)) (dom (blk_of th) id_hn) (base (blk_of th) id_hn)
      (v_cidx dims (tid_of th) (blk_of th)) (Bits (Integer W32) (houtF d b j))
      (flat_store_bytes cfg (houtF d b j))) (tev th 3).
Proof.
  intros i th Found Pb Last; cbv zeta.
  exact (phase3_writer_hn_w dims Ok dirs Dirs GXB GXT G HG settings threads M env desc ext dom base valloc ExtB ExtW ExtGX ExtH0 ExtC0
    Pool Cover sd Lay SdDirs cell Link Checks w bias gx h0w c0w Valid ga GA M0 OkM i th Found Pb Last).
Qed.
End Words.
