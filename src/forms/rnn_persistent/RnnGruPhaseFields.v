From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ExecutionOutcome StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence LaunchContext ThreadStep Interleaving Barrier AccessEvents Progress OperationalFork.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PhaseCertificate.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases grid.GridPhasePlan grid.GridCountedLoop.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnBody RnnEnv RnnCheck RnnSeg4 RnnPhaseThread RnnFootPairs
  RnnPhasePlan.
From Kcert.Forms.rnn_persistent Require Import RnnPhaseFields RnnGruPhaseThread RnnGruPhasePlan RnnGruFinalStep.
Import ListNotations.
Open Scope Z_scope.
Section Fields.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_geometry_ok dims.
Hypothesis Gru: rd_lstm dims=false.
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
Hypothesis GXB : z (rd_gx_b dims) = D * (z (r_gates dims)*H).
Hypothesis GXT : z (rd_gx_t dims) = B * z (rd_gx_b dims).
Hypothesis OUTB : z (rd_out_b dims) = D * H.
Hypothesis OUTT : z (rd_out_t dims) = B * z (rd_out_b dims).
Variables (settings : interleaving_settings) (capabilities : barrier_capabilities) (participants : list kernel_participant).
Local Notation limits := (settings_limits settings).
Local Notation cfg := (settings_memory settings).
Hypothesis width : launch_index_width limits = Index64.
Variable ext : nat -> Z.
Hypothesis ExtW : D * z (r_gates dims * rd_hidden dims * rd_hidden dims) <= ext id_whh.
Hypothesis ExtB : D * z (r_gates dims * rd_hidden dims) <= ext id_bhh.
Hypothesis ExtGX : T * z (rd_gx_t dims) <= ext id_gx.
Hypothesis ExtH0 : D * B * H <= ext id_h0.
Hypothesis ExtC0 : D * B * H <= ext id_c0.
Hypothesis ExtOUT : T * z (rd_out_t dims) <= ext id_out.
Hypothesis ExtCN : D * B * H <= ext id_cn.
Hypothesis ExtHN : D * B * H <= ext id_hn.
Hypothesis ExtHS : B * z (r_slab dims) <= ext id_hs.
Hypothesis ExtPART : ext id_part = z (r_gates dims)*U * B * SL.
Hypothesis ExtACT : ext id_act = z (r_gates dims)*U * B.
Local Notation hw := (config_hardware cfg).
Hypothesis BodyT : body_ok hw (rd_act dims true) [id_gh; id_agx] [rd_act_out dims true].
Hypothesis BodyF : body_ok hw (rd_act dims false) [id_gh; id_agx] [rd_act_out dims false].
Hypothesis BodyC : body_ok hw (rd_cell dims) RnnGruSeg4.cell_ins [rd_cell_h dims].
Hypothesis ExtPos:forall k,In k view_ids -> 0<ext k.
Variable Inv : nat -> byte_memory -> Prop.
Local Notation launch th := (thread_context (collective_thread th)).
Local Notation tid_of th := (gpu_identity_value (launch th) GpuThreadId AxisX).
Local Notation blk_of th := (gpu_identity_value (launch th) GpuBlockId AxisX).

(** What each phase launch provides: its threads are the kernel's lanes over regions that do not overlap,
    and (M9) the planned writes of the planned events lead from [Inv G] to [Inv (S G)]. *)
Hypothesis Launch : forall G M c0, (G < rd_steps dims)%nat -> Inv G M ->
  initialize_barriers settings capabilities (phase_body (rnn_spec dims) (counted_phase_op Index64) G) participants M = Returned c0 ->
  exists env desc dom base valloc,
    (forall i th, nth_error (collective_threads c0) i = Some th ->
       rnn_thread dims dirs G settings M env desc ext dom base valloc th) /\
    (forall b t, 0 <= b < D * HU -> 0 <= t < NT ->
       exists i th, nth_error (collective_threads c0) i = Some th /\ blk_of th = b /\ tid_of th = t) /\
    (forall i j th th', nth_error (collective_threads c0) i = Some th -> nth_error (collective_threads c0) j = Some th' ->
       blk_of th = blk_of th' -> tid_of th = tid_of th' -> i = j) /\
    (forall th, In th (collective_threads c0) ->
       check_bound_launch_context limits (settings_shape settings) (launch th) = Returned tt) /\
    (forall b1 b2 k1 k2 p1 p2, 0 <= b1 < D * HU -> 0 <= b2 < D * HU -> In k1 view_ids -> In k2 view_ids ->
       0 <= p1 < ext k1 -> 0 <= p2 < ext k2 -> (k1 <> k2 \/ (In k1 shared_ids /\ b1 <> b2)) -> dom b1 k1 = dom b2 k2 ->
       base b1 k1 + 4 * p1 + 4 <= base b2 k2 + 4 * p2 \/ base b2 k2 + 4 * p2 + 4 <= base b1 k1 + 4 * p1) /\
    (forall b1 b2 k, 0 <= b1 < D * HU -> 0 <= b2 < D * HU -> In k global_ids -> dom b1 k = dom b2 k /\ base b1 k = base b2 k) /\
    (forall fuel, (forall i th p, nth_error (collective_threads c0) i = Some th -> (p <= 3)%nat ->
        run_events (plan_steps (rnn_plan settings (collective_threads c0) M fuel) i p) =
        thread_events dims G settings (collective_threads c0) M desc dom base th p
          (tf dims G settings (collective_threads c0) M desc dom base p (block_of_thread th))) ->
      forall final, byte_memory_equiv final (apply_writes M (plan_sequence c0 (rnn_plan settings (collective_threads c0) M fuel))) ->
        Inv (S G) final).

Theorem rnn_plans_ok : phase_plans_ok (rnn_spec dims) settings capabilities participants (counted_phase_op Index64)
  (rd_steps dims) Inv.
Proof.
  intros G M c0 Lt InvM Init.
  destruct (initialize_barriers_state _ _ _ _ _ _ Init) as [ES EM].
  destruct (Launch G M c0 Lt InvM Init) as [env [desc [dom [base [valloc [Pool [Cover [Unique [Contexts [Apart [Global Step]]]]]]]]]]].
  destruct (rnn_phase_plan dims Ok Gru Bodies dirs Dirs GXB GXT OUTB OUTT G Lt settings width (collective_threads c0) M
    env desc ext dom base valloc ExtW ExtB ExtGX ExtH0 ExtOUT ExtHN ExtHS ExtPART ExtACT BodyT BodyF BodyC
    Pool Cover Unique Contexts (scratch_distinct dims Ok dirs Dirs G Lt settings (collective_threads c0) M env desc ext dom base valloc Pool Cover ExtPos Apart) Apart Global) as [fuel [Valid Ev]].
  exists (rnn_plan settings (collective_threads c0) M fuel); rewrite ES, EM; split; [exact Valid|].
  exact (Step fuel Ev).
Qed.

End Fields.
