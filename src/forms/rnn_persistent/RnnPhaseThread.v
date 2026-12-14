(** * One thread of a phase launch, block phase by block phase (milestones 7-8, LSTM)

    The four block phases of a thread in the phase launch [phase_body (rnn_spec dims) (counted_phase_op Index64) G]:

    - phase 0, from the launch state: the prologue ([prologue_phase_run]) then sub-phase 1 ([seg1_phase_run]),
      stopping at block barrier 1 with environment [E1] (= [senv seg_value env0 seg1_ids]);
    - phase 1, after barrier 1: sub-phase 2 ([seg2_phase_run]), stopping at barrier 2;
    - phase 2, after barrier 2: sub-phase 3 ([seg3_run]) with the environment [E1] (sub-phase 2 binds nothing
      outside its guard), stopping at barrier 3;
    - phase 3, after barrier 3: sub-phase 4 ([seg4_run]), to [ThreadFinished].

    Each phase runs from its block's frozen memory ([M0], [F1], [F2], [F3]): the words a load returns are read
    from that memory ([mem_bytes]), so the value function [ld] of the thread is fixed by [M0] (block phase 0) and
    [F1] (the [hs] words of block phase 1); the [part] / [act] words of phases 2 / 3 are those of [F2] / [F3].
    The values themselves stay symbolic (M9). What the phases need from the frozen memories is only that the
    views are those of [M0] (equal headers) and that the shared words they read are initialized
    ([readable]); [RnnPhasePlan] proves both for the frozen memories of the plan.

    All range hypotheses of the four sub-phase runs are discharged here from [rnn_dims_ok], the strides of
    M10's [RnnStep] and the view extents ([RnnPhaseLayout]). *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue ExecutionOutcome RuntimeTypes
  RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace MemoryEquivalence AddressBinding.
From Kcert.Analyses.phases Require Import PhaseRun ViewAccess WordMemory.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases grid.GridCountedLoop.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnRun1 RnnRun2 RnnBody RnnIndex RnnEnv RnnPrologue
  RnnPrologue2 RnnPrologue3 RnnPrologue4 RnnSeg1 RnnSeg2 RnnSeg12 RnnSeg3 RnnSeg4 RnnPhaseLayout.
From Kcert.Forms.rnn_persistent Require Import RnnSlotAccess.
Import ListNotations.
Open Scope Z_scope.

(** ** Words of a memory *)
Definition mem_bytes (F : byte_memory) (id : nat) (pos : Z) : list Z :=
  match F id with
  | Some a => match read_bytes (allocation_cells a) (4 * pos) 4 with Returned bs => bs | _ => [] end
  | None => []
  end.
Definition readable (F : byte_memory) (id : nat) (pos : Z) : Prop := exists bytes, word_at F id pos bytes.
Lemma readable_word : forall F id pos, readable F id pos -> word_at F id pos (mem_bytes F id pos).
Proof.
  intros F id pos [bytes [a [Found Read]]]; exists a; split; [exact Found|].
  unfold mem_bytes; rewrite Found, Read; reflexivity.
Qed.

(** ** Positions in the segment *)
Lemma step_at_seg1 : forall dims, step_at (rnn_spec dims) (length (s_phase1 dims)) =
  RegionDo (block_barrier 1) (step_at (rnn_spec dims) (S (length (s_phase1 dims)))).
Proof.
  intros dims; unfold step_at; cbn [rnn_spec persistent_segment]; unfold r_segment.
  rewrite <- (Nat.add_0_r (length (s_phase1 dims))) at 1; rewrite <- Nat.add_1_r, !skipn_length_app; reflexivity.
Qed.
Lemma step_at_seg2 : forall dims, step_at (rnn_spec dims) (S (length (s_phase1 dims)) + 1) =
  RegionDo (block_barrier 2) (step_at (rnn_spec dims) (seg3_index dims)).
Proof.
  intros dims; unfold step_at, seg3_index; cbn [rnn_spec persistent_segment]; unfold r_segment.
  replace (S (length (s_phase1 dims)) + 1)%nat with (length (s_phase1 dims) + 2)%nat by lia.
  rewrite !skipn_length_app; reflexivity.
Qed.


(** ** Membership in the prologue's ids *)
Ltac expand := unfold pro_ids, prologue_ids, ids_I8, ids_I7, ids_I6, ids_I5, ids_I4, ids_I3, ids_I2, ids_I1, ids_identities,
  ids_constants, round_ids, ks_list, slice_list, lane_list, row_list, round_list, gate_list, p_block, p_dot, p_gate, p_cell, p_rows,
  i_opc, i_cmpc in *;
  rewrite ?results_of_app, ?results_of_flat_map in *; cbn [results_of flat_map instr_results app i_const i_bin i_cmp] in *.
Ltac inl := match goal with
  | |- In ?x (?l ++ ?m) => apply in_or_app; first [left; inl|right; inl]
  | |- In ?x (?y :: _) => first [constr_eq x y; left; reflexivity|right; inl]
  | |- In (?g ?a) (map ?f _) => constr_eq g f; apply in_map_iff; exists a; split; [reflexivity|apply in_seq; lia]
  | |- In ?x (flat_map _ _) => apply in_flat_map; eexists; split; cycle 1; [cbn beta; inl|apply in_seq; lia]
  end.
Ltac inl2 := match goal with
  | |- In ?x (?l ++ ?m) => apply in_or_app; first [left; inl2|right; inl2]
  | |- In ?x (?y :: _) => first [constr_eq x y; left; reflexivity|right; inl2]
  end.
Lemma pro_singles : forall dims, forall x, In x [id_cand; id_pbase; id_tid; id_abias; id_abase; id_ocol] -> In x (pro_ids dims).
Proof.
  intros dims x Hx; expand.
  destruct Hx as [<-|Hx]; [change id_cand with (kid 35); inl2|].
  destruct Hx as [<-|Hx]; [change id_pbase with (kid 40); inl2|].
  destruct Hx as [<-|Hx]; [inl2|].
  destruct Hx as [<-|Hx]; [change id_abias with (kid 72); inl2|].
  destruct Hx as [<-|Hx]; [inl2|].
  destruct Hx as [<-|Hx]; [inl2|].
  destruct Hx.
Qed.
Lemma pro_kq : forall dims q, (q < rd_slices dims)%nat -> In (id_kq q) (pro_ids dims).
Proof. intros dims q Hq; expand; do 6 right; apply in_or_app; left; apply in_or_app; left; do 7 (apply in_or_app; left); inl. Qed.
Lemma pro_kg : forall dims g, rnn_dims_ok dims -> (g < 4)%nat -> In (id_kg g) (pro_ids dims).
Proof.
  intros dims g Okd Hg; assert (G4 : r_gates dims = 4%nat) by (unfold r_gates; rewrite (dk_lstm _ Okd); reflexivity).
  expand; rewrite G4; do 6 right; apply in_or_app; left; apply in_or_app; left; do 7 (apply in_or_app; left); inl.
Qed.
Lemma seg1_not_act : forall dims x, In x (seg1_ids dims) -> x <> id_act.
Proof.
  intros dims x Hin; unfold seg1_ids, seg1_new, time_ids, hv_ids in Hin; expand.
  repeat match type of Hin with
  | In _ (_ ++ _) => apply in_app_or in Hin; destruct Hin as [Hin|Hin]
  | In _ (flat_map _ _) => let y := fresh "y" in let Hy := fresh "Hy" in apply in_flat_map in Hin; destruct Hin as [y [Hy Hin]]; cbn beta in Hin
  | In _ (map _ _) => let y := fresh "y" in let Hy := fresh "Hy" in apply in_map_iff in Hin; destruct Hin as [y [<- Hy]]
  | In _ (_ :: _) => destruct Hin as [<-|Hin]
  | In _ [] => destruct Hin
  end; unfold_names; unfold kid, kc, fam, lane; lia.
Qed.
Lemma like_valid : forall cfg b, word_like cfg b -> b = wordb (bword b) /\ word_valid (bword b).
Proof. intros cfg b L; destruct (word_like_bword cfg b L) as [E [V _]]; split; [exact E|exact V]. Qed.

(** ** The thread *)
Section Thread.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_dims_ok dims.
Variable dirs : nat.
Hypothesis Dirs : (dirs <= 2)%nat.
Local Notation H := (z (rd_hidden dims)).
Local Notation B := (z (rd_batch dims)).
Local Notation U := (z (rd_units dims)).
Local Notation SL := (z (rd_slices dims)).
Local Notation T := (z (rd_steps dims)).
Local Notation D := (z dirs).
Hypothesis GXB : z (rd_gx_b dims) = D * (4 * H).
Hypothesis GXT : z (rd_gx_t dims) = B * z (rd_gx_b dims).
Hypothesis OUTB : z (rd_out_b dims) = D * H.
Hypothesis OUTT : z (rd_out_t dims) = B * z (rd_out_b dims).
Variable G : nat.
Hypothesis HG : (G < rd_steps dims)%nat.
Variables (cfg : byte_memory_config) (limits : launch_limits) (launch : launch_context).
Local Notation context := (PhysicalContext limits launch).
Local Notation owner := (execution_access_context context).
Hypothesis checked : check_execution_context Index64 context = Returned tt.
Hypothesis width : launch_index_width limits = Index64.
Local Notation tid := (gpu_identity_value launch GpuThreadId AxisX).
Local Notation blk := (gpu_identity_value launch GpuBlockId AxisX).
Hypothesis Tid : 0 <= tid < z (rd_threads dims).
Hypothesis Blk : 0 <= blk < D * z (rd_hidden dims / rd_units dims).
Let Blk2 : 0 <= blk < 2 * z (rd_hidden dims / rd_units dims).
Proof. exact (blk_two dims _ dirs Blk Dirs). Qed.

(** The launch environment and the views it binds (ids 0-7 and 120-122). *)
Variable env0 : runtime_environment.
Hypothesis Fresh0 : launch_fresh env0.
Variable desc : nat -> memref_descriptor.
Variables (ext : nat -> Z) (dom : nat -> memory_domain) (base : nat -> Z).
Definition view_ids : list nat := [id_whh; id_bhh; id_gx; id_h0; id_c0; id_out; id_cn; id_hn; id_hs; id_part; id_act].
Definition written_ids : list nat := [id_out; id_cn; id_hn; id_hs; id_part; id_act].
Hypothesis Env : forall k, In k view_ids -> env0 k = Some (FloatingMemrefBinding Binary32 (desc k)).
Local Notation alloc k := (view_allocation (desc k)).

(** The phase-start memory: every view readable, the written ones writable; the inputs initialized, and from
    phase 1 on the [cn] words and the previous [out] row of the direction. *)
Variable M0 : byte_memory.
Hypothesis ReadyR : forall k, In k view_ids -> rnn_read_slot true k=true -> view_at Index64 cfg owner ReadAccess M0 (desc k) (ext k) (dom k) (base k).
Hypothesis ReadyW : forall k, In k written_ids -> rnn_write_slot true k=true -> view_at Index64 cfg owner WriteAccess M0 (desc k) (ext k) (dom k) (base k).
Hypothesis Inputs : forall k pos, In k [id_whh; id_bhh; id_gx; id_h0; id_c0] -> 0 <= pos < ext k -> readable M0 (alloc k) pos.
Hypothesis CarryCN : v_pb dims tid = true -> v_first G = false -> readable M0 (alloc id_cn) (v_cidx dims tid blk).
Hypothesis CarryOUT : forall r l, (r < r_rounds dims)%nat -> (l < 4)%nat -> v_ok dims tid r = true -> v_first G = false ->
  readable M0 (alloc id_out) (v_oi dims tid blk G r l).
(** The view extents: at least the layout of M10's [RnnStep]; the scratch arrays of the kernel's sizes. *)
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
(** The gate and cell bodies (M9 establishes these when the pass builds them). *)
Local Notation hw := (config_hardware cfg).
Hypothesis BodyT : body_ok hw (rd_act dims true) [id_gh; id_agx] [rd_act_out dims true].
Hypothesis BodyF : body_ok hw (rd_act dims false) [id_gh; id_agx] [rd_act_out dims false].
Hypothesis BodyC : body_ok hw (rd_cell dims) cell_ins [rd_cell_h dims; rd_cell_c dims].

(** The frozen memories of block phases 1-3: same views, and the shared words the phase reads initialized. *)
Variables (F1 F2 F3 : byte_memory).
Hypothesis Head1 : memory_headers_equal M0 F1.
Hypothesis Head2 : memory_headers_equal M0 F2.
Hypothesis Head3 : memory_headers_equal M0 F3.
Hypothesis Words1 : v_dot dims tid = true -> forall b k, (b < r_br dims)%nat -> (k < r_ks dims)%nat ->
  readable F1 (alloc id_hs) (s_hpos dims tid b k).
Hypothesis Words2 : forall pos, 0 <= pos < 4 * U * B * SL -> readable F2 (alloc id_part) pos.
Hypothesis Words3 : forall pos, 0 <= pos < 4 * U * B -> readable F3 (alloc id_act) pos.

(** The thread's loads: block phase 0 reads [M0], block phase 1 reads [F1]. *)
Definition ld_of (F : byte_memory) : nat -> nat -> Z -> runtime_binding := fun p id pos =>
  match p with
  | O => flat_load_binding Index64 cfg (mem_bytes M0 (view_allocation (desc id)) pos)
  | _ => flat_load_binding Index64 cfg (mem_bytes F (view_allocation (desc id)) pos)
  end.
Local Notation ld := (ld_of F1).
Local Notation bytes F k := (fun pos => mem_bytes F (view_allocation (desc k)) pos).
Definition E1 : runtime_environment := senv (seg_value dims tid blk G ld) env0 (seg1_ids dims).

(** The start of each block phase. *)
Definition start0 := initial_thread_control (phase_body (rnn_spec dims) (counted_phase_op Index64) G) env0.
Definition start1 := ThreadRunning ReturnExit [] (step_at (rnn_spec dims) (S (length (s_phase1 dims)))) E1 FinishThread.
Definition start2 := ThreadRunning ReturnExit [] (step_at (rnn_spec dims) (seg3_index dims)) E1 FinishThread.
Definition start3 := ThreadRunning ReturnExit [] (step_at (rnn_spec dims) (seg4_index dims)) E1 FinishThread.

(** The words the phases use. *)
Definition w_bias : Z := bword (seg_value dims tid blk G ld id_abias).
Definition w_gx : Z := bword (s_agx dims tid blk G ld).
Definition w_c : Z := bword (s_cold dims tid blk G ld).

(** The events of each block phase. *)
Definition events0 := prologue_events dims cfg limits launch (desc id_whh) (desc id_bhh) (dom id_whh) (dom id_bhh)
    (base id_whh) (base id_bhh) (bytes M0 id_whh) (bytes M0 id_bhh) ++
  seg1_events dims cfg limits launch ld G (desc id_gx) (desc id_c0) (desc id_cn) (desc id_h0) (desc id_out) (desc id_hs)
    (dom id_gx) (dom id_c0) (dom id_cn) (dom id_h0) (dom id_out) (dom id_hs)
    (base id_gx) (base id_c0) (base id_cn) (base id_h0) (base id_out) (base id_hs)
    (bytes M0 id_gx) (bytes M0 id_c0) (bytes M0 id_cn) (bytes M0 id_h0) (bytes M0 id_out).
Definition events1 := seg2_events dims cfg limits launch ld (desc id_hs) (desc id_part) (dom id_hs) (dom id_part)
  (base id_hs) (base id_part) (bytes F1 id_hs).
Definition events2 := seg3_events dims cfg context tid w_bias w_gx (desc id_part) (desc id_act) (dom id_part) (dom id_act)
  (base id_part) (base id_act) (bytes F2 id_part).
Definition events3 := seg4_events dims cfg context tid blk w_c (v_trow dims blk G) (v_last dims G) (desc id_act) (desc id_out)
  (desc id_cn) (desc id_hn) (dom id_act) (dom id_out) (dom id_cn) (dom id_hn) (base id_act) (base id_out) (base id_cn)
  (base id_hn) (bytes F3 id_act).

Ltac inv := unfold view_ids, written_ids; cbn [In]; unfold_names; lia.
Local Notation RW := (fun k => view_at_headers _ _ _ _ _ _ _ _ _ _).

Lemma eval_phase_op : eval_scalar Index64 (counted_phase_op Index64 G) [] = Returned (Bits Index (z G)).
Proof.
  rewrite (eval_counted_phase_op Index64 G); unfold make_bits; f_equal; f_equal.
  pose proof (dk_steps_max _ Ok).
  unfold normalize_bits; cbn; rewrite !Z.mod_small; unfold z in *; try lia.
Qed.

(** *** Block phase 0: prologue and sub-phase 1 *)
Theorem phase0_run : exists steps final, phase_run Index64 cfg context start0 M0 steps
    (ThreadRunning ReturnExit [] (RegionDo (block_barrier 1) (step_at (rnn_spec dims) (S (length (s_phase1 dims))))) E1 FinishThread)
    final /\ run_events steps = events0.
Proof.
  destruct (prologue_phase_run dims Ok cfg limits launch checked width Tid Blk2 ld env0 Fresh0 M0 (desc id_whh) (desc id_bhh)
    (ext id_whh) (ext id_bhh) (dom id_whh) (dom id_bhh) (base id_whh) (base id_bhh) (bytes M0 id_whh) (bytes M0 id_bhh)
    (Env id_whh ltac:(inv)) (ReadyR id_whh ltac:(inv) eq_refl)
    (fun pos R => readable_word _ _ _ (Inputs id_whh pos ltac:(inv) R)) (fun _ => eq_refl)
    (fun _ k Hk => let R := range_w dims Ok _ _ dirs Tid Blk Dirs k Hk in conj (proj1 R) (Z.lt_le_trans _ _ _ (proj2 R) ExtW))
    (Env id_bhh ltac:(inv)) (ReadyR id_bhh ltac:(inv) eq_refl)
    (fun pos R => readable_word _ _ _ (Inputs id_bhh pos ltac:(inv) R)) (fun _ => eq_refl)
    (fun Pa => let R := range_b dims Ok _ _ dirs Tid Blk Dirs Pa in conj (proj1 R) (Z.lt_le_trans _ _ _ (proj2 R) ExtB))
    (counted_phase_op Index64) G) as [s1 [Run1 Ev1]].
  rewrite (prologue_env_seg dims launch ld env0 G) in Run1.
  destruct (seg1_phase_run dims Ok cfg limits launch checked Tid Blk2 ld env0 Fresh0 G HG M0
    (desc id_gx) (desc id_c0) (desc id_cn) (desc id_h0) (desc id_out) (desc id_hs)
    (ext id_gx) (ext id_c0) (ext id_cn) (ext id_h0) (ext id_out) (ext id_hs)
    (dom id_gx) (dom id_c0) (dom id_cn) (dom id_h0) (dom id_out) (dom id_hs)
    (base id_gx) (base id_c0) (base id_cn) (base id_h0) (base id_out) (base id_hs)
    (bytes M0 id_gx) (bytes M0 id_c0) (bytes M0 id_cn) (bytes M0 id_h0) (bytes M0 id_out)
    (Env id_gx ltac:(inv)) (ReadyR id_gx ltac:(inv) eq_refl)
    (fun pos R => readable_word _ _ _ (Inputs id_gx pos ltac:(inv) R)) (fun _ => eq_refl)
    (fun Pa => let R := range_gx dims Ok dirs Dirs GXB GXT G HG _ _ Tid Blk Pa in conj (proj1 R) (Z.lt_le_trans _ _ _ (proj2 R) ExtGX))
    (Env id_c0 ltac:(inv)) (ReadyR id_c0 ltac:(inv) eq_refl)
    (fun pos R => readable_word _ _ _ (Inputs id_c0 pos ltac:(inv) R)) (fun _ => eq_refl)
    (fun Pb _ => let R := range_cidx dims Ok dirs Dirs G HG _ _ Tid Blk Pb in conj (proj1 R) (Z.lt_le_trans _ _ _ (proj2 R) ExtC0))
    (Env id_cn ltac:(inv)) (ReadyR id_cn ltac:(inv) eq_refl)
    (fun Pb First => readable_word _ _ _ (CarryCN Pb First)) (fun _ => eq_refl)
    (fun Pb _ => let R := range_cidx dims Ok dirs Dirs G HG _ _ Tid Blk Pb in conj (proj1 R) (Z.lt_le_trans _ _ _ (proj2 R) ExtCN))
    (Env id_h0 ltac:(inv)) (ReadyR id_h0 ltac:(inv) eq_refl)
    (fun pos R => readable_word _ _ _ (Inputs id_h0 pos ltac:(inv) R)) (fun _ => eq_refl)
    (fun r l _ Hl Okr _ => let R := range_h0i dims Ok dirs Dirs G HG _ _ Tid Blk r l Okr Hl in
       conj (proj1 R) (Z.lt_le_trans _ _ _ (proj2 R) ExtH0))
    (Env id_out ltac:(inv)) (ReadyR id_out ltac:(inv) eq_refl)
    (fun r l Hr Hl Okr First => readable_word _ _ _ (CarryOUT r l Hr Hl Okr First)) (fun _ => eq_refl)
    (fun r l _ Hl Okr First => let R := range_oi dims Ok dirs Dirs OUTB OUTT G HG _ _ Tid Blk First r l Okr Hl in
       conj (proj1 R) (Z.lt_le_trans _ _ _ (proj2 R) ExtOUT))
    (Env id_hs ltac:(inv)) (ReadyW id_hs ltac:(inv) eq_refl)
    (fun r l _ Hl Okr => let R := range_hsi dims Ok dirs Dirs G HG _ _ Tid Blk r l Okr Hl in
       conj (proj1 R) (Z.lt_le_trans _ _ _ (proj2 R) ExtHS))
    (dk_lstm _ Ok) (counted_phase_op Index64) eval_phase_op (pro_ids dims) (pro_ext1 dims) (pro_ok dims) (pro_lanes dims)
    (fun t n Lt C => pro_fresh dims t n Lt (or_introl C))
    (fun x Hx => let A := pro_args dims x Hx in conj (proj1 A) (proj1 (proj2 A)))) as [s2 [Run2 Ev2]].
  exists (s1 ++ s2), (apply_writes M0 (seg1_events dims cfg limits launch ld G (desc id_gx) (desc id_c0) (desc id_cn) (desc id_h0)
    (desc id_out) (desc id_hs) (dom id_gx) (dom id_c0) (dom id_cn) (dom id_h0) (dom id_out) (dom id_hs)
    (base id_gx) (base id_c0) (base id_cn) (base id_h0) (base id_out) (base id_hs)
    (bytes M0 id_gx) (bytes M0 id_c0) (bytes M0 id_cn) (bytes M0 id_h0) (bytes M0 id_out))); split.
  - apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _)); eexists; eexists; split; [exact Run1|].
    rewrite <- step_at_seg1; exact Run2.
  - rewrite run_events_app, Ev1, Ev2; reflexivity.
Qed.

Lemma E1_pro : forall x, In x (pro_ids dims) -> E1 x = Some (seg_value dims tid blk G ld x).
Proof. intros x Hx; apply seg1_env_in; unfold seg1_ids; apply in_or_app; left; exact Hx. Qed.
Lemma E1_env : forall x, ~ In x (seg1_ids dims) -> E1 x = env0 x.
Proof. intros x Hx; unfold E1; apply senv_out; exact Hx. Qed.
Lemma E1_view : forall k, In k [id_out; id_cn; id_hn; id_part; id_act] -> E1 k = Some (FloatingMemrefBinding Binary32 (desc k)).
Proof.
  intros k Hk; rewrite E1_env; [apply Env; destruct Hk as [<-|[<-|[<-|[<-|[<-|[]]]]]]; inv|].
  intros Hin; pose proof (seg1_args dims k Hin) as [A [_ C]]; pose proof (seg1_not_act dims k Hin).
  destruct Hk as [<-|[<-|[<-|[<-|[<-|[]]]]]]; unfold id_out, id_cn, id_hn, id_part, id_act, id_hs in *; lia.
Qed.
Ltac single x := rewrite E1_pro by (first [apply pro_singles; cbn [In]; tauto|apply pro_ext1; cbn [In]; tauto]); unfold x; rewrite seg_kid_pro by lia; reflexivity.

(** *** Block phase 1: sub-phase 2 *)
Theorem phase1_run : exists steps final, phase_run Index64 cfg context start1 F1 steps
    (ThreadRunning ReturnExit [] (RegionDo (block_barrier 2) (step_at (rnn_spec dims) (seg3_index dims))) E1 FinishThread)
    final /\ run_events steps = events1.
Proof.
  assert (RH : v_dot dims tid = true -> forall b k, (b < r_br dims)%nat -> (k < r_ks dims)%nat -> 0 <= s_hpos dims tid b k < ext id_hs).
  { intros Dot b k Hb Hk; pose proof (range_hpos dims Ok dirs Dirs G HG _ _ Tid Blk Dot b k Hb Hk); lia. }
  assert (RP : v_dot dims tid = true -> forall b, (b < r_br dims)%nat -> 0 <= v_pidx dims tid b < ext id_part).
  { intros Dot b Hb; rewrite ExtPART; exact (range_pidx dims Ok dirs Dirs G HG _ _ Tid Blk Dot b Hb). }
  destruct (seg2_phase_run dims Ok cfg limits launch checked Tid Blk2 ld env0 Fresh0 G (bytes M0 id_whh) (fun _ => eq_refl) F1
    (desc id_hs) (desc id_part) (ext id_hs) (ext id_part) (dom id_hs) (dom id_part) (base id_hs) (base id_part) (bytes F1 id_hs)
    (Env id_hs ltac:(inv)) (view_at_headers _ _ _ _ _ _ _ _ _ _ (ReadyR id_hs ltac:(inv) eq_refl) Head1)
    (fun Dot b k Hb Hk => readable_word _ _ _ (Words1 Dot b k Hb Hk)) (fun _ => eq_refl) RH
    (Env id_part ltac:(inv)) (view_at_headers _ _ _ _ _ _ _ _ _ _ (ReadyW id_part ltac:(inv) eq_refl) Head1) RP
    (seg1_ids dims) (seg1_ext dims) (seg1_rows dims) (seg1_ks dims) (seg1_fresh dims) (seg1_args dims)) as [steps [Run Ev]].
  eexists; eexists; split; [|exact Ev].
  rewrite <- step_at_seg2; exact Run.
Qed.

(** *** Block phase 2: sub-phase 3 *)
Theorem phase2_run : exists steps final, phase_run Index64 cfg context start2 F2 steps
    (ThreadRunning ReturnExit [] (RegionDo (block_barrier 3) (step_at (rnn_spec dims) (seg4_index dims))) E1 FinishThread)
    final /\ run_events steps = events2.
Proof.
  assert (Lb : word_like cfg (seg_value dims tid blk G ld id_abias)).
  { unfold id_abias; rewrite seg_kid_pro by lia; cbn [single_value]; unfold v_abias, v_blb.
    destruct (v_pa dims tid); [left; eexists; reflexivity|right; reflexivity]. }
  assert (Lx : word_like cfg (s_agx dims tid blk G ld)).
  { unfold s_agx, s_gld; destruct (v_pa dims tid); [left; eexists; reflexivity|right; reflexivity]. }
  destruct (like_valid _ _ Lb) as [Eb Vb]; destruct (like_valid _ _ Lx) as [Ex Vx].
  assert (Ebias : E1 id_abias = Some (wordb w_bias)).
  { rewrite E1_pro by (apply pro_singles; cbn [In]; tauto); unfold w_bias; rewrite <- Eb; reflexivity. }
  assert (Egx : E1 id_agx = Some (wordb w_gx)).
  { unfold E1; rewrite (seg1_env_agx dims tid blk G ld env0 HG); unfold w_gx; rewrite <- Ex; reflexivity. }
  assert (Ekq : forall q, (q < rd_slices dims)%nat -> E1 (id_kq q) = Some (idx (z q))).
  { intros q Hq; rewrite E1_pro by (apply pro_kq; exact Hq); unfold id_kq; rewrite seg_fam_pro by lia; reflexivity. }
  assert (RP : v_pa dims tid = true -> forall q, (q < rd_slices dims)%nat -> 0 <= v_pbase dims tid + z q < ext id_part).
  { intros Pa q Hq; rewrite ExtPART; exact (range_pbase dims Ok dirs Dirs G HG _ _ Tid Blk Pa q Hq). }
  assert (RA : v_pa dims tid = true -> 0 <= tid < ext id_act).
  { intros Pa; rewrite ExtACT; exact (range_act dims Ok dirs Dirs G HG _ _ Tid Blk Pa). }
  assert (WP : forall pos, 0 <= pos < ext id_part -> word_at F2 (alloc id_part) pos (bytes F2 id_part pos)).
  { intros pos Pos; rewrite ExtPART in Pos; exact (readable_word _ _ _ (Words2 pos Pos)). }
  destruct (seg3_run dims Ok cfg context checked tid blk Tid Blk2 E1 w_bias w_gx (desc id_part) (desc id_act)
    ltac:(single id_pa) ltac:(single id_cand) ltac:(single id_pbase) Ekq ltac:(single id_tid)
    ltac:(rewrite E1_pro by (apply pro_ext1; cbn [In]; tauto); unfold id_fzero; rewrite seg_kid_pro by lia; reflexivity)
    Ebias Egx Vb Vx (E1_view id_part ltac:(cbn [In]; tauto)) (E1_view id_act ltac:(cbn [In]; tauto))
    (seg1_fresh3 dims tid blk G ld env0 HG Fresh0) BodyT BodyF F2 (ext id_part) (ext id_act) (dom id_part) (dom id_act)
    (base id_part) (base id_act) (bytes F2 id_part)
    (view_at_headers _ _ _ _ _ _ _ _ _ _ (ReadyR id_part ltac:(inv) eq_refl) Head2) WP RP
    (view_at_headers _ _ _ _ _ _ _ _ _ _ (ReadyW id_act ltac:(inv) eq_refl) Head2) RA) as [steps [Run Ev]].
  eexists; eexists; split; [|exact Ev].
  rewrite <- seg3_barrier_next, <- seg3_at_barrier; exact Run.
Qed.

(** *** Block phase 3: sub-phase 4 *)
Theorem phase3_run : exists steps final, phase_run Index64 cfg context start3 F3 steps ThreadFinished final /\
  run_events steps = events3.
Proof.
  assert (Lc : word_like cfg (s_cold dims tid blk G ld)).
  { unfold s_cold, s_cld; destruct (v_pb dims tid); [destruct (v_first G); left; eexists; reflexivity|right; reflexivity]. }
  destruct (like_valid _ _ Lc) as [Ec Vc].
  assert (Ecold : E1 id_cold = Some (wordb w_c)).
  { unfold E1; rewrite (seg1_env_cold dims tid blk G ld env0 HG); unfold w_c; rewrite <- Ec; reflexivity. }
  destruct (seg1_env_trow dims Ok tid blk G ld env0 Tid Blk2 HG) as [Etrow Trow].
  assert (Ekg : forall g, (g < 4)%nat -> E1 (id_kg g) = Some (idx (z (g * rd_units dims * rd_batch dims)))).
  { intros g Hg; rewrite E1_pro by (apply pro_kg; [exact Ok|exact Hg]); unfold id_kg; rewrite seg_fam_pro by lia; reflexivity. }
  assert (WA : forall pos, 0 <= pos < ext id_act -> word_at F3 (alloc id_act) pos (bytes F3 id_act pos)).
  { intros pos Pos; rewrite ExtACT in Pos; exact (readable_word _ _ _ (Words3 pos Pos)). }
  assert (RA : v_pb dims tid = true -> forall g, (g < 4)%nat ->
    0 <= v_abase dims tid + z (g * (rd_units dims * rd_batch dims)) < ext id_act).
  { intros Pb g Hg; rewrite ExtACT; exact (range_abase dims Ok dirs Dirs G HG _ _ Tid Blk Pb g Hg). }
  assert (RO : v_pb dims tid = true -> 0 <= v_trow dims blk G + v_ocol dims tid blk < ext id_out).
  { intros Pb; pose proof (range_outw dims Ok dirs Dirs OUTB OUTT G HG _ _ Tid Blk Pb); lia. }
  assert (RC : v_pb dims tid = true -> 0 <= v_cidx dims tid blk < ext id_cn).
  { intros Pb; pose proof (range_cidx dims Ok dirs Dirs G HG _ _ Tid Blk Pb); lia. }
  assert (RHn : v_pb dims tid = true -> v_last dims G = true -> 0 <= v_cidx dims tid blk < ext id_hn).
  { intros Pb _; pose proof (range_cidx dims Ok dirs Dirs G HG _ _ Tid Blk Pb); lia. }
  destruct (seg4_run dims Ok cfg context checked tid blk Tid Blk2 E1 w_c (v_trow dims blk G) (v_last dims G)
    (desc id_act) (desc id_out) (desc id_cn) (desc id_hn)
    ltac:(rewrite E1_pro by (apply pro_ext1; cbn [In]; tauto); unfold id_pb; rewrite seg_kid_pro by lia; reflexivity)
    ltac:(single id_abase) Ekg Ecold Vc Etrow Trow ltac:(single id_ocol)
    ltac:(rewrite E1_pro by (apply pro_ext1; cbn [In]; tauto); unfold id_cidx; rewrite seg_kid_pro by lia; reflexivity)
    (seg1_env_last dims tid blk G ld env0 HG)
    (E1_view id_act ltac:(cbn [In]; tauto)) (E1_view id_out ltac:(cbn [In]; tauto)) (E1_view id_cn ltac:(cbn [In]; tauto))
    (E1_view id_hn ltac:(cbn [In]; tauto)) (seg1_fresh4 dims tid blk G ld env0 HG Fresh0) BodyC F3
    (ext id_act) (ext id_out) (ext id_cn) (ext id_hn) (dom id_act) (dom id_out) (dom id_cn) (dom id_hn)
    (base id_act) (base id_out) (base id_cn) (base id_hn) (bytes F3 id_act)
    (view_at_headers _ _ _ _ _ _ _ _ _ _ (ReadyR id_act ltac:(inv) eq_refl) Head3) WA RA
    (view_at_headers _ _ _ _ _ _ _ _ _ _ (ReadyW id_out ltac:(inv) eq_refl) Head3) RO
    (view_at_headers _ _ _ _ _ _ _ _ _ _ (ReadyW id_cn ltac:(inv) eq_refl) Head3) RC
    (view_at_headers _ _ _ _ _ _ _ _ _ _ (ReadyW id_hn ltac:(inv) eq_refl) Head3) RHn) as [steps [Run Ev]].
  eexists; eexists; split; [exact Run|exact Ev].
Qed.
End Thread.
