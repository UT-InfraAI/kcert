(** The four actual block-phase runs of a three-gate GRU thread. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue ExecutionOutcome RuntimeTypes
  RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace MemoryEquivalence AddressBinding.
From Kcert.Analyses.phases Require Import PhaseRun ViewAccess WordMemory.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases grid.GridCountedLoop.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnRun1 RnnRun2 RnnBody RnnIndex RnnEnv RnnPrologue
  RnnPrologue2 RnnPrologue3 RnnPrologue4 RnnSeg1 RnnSeg2 RnnSeg12 RnnSeg3 RnnSeg4 RnnPhaseLayout RnnPhaseThread RnnGruSeg4.
From Kcert.Forms.rnn_persistent Require Import RnnSlotAccess.
Import ListNotations.
Open Scope Z_scope.

Lemma gru_seg1_not_act : forall dims x, In x (gru_seg1_ids dims) -> x <> id_act.
Proof.
  intros dims x Hin; unfold gru_seg1_ids, gru_seg1_new, time_ids, hv_ids in Hin; expand.
  repeat match type of Hin with
  | In _ (_ ++ _) => apply in_app_or in Hin; destruct Hin as [Hin|Hin]
  | In _ (flat_map _ _) => let y := fresh "y" in let Hy := fresh "Hy" in apply in_flat_map in Hin; destruct Hin as [y [Hy Hin]]; cbn beta in Hin
  | In _ (map _ _) => let y := fresh "y" in let Hy := fresh "Hy" in apply in_map_iff in Hin; destruct Hin as [y [<- Hy]]
  | In _ (_ :: _) => destruct Hin as [<-|Hin]
  | In _ [] => destruct Hin
  end; unfold_names; unfold kid, kc, fam, lane; lia.
Qed.
Lemma gru_pro_kg : forall dims g, (g<r_gates dims)%nat -> In (id_kg g) (pro_ids dims).
Proof. intros dims g Hg;expand;do 6 right;apply in_or_app;left;apply in_or_app;left;do 7 (apply in_or_app;left);inl. Qed.
Lemma gru_pro_hp : forall dims, In id_hpidx (pro_ids dims).
Proof. intros dims;expand;change id_hpidx with (kid 64);inl2. Qed.
Section Thread.
Variable dims : rnn_dims.
Hypothesis Ok:rnn_geometry_ok dims.
Hypothesis Gru:rd_lstm dims=false.
Let G3:r_gates dims=3%nat. Proof. unfold r_gates;rewrite Gru;reflexivity. Qed.
Variable dirs : nat.
Hypothesis Dirs : (dirs <= 2)%nat.
Local Notation H := (z (rd_hidden dims)).
Local Notation B := (z (rd_batch dims)).
Local Notation U := (z (rd_units dims)).
Local Notation SL := (z (rd_slices dims)).
Local Notation T := (z (rd_steps dims)).
Local Notation D := (z dirs).
Hypothesis GXB : z (rd_gx_b dims) = D * (z (r_gates dims) * H).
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
Hypothesis Env : forall k, In k view_ids -> env0 k = Some (FloatingMemrefBinding Binary32 (desc k)).
Local Notation alloc k := (view_allocation (desc k)).

(** The phase-start memory: every view readable, the written ones writable; the inputs initialized, and from
    phase 1 on the [cn] words and the previous [out] row of the direction. *)
Variable M0 : byte_memory.
Hypothesis ReadyR : forall k, In k view_ids -> rnn_read_slot false k=true -> view_at Index64 cfg owner ReadAccess M0 (desc k) (ext k) (dom k) (base k).
Hypothesis ReadyW : forall k, In k written_ids -> rnn_write_slot false k=true -> view_at Index64 cfg owner WriteAccess M0 (desc k) (ext k) (dom k) (base k).
Hypothesis Inputs : forall k pos, In k [id_whh; id_bhh; id_gx; id_h0] -> 0 <= pos < ext k -> readable M0 (alloc k) pos.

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
Hypothesis ExtPART : ext id_part = z (r_gates dims) * U * B * SL.
Hypothesis ExtACT : ext id_act = z (r_gates dims) * U * B.
(** The gate and cell bodies (M9 establishes these when the pass builds them). *)
Local Notation hw := (config_hardware cfg).
Hypothesis BodyT : body_ok hw (rd_act dims true) [id_gh; id_agx] [rd_act_out dims true].
Hypothesis BodyF : body_ok hw (rd_act dims false) [id_gh; id_agx] [rd_act_out dims false].
Hypothesis BodyC : body_ok hw (rd_cell dims) RnnGruSeg4.cell_ins [rd_cell_h dims].

(** The frozen memories of block phases 1-3: same views, and the shared words the phase reads initialized. *)
Variables (F1 F2 F3 : byte_memory).
Hypothesis Head1 : memory_headers_equal M0 F1.
Hypothesis Head2 : memory_headers_equal M0 F2.
Hypothesis Head3 : memory_headers_equal M0 F3.
Hypothesis Words1 : v_dot dims tid = true -> forall b k, (b < r_br dims)%nat -> (k < r_ks dims)%nat ->
  readable F1 (alloc id_hs) (s_hpos dims tid b k).
Hypothesis Words2 : forall pos, 0 <= pos < z (r_gates dims) * U * B * SL -> readable F2 (alloc id_part) pos.
Hypothesis Hidden3 : v_pb dims tid=true -> readable F3 (alloc id_hs) (v_hpidx dims tid blk).
Hypothesis Words3 : forall pos, 0 <= pos < z (r_gates dims) * U * B -> readable F3 (alloc id_act) pos.

(** The thread's loads: block phase 0 reads [M0], block phase 1 reads [F1]. *)
Definition ld_of (F : byte_memory) : nat -> nat -> Z -> runtime_binding := fun p id pos =>
  match p with
  | O => flat_load_binding Index64 cfg (mem_bytes M0 (view_allocation (desc id)) pos)
  | _ => flat_load_binding Index64 cfg (mem_bytes F (view_allocation (desc id)) pos)
  end.
Local Notation ld := (ld_of F1).
Local Notation bytes F k := (fun pos => mem_bytes F (view_allocation (desc k)) pos).
Definition E1 : runtime_environment := senv (seg_value dims tid blk G ld) env0 (gru_seg1_ids dims).

(** The start of each block phase. *)
Definition start0 := initial_thread_control (phase_body (rnn_spec dims) (counted_phase_op Index64) G) env0.
Definition start1 := ThreadRunning ReturnExit [] (step_at (rnn_spec dims) (S (length (s_phase1 dims)))) E1 FinishThread.
Definition start2 := ThreadRunning ReturnExit [] (step_at (rnn_spec dims) (seg3_index dims)) E1 FinishThread.
Definition start3 := ThreadRunning ReturnExit [] (step_at (rnn_spec dims) (seg4_index dims)) E1 FinishThread.

(** The words the phases use. *)
Definition w_bias : Z := bword (seg_value dims tid blk G ld id_abias).
Definition w_gx : Z := bword (s_agx dims tid blk G ld).
Definition w_bgx : Z := bword (s_bgx dims tid blk G ld).

(** The events of each block phase. *)
Definition events0 := prologue_events dims cfg limits launch (desc id_whh) (desc id_bhh) (dom id_whh) (dom id_bhh)
    (base id_whh) (base id_bhh) (bytes M0 id_whh) (bytes M0 id_bhh) ++
  gru_seg1_events dims cfg limits launch ld G (desc id_gx) (desc id_h0) (desc id_out) (desc id_hs)
    (dom id_gx) (dom id_h0) (dom id_out) (dom id_hs)
    (base id_gx) (base id_h0) (base id_out) (base id_hs)
    (bytes M0 id_gx) (bytes M0 id_h0) (bytes M0 id_out).
Definition events1 := seg2_events dims cfg limits launch ld (desc id_hs) (desc id_part) (dom id_hs) (dom id_part)
  (base id_hs) (base id_part) (bytes F1 id_hs).
Definition events2 := seg3_events dims cfg context tid w_bias w_gx (desc id_part) (desc id_act) (dom id_part) (dom id_act)
  (base id_part) (base id_act) (bytes F2 id_part).
Definition events3 := RnnGruSeg4.seg4_events dims cfg context tid blk w_bgx (v_trow dims blk G) (v_last dims G) (desc id_act) (desc id_out)
  (desc id_hs) (desc id_hn) (dom id_act) (dom id_out) (dom id_hs) (dom id_hn) (base id_act) (base id_out) (base id_hs)
  (base id_hn) (bytes F3 id_act) (bytes F3 id_hs (v_hpidx dims tid blk)).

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
  destruct (gru_seg1_phase_run dims Ok cfg limits launch checked Tid Blk2 ld env0 Fresh0 G HG M0
    (desc id_gx) (desc id_h0) (desc id_out) (desc id_hs)
    (ext id_gx) (ext id_h0) (ext id_out) (ext id_hs)
    (dom id_gx) (dom id_h0) (dom id_out) (dom id_hs)
    (base id_gx) (base id_h0) (base id_out) (base id_hs)
    (bytes M0 id_gx) (bytes M0 id_h0) (bytes M0 id_out)
    (Env id_gx ltac:(inv)) (ReadyR id_gx ltac:(inv) eq_refl)
    (fun pos R => readable_word _ _ _ (Inputs id_gx pos ltac:(inv) R)) (fun _ => eq_refl)
    (fun Pb => let R := range_bgx dims Ok dirs Dirs GXB GXT G HG _ _ Tid Blk Pb in conj (proj1 R) (Z.lt_le_trans _ _ _ (proj2 R) ExtGX))
    (fun Pa => let R := range_gx_geometry dims Ok dirs Dirs GXB GXT G HG _ _ Tid Blk Pa in conj (proj1 R) (Z.lt_le_trans _ _ _ (proj2 R) ExtGX))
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
    Gru (counted_phase_op Index64) eval_phase_op (pro_ids dims) (gru_pro_ext1 dims) (pro_ok dims) (pro_lanes dims)
    (fun t n Lt C => pro_fresh dims t n Lt (or_introl C))
    (fun x Hx => let A := pro_args dims x Hx in conj (proj1 A) (proj1 (proj2 A)))) as [s2 [Run2 Ev2]].
  exists (s1 ++ s2), (apply_writes M0 (gru_seg1_events dims cfg limits launch ld G (desc id_gx) (desc id_h0)
    (desc id_out) (desc id_hs) (dom id_gx) (dom id_h0) (dom id_out) (dom id_hs)
    (base id_gx) (base id_h0) (base id_out) (base id_hs)
    (bytes M0 id_gx) (bytes M0 id_h0) (bytes M0 id_out))); split.
  - apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _)); eexists; eexists; split; [exact Run1|].
    rewrite <- step_at_seg1; exact Run2.
  - rewrite run_events_app, Ev1, Ev2; reflexivity.
Qed.

Lemma E1_pro : forall x, In x (pro_ids dims) -> E1 x = Some (seg_value dims tid blk G ld x).
Proof. intros x Hx; apply gru_seg1_env_in; unfold gru_seg1_ids; apply in_or_app; left; exact Hx. Qed.
Lemma E1_env : forall x, ~ In x (gru_seg1_ids dims) -> E1 x = env0 x.
Proof. intros x Hx; unfold E1; apply senv_out; exact Hx. Qed.
Lemma E1_view : forall k, In k [id_out; id_hs; id_hn; id_part; id_act] -> E1 k = Some (FloatingMemrefBinding Binary32 (desc k)).
Proof.
  intros k Hk; rewrite E1_env; [apply Env; destruct Hk as [<-|[<-|[<-|[<-|[<-|[]]]]]]; inv|].
  intros Hin; pose proof (gru_seg1_args dims k Hin) as [A [Nhs C]]; pose proof (gru_seg1_not_act dims k Hin).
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
  { intros Dot b Hb; rewrite ExtPART; exact (range_pidx_geometry dims Ok dirs Dirs G HG _ _ Tid Blk Dot b Hb). }
  destruct (seg2_phase_run dims Ok cfg limits launch checked Tid Blk2 ld env0 Fresh0 G (bytes M0 id_whh) (fun _ => eq_refl) F1
    (desc id_hs) (desc id_part) (ext id_hs) (ext id_part) (dom id_hs) (dom id_part) (base id_hs) (base id_part) (bytes F1 id_hs)
    (Env id_hs ltac:(inv)) (view_at_headers _ _ _ _ _ _ _ _ _ _ (ReadyR id_hs ltac:(inv) eq_refl) Head1)
    (fun Dot b k Hb Hk => readable_word _ _ _ (Words1 Dot b k Hb Hk)) (fun _ => eq_refl) RH
    (Env id_part ltac:(inv)) (view_at_headers _ _ _ _ _ _ _ _ _ _ (ReadyW id_part ltac:(inv) eq_refl) Head1) RP
    (gru_seg1_ids dims) (gru_seg1_ext dims) (gru_seg1_rows dims) (gru_seg1_ks dims) (gru_seg1_fresh dims) (gru_seg1_args dims)) as [steps [Run Ev]].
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
  { unfold E1; rewrite (gru_seg1_env_agx dims tid blk G ld env0 HG); unfold w_gx; rewrite <- Ex; reflexivity. }
  assert (Ekq : forall q, (q < rd_slices dims)%nat -> E1 (id_kq q) = Some (idx (z q))).
  { intros q Hq; rewrite E1_pro by (apply pro_kq; exact Hq); unfold id_kq; rewrite seg_fam_pro by lia; reflexivity. }
  assert (RP : v_pa dims tid = true -> forall q, (q < rd_slices dims)%nat -> 0 <= v_pbase dims tid + z q < ext id_part).
  { intros Pa q Hq; rewrite ExtPART; exact (range_pbase_geometry dims Ok dirs Dirs G HG _ _ Tid Blk Pa q Hq). }
  assert (RA : v_pa dims tid = true -> 0 <= tid < ext id_act).
  { intros Pa; rewrite ExtACT; eapply range_act_geometry;eauto. }
  assert (WP : forall pos, 0 <= pos < ext id_part -> word_at F2 (alloc id_part) pos (bytes F2 id_part pos)).
  { intros pos Pos; rewrite ExtPART in Pos; exact (readable_word _ _ _ (Words2 pos Pos)). }
  destruct (seg3_run dims Ok cfg context checked tid blk Tid Blk2 E1 w_bias w_gx (desc id_part) (desc id_act)
    ltac:(single id_pa) ltac:(single id_cand) ltac:(single id_pbase) Ekq ltac:(single id_tid)
    ltac:(rewrite E1_pro by (apply pro_ext1; cbn [In]; tauto); unfold id_fzero; rewrite seg_kid_pro by lia; reflexivity)
    Ebias Egx Vb Vx (E1_view id_part ltac:(cbn [In]; tauto)) (E1_view id_act ltac:(cbn [In]; tauto))
    (gru_seg1_fresh3 dims tid blk G ld env0 HG Fresh0) BodyT BodyF F2 (ext id_part) (ext id_act) (dom id_part) (dom id_act)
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
  assert (Lx : word_like cfg (s_bgx dims tid blk G ld)).
  { unfold s_bgx,s_bgld;destruct (v_pb dims tid);[left;eexists;reflexivity|right;reflexivity]. }
  destruct (like_valid _ _ Lx) as [Ex Vx].
  assert (Ebgx:E1 id_bgx=Some (wordb w_bgx)).
  { unfold E1;rewrite (gru_seg1_env_bgx dims tid blk G ld env0 HG);unfold w_bgx;rewrite <-Ex;reflexivity. }
  destruct (gru_seg1_env_trow dims Ok tid blk G ld env0 Tid Blk2 HG) as [Etrow Trow].
  assert (Ekg : forall g, (g < 3)%nat -> E1 (id_kg g) = Some (idx (z (g * rd_units dims * rd_batch dims)))).
  { intros g Hg; rewrite E1_pro by (apply gru_pro_kg;rewrite G3;exact Hg); unfold id_kg; rewrite seg_fam_pro by lia; reflexivity. }
  assert (WA : forall pos, 0 <= pos < ext id_act -> word_at F3 (alloc id_act) pos (bytes F3 id_act pos)).
  { intros pos Pos; rewrite ExtACT in Pos; exact (readable_word _ _ _ (Words3 pos Pos)). }
  assert (RA : v_pb dims tid = true -> forall g, (g < 3)%nat ->
    0 <= v_abase dims tid + z (g * (rd_units dims * rd_batch dims)) < ext id_act).
  { intros Pb g Hg; rewrite ExtACT; exact (range_abase_geometry dims Ok dirs Dirs G HG _ _ Tid Blk Pb g ltac:(rewrite G3;exact Hg)). }
  assert (RO : v_pb dims tid = true -> 0 <= v_trow dims blk G + v_ocol dims tid blk < ext id_out).
  { intros Pb; pose proof (range_outw dims Ok dirs Dirs OUTB OUTT G HG _ _ Tid Blk Pb); lia. }
  assert (RS:v_pb dims tid=true -> 0<=v_hpidx dims tid blk<ext id_hs).
  { intros Pb;destruct (hidden_transfer_cover dims Ok dirs Dirs G HG _ _ Tid Blk Pb) as (t & r & l & W & R & L & A & _ & _ & P).
    rewrite <-P;pose proof (range_hsi dims Ok dirs Dirs G HG t blk W Blk r l A L);lia. }
  assert (RHn : v_pb dims tid = true -> v_last dims G = true -> 0 <= v_cidx dims tid blk < ext id_hn).
  { intros Pb _; pose proof (range_cidx dims Ok dirs Dirs G HG _ _ Tid Blk Pb); lia. }
  destruct (RnnGruSeg4.seg4_run dims Ok Gru cfg context checked tid blk Tid Blk2 E1 w_bgx (v_trow dims blk G) (v_last dims G)
    (desc id_act) (desc id_out) (desc id_hs) (desc id_hn)
    ltac:(rewrite E1_pro by (apply pro_ext1; cbn [In]; tauto); unfold id_pb; rewrite seg_kid_pro by lia; reflexivity)
    ltac:(single id_abase) Ekg Ebgx Vx Etrow Trow ltac:(single id_ocol)
    ltac:(rewrite E1_pro by (apply pro_ext1; cbn [In]; tauto); unfold id_cidx; rewrite seg_kid_pro by lia; reflexivity)
    (gru_seg1_env_last dims tid blk G ld env0 HG)
    (E1_view id_act ltac:(cbn [In]; tauto)) (E1_view id_out ltac:(cbn [In]; tauto)) (E1_view id_hs ltac:(cbn [In]; tauto))
    ltac:(rewrite E1_pro by apply gru_pro_hp;unfold id_hpidx;rewrite seg_kid_pro by lia;reflexivity)
    (gru_hidden_fresh dims tid blk G ld env0 HG Fresh0) (E1_view id_hn ltac:(cbn [In]; tauto)) (gru_seg1_fresh4 dims tid blk G ld env0 HG Fresh0) BodyC F3
    (ext id_act) (ext id_out) (ext id_hs) (ext id_hn) (dom id_act) (dom id_out) (dom id_hs) (dom id_hn)
    (base id_act) (base id_out) (base id_hs) (base id_hn) (bytes F3 id_act) (bytes F3 id_hs (v_hpidx dims tid blk))
    (view_at_headers _ _ _ _ _ _ _ _ _ _ (ReadyR id_act ltac:(inv) eq_refl) Head3) WA RA
    (view_at_headers _ _ _ _ _ _ _ _ _ _ (ReadyW id_out ltac:(inv) eq_refl) Head3) RO
    (view_at_headers _ _ _ _ _ _ _ _ _ _ (ReadyR id_hs ltac:(inv) eq_refl) Head3) RS (fun Pb=>readable_word _ _ _ (Hidden3 Pb))
    (view_at_headers _ _ _ _ _ _ _ _ _ _ (ReadyW id_hn ltac:(inv) eq_refl) Head3) RHn) as [steps [Run Ev]].
  eexists; eexists; split; [exact Run|exact Ev].
Qed.
End Thread.
