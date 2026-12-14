(** * The phase plan of one phase launch of the persistent RNN kernel (milestones 7-8, LSTM)

    For the phase launch [phase_body (rnn_spec dims) (counted_phase_op Index64) G] started from a memory [M]:

    - [tf p b]: the frozen memory of block [b] at block phase [p] (the start memory with every earlier phase's
      writes of the block's lanes applied), computed from the explicit per-thread event lists
      [thread_events th p (tf p b)] of [RnnPhaseThread];
    - [frozen_ready]: the views of every frozen memory are those of [M], and the shared words a phase reads are
      initialized: every [hs] word a dot lane reads was stored in phase 0 by a transfer lane of the block, every
      [part] word in phase 1, every [act] word in phase 2 ([written_readable]);
    - [thread_phase]: each thread's run of block phase [p] from [tf p b] exists, stops at the next block
      barrier (site [p+1]) or finishes after phase 3, and its events are [thread_events];
    - the plan is [built_plan] with a fuel above every run's length ([fuel_exists]); [built_follows]: the
      computed plan's starts and frozen memories are the ones above;
    - [rnn_plan_valid]: the plan is a [phase_plan_valid] (footprints in [RnnFootLocal]).

    Hypotheses (the launch and its memory): [rnn_thread] for every thread (its context, ids, launch state, its
    views at the block's regions, the initialized input words, and from phase 1 on the [cn] / previous [out]
    words it reads), every (block, lane) present once ([Cover], [Unique]), checked contexts, the view extents
    and the gate / cell bodies' [body_ok]. *)

From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits ExecutionOutcome RuntimeTypes RuntimeBinding
  Structured StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents
  Trace Ordering AddressBinding FixedViews RankedLayout PhaseAdmission.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PlanBuild WordMemory WordCells ViewAccess PhaseViews.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases grid.GridCountedLoop grid.GridInit.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnRun2 RnnBody RnnIndex RnnEnv RnnSeg1 RnnSeg3 RnnSeg4
  RnnCheck RnnPhaseLayout RnnPhaseThread RnnPhaseCells RnnFootSlots RnnFootPairs.
From Kcert.Forms.rnn_persistent Require Import RnnSlotAccess.
Import ListNotations.
Open Scope Z_scope.

(** ** Generic facts *)
Lemma pool_events_in : forall select start pool index thread event,
  nth_error pool index = Some thread -> In event (select (start + index)%nat thread) -> In event (pool_events select start pool).
Proof.
  intros select start pool; revert start; induction pool as [|t pool IH]; intros start [|index] thread event Found Inside;
    cbn in Found; try discriminate; cbn [pool_events]; apply in_or_app.
  - injection Found as <-; rewrite Nat.add_0_r in Inside; left; exact Inside.
  - right; apply (IH (S start) index thread event Found); rewrite Nat.add_succ_r in Inside; exact Inside.
Qed.

(** A word store and the cells it writes. *)
Lemma store_cell_bytes : forall cfg owner id domain base pos value raw other offset,
  writes_cell (word_event owner WriteAccess id domain base pos value (flat_store_bytes cfg raw)) other offset = true ->
  exists b, nth_error (flat_store_bytes cfg raw) (Z.to_nat (offset - 4 * pos)) = Some b /\ byte_valid b.
Proof.
  intros cfg owner id domain base pos value raw other offset W.
  destruct (store_bytes_shape cfg raw) as [Len Valid].
  rewrite word_writes_cell in W by exact Len; rewrite !Bool.andb_true_iff, Z.leb_le, Z.ltb_lt in W.
  destruct W as [[_ Lo] Hi].
  destruct (nth_error (flat_store_bytes cfg raw) (Z.to_nat (offset - 4 * pos))) as [b|] eqn:N.
  - exists b; split; [reflexivity|]; rewrite Forall_forall in Valid; apply Valid; eapply nth_error_In; exact N.
  - apply nth_error_None in N; rewrite Len in N; lia.
Qed.

(** A word is initialized after a list of word stores that contains a store to it. *)
Theorem stored_readable : forall cfg memory events id pos owner domain base value raw,
  memory id <> None ->
  In (word_event owner WriteAccess id domain base pos value (flat_store_bytes cfg raw)) events ->
  (forall e, In e events -> event_mode e = WriteAccess -> exists o d b p v r,
     e = word_event o WriteAccess (event_allocation e) d b p v (flat_store_bytes cfg r)) ->
  readable (apply_writes memory events) id pos.
Proof.
  intros cfg memory events id pos owner domain base value raw Present Inside Stores.
  apply written_readable; [exact Present| |].
  - intros index Below Empty.
    assert (W : writes_cell (word_event owner WriteAccess id domain base pos value (flat_store_bytes cfg raw)) id
      (4 * pos + Z.of_nat index) = true).
    { rewrite word_writes_cell by exact (proj1 (store_bytes_shape cfg raw)); rewrite Nat.eqb_refl; cbn [andb].
      apply Bool.andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia. }
    assert (In (word_event owner WriteAccess id domain base pos value (flat_store_bytes cfg raw))
      (cell_writes id (4 * pos + Z.of_nat index) events)) as C by (apply filter_In; split; assumption).
    rewrite Empty in C; destruct C.
  - intros index e Below C; apply filter_In in C as [In_e W].
    assert (Mode : event_mode e = WriteAccess).
    { unfold writes_cell in W; apply Bool.andb_true_iff in W as [A _]; unfold access_writes in A.
      destruct (event_mode e); [discriminate|reflexivity]. }
    destruct (Stores e In_e Mode) as [o [d [b [p [v [r Shape]]]]]].
    rewrite Shape in W |- *; cbn [event_bytes event_offset word_event].
    exact (store_cell_bytes cfg o _ d b p v r _ _ W).
Qed.

Theorem phase_run_views' : forall P iw cfg context control memory steps next next_memory,
  phase_run iw cfg context control memory steps next next_memory ->
  phase_control_views P control -> phase_control_views P next.
Proof.
  intros P iw cfg context control memory steps next next_memory Run; induction Run; intros Views; [exact Views|].
  apply IHRun; eapply phase_step_thread_views; eassumption.
Qed.
Lemma flat_injective' : forall descriptor extent, flat_view descriptor extent -> descriptor_injective descriptor.
Proof.
  intros descriptor extent [_ [Offset [Extents Strides]]]; apply identity_descriptor_injective.
  unfold row_major_layout; rewrite Offset, Extents, Strides; split; reflexivity.
Qed.

(** ** The phase launch binds no new views *)
Lemma fold_views : forall l e, phase_fixed_views_region (fold_right RegionDo e l) =
  forallb phase_fixed_views_instruction l && phase_fixed_views_region e.
Proof. intros l e; induction l as [|i l IH]; [reflexivity|]; cbn; rewrite IH, Bool.andb_assoc; reflexivity. Qed.
Lemma forallb_flat_map_t : forall (A B : Type) (f : B -> bool) (g : A -> list B) l,
  (forall x, forallb f (g x) = true) -> forallb f (flat_map g l) = true.
Proof. intros A B f g l H; induction l as [|x l IH]; [reflexivity|]; cbn; rewrite forallb_app, H, IH; reflexivity. Qed.
Lemma forallb_map_t : forall (A B : Type) (f : B -> bool) (g : A -> B) l,
  (forall x, f (g x) = true) -> forallb f (map g l) = true.
Proof. intros A B f g l H; induction l as [|x l IH]; [reflexivity|]; cbn; rewrite H, IH; reflexivity. Qed.
Ltac views_step :=
  match goal with
  | |- forallb _ (_ ++ _) = true => rewrite forallb_app; apply andb_true_intro; split
  | |- forallb _ (flat_map _ _) = true => apply forallb_flat_map_t; intros ?
  | |- forallb _ (map _ _) = true => apply forallb_map_t; intros ?
  | |- forallb ?f (?i :: ?l) = true => change (f i && forallb f l = true); apply andb_true_intro; split
  | |- forallb _ [] = true => reflexivity
  | |- phase_fixed_views_instruction (IfInstruction _ _ _ _ _) = true =>
      cbn [phase_fixed_views_instruction]; apply andb_true_intro; split
  | |- phase_fixed_views_region (block _ _) = true => unfold block; rewrite fold_views; apply andb_true_intro; split
  | |- phase_fixed_views_region (fold_right RegionDo _ _) = true => rewrite fold_views; apply andb_true_intro; split
  | |- phase_fixed_views_region (RegionEnd _ _) = true => reflexivity
  | |- phase_fixed_views_region (yield _) = true => reflexivity
  | |- phase_fixed_views_instruction _ = true => reflexivity
  end.
Lemma pure_views : forall l, forallb pure_instructionb l = true -> forallb phase_fixed_views_instruction l = true.
Proof. intros l; apply forallb_impl; intros [] H; try discriminate; reflexivity. Qed.
Theorem body_views : forall dims op G, rnn_bodies_ok dims = true ->
  phase_fixed_views_region (phase_body (rnn_spec dims) op G) = true.
Proof.
  intros dims op G Bodies; unfold rnn_bodies_ok in Bodies; apply andb_prop in Bodies as [B C]; apply andb_prop in B as [A1 A2].
  unfold phase_body, phase_at, phase_tail1, phase_tail2, phase_tail3, step_at, step_tail, prologue_list; rewrite !skipn_O.
  rewrite !fold_views; cbn [phase_fixed_views_region phase_fixed_views_instruction rnn_spec persistent_prologue persistent_segment].
  rewrite fold_views; unfold phase_instruction; cbn [phase_fixed_views_instruction phase_fixed_views_region andb]; rewrite Bool.andb_true_r; apply andb_true_intro; split.
  - unfold r_prologue, p_identities, p_constants, p_block, p_dot, p_gate, p_cell, p_rows, p_round, p_weights, p_bias,
      guarded_load, i_opc, i_cmpc; repeat views_step.
  - unfold r_segment, s_phase1, s_time, s_gx, s_carry, s_round_load, s_round_store, s_phase2, s_chain_step, s_phase3,
      s_reduce_step, s_gate_body, s_phase4, s_gate_load, guarded_load, guarded, i_opc;
      destruct (rd_lstm dims); repeat views_step; try (apply pure_views; assumption).
Qed.


Lemma list_bound : forall (A : Type) (l : list A) (P : nat -> A -> nat -> Prop),
  (forall i x n m, P i x n -> (n <= m)%nat -> P i x m) ->
  (forall i x, nth_error l i = Some x -> exists n, P i x n) ->
  exists n, forall i x, nth_error l i = Some x -> P i x n.
Proof.
  intros A l; induction l as [|a l IH]; intros P Mono Each; [exists 0%nat; intros [|i] x F; discriminate|].
  destruct (Each 0%nat a eq_refl) as [n0 P0].
  destruct (IH (fun i x n => P (S i) x n) (fun i x n m H Le => Mono (S i) x n m H Le) (fun i x F => Each (S i) x F)) as [n1 P1].
  exists (Nat.max n0 n1); intros [|i] x F; cbn in F.
  - injection F as <-; apply (Mono _ _ n0); [exact P0|lia].
  - apply (Mono _ _ n1); [exact (P1 i x F)|lia].
Qed.

(** ** The launch *)
Section Plan.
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

(** What a launch thread is: a lane of a block of the launch, at the phase body's start, with the views of its
    block, the input words initialized, and the carried words it reads initialized (phases [G >= 1]). *)
Record rnn_thread (th : barrier_thread) : Prop := {
  rt_checked : check_execution_context Index64 (PhysicalContext limits (launch th)) = Returned tt;
  rt_tid : 0 <= tid_of th < NT;
  rt_blk : 0 <= blk_of th < D * HU;
  rt_block : block_of_thread th = Z.to_N (blk_of th);
  rt_state : thread_state (collective_thread th) = start0 dims G (env th);
  rt_fresh : launch_fresh (env th);
  rt_env : forall k, In k view_ids -> env th k = Some (FloatingMemrefBinding Binary32 (desc th k));
  rt_alloc : forall k, In k view_ids -> view_allocation (desc th k) = valloc (blk_of th) k;
  rt_placement : forall k, In k view_ids -> rnn_view_placement M (desc th k) (ext k) (dom (blk_of th) k) (base (blk_of th) k);
  rt_readyR : forall k, In k view_ids -> rnn_read_slot true k=true ->
    view_at Index64 cfg (owner th) ReadAccess M (desc th k) (ext k) (dom (blk_of th) k) (base (blk_of th) k);
  rt_readyW : forall k, In k written_ids -> rnn_write_slot true k=true ->
    view_at Index64 cfg (owner th) WriteAccess M (desc th k) (ext k) (dom (blk_of th) k) (base (blk_of th) k);
  rt_inputs : forall k pos, In k [id_whh; id_bhh; id_gx; id_h0; id_c0] -> 0 <= pos < ext k ->
    readable M (view_allocation (desc th k)) pos;
  rt_cn : v_pb dims (tid_of th) = true -> v_first G = false ->
    readable M (view_allocation (desc th id_cn)) (v_cidx dims (tid_of th) (blk_of th));
  rt_out : forall r l, (r < r_rounds dims)%nat -> (l < 4)%nat -> v_ok dims (tid_of th) r = true -> v_first G = false ->
    readable M (view_allocation (desc th id_out)) (v_oi dims (tid_of th) (blk_of th) G r l);
  rt_wait : collective_wait th = None /\ collective_generation th = 0%N;
}.
Hypothesis Pool : forall i th, nth_error threads i = Some th -> rnn_thread th.
Hypothesis Cover : forall b t, 0 <= b < D * HU -> 0 <= t < NT ->
  exists i th, nth_error threads i = Some th /\ blk_of th = b /\ tid_of th = t.
Hypothesis Unique : forall i j th th', nth_error threads i = Some th -> nth_error threads j = Some th' ->
  blk_of th = blk_of th' -> tid_of th = tid_of th' -> i = j.
Hypothesis Contexts : forall th, In th threads ->
  check_bound_launch_context limits (settings_shape settings) (launch th) = Returned tt.

Ltac inv := unfold view_ids, written_ids; cbn [In]; unfold_names; lia.

(** ** Events and frozen memories *)
Local Notation bN th := (block_of_thread th).
Definition ev0 th := events0 dims G cfg limits (launch th) (desc th) (dom (blk_of th)) (base (blk_of th)) M M.
Definition tf1 (b : N) : byte_memory :=
  apply_writes M (pool_events (fun _ th => if N.eqb (bN th) b then ev0 th else []) 0 threads).
Definition thread_events (th : barrier_thread) (p : nat) (F : byte_memory) : list byte_access_event :=
  match p with
  | O => events0 dims G cfg limits (launch th) (desc th) (dom (blk_of th)) (base (blk_of th)) M (tf1 (bN th))
  | 1%nat => events1 dims cfg limits (launch th) (desc th) (dom (blk_of th)) (base (blk_of th)) M (tf1 (bN th))
  | 2%nat => events2 dims G cfg limits (launch th) (desc th) (dom (blk_of th)) (base (blk_of th)) M (tf1 (bN th)) F
  | 3%nat => events3 dims G cfg limits (launch th) (desc th) (dom (blk_of th)) (base (blk_of th)) M (tf1 (bN th)) F
  | _ => []
  end.
Definition block_select (b : N) (p : nat) (F : byte_memory) := fun (_ : nat) th =>
  if N.eqb (bN th) b then thread_events th p F else [].
Fixpoint tf (p : nat) (b : N) : byte_memory :=
  match p with
  | O => M
  | S q => apply_writes (tf q b) (pool_events (block_select b q (tf q b)) 0 threads)
  end.
Definition start (th : barrier_thread) (p : nat) : thread_control :=
  match p with
  | O => start0 dims G (env th)
  | 1%nat => start1 dims G cfg (launch th) (env th) (desc th) M (tf1 (bN th))
  | 2%nat => start2 dims G cfg (launch th) (env th) (desc th) M (tf1 (bN th))
  | _ => start3 dims G cfg (launch th) (env th) (desc th) M (tf1 (bN th))
  end.

Lemma ev0_frozen : forall th F, events0 dims G cfg limits (launch th) (desc th) (dom (blk_of th)) (base (blk_of th)) M F = ev0 th.
Proof. intros; reflexivity. Qed.
Lemma tf_one : forall b, tf 1 b = tf1 b.
Proof.
  intros b; cbn [tf]; unfold tf1; f_equal; try (apply pool_events_ext; intros i th _; unfold block_select;
  destruct (N.eqb (bN th) b); [apply ev0_frozen|reflexivity]).
Qed.

Lemma tf_S : forall q b, tf (S q) b = apply_writes (tf q b) (pool_events (block_select b q (tf q b)) 0 threads).
Proof. reflexivity. Qed.
Lemma tf_headers : forall p b, memory_headers_equal M (tf p b).
Proof.
  induction p as [|p IH]; intros b; [intros id; reflexivity|].
  cbn [tf]; eapply memory_headers_equal_trans'; [apply IH|apply apply_writes_headers].
Qed.
Lemma block_member : forall b p F e, In e (pool_events (block_select b p F) 0 threads) ->
  exists i th, nth_error threads i = Some th /\ bN th = b /\ In e (thread_events th p F).
Proof.
  intros b p F e Inside; destruct (pool_events_member _ _ _ _ Inside) as [i [th [Found In_e]]].
  unfold block_select in In_e; destruct (N.eqb_spec (bN th) b) as [Eq|]; [|destruct In_e].
  exists i, th; split; [exact Found|split; [exact Eq|exact In_e]].
Qed.
Lemma ev0_member : forall b e, In e (pool_events (fun _ th => if N.eqb (bN th) b then ev0 th else []) 0 threads) ->
  exists i th, nth_error threads i = Some th /\ bN th = b /\ In e (ev0 th).
Proof.
  intros b e Inside; destruct (pool_events_member _ _ _ _ Inside) as [i [th [Found In_e]]].
  destruct (N.eqb_spec (bN th) b) as [Eq|]; [|destruct In_e].
  exists i, th; split; [exact Found|split; [exact Eq|exact In_e]].
Qed.

Section ThreadFacts.
Variables (i : nat) (th : barrier_thread).
Hypothesis Found : nth_error threads i = Some th.
Let R := Pool i th Found.
Local Notation Tid := (rt_tid th R).
Local Notation Blk := (rt_blk th R).
Local Notation sl p F e := (slot dims G cfg limits (launch th) (desc th) ext (dom (blk_of th)) (base (blk_of th)) p e).

Lemma slots_of : forall p F e, (p <= 3)%nat -> In e (thread_events th p F) -> sl p F e.
Proof.
  intros [|[|[|[|p]]]] F e Bound Inside; cbn [thread_events] in Inside; try lia.
  - exact (slots0 dims Ok dirs Dirs GXB GXT OUTB OUTT G HG cfg limits (launch th) Tid Blk (desc th) ext (dom (blk_of th))
      (base (blk_of th)) ExtW ExtB ExtGX ExtH0 ExtC0 ExtOUT ExtCN ExtHS M (tf1 (bN th)) e Inside).
  - exact (slots1 dims Ok dirs Dirs G HG cfg limits (launch th) Tid Blk (desc th) ext (dom (blk_of th)) (base (blk_of th))
      ExtHS ExtPART M (tf1 (bN th)) e Inside).
  - exact (slots2 dims Ok dirs Dirs G HG cfg limits (launch th) Tid Blk (desc th) ext (dom (blk_of th)) (base (blk_of th))
      ExtPART ExtACT M (tf1 (bN th)) F e Inside).
  - exact (slots3 dims Ok dirs Dirs OUTB OUTT G HG cfg limits (launch th) Tid Blk (desc th) ext (dom (blk_of th))
      (base (blk_of th)) ExtOUT ExtCN ExtHN ExtACT M (tf1 (bN th)) F e Inside).
Qed.
End ThreadFacts.

(** Every write of a block phase is a word store. *)
Lemma slot_store : forall p e th, slot dims G cfg limits (launch th) (desc th) ext (dom (blk_of th)) (base (blk_of th)) p e ->
  event_mode e = WriteAccess -> exists o d b q v r, e = word_event o WriteAccess (event_allocation e) d b q v (flat_store_bytes cfg r).
Proof.
  intros p e th [k [pos [mode [value [bytes [E [_ [_ [W _]]]]]]]]] Mode; subst e; cbn [event_mode word_event] in Mode; subst mode.
  destruct (W eq_refl) as [[raw ->] _]; do 6 eexists; reflexivity.
Qed.
Lemma block_stores : forall b p F, (p <= 3)%nat -> forall e, In e (pool_events (block_select b p F) 0 threads) ->
  event_mode e = WriteAccess -> exists o d bs q v r, e = word_event o WriteAccess (event_allocation e) d bs q v (flat_store_bytes cfg r).
Proof.
  intros b p F Bound e Inside Mode; destruct (block_member b p F e Inside) as [i [th [Found [_ In_e]]]].
  exact (slot_store p e th (slots_of i th Found p F e Bound In_e) Mode).
Qed.

Lemma present_of : forall th k, rnn_thread th -> In k view_ids -> M (view_allocation (desc th k)) <> None.
Proof.
  intros th k R Hk; destruct (rt_placement th R k Hk) as [a [Found _]]; rewrite Found; discriminate.
Qed.

(** ** The frozen memories hold the shared words each phase reads *)
Section Frozen.
Variables (i : nat) (th : barrier_thread).
Hypothesis Found : nth_error threads i = Some th.
Let R := Pool i th Found.
Local Notation Tid := (rt_tid th R).
Local Notation Blk := (rt_blk th R).

Lemma same_block_alloc : forall th' k, rnn_thread th' -> blk_of th' = blk_of th -> In k view_ids ->
  view_allocation (desc th' k) = view_allocation (desc th k).
Proof. intros th' k R' E Hk; rewrite (rt_alloc th' R' k Hk), (rt_alloc th R k Hk), E; reflexivity. Qed.
Lemma same_block_N : forall th', rnn_thread th' -> blk_of th' = blk_of th -> bN th' = bN th.
Proof. intros th' R' E; rewrite (rt_block th' R'), (rt_block th R), E; reflexivity. Qed.

Theorem frozen_hs : v_dot dims (tid_of th) = true -> forall b k, (b < r_br dims)%nat -> (k < r_ks dims)%nat ->
  readable (tf1 (bN th)) (view_allocation (desc th id_hs)) (s_hpos dims (tid_of th) b k).
Proof.
  intros Dot b k Hb Hk.
  destruct (hs_cover dims Ok dirs Dirs _ _ Tid Blk Dot b k Hb Hk) as [t' [r [l [T' [Hr [Hl [Okr E]]]]]]].
  destruct (Cover (blk_of th) t' Blk T') as [i' [th' [Found' [B' T'']]]].
  pose proof (Pool i' th' Found') as R'.
  rewrite <- T'' in Okr, E.
  destruct (writer0 dims dirs Dirs G HG cfg limits (launch th') (desc th') (dom (blk_of th')) (base (blk_of th')) M M r l Hr Hl Okr)
    as [e [value [raw [In_e Ee]]]].
  rewrite E, B', (same_block_alloc th' id_hs R' B' ltac:(inv)) in Ee; subst e.
  eapply (stored_readable cfg M _ _ _ _ _ _ _ _ (present_of th id_hs R ltac:(inv))).
  - apply (pool_events_in _ 0 threads i' th'); [exact Found'|cbn [Nat.add]].
    rewrite (same_block_N th' R' B'), N.eqb_refl; exact In_e.
  - intros e' Inside Mode; destruct (ev0_member _ _ Inside) as [i'' [th'' [Found'' [_ In_e']]]].
    exact (slot_store 0 e' th'' (slots_of i'' th'' Found'' 0 M e' ltac:(lia) In_e') Mode).
Qed.

Theorem frozen_part : forall pos, 0 <= pos < 4 * U * B * SL ->
  readable (tf 2 (bN th)) (view_allocation (desc th id_part)) pos.
Proof.
  intros pos Pos.
  destruct (part_cover dims Ok dirs Dirs _ _ Tid Blk pos Pos) as [t' [b [T' [Dot [Hb E]]]]].
  destruct (Cover (blk_of th) t' Blk T') as [i' [th' [Found' [B' T'']]]].
  pose proof (Pool i' th' Found') as R'.
  rewrite <- T'' in Dot, E.
  destruct (writer1 dims dirs Dirs G HG cfg limits (launch th') (desc th') (dom (blk_of th')) (base (blk_of th')) M (tf1 (bN th')) Dot b Hb)
    as [e [value [raw [In_e Ee]]]].
  rewrite E, B', (same_block_alloc th' id_part R' B' ltac:(inv)) in Ee; subst e.
  rewrite tf_S; eapply (stored_readable cfg _ _ _ _ _ _ _ _ _).
  - rewrite tf_one; apply apply_writes_present, (present_of th id_part R ltac:(inv)).
  - apply (pool_events_in _ 0 threads i' th'); [exact Found'|cbn [Nat.add]].
    unfold block_select; rewrite (same_block_N th' R' B'), N.eqb_refl; exact In_e.
  - exact (block_stores _ 1 _ ltac:(lia)).
Qed.

Theorem frozen_act : forall pos, 0 <= pos < 4 * U * B ->
  readable (tf 3 (bN th)) (view_allocation (desc th id_act)) pos.
Proof.
  intros pos Pos.
  assert (T' : 0 <= pos < NT) by (pose proof (dk_gate_threads _ Ok) as GT; apply Nat2Z.inj_le in GT;
    rewrite !Nat2Z.inj_mul in GT; fold z in GT; change (z 4) with 4 in GT; lia).
  destruct (Cover (blk_of th) pos Blk T') as [i' [th' [Found' [B' T'']]]].
  pose proof (Pool i' th' Found') as R'.
  assert (Pa : v_pa dims (tid_of th') = true).
  { rewrite T''; unfold v_pa; apply Z.ltb_lt; unfold r_gates; rewrite (dk_lstm _ Ok), !Nat2Z.inj_mul; fold z; change (z 4) with 4; lia. }
  destruct (writer2 dims G cfg limits (launch th') (desc th') (dom (blk_of th')) (base (blk_of th')) M (tf1 (bN th'))
    (tf 2 (bN th)) Pa) as [e [value [raw [In_e Ee]]]].
  rewrite T'', B', (same_block_alloc th' id_act R' B' ltac:(inv)) in Ee; subst e.
  rewrite tf_S; eapply (stored_readable cfg _ _ _ _ _ _ _ _ _).
  - rewrite tf_S, tf_one; apply apply_writes_present, apply_writes_present, (present_of th id_act R ltac:(inv)).
  - apply (pool_events_in _ 0 threads i' th'); [exact Found'|cbn [Nat.add]].
    unfold block_select; rewrite (same_block_N th' R' B'), N.eqb_refl; exact In_e.
  - exact (block_stores _ 2 _ ltac:(lia)).
Qed.
End Frozen.

(** ** Each thread's block phases *)
Definition E1_of (th : barrier_thread) := E1 dims G cfg (launch th) (env th) (desc th) M (tf1 (bN th)).
Definition phase_stop (th : barrier_thread) (p : nat) (stop : thread_control) : Prop :=
  match p with
  | 3%nat => stop = ThreadFinished
  | _ => exists following, stop = ThreadRunning ReturnExit [] (RegionDo (block_barrier (N.of_nat (S p))) following) (E1_of th) FinishThread /\
      start th (S p) = ThreadRunning ReturnExit [] following (E1_of th) FinishThread
  end.

Theorem thread_phase : forall i th p, nth_error threads i = Some th -> (p <= 3)%nat ->
  exists steps stop final, phase_run Index64 cfg (plan_context settings th) (start th p) (tf p (bN th)) steps stop final /\
    run_events steps = thread_events th p (tf p (bN th)) /\ phase_stop th p stop.
Proof.
  intros i th p Found Bound; pose proof (Pool i th Found) as R.
  pose proof (rt_checked th R) as Ck; pose proof (rt_tid th R) as Tid; pose proof (rt_blk th R) as Blk.
  unfold plan_context.
  destruct p as [|[|[|[|p]]]]; [| | | |lia].
  - destruct (phase0_run dims Ok dirs Dirs GXB GXT OUTB OUTT G HG cfg limits (launch th) Ck width Tid Blk (env th) (rt_fresh th R)
      (desc th) ext (dom (blk_of th)) (base (blk_of th)) (rt_env th R) M (rt_readyR th R) (rt_readyW th R) (rt_inputs th R)
      (rt_cn th R) (rt_out th R) ExtW ExtB ExtGX ExtH0 ExtC0 ExtOUT ExtCN ExtHS (tf1 (bN th))) as [steps [final [Run Ev]]].
    do 3 eexists; split; [exact Run|split; [exact Ev|]].
    eexists; split; [reflexivity|reflexivity].
  - destruct (phase1_run dims Ok dirs Dirs G HG cfg limits (launch th) Ck Tid Blk (env th) (rt_fresh th R)
      (desc th) ext (dom (blk_of th)) (base (blk_of th)) (rt_env th R) M (rt_readyR th R) (rt_readyW th R) ExtHS ExtPART
      (tf1 (bN th)) (eq_ind _ (fun F => memory_headers_equal M F) (tf_headers 1 (bN th)) _ (tf_one (bN th)))
      (frozen_hs i th Found)) as [steps [final [Run Ev]]].
    do 3 eexists; split; [rewrite tf_one; exact Run|split; [exact Ev|]].
    eexists; split; [reflexivity|reflexivity].
  - destruct (phase2_run dims Ok dirs Dirs G HG cfg limits (launch th) Ck Tid Blk (env th) (rt_fresh th R)
      (desc th) ext (dom (blk_of th)) (base (blk_of th)) (rt_env th R) M (rt_readyR th R) (rt_readyW th R) ExtPART ExtACT
      BodyT BodyF (tf1 (bN th)) (tf 2 (bN th)) (tf_headers 2 (bN th)) (frozen_part i th Found)) as [steps [final [Run Ev]]].
    do 3 eexists; split; [exact Run|split; [exact Ev|]].
    eexists; split; [reflexivity|reflexivity].
  - destruct (phase3_run dims Ok dirs Dirs OUTB OUTT G HG cfg limits (launch th) Ck Tid Blk (env th) (rt_fresh th R)
      (desc th) ext (dom (blk_of th)) (base (blk_of th)) (rt_env th R) M (rt_readyR th R) (rt_readyW th R) (rt_cn th R) (rt_out th R)
      ExtOUT ExtCN ExtHN ExtACT BodyC (tf1 (bN th)) (tf 3 (bN th)) (tf_headers 3 (bN th)) (frozen_act i th Found))
      as [steps [final [Run Ev]]].
    do 3 eexists; split; [exact Run|split; [exact Ev|reflexivity]].
Qed.

Lemma stop_at : forall th p stop, phase_stop th p stop -> at_stop stop = true.
Proof.
  intros th [|[|[|[|p]]]] stop S; unfold phase_stop in S; [destruct S as [f [-> _]]|destruct S as [f [-> _]]
    |destruct S as [f [-> _]]|rewrite S|destruct S as [f [-> _]]]; reflexivity.
Qed.

Theorem fuel_exists : exists fuel, forall i th, nth_error threads i = Some th -> forall p, (p <= 3)%nat ->
  exists steps stop final, phase_run Index64 cfg (plan_context settings th) (start th p) (tf p (bN th)) steps stop final /\
    run_events steps = thread_events th p (tf p (bN th)) /\ phase_stop th p stop /\ (length steps <= fuel)%nat.
Proof.
  apply (list_bound _ threads (fun i th fuel => forall p, (p <= 3)%nat ->
    exists steps stop final, phase_run Index64 cfg (plan_context settings th) (start th p) (tf p (bN th)) steps stop final /\
      run_events steps = thread_events th p (tf p (bN th)) /\ phase_stop th p stop /\ (length steps <= fuel)%nat)).
  - intros i x n m Pn Le p Bound; destruct (Pn p Bound) as [steps [stop [final [A [B [C D]]]]]].
    exists steps, stop, final; repeat split; [exact A|exact B|exact C|lia].
  - intros i th Found.
    destruct (thread_phase i th 0 Found ltac:(lia)) as [s0 [t0 [f0 [A0 [B0 C0]]]]].
    destruct (thread_phase i th 1 Found ltac:(lia)) as [s1 [t1 [f1 [A1 [B1 C1]]]]].
    destruct (thread_phase i th 2 Found ltac:(lia)) as [s2 [t2 [f2 [A2 [B2 C2]]]]].
    destruct (thread_phase i th 3 Found ltac:(lia)) as [s3 [t3 [f3 [A3 [B3 C3]]]]].
    exists (Nat.max (length s0) (Nat.max (length s1) (Nat.max (length s2) (length s3)))).
    intros [|[|[|[|p]]]] Bound; [exists s0, t0, f0|exists s1, t1, f1|exists s2, t2, f2|exists s3, t3, f3|lia];
      repeat split; try assumption; lia.
Qed.

(** ** The plan computed from the runs *)
Section Built.
Variable fuel : nat.
Hypothesis Fuel : forall i th, nth_error threads i = Some th -> forall p, (p <= 3)%nat ->
  exists steps stop final, phase_run Index64 cfg (plan_context settings th) (start th p) (tf p (bN th)) steps stop final /\
    run_events steps = thread_events th p (tf p (bN th)) /\ phase_stop th p stop /\ (length steps <= fuel)%nat.

Definition rnn_plan : phase_plan := built_plan settings threads M fuel (fun _ => 3%nat) (fun _ p => N.of_nat (S p)) (fun _ _ => []).
Local Notation built p := (PlanBuild.built settings threads M fuel p).
Local Notation result p i := (run_result settings threads fuel (fst (built p)) (snd (built p)) i).

Theorem built_follows : forall p, (p <= 3)%nat ->
  (forall i th, nth_error threads i = Some th -> fst (built p) i = start th p) /\ (forall b, snd (built p) b = tf p b).
Proof.
  induction p as [|p IH]; intros Bound.
  - split; [|intros b; reflexivity].
    intros i th Found; cbn [PlanBuild.built fst]; unfold initial_at, thread_at; rewrite Found.
    exact (rt_state th (Pool i th Found)).
  - destruct (IH ltac:(lia)) as [Starts Frozens].
    assert (Res : forall i th, nth_error threads i = Some th -> exists steps stop final, result p i = Some (steps, stop, final) /\
      run_events steps = thread_events th p (tf p (bN th)) /\ phase_stop th p stop).
    { intros i th Found; destruct (Fuel i th Found p ltac:(lia)) as [steps [stop [final [Run [Ev [St Len]]]]]].
      exists steps, stop, final; split; [|split; assumption].
      unfold run_result; rewrite (context_at_found settings threads _ _ Found), (block_at_found threads _ _ Found).
      rewrite (Starts i th Found), (Frozens (bN th)); apply run_to_stop_complete;
        [rewrite width; exact Run|exact (stop_at th p stop St)|exact Len]. }
    split.
    + intros i th Found; destruct (Res i th Found) as [steps [stop [final [Rr [_ St]]]]].
      cbn [PlanBuild.built]; destruct (built p) as [starts frozens] eqn:Bp; cbn [fst].
      cbn [fst snd] in Rr; rewrite Rr; cbn [result_stop].
      destruct p as [|[|[|p]]]; [| | |lia]; destruct St as [following [-> Next]]; cbn [resume_after]; rewrite <- Next; reflexivity.
    + intros b; cbn [PlanBuild.built]; destruct (built p) as [starts frozens] eqn:Bp; cbn [snd].
      cbn [fst snd] in Frozens, Res; rewrite (Frozens b), tf_S; f_equal.
      unfold built_events; apply pool_events_ext; intros i th Found; cbn [Nat.add]; unfold block_select.
      destruct (N.eqb_spec (bN th) b) as [Eq|]; [|reflexivity].
      destruct (Res i th Found) as [steps [stop [final [Rr [Ev _]]]]]; rewrite Rr; cbn [result_steps]; rewrite Ev, Eq; reflexivity.
Qed.

Lemma built_thread : forall i th p, nth_error threads i = Some th -> (p <= 3)%nat ->
  built_start settings threads M fuel i p = start th p /\ built_frozen settings threads M fuel (bN th) p = tf p (bN th) /\
  exists steps stop final, result p i = Some (steps, stop, final) /\
    phase_run Index64 cfg (plan_context settings th) (start th p) (tf p (bN th)) steps stop final /\
    run_events steps = thread_events th p (tf p (bN th)) /\ phase_stop th p stop.
Proof.
  intros i th p Found Bound; destruct (built_follows p Bound) as [Starts Frozens].
  split; [exact (Starts i th Found)|split; [exact (Frozens (bN th))|]].
  destruct (Fuel i th Found p Bound) as [steps [stop [final [Run [Ev [St Len]]]]]].
  exists steps, stop, final; split; [|split; [exact Run|split; assumption]].
  unfold run_result; rewrite (context_at_found settings threads _ _ Found), (block_at_found threads _ _ Found).
  rewrite (Starts i th Found), (Frozens (bN th)); apply run_to_stop_complete;
    [rewrite width; exact Run|exact (stop_at th p stop St)|exact Len].
Qed.
Lemma built_events_of : forall i th p, nth_error threads i = Some th -> (p <= 3)%nat ->
  run_events (built_steps settings threads M fuel i p) = thread_events th p (tf p (bN th)).
Proof.
  intros i th p Found Bound; destruct (built_thread i th p Found Bound) as [_ [_ [steps [stop [final [Rr [_ [Ev _]]]]]]]].
  unfold built_steps; rewrite Rr; exact Ev.
Qed.
End Built.

(** ** Views: the phase launch only uses the launch's flat views *)
Lemma start0_views : forall i th, nth_error threads i = Some th -> phase_control_views descriptor_injective (start th 0).
Proof.
  intros i th Found; pose proof (Pool i th Found) as R; cbn [start]; unfold start0, initial_thread_control.
  split; [exact (body_views dims _ G Bodies)|split; [|exact I]].
  intros id binding Bound.
  destruct (in_dec Nat.eq_dec id view_ids) as [V|NV].
  - rewrite (rt_env th R id V) in Bound; injection Bound as <-; cbn [binding_views].
    destruct (rt_placement th R id V) as [a [_ [_ [_ [Flat _]]]]]; exact (flat_injective' _ _ Flat).
  - rewrite (rt_fresh th R id) in Bound; [discriminate|].
    intros C; apply NV; unfold view_ids; cbn [In]; unfold_names; lia.
Qed.
Lemma views_layouts' : forall control, phase_control_views descriptor_injective control -> control_layouts control.
Proof.
  intros [expected types region env0 continuation|] Views; [|exact I].
  destruct Views as [_ [Env _]]; intros id descriptor Found; exact (Env id _ Found).
Qed.

Section Valid.
Variable fuel : nat.
Hypothesis Fuel : forall i th, nth_error threads i = Some th -> forall p, (p <= 3)%nat ->
  exists steps stop final, phase_run Index64 cfg (plan_context settings th) (start th p) (tf p (bN th)) steps stop final /\
    run_events steps = thread_events th p (tf p (bN th)) /\ phase_stop th p stop /\ (length steps <= fuel)%nat.
Hypothesis Apart : forall b1 b2 k1 k2 p1 p2, 0 <= b1 < D * HU -> 0 <= b2 < D * HU -> In k1 view_ids -> In k2 view_ids ->
  0 <= p1 < ext k1 -> 0 <= p2 < ext k2 -> (k1 <> k2 \/ (In k1 shared_ids /\ b1 <> b2)) -> dom b1 k1 = dom b2 k2 ->
  base b1 k1 + 4 * p1 + 4 <= base b2 k2 + 4 * p2 \/ base b2 k2 + 4 * p2 + 4 <= base b1 k1 + 4 * p1.
Hypothesis Global : forall b1 b2 k, 0 <= b1 < D * HU -> 0 <= b2 < D * HU -> In k global_ids ->
  dom b1 k = dom b2 k /\ base b1 k = base b2 k.

Lemma start_views : forall p i th, (p <= 3)%nat -> nth_error threads i = Some th ->
  phase_control_views descriptor_injective (start th p).
Proof.
  induction p as [|p IH]; intros i th Bound Found; [exact (start0_views i th Found)|].
  destruct (Fuel i th Found p ltac:(lia)) as [steps [stop [final [Run [_ [St _]]]]]].
  pose proof (phase_run_views' _ _ _ _ _ _ _ _ _ Run (IH i th ltac:(lia) Found)) as Views.
  assert (Lt : (p < 3)%nat) by lia.
  assert (Gen : forall following, phase_control_views descriptor_injective
      (ThreadRunning ReturnExit [] (RegionDo (block_barrier (N.of_nat (S p))) following) (E1_of th) FinishThread) ->
      phase_control_views descriptor_injective (ThreadRunning ReturnExit [] following (E1_of th) FinishThread)).
  { intros following [Region [Env Cont]]; cbn [phase_fixed_views_region] in Region.
    apply Bool.andb_true_iff in Region as [_ Following]; split; [exact Following|split; [exact Env|exact Cont]]. }
  destruct p as [|[|[|p]]]; [| | |lia]; destruct St as [following [Stop Next]]; rewrite Next; apply Gen; rewrite <- Stop; exact Views.
Qed.

Lemma blk_eq : forall i j th th', nth_error threads i = Some th -> nth_error threads j = Some th' -> bN th = bN th' ->
  blk_of th = blk_of th'.
Proof.
  intros i j th th' F F' E; pose proof (Pool i th F) as R; pose proof (Pool j th' F') as R'.
  rewrite (rt_block th R), (rt_block th' R') in E; pose proof (rt_blk th R); pose proof (rt_blk th' R'); lia.
Qed.

Theorem rnn_plan_valid : phase_plan_valid settings threads M (rnn_plan fuel).
Proof.
  split.
  - exact Contexts.
  - intros i th Found; split; [|exact (rt_wait th (Pool i th Found))].
    cbn [plan_start rnn_plan built_plan]; unfold built_start; cbn [PlanBuild.built fst]; unfold initial_at, thread_at; rewrite Found; reflexivity.
  - intros i th p Found Bound; cbn [plan_phases rnn_plan built_plan] in Bound.
    destruct (built_thread fuel Fuel i th p Found Bound) as [S [Fz [steps [stop [final [Rr [Run _]]]]]]].
    exists final; unfold rnn_plan; rewrite (built_frozen_agrees settings threads M fuel); cbn [plan_start plan_steps plan_stop built_plan].
    rewrite S, Fz; unfold built_steps, built_stop; rewrite Rr; cbn [result_steps result_stop]; rewrite width; exact Run.
  - intros i th p Found Bound; cbn [plan_phases plan_start plan_stop plan_site plan_loops rnn_plan built_plan] in *.
    destruct (built_thread fuel Fuel i th p Found ltac:(lia)) as [_ [_ [steps [stop [final [Rr [_ [_ St]]]]]]]].
    destruct (built_thread fuel Fuel i th (S p) Found ltac:(lia)) as [S1 _].
    unfold built_stop; rewrite Rr; cbn [result_stop]; rewrite S1.
    destruct p as [|[|[|p]]]; [| | |lia]; destruct St as [following [-> Next]];
      do 6 eexists; (split; [reflexivity|split; [reflexivity|split; [exact Next|split; reflexivity]]]).
  - intros i th Found; cbn [plan_phases plan_stop rnn_plan built_plan].
    destruct (built_thread fuel Fuel i th 3 Found ltac:(lia)) as [_ [_ [steps [stop [final [Rr [_ [_ St]]]]]]]].
    unfold built_stop; rewrite Rr; exact St.
  - intros first second left right p a b Diff Left Right Same Bound A B.
    cbn [plan_phases plan_steps rnn_plan built_plan] in *.
    rewrite (built_events_of fuel Fuel first left p Left Bound) in A.
    rewrite (built_events_of fuel Fuel second right p Right Bound) in B.
    pose proof (Pool first left Left) as RL; pose proof (Pool second right Right) as RR.
    pose proof (blk_eq first second left right Left Right Same) as Eb.
    apply (slots_local dims Ok dirs Dirs OUTB OUTT G HG cfg limits ext dom base Apart (launch left) (launch right) (desc left)
      (desc right) (rt_tid left RL) (rt_tid right RR) (rt_blk left RL) (rt_blk right RR) p a b Bound Eb).
    + intros Et; exact (Diff (Unique first second left right Left Right Eb Et)).
    + exact (slots_of first left Left p _ a Bound A).
    + exact (slots_of second right Right p _ b Bound B).
  - intros first second left right p other a b Left Right Diff Bound Other A B.
    cbn [plan_phases plan_steps rnn_plan built_plan] in *.
    rewrite (built_events_of fuel Fuel first left p Left Bound) in A.
    rewrite (built_events_of fuel Fuel second right other Right Other) in B.
    pose proof (Pool first left Left) as RL; pose proof (Pool second right Right) as RR.
    apply (slots_cross dims Ok dirs Dirs OUTB OUTT G HG cfg limits ext dom base Apart Global (launch left) (launch right)
      (desc left) (desc right) (rt_tid left RL) (rt_tid right RR) (rt_blk left RL) (rt_blk right RR) p other a b Bound Other).
    + intros Eb; apply Diff; rewrite (rt_block left RL), (rt_block right RR), Eb; reflexivity.
    + exact (slots_of first left Left p _ a Bound A).
    + exact (slots_of second right Right other _ b Other B).
  - intros i th p steps rest control control_memory Found Bound Split Run.
    cbn [plan_phases plan_start rnn_plan built_plan] in *.
    destruct (built_thread fuel Fuel i th p Found Bound) as [S _]; rewrite S in Run.
    exact (views_layouts' _ (phase_run_views' _ _ _ _ _ _ _ _ _ Run (start_views p i th Bound Found))).
Qed.
End Valid.

(** ** The plan of the phase launch *)
Theorem rnn_phase_plan :
  (forall b1 b2 k1 k2 p1 p2, 0 <= b1 < D * HU -> 0 <= b2 < D * HU -> In k1 view_ids -> In k2 view_ids ->
    0 <= p1 < ext k1 -> 0 <= p2 < ext k2 -> (k1 <> k2 \/ (In k1 shared_ids /\ b1 <> b2)) -> dom b1 k1 = dom b2 k2 ->
    base b1 k1 + 4 * p1 + 4 <= base b2 k2 + 4 * p2 \/ base b2 k2 + 4 * p2 + 4 <= base b1 k1 + 4 * p1) ->
  (forall b1 b2 k, 0 <= b1 < D * HU -> 0 <= b2 < D * HU -> In k global_ids -> dom b1 k = dom b2 k /\ base b1 k = base b2 k) ->
  exists fuel, phase_plan_valid settings threads M (rnn_plan fuel) /\
    forall i th p, nth_error threads i = Some th -> (p <= 3)%nat ->
      run_events (plan_steps (rnn_plan fuel) i p) = thread_events th p (tf p (bN th)).
Proof.
  intros Apart Global; destruct fuel_exists as [fuel Fuel]; exists fuel; split.
  - exact (rnn_plan_valid fuel Fuel Apart Global).
  - intros i th p Found Bound; exact (built_events_of fuel Fuel i th p Found Bound).
Qed.
End Plan.
