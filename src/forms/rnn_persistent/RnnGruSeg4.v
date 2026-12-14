(** Final publication by a GRU cell thread, including its third-gate input and scratch hidden load. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingCompute FloatingOps
  ExecutionOutcome RuntimeTypes RuntimeBinding Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps ViewAccess WordMemory.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases.
From Kcert.Forms.row_scan_stage Require Import StagedThread.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnIndex RnnEnv RnnRun2 RnnBody RnnSeg3 RnnSeg4.
Import ListNotations.
Open Scope Z_scope.

Section Gru.
#[local] Set Default Proof Using "All".
Variable dims : rnn_dims.
Hypothesis Ok : rnn_geometry_ok dims.
Hypothesis Gru:rd_lstm dims=false.
Variables (cfg : byte_memory_config) (context : thread_execution_context).
Hypothesis checked : check_execution_context Index64 context = Returned tt.
Local Notation hw := (config_hardware cfg).
Local Notation owner := (execution_access_context context).
Variables (tid blk : Z).
Hypothesis Tid : 0 <= tid < z (rd_threads dims).
Hypothesis Blk : 0 <= blk < 2 * z (rd_hidden dims / rd_units dims).
Local Notation pb := (v_pb dims tid).
Local Notation abase := (v_abase dims tid).
Local Notation ocol := (v_ocol dims tid blk).
Local Notation cidx := (v_cidx dims tid blk).
Local Notation UB := (rd_units dims * rd_batch dims)%nat.

(** The environment after barrier 3. [trow] is the out row of the step ([v_trow]), [last] the last-phase flag. *)
Variable env : runtime_environment.
Variables (gx trow : Z) (last : bool).
Variables (da dO ds dH : memref_descriptor).
Hypothesis Epb : env id_pb = Some (flagb pb).
Hypothesis Eabase : env id_abase = Some (idx abase).
Hypothesis Ekg : forall g, (g < 3)%nat -> env (id_kg g) = Some (idx (z (g * rd_units dims * rd_batch dims))).
Hypothesis Egx : env id_bgx = Some (wordb gx).
Hypothesis Vgx : word_valid gx.
Hypothesis Etrow : env id_trow = Some (idx trow).
Hypothesis Trow : 0 <= trow < 2^62.
Hypothesis Eocol : env id_ocol = Some (idx ocol).
Hypothesis Ecidx : env id_cidx = Some (idx cidx).
Hypothesis Elast : env id_last = Some (flagb last).
Hypothesis Eact : env id_act = Some (FloatingMemrefBinding Binary32 da).
Hypothesis Eout : env id_out = Some (FloatingMemrefBinding Binary32 dO).
Hypothesis Ehs : env id_hs = Some (FloatingMemrefBinding Binary32 ds).
Hypothesis Ehp : env id_hpidx = Some (idx (v_hpidx dims tid blk)).
Hypothesis FreshH : env id_hprev=None.
Hypothesis Ehn : env id_hn = Some (FloatingMemrefBinding Binary32 dH).
Hypothesis Fresh4 : forall r, (id_tag r = 80 \/ id_tag r = 81 \/ id_tag r = body_tag \/ r = id_oidx)%nat -> env r = None.
(** The cell body. *)
Definition cell_ins : list nat := map id_aval (seq 0 3) ++ [id_bgx;id_hprev].
Hypothesis BodyC : body_ok hw (rd_cell dims) cell_ins [rd_cell_h dims].

(** The frozen memory and the views. *)
Variable M : byte_memory.
Variables (eA eO es eH : Z) (domA domO doms domH : memory_domain) (baseA baseO bases baseH : Z) (bytesA : Z -> list Z) (hbytes:list Z).
Hypothesis ReadyA : view_at Index64 cfg owner ReadAccess M da eA domA baseA.
Hypothesis WordA : forall pos, 0 <= pos < eA -> word_at M (view_allocation da) pos (bytesA pos).
Hypothesis RangeA : pb = true -> forall g, (g < 3)%nat -> 0 <= abase + z (g * UB) < eA.
Hypothesis ReadyO : view_at Index64 cfg owner WriteAccess M dO eO domO baseO.
Hypothesis RangeO : pb = true -> 0 <= trow + ocol < eO.
Hypothesis ReadyS : view_at Index64 cfg owner ReadAccess M ds es doms bases.
Hypothesis RangeS : pb=true -> 0<=v_hpidx dims tid blk<es.
Hypothesis WordS : pb=true -> word_at M (view_allocation ds) (v_hpidx dims tid blk) hbytes.
Hypothesis ReadyH : view_at Index64 cfg owner WriteAccess M dH eH domH baseH.
Hypothesis RangeH : pb = true -> last = true -> 0 <= cidx < eH.

(** ** The words *)
Definition seg4_act (g : nat) : Z := load_word cfg (bytesA (abase + z (g * UB))).
Definition seg4_inputs : list (nat * Z) := combine cell_ins (map seg4_act (seq 0 3) ++ [gx;load_word cfg hbytes]).
Definition seg4_h : Z := bd_body_word hw (rd_cell dims) seg4_inputs (rd_cell_h dims).
Definition gru_hidden_event := word_event owner ReadAccess (view_allocation ds) doms bases (v_hpidx dims tid blk)
 (flat_load_value Index64 cfg hbytes) hbytes.

Definition seg4_read (g : nat) : byte_access_event :=
  word_event owner ReadAccess (view_allocation da) domA baseA (abase + z (g * UB))
    (flat_load_value Index64 cfg (bytesA (abase + z (g * UB)))) (bytesA (abase + z (g * UB))).
Definition seg4_write (d : memref_descriptor) dom base position raw : byte_access_event :=
  word_event owner WriteAccess (view_allocation d) dom base position (Bits (Integer W32) raw) (flat_store_bytes cfg raw).
Definition seg4_events : list byte_access_event :=
  if pb then flat_map (fun g => [seg4_read g]) (seq 0 3) ++ [gru_hidden_event] ++ [seg4_write dO domO baseO (trow + ocol) seg4_h] ++ (if last then [seg4_write dH domH baseH cidx seg4_h] else [])
  else [].
Definition seg4_mem_out : byte_memory := store_word M (view_allocation dO) (trow + ocol) (flat_store_bytes cfg seg4_h).
Definition seg4_memory : byte_memory :=
  if pb then (if last then store_word seg4_mem_out (view_allocation dH) cidx (flat_store_bytes cfg seg4_h) else seg4_mem_out) else M.

(** The values of the ids the sub-phase binds outside the cell body. *)
Definition v4 (id : nat) : runtime_binding :=
  if Nat.eqb (id_tag id) 80 then idx (abase + z (id_index id * UB))
  else if Nat.eqb (id_tag id) 81 then wordb (seg4_act (id_index id))
  else if Nat.eqb id id_oidx then idx (trow + ocol) else if Nat.eqb id id_hprev then wordb (load_word cfg hbytes) else wordb 0.
Lemma v4_80 : forall g, v4 (fam 80 g) = idx (abase + z (g * UB)).
Proof. intros g; unfold v4, fam; destruct (tagged_parts 80 g ltac:(lia)) as [-> ->]; reflexivity. Qed.
Lemma v4_81 : forall g, v4 (fam 81 g) = wordb (seg4_act g).
Proof. intros g; unfold v4, fam; destruct (tagged_parts 81 g ltac:(lia)) as [-> ->]; reflexivity. Qed.
Lemma v4_oidx : v4 id_oidx = idx (trow + ocol).
Proof. unfold v4, id_oidx; rewrite kid_tag; reflexivity. Qed.

Local Notation E := (senv v4 env).

Lemma fresh4_fam : forall f g, (f = 80 \/ f = 81)%nat -> env (fam f g) = None.
Proof. intros f g F; apply Fresh4; rewrite fam_tag by lia; lia. Qed.

(** One gate load. *)
Lemma gate_load_step : forall x, (x < 3)%nat -> pb = true -> exists steps,
  code_run Index64 cfg context YieldExit [] (s_gate_load x) (E ([] ++ gl_ids x)) M steps
    (E (([] ++ gl_ids x) ++ [fam 80 x; fam 81 x])) M /\ run_events steps = [seg4_read x].
Proof.
  intros x Hx Pb; cbn [app].
  pose proof (b_abase dims Ok tid blk Tid Blk) as Ba; pose proof (c_ub dims Ok tid blk Tid Blk) as Cu.
  pose proof (RangeA Pb x Hx) as Rx.
  unfold s_gate_load, r_aidx.
  eexists; split.
  - eapply run_cons_snoc.
    { eapply run_bin_at with (va := abase) (vb := z (x * rd_units dims * rd_batch dims));
        [exact checked| | |apply eval_index_add; [lia|unfold z; lia|rewrite modulus_value; unfold z in *; nia]| |notin4|apply fresh4_fam; lia].
      - rewrite senv_out by notin4; exact Eabase.
      - unfold id_kg; rewrite senv_out by notin4; exact (Ekg x Hx).
      - rewrite v4_80, Nat.mul_assoc; reflexivity. }
    eapply run_cons_snoc.
    { eapply run_load_at; [exact checked|exact ReadyA|exact Rx| | |exact (WordA _ Rx)| | |apply fresh4_fam; lia].
      - rewrite senv_out by notin4; exact Eact.
      - rewrite senv_in by inl4; apply f_equal, v4_80.
      - unfold id_aval; rewrite v4_81; unfold seg4_act; apply flat_load_word.
      - notin4. }
    rewrite <- !app_assoc; cbn [app]; apply code_run_nil.
  - reflexivity.
Qed.

Lemma seg4_valid : word_valid seg4_h.
Proof.
  destruct BodyC as [_ [_ [_ [_ [_ Ev]]]]].
  assert (Len : length (map seg4_act (seq 0 3) ++ [gx;load_word cfg hbytes]) = length cell_ins) by reflexivity.
  assert (Valid : forall w, In w (map seg4_act (seq 0 3) ++ [gx;load_word cfg hbytes]) -> word_valid w).
  { intros w Hw; apply in_app_or in Hw as [Hw|[<-|[<-|[]]]]; [apply in_map_iff in Hw as [g [<- _]]; apply load_word_valid|exact Vgx|apply load_word_valid]. }
  destruct (Ev _ Len Valid) as [penv' [Eval W]].
  unfold seg4_h,bd_body_word,seg4_inputs;rewrite Eval;unfold bd_word.
  destruct (W _ (or_introl eq_refl)) as [h [Wh Vh]];rewrite Wh;exact Vh.
Qed.

(** The guarded code of a cell thread. *)
Lemma seg4_inner : pb = true -> exists steps local,
  code_run Index64 cfg context YieldExit [] (flat_map s_gate_load (gate_list dims) ++ [LoadInstruction id_hprev id_hs [id_hpidx]] ++ rd_cell dims ++
     [i_bin Add id_oidx id_trow id_ocol; StoreInstruction id_out (rd_cell_h dims) [id_oidx]] ++
     [guarded id_last [StoreInstruction id_hn (rd_cell_h dims) [id_cidx]]])
    env M steps local seg4_memory /\ run_events steps = seg4_events.
Proof.
  intros Pb.
  unfold gate_list; unfold r_gates;rewrite Gru.
  destruct (run_flat_seq_ev v4 Index64 cfg context YieldExit [] env s_gate_load (fun g => [fam 80 g; fam 81 g])
    (fun g => [seg4_read g]) 0 3 [] M) as [s1 [Run1 Ev1]].
  { intros x Hx; rewrite Nat.sub_0_r; apply gate_load_step; [lia|exact Pb]. }
  fold (gl_ids 3) in Run1; cbn [app] in Run1; rewrite senv_nil in Run1.
  assert (ReadH:code_run Index64 cfg context YieldExit [] [LoadInstruction id_hprev id_hs [id_hpidx]]
     (E (gl_ids 3)) M [Some gru_hidden_event] (E (gl_ids 3++[id_hprev])) M).
  { eapply run_load_at;[exact checked|exact ReadyS|exact (RangeS Pb)| | |exact (WordS Pb)| |notin4|exact FreshH].
    - rewrite senv_out by notin4;exact Ehs.
    - rewrite senv_out by notin4;exact Ehp.
    - change (wordb (load_word cfg hbytes) = flat_load_binding Index64 cfg hbytes);apply flat_load_word. }
  (* the cell body *)
  pose proof BodyC as [_ [_ [_ [Tags [Outs _]]]]].
  assert (Ins : forall id w, In (id, w) seg4_inputs -> E (gl_ids 3++[id_hprev]) id = Some (wordb w)).
  { intros id w Hin; unfold seg4_inputs, cell_ins in Hin; cbn [seq map app combine] in Hin.
    destruct Hin as [Hin|[Hin|[Hin|[Hin|[Hin|[]]]]]]; injection Hin as <- <-;
      first [rewrite senv_in by (unfold id_aval, gl_ids; cbn [seq flat_map app]; inl4); unfold id_aval; rewrite v4_81; reflexivity
            |rewrite senv_out by (intros Hin;apply in_app_or in Hin as [Hin|[Hin|[]]];[notin_gl Hin|unfold_ids_in Hin;lia]); exact Egx
            |rewrite senv_in by (apply in_or_app;right;left;reflexivity);reflexivity]. }
  assert (Valid : forall w, In w (map seg4_act (seq 0 3) ++ [gx;load_word cfg hbytes]) -> word_valid w).
  { intros w Hw; apply in_app_or in Hw as [Hw|[<-|[<-|[]]]]; [apply in_map_iff in Hw as [g [<- _]]; apply load_word_valid|exact Vgx|apply load_word_valid]. }
  assert (Tag : forall r, id_tag r = body_tag -> E (gl_ids 3++[id_hprev]) r = None).
  { intros r Tr; rewrite senv_out; [apply Fresh4; tauto|].
    intros Hin;apply in_app_or in Hin as [Hin|[<-|[]]];[|unfold id_hprev in Tr;rewrite kid_tag in Tr;discriminate]; apply in_gl in Hin as [y [_ [E1|E1]]]; subst r; rewrite fam_tag in Tr by lia; discriminate. }
  destruct (body_run_ok cfg context checked YieldExit [] (rd_cell dims) cell_ins [rd_cell_h dims]
    (map seg4_act (seq 0 3) ++ [gx;load_word cfg hbytes]) (E (gl_ids 3++[id_hprev])) M BodyC eq_refl Valid Ins Tag) as [F [Run2 [Words Keep]]].
  fold seg4_inputs in Words.
  destruct (Words _ (or_introl eq_refl)) as [Fh _].
  fold seg4_h in Fh.
  pose proof seg4_valid as Vh.
  assert (NotRes : forall x, id_tag x <> body_tag -> ~ In x (bd_results (rd_cell dims))).
  { intros x Tx Hin; apply Tx, Tags, Hin. }
  assert (KeepE : forall x, id_tag x <> body_tag -> ~ In x (gl_ids 3++[id_hprev]) -> F x = env x).
  { intros x Tx Gx; rewrite Keep by (apply NotRes, Tx); apply senv_out, Gx. }
  assert (K8 : forall s, s<>221%nat -> F (kid s) = env (kid s)).
  { intros s Ne;apply KeepE;[rewrite kid_tag;discriminate|intros Hin;apply in_app_or in Hin as [Hin|[Hin|[]]];[notin_gl Hin|unfold_ids_in Hin;lia]]. }
  assert (Kv : forall v, (v < 8)%nat -> F v = env v).
  { intros v Hv; apply KeepE; [rewrite small_tag by lia; unfold body_tag; lia|intros Hin;apply in_app_or in Hin as [Hin|[Hin|[]]];[notin_gl Hin|unfold_ids_in Hin;lia]]. }
  (* the out index *)
  pose proof (b_ocol dims Ok tid blk Tid Blk) as Bo.
  assert (Run3 : code_run Index64 cfg context YieldExit [] [i_bin Add id_oidx id_trow id_ocol] (senv v4 F []) M [None]
      (senv v4 F ([] ++ [id_oidx])) M).
  { eapply run_bin_at with (va := trow) (vb := ocol);
      [exact checked| | |apply eval_index_add; [lia|lia|rewrite modulus_value; lia]|apply v4_oidx|intros []|].
    - rewrite senv_nil; unfold id_trow; rewrite K8 by lia; exact Etrow.
    - rewrite senv_nil; unfold id_ocol; rewrite K8 by lia; exact Eocol.
    - unfold id_oidx; rewrite K8 by lia; apply Fresh4; tauto. }
  cbn [app] in Run3; rewrite senv_nil in Run3.
  set (G := senv v4 F [id_oidx]).
  (* outputs are not the out index *)
  assert (OutNe : forall o, In o [rd_cell_h dims] -> o <> id_oidx).
  { intros o Ho Eo; subst o; apply Outs in Ho; apply in_app_or in Ho as [Ho|Ho].
    - unfold cell_ins in Ho; cbn [seq map app In] in Ho; repeat destruct Ho as [Ho|Ho]; try contradiction; unfold_ids_in Ho; lia.
    - apply Tags in Ho; unfold id_oidx in Ho; rewrite kid_tag in Ho; discriminate. }
  assert (Gh : G (rd_cell_h dims) = Some (wordb seg4_h)).
  { unfold G; rewrite senv_out; [exact Fh|intros [Hin|[]]; exact (OutNe _ (or_introl eq_refl) (eq_sym Hin))]. }
  assert (Gk : forall s, s <> 222%nat -> s<>221%nat -> G (kid s) = env (kid s)).
  { intros s Hs Ne; unfold G; rewrite senv_out; [apply K8,Ne|intros [Hin|[]]; unfold id_oidx, kid in Hin; lia]. }
  assert (Gv : forall v, (v < 8)%nat -> G v = env v).
  { intros v Hv; unfold G; rewrite senv_out; [apply Kv, Hv|intros [Hin|[]]; unfold id_oidx, kid in Hin; lia]. }
  (* the stores *)
  assert (Run4 := run_store_at cfg context checked YieldExit [] M G id_out (rd_cell_h dims) id_oidx dO eO domO baseO (trow + ocol)
    seg4_h ReadyO (RangeO Pb) Vh ltac:(rewrite Gv by (unfold id_out; lia); exact Eout)
    ltac:(unfold G; rewrite senv_in by (left; reflexivity); apply f_equal, v4_oidx) Gh).
  assert (Run6 : exists s6, code_run Index64 cfg context YieldExit [] [guarded id_last [StoreInstruction id_hn (rd_cell_h dims) [id_cidx]]]
      G seg4_mem_out s6 G (if last then store_word seg4_mem_out (view_allocation dH) cidx (flat_store_bytes cfg seg4_h) else seg4_mem_out) /\
      run_events s6 = if last then [seg4_write dH domH baseH cidx seg4_h] else []).
  { destruct last eqn:La.
    - eexists; split.
      { eapply run_guard_at with (fc := true); [exact checked|unfold id_last; rewrite Gk by lia; exact Elast| |discriminate].
        intros _; eapply run_store_at; [exact checked|exact (view_at_store _ _ _ _ _ _ _ _ _ _ _ _ ReadyH)
          |exact (RangeH Pb eq_refl)|exact Vh|rewrite Gv by (unfold id_hn; lia); exact Ehn|unfold id_cidx; rewrite Gk by lia; exact Ecidx|exact Gh]. }
      rewrite run_events_wrap; reflexivity.
    - exists [None; None]; split; [|reflexivity].
      eapply (run_guard_at cfg context checked YieldExit [] seg4_mem_out G id_last false _ [] G seg4_mem_out);
        [unfold id_last; rewrite Gk by lia; exact Elast|discriminate|intros _; split; reflexivity]. }
  destruct Run6 as [s6 [Run6 Ev6]].
  exists (s1 ++ [Some gru_hidden_event] ++ map (fun _ => None) (rd_cell dims) ++ ([None] ++ [Some (seg4_write dO domO baseO (trow + ocol) seg4_h)]) ++
    s6), G; split.
  - unfold seg4_memory; rewrite Pb.
    apply (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run1).
    apply (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ReadH).
    apply (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run2).
    apply (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (code_run_app _ _ _ _ _ [_] [_] _ _ _ _ _ _ _ _ Run3 Run4)).
    exact Run6.
  - unfold seg4_events; rewrite Pb, !run_events_app, Ev1, run_events_none, Ev6; reflexivity.
Qed.

(** ** Sub-phase 4 *)
Theorem seg4_code : forall expected types, exists steps,
  code_run Index64 cfg context expected types (s_phase4 dims) env M steps env seg4_memory /\ run_events steps = seg4_events.
Proof.
  intros expected types; unfold s_phase4; rewrite Gru.
  pose proof seg4_inner as Inner; pose proof (run_guard_at cfg context checked expected types M env id_pb) as Guard.
  pose proof Epb as Fpb.
  unfold seg4_memory, seg4_events in *; cbn [app] in Inner |- *.
  destruct pb eqn:Pb.
  - destruct (Inner eq_refl) as [steps [local [Run Ev]]].
    exists (None :: steps ++ [None]); split.
    + eapply (Guard true); [exact Fpb| |discriminate]; intros _; exact Run.
    + rewrite run_events_wrap; exact Ev.
  - exists [None; None]; split; [|reflexivity].
    eapply (Guard false _ [] env M); [exact Fpb|discriminate|].
    intros _; split; reflexivity.
Qed.

(** The same as a run of the phase launch, from after barrier 3 to the finished thread. *)
Theorem seg4_run : exists steps,
  phase_run Index64 cfg context (ThreadRunning ReturnExit [] (step_at (rnn_spec dims) (seg4_index dims)) env FinishThread) M steps
    ThreadFinished seg4_memory /\ run_events steps = seg4_events.
Proof.
  destruct (seg4_code ReturnExit []) as [steps [Run Ev]]; exists (steps ++ [None]); split.
  - apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _)); eexists _, _; split.
    + rewrite seg4_at; exact (Run _ FinishThread).
    + rewrite seg4_at_end; econstructor; [unfold step_thread; rewrite checked; reflexivity|reflexivity|constructor].
  - rewrite run_events_app, Ev; cbn; apply app_nil_r.
Qed.
End Gru.
