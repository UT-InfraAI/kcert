(** * Sub-phase 3 of the persistent RNN segment as one thread's run (milestone 7, LSTM)

    Role A (gate threads, [v_pa]: [tid < G*U*B]): the slice reduce [tot_{q+1} = tot_q + part[pbase + q]] from
    +0 over the [S] partials in shared [part], then [gh = tot_S + b_hh], the gate body ([rd_act] of the
    candidate flag [v_cand]) on [gh] and the thread's gx word, and the store of the activation to shared
    [act[tid]]. Other threads skip the guard.

    [seg3_code]: from any environment [env] that binds the inputs of the sub-phase (the role flags and index
    values of [RnnIndex], the b_hh and gx words, the views) and nothing the sub-phase binds, and from any
    memory [M] (the frozen memory after barrier 2), the sub-phase is a code run back to [env] (its bindings
    are local to the guard) with memory [seg3_memory] and events exactly [seg3_events]: the [S] partial reads
    and the one [act] write ([] for a non-gate thread). Its words are [seg3_part] (the partials read),
    [seg3_tot] (the reduce, M10's [rn_gh] order: [gt_binary_word ComputeAdd]), [seg3_gh] and [seg3_act]
    ([bd_body_word] of the gate body on [(id_gh, gh); (id_agx, gx)], M10's [rn_gate_word] for the link of
    the HANDOFF: [rg_gh = id_gh], [rg_gx = Some id_agx], [rg_out = rd_act_out]).

    [seg3_run]: the same as a [phase_run] of the phase launch, from the segment position after barrier 2 to
    the position of barrier 3 ([seg3_at_barrier]). *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingCompute FloatingOps
  ExecutionOutcome RuntimeTypes RuntimeBinding Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace OrderedTileGemm.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps ViewAccess WordMemory.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases.
From Kcert.Forms.row_scan_stage Require Import StagedThread.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnIndex RnnEnv RnnRun2 RnnBody.
Import ListNotations.
Open Scope Z_scope.

(** ** Positions in the segment *)
Lemma skipn_length_app : forall (A : Type) (a b : list A) n, skipn (length a + n) (a ++ b) = skipn n b.
Proof. intros A a; induction a as [|x a IH]; intros b n; [reflexivity|exact (IH b n)]. Qed.

(** The index of sub-phase 3 in the segment. *)
Definition seg3_index (dims : rnn_dims) : nat := (length (s_phase1 dims) + 3)%nat.

Lemma skipn_seg3 : forall dims, skipn (seg3_index dims) (r_segment dims) = s_phase3 dims ++ [block_barrier 3] ++ s_phase4 dims.
Proof. intros dims; unfold seg3_index, r_segment; rewrite skipn_length_app; reflexivity. Qed.
Lemma skipn_seg3_barrier : forall dims, skipn (S (seg3_index dims)) (r_segment dims) = [block_barrier 3] ++ s_phase4 dims.
Proof.
  intros dims; unfold seg3_index, r_segment; rewrite <- Nat.add_succ_r, skipn_length_app; reflexivity.
Qed.

Section Positions.
Variables (dims : rnn_dims).
Lemma seg3_at : step_at (rnn_spec dims) (seg3_index dims) = fold_right RegionDo (step_at (rnn_spec dims) (S (seg3_index dims))) (s_phase3 dims).
Proof. unfold step_at; cbn [rnn_spec persistent_segment]; rewrite skipn_seg3, skipn_seg3_barrier; reflexivity. Qed.
(** At [S (seg3_index dims)] the thread waits at barrier 3. *)
Lemma seg3_at_barrier : step_at (rnn_spec dims) (S (seg3_index dims)) =
  RegionDo (block_barrier 3) (step_at (rnn_spec dims) (S (S (seg3_index dims)))).
Proof.
  unfold step_at; cbn [rnn_spec persistent_segment]; rewrite skipn_seg3_barrier.
  unfold seg3_index, r_segment; rewrite <- !Nat.add_succ_r, skipn_length_app; reflexivity.
Qed.
End Positions.

(** ** The reduce ids *)
Definition red_ids (n : nat) : list nat := flat_map (fun q => [fam 70 q; fam 71 q; fam 72 (S q)]) (seq 0 n).
Lemma in_red : forall n id, In id (red_ids n) -> exists y, (y < n)%nat /\ (id = fam 70 y \/ id = fam 71 y \/ id = fam 72 (S y)).
Proof.
  intros n id Inside; unfold red_ids in Inside; apply in_flat_map in Inside as [y [Hy Inside]]; apply in_seq in Hy.
  exists y; split; [lia|]; destruct Inside as [E|[E|[E|[]]]]; auto.
Qed.
Lemma red_ids_S : forall n, red_ids (S n) = red_ids n ++ [fam 70 n; fam 71 n; fam 72 (S n)].
Proof. intros n; unfold red_ids; rewrite seq_S, flat_map_app; cbn [flat_map]; rewrite app_nil_r; reflexivity. Qed.

Ltac notin_red H := match type of H with
  | In _ (_ ++ _) => apply in_app_or in H; destruct H as [H|H]; notin_red H
  | In _ (red_ids _) => let y := fresh "y" in let Hy := fresh "Hy" in let E := fresh "E" in
      apply in_red in H; destruct H as [y [Hy [E|[E|E]]]]; unfold_ids_in E; unfold fam in E; lia
  | In _ (_ :: _) => let E := fresh "E" in destruct H as [E|H]; [unfold_ids_in E; unfold fam in E; lia|notin_red H]
  | In _ [] => destruct H
  end.
Ltac notin3 := let H := fresh "Hin" in intro H; notin_red H.
Ltac inl := match goal with
  | |- In _ (_ ++ _) => apply in_or_app; first [left; inl|right; inl]
  | |- In _ (_ :: _) => first [left; reflexivity|right; inl]
  end.

Lemma red_last : forall n, (0 < n)%nat -> In (fam 72 n) (red_ids n).
Proof. intros [|n] Pos; [lia|]; rewrite red_ids_S; inl. Qed.

Section Seg3.
#[local] Set Default Proof Using "All".
Variable dims : rnn_dims.
Hypothesis Ok : rnn_geometry_ok dims.
Variables (cfg : byte_memory_config) (context : thread_execution_context).
Hypothesis checked : check_execution_context Index64 context = Returned tt.
Local Notation hw := (config_hardware cfg).
Local Notation owner := (execution_access_context context).
Variables (tid blk : Z).
Hypothesis Tid : 0 <= tid < z (rd_threads dims).
Hypothesis Blk : 0 <= blk < 2 * z (rd_hidden dims / rd_units dims).
Local Notation SL := (rd_slices dims).
Local Notation pa := (v_pa dims tid).
Local Notation cand := (v_cand dims tid).
Local Notation pbase := (v_pbase dims tid).

(** The environment after barrier 2. *)
Variable env : runtime_environment.
Variables (wb wx : Z).          (* the thread's b_hh and gx words *)
Variables (dp da : memref_descriptor).
Hypothesis Epa : env id_pa = Some (flagb pa).
Hypothesis Ecand : env id_cand = Some (flagb cand).
Hypothesis Epbase : env id_pbase = Some (idx pbase).
Hypothesis Ekq : forall q, (q < SL)%nat -> env (id_kq q) = Some (idx (z q)).
Hypothesis Etid : env id_tid = Some (idx tid).
Hypothesis Ezero : env id_fzero = Some (wordb 0).
Hypothesis Ebias : env id_abias = Some (wordb wb).
Hypothesis Egx : env id_agx = Some (wordb wx).
Hypothesis Vb : word_valid wb.
Hypothesis Vx : word_valid wx.
Hypothesis Epart : env id_part = Some (FloatingMemrefBinding Binary32 dp).
Hypothesis Eact : env id_act = Some (FloatingMemrefBinding Binary32 da).
(** Nothing the sub-phase binds is bound yet. *)
Hypothesis Fresh3 : forall r, (id_tag r = 70 \/ id_tag r = 71 \/ id_tag r = 72 \/ id_tag r = body_tag \/ r = id_gh \/ r = id_a)%nat ->
  env r = None.
(** The gate bodies. *)
Hypothesis BodyT : body_ok hw (rd_act dims true) [id_gh; id_agx] [rd_act_out dims true].
Hypothesis BodyF : body_ok hw (rd_act dims false) [id_gh; id_agx] [rd_act_out dims false].

(** The frozen memory and the two shared views. *)
Variable M : byte_memory.
Variables (eP eA : Z) (domP domA : memory_domain) (baseP baseA : Z) (bytesP : Z -> list Z).
Hypothesis ReadyP : view_at Index64 cfg owner ReadAccess M dp eP domP baseP.
Hypothesis WordP : forall pos, 0 <= pos < eP -> word_at M (view_allocation dp) pos (bytesP pos).
Hypothesis RangeP : pa = true -> forall q, (q < SL)%nat -> 0 <= pbase + z q < eP.
Hypothesis ReadyA : view_at Index64 cfg owner WriteAccess M da eA domA baseA.
Hypothesis RangeA : pa = true -> 0 <= tid < eA.

(** ** The words *)
Definition seg3_part (q : nat) : Z := load_word cfg (bytesP (pbase + z q)).
Definition seg3_tot (n : nat) : Z := fold_left (fun acc q => gt_binary_word ComputeAdd acc (seg3_part q)) (seq 0 n) 0.
Definition seg3_gh : Z := gt_binary_word ComputeAdd (seg3_tot SL) wb.
Definition seg3_act : Z := bd_body_word hw (rd_act dims cand) (combine [id_gh; id_agx] [seg3_gh; wx]) (rd_act_out dims cand).

Definition seg3_read (q : nat) : byte_access_event :=
  word_event owner ReadAccess (view_allocation dp) domP baseP (pbase + z q) (flat_load_value Index64 cfg (bytesP (pbase + z q)))
    (bytesP (pbase + z q)).
Definition seg3_write : byte_access_event :=
  word_event owner WriteAccess (view_allocation da) domA baseA tid (Bits (Integer W32) seg3_act) (flat_store_bytes cfg seg3_act).
Definition seg3_events : list byte_access_event := if pa then flat_map (fun q => [seg3_read q]) (seq 0 SL) ++ [seg3_write] else [].
Definition seg3_memory : byte_memory := if pa then store_word M (view_allocation da) tid (flat_store_bytes cfg seg3_act) else M.

Lemma seg3_tot_S : forall n, seg3_tot (S n) = gt_binary_word ComputeAdd (seg3_tot n) (seg3_part n).
Proof. intros n; unfold seg3_tot; rewrite seq_S, fold_left_app; reflexivity. Qed.
Lemma seg3_tot_valid : forall n, word_valid (seg3_tot n).
Proof. intros [|n]; [unfold word_valid; cbn; lia|rewrite seg3_tot_S; apply add_word_valid]. Qed.

(** The values of the ids the sub-phase binds. *)
Definition v3 (id : nat) : runtime_binding :=
  if Nat.eqb (id_tag id) 70 then idx (pbase + z (id_index id))
  else if Nat.eqb (id_tag id) 71 then wordb (seg3_part (id_index id))
  else if Nat.eqb (id_tag id) 72 then wordb (seg3_tot (id_index id))
  else if Nat.eqb id id_gh then wordb seg3_gh
  else if Nat.eqb id id_a then wordb seg3_act else wordb 0.
Lemma v3_70 : forall q, v3 (fam 70 q) = idx (pbase + z q).
Proof. intros q; unfold v3, fam; destruct (tagged_parts 70 q ltac:(lia)) as [-> ->]; reflexivity. Qed.
Lemma v3_71 : forall q, v3 (fam 71 q) = wordb (seg3_part q).
Proof. intros q; unfold v3, fam; destruct (tagged_parts 71 q ltac:(lia)) as [-> ->]; reflexivity. Qed.
Lemma v3_72 : forall q, v3 (fam 72 q) = wordb (seg3_tot q).
Proof. intros q; unfold v3, fam; destruct (tagged_parts 72 q ltac:(lia)) as [-> ->]; reflexivity. Qed.
Lemma v3_gh : v3 id_gh = wordb seg3_gh.
Proof. unfold v3, id_gh; rewrite kid_tag; reflexivity. Qed.
Lemma v3_a : v3 id_a = wordb seg3_act.
Proof. unfold v3, id_a; rewrite kid_tag; reflexivity. Qed.

Local Notation E := (senv v3 env).

Lemma fresh_fam : forall f q, (f = 70 \/ f = 71 \/ f = 72)%nat -> env (fam f q) = None.
Proof. intros f q F; apply Fresh3; rewrite fam_tag by lia; lia. Qed.

(** One reduce step. *)
Lemma reduce_step : forall x, (x < SL)%nat -> pa = true -> exists steps,
  code_run Index64 cfg context YieldExit [] (s_reduce_step x) (E ([] ++ red_ids x)) M steps
    (E (([] ++ red_ids x) ++ [fam 70 x; fam 71 x; fam 72 (S x)])) M /\ run_events steps = [seg3_read x].
Proof.
  intros x Hx Pa; cbn [app].
  pose proof (b_pbase dims Ok tid blk Tid Blk) as Bp; pose proof (c_slices dims Ok tid blk Tid Blk) as Cs.
  pose proof (RangeP Pa x Hx) as Rx.
  unfold s_reduce_step, r_pidx3, r_pval; cbn [r_tot Nat.eqb].
  eexists; split.
  - eapply run_cons_snoc.
    { eapply run_bin_at with (va := pbase) (vb := z x); [exact checked| | |apply eval_index_add; [lia|unfold z; lia|rewrite modulus_value; unfold z in *; lia]|
        rewrite v3_70; reflexivity| |apply fresh_fam; lia].
      - rewrite senv_out by notin3; exact Epbase.
      - unfold id_kq; rewrite senv_out by notin3; exact (Ekq x Hx).
      - notin3. }
    eapply run_cons_snoc.
    { eapply run_load_at; [exact checked|exact ReadyP|exact Rx| | |exact (WordP _ Rx)| | |apply fresh_fam; lia].
      - rewrite senv_out by notin3; exact Epart.
      - rewrite senv_in by inl; apply f_equal, v3_70.
      - rewrite v3_71; unfold seg3_part; apply flat_load_word.
      - notin3. }
    eapply run_cons_snoc.
    { eapply run_float_at; [exact checked| |rewrite v3_72, seg3_tot_S; apply eval_add_word; [apply seg3_tot_valid|apply load_word_valid]
        | |apply fresh_fam; lia].
      - cbn [lookup_bindings].
        assert (Tot : E ((red_ids x ++ [fam 70 x]) ++ [fam 71 x]) (r_tot x) = Some (wordb (seg3_tot x))).
        { destruct x as [|x]; cbn [r_tot Nat.eqb].
          - rewrite senv_out by notin3; exact Ezero.
          - rewrite senv_in by (rewrite red_ids_S; inl).
            apply f_equal, v3_72. }
        rewrite Tot, senv_in by (apply in_or_app; right; left; reflexivity); rewrite v3_71; reflexivity.
      - notin3. }
    rewrite <- !app_assoc; cbn [app]; apply code_run_nil.
  - reflexivity.
Qed.

(** The guarded code of a gate thread. *)
Lemma seg3_inner : pa = true -> exists steps local,
  code_run Index64 cfg context YieldExit [] (flat_map s_reduce_step (slice_list dims) ++ [f_add id_gh (r_tot SL) id_abias; s_gate_body dims;
     StoreInstruction id_act id_a [id_tid]]) env M steps local seg3_memory /\ run_events steps = flat_map (fun q => [seg3_read q]) (seq 0 SL) ++ [seg3_write].
Proof.
  intros Pa.
  pose proof (c_slices dims Ok tid blk Tid Blk) as Cs.
  destruct (run_flat_seq_ev v3 Index64 cfg context YieldExit [] env s_reduce_step (fun q => [fam 70 q; fam 71 q; fam 72 (S q)])
    (fun q => [seg3_read q]) 0 SL [] M) as [s1 [Run1 Ev1]].
  { intros x Hx; rewrite Nat.sub_0_r; apply reduce_step; [lia|exact Pa]. }
  fold (red_ids SL) in Run1; cbn [app] in Run1; rewrite senv_nil in Run1.
  (* gh *)
  assert (SLpos : (0 < SL)%nat) by exact (dk_slices _ Ok).
  assert (Run2 : code_run Index64 cfg context YieldExit [] [f_add id_gh (r_tot SL) id_abias] (E (red_ids SL)) M [None]
      (E (red_ids SL ++ [id_gh])) M).
  { eapply run_float_at; [exact checked| |rewrite v3_gh; unfold seg3_gh; apply eval_add_word; [apply seg3_tot_valid|exact Vb]| |].
    - cbn [lookup_bindings].
      replace (r_tot SL) with (fam 72 SL) by (unfold r_tot; destruct (Nat.eqb_spec SL 0); [lia|reflexivity]).
      rewrite senv_in by (apply red_last; exact SLpos); rewrite v3_72.
      rewrite senv_out by notin3; rewrite Ebias; reflexivity.
    - notin3.
    - apply Fresh3; tauto. }
  (* the gate body *)
  assert (Run3 : exists s3, code_run Index64 cfg context YieldExit [] [s_gate_body dims] (E (red_ids SL ++ [id_gh])) M s3
      (E ((red_ids SL ++ [id_gh]) ++ [id_a])) M /\ run_events s3 = []).
  { assert (Body := fun c (B : body_ok hw (rd_act dims c) [id_gh; id_agx] [rd_act_out dims c]) =>
      body_run_ok cfg context checked YieldExit [f32] (rd_act dims c) [id_gh; id_agx] [rd_act_out dims c] [seg3_gh; wx]
        (E (red_ids SL ++ [id_gh])) M B eq_refl).
    assert (Ins : forall id w, In (id, w) (combine [id_gh; id_agx] [seg3_gh; wx]) -> E (red_ids SL ++ [id_gh]) id = Some (wordb w)).
    { intros id w [E1|[E1|[]]]; injection E1 as <- <-.
      - rewrite senv_in by inl; apply f_equal, v3_gh.
      - rewrite senv_out by notin3; exact Egx. }
    assert (Valid : forall w, In w [seg3_gh; wx] -> word_valid w) by (intros w [<-|[<-|[]]]; [apply add_word_valid|exact Vx]).
    assert (Tag : forall r, id_tag r = body_tag -> E (red_ids SL ++ [id_gh]) r = None).
    { intros r Tr; rewrite senv_out; [apply Fresh3; tauto|].
      intros Hin; apply in_app_or in Hin as [Hin|[Hin|[]]].
      - apply in_red in Hin as [y [_ [E1|[E1|E1]]]]; subst r; rewrite fam_tag in Tr by lia; discriminate.
      - subst r; unfold id_gh in Tr; rewrite kid_tag in Tr; discriminate. }
    destruct (Body cand ltac:(destruct cand; assumption) Valid Ins Tag) as [final [RunB [Outs _]]].
    destruct (Outs (rd_act_out dims cand) (or_introl eq_refl)) as [Out ValidOut].
    eexists; split; [|rewrite run_events_wrap; apply run_events_none].
    unfold s_gate_body; eapply run_choice_at with (fc := cand) (yielded := [rd_act_out dims cand]) (branch_env := final)
        (steps := map (fun _ => None) (rd_act dims cand));
      [exact checked| | | | | |].
    - rewrite senv_out by notin3; exact Ecand.
    - revert RunB; destruct cand; intros RunB; apply code_block_run; exact RunB.
    - cbn [lookup_bindings]; rewrite Out; cbn [bind_execution map]; rewrite v3_a; reflexivity.
    - cbn [map]; rewrite v3_a; unfold f32; cbn [runtime_arguments_check].
      apply (words_typed (fun _ => wordb seg3_act) [id_a]); intros x _; exists seg3_act; split; [apply word_validb, ValidOut|reflexivity].
    - repeat constructor; intros [].
    - intros r [<-|[]]; split; [notin3|apply Fresh3; tauto]. }
  destruct Run3 as [s3 [Run3 Ev3]].
  (* the store *)
  assert (ValidAct : word_valid seg3_act).
  { unfold seg3_act; destruct BodyT as [_ [_ [_ [_ [OutsT EvT]]]]]; destruct BodyF as [_ [_ [_ [_ [OutsF EvF]]]]].
    assert (Valid : forall w, In w [seg3_gh; wx] -> word_valid w) by (intros w [<-|[<-|[]]]; [apply add_word_valid|exact Vx]).
    destruct cand; [destruct (EvT [seg3_gh; wx] eq_refl Valid) as [penv' [Ev W]]|destruct (EvF [seg3_gh; wx] eq_refl Valid) as [penv' [Ev W]]];
      destruct (W _ (or_introl eq_refl)) as [w [Wo Vw]]; unfold bd_body_word; rewrite Ev; unfold bd_word; rewrite Wo; exact Vw. }
  assert (Run4 := run_store_at cfg context checked YieldExit [] M (E ((red_ids SL ++ [id_gh]) ++ [id_a])) id_act id_a id_tid da eA domA baseA
    tid seg3_act ReadyA (RangeA Pa) ValidAct).
  specialize (Run4 ltac:(rewrite senv_out by notin3; exact Eact) ltac:(rewrite senv_out by notin3; exact Etid)
    ltac:(rewrite senv_in by inl; apply f_equal, v3_a)).
  exists (s1 ++ [None] ++ s3 ++ [Some seg3_write]), (E ((red_ids SL ++ [id_gh]) ++ [id_a])); split.
  - unfold seg3_memory; rewrite Pa.
    apply (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run1).
    apply (code_run_app _ _ _ _ _ [_] _ _ _ _ _ _ _ _ _ Run2).
    apply (code_run_app _ _ _ _ _ [_] _ _ _ _ _ _ _ _ _ Run3).
    exact Run4.
  - rewrite !run_events_app, Ev1, Ev3; reflexivity.
Qed.

(** ** Sub-phase 3 *)
Theorem seg3_code : forall expected types, exists steps,
  code_run Index64 cfg context expected types (s_phase3 dims) env M steps env seg3_memory /\ run_events steps = seg3_events.
Proof.
  intros expected types; unfold s_phase3, seg3_events.
  pose proof seg3_inner as Inner; pose proof Epa as Fpa; pose proof (run_guard_at cfg context checked expected types M env id_pa) as Guard.
  unfold seg3_memory in *; destruct pa eqn:Pa.
  - destruct (Inner eq_refl) as [steps [local [Run Ev]]].
    exists (None :: steps ++ [None]); split.
    + eapply (Guard true); [exact Fpa|intros _; exact Run|discriminate].
    + rewrite run_events_wrap; exact Ev.
  - exists [None; None]; split; [|reflexivity].
    eapply (Guard false _ [] env M); [exact Fpa|discriminate|].
    intros _; split; reflexivity.
Qed.

(** The same as a run of the phase launch, from after barrier 2 to barrier 3. *)
Theorem seg3_run : exists steps,
  phase_run Index64 cfg context (ThreadRunning ReturnExit [] (step_at (rnn_spec dims) (seg3_index dims)) env FinishThread) M steps
    (ThreadRunning ReturnExit [] (step_at (rnn_spec dims) (S (seg3_index dims))) env FinishThread) seg3_memory /\
  run_events steps = seg3_events.
Proof.
  destruct (seg3_code ReturnExit []) as [steps [Run Ev]]; exists steps; split; [|exact Ev].
  rewrite seg3_at; exact (Run _ FinishThread).
Qed.
End Seg3.
