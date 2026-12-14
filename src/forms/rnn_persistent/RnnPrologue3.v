(** * The prologue of a phase launch of the persistent RNN kernel (milestone 7)

    [prologue_phase_run]: in every phase launch [phase_body (rnn_spec dims) phase_op G], a thread runs from its
    launch environment through the prologue and the three loop-bound constants to [phase_tail3 G] (the phase
    constant), with memory unchanged, its only events the W_hh / b_hh reads, and environment [prologue_env]:
    the launch environment extended by [prologue_ids ++ [id_lo; id_hi; id_st]] at their closed forms. The
    environment does not depend on [G]: this is the [Ep i] of [rnn_obligations] (its [phase_run] field for
    [G >= 1] is this theorem once the launch environment, views and memory words are instantiated). *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingOps ExecutionOutcome RuntimeTypes
  RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps ViewAccess WordMemory.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnIndex RnnEnv RnnPrologue RnnPrologue2.
Import ListNotations.
Open Scope Z_scope.

Section Phase.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_geometry_ok dims.
Variables (cfg : byte_memory_config) (limits : launch_limits) (launch : launch_context).
Local Notation context := (PhysicalContext limits launch).
Hypothesis checked : check_execution_context Index64 context = Returned tt.
Hypothesis width : launch_index_width limits = Index64.
Local Notation tid := (gpu_identity_value launch GpuThreadId AxisX).
Local Notation blk := (gpu_identity_value launch GpuBlockId AxisX).
Hypothesis Tid : 0 <= tid < z (rd_threads dims).
Hypothesis Blk : 0 <= blk < 2 * z (rd_hidden dims / rd_units dims).
Variable ld : nat -> nat -> Z -> runtime_binding.
Variable env0 : runtime_environment.
Hypothesis Fresh0 : launch_fresh env0.
Local Notation V := (rnn_value dims tid blk 0 ld).
Local Notation E := (senv V env0).
Variables (M : byte_memory) (dw db : memref_descriptor) (ew eb : Z) (domw domb : memory_domain) (basew baseb : Z).
Variables (bytesW bytesB : Z -> list Z).
Local Notation owner := (execution_access_context context).
Hypothesis ViewW : env0 id_whh = Some (FloatingMemrefBinding Binary32 dw).
Hypothesis ReadyW : view_at Index64 cfg owner ReadAccess M dw ew domw basew.
Hypothesis WordW : forall pos, 0 <= pos < ew -> word_at M (view_allocation dw) pos (bytesW pos).
Hypothesis LdW : forall pos, ld 0 id_whh pos = flat_load_binding Index64 cfg (bytesW pos).
Hypothesis RangeW : v_dot dims tid = true -> forall k, (k < r_ks dims)%nat -> 0 <= v_wbase dims tid blk + z k < ew.
Hypothesis ViewB : env0 id_bhh = Some (FloatingMemrefBinding Binary32 db).
Hypothesis ReadyB : view_at Index64 cfg owner ReadAccess M db eb domb baseb.
Hypothesis WordB : forall pos, 0 <= pos < eb -> word_at M (view_allocation db) pos (bytesB pos).
Hypothesis LdB : forall pos, ld 0 id_bhh pos = flat_load_binding Index64 cfg (bytesB pos).
Hypothesis RangeB : v_pa dims tid = true -> 0 <= v_bidx dims tid blk < eb.
Variable phase_op : nat -> scalar_operation.

Definition prologue_env := E (prologue_ids dims ++ [id_lo; id_hi; id_st]).
Definition prologue_events := weight_events dims cfg limits launch dw domw basew bytesW ++
  bias_events dims cfg limits launch db domb baseb bytesB.

Ltac inlist := first [left; reflexivity|right; inlist].
Ltac notin_hyp Hin :=
  match type of Hin with
  | In _ (_ ++ _) => apply in_app_or in Hin; destruct Hin as [Hin|Hin]; notin_hyp Hin
  | In _ [] => destruct Hin
  | In _ (flat_map _ _) => let y := fresh "y" in let Hy := fresh "Hy" in
      apply in_flat_map in Hin; destruct Hin as [y [Hy Hin]]; apply in_seq in Hy; cbn beta in Hin; notin_hyp Hin
  | In _ (map _ _) => let x := fresh "x" in let Ex := fresh "Ex" in let Hx := fresh "Hx" in
      apply in_map_iff in Hin; destruct Hin as [x [Ex Hx]]; try apply in_seq in Hx; unfold_ids_in Ex; lia
  | In _ (_ :: _) => destruct Hin as [Hin|Hin]; [unfold_ids_in Hin; lia|notin_hyp Hin]
  | In ?r ?ids => first
      [ match goal with Fresh : forall _, In _ _ -> ~ In _ ids |- _ =>
          revert Hin; apply Fresh; cbn [In]; inlist end
      | match goal with Out : forall _ _, (_ < 128)%nat -> _ -> ~ In _ ids |- _ =>
          unfold_ids_in Hin; revert Hin; apply Out; lia end
      | match goal with Args : forall _, In _ ids -> (8 <= _)%nat |- _ =>
          apply Args in Hin; unfold_ids_in Hin; lia end ]
  end.

Lemma bounds_fresh : forall r, In r [id_lo; id_hi; id_st] -> ~ In r (prologue_ids dims).
Proof.
  intros r Hr Hin; unfold prologue_ids, ids_I8, ids_I7, ids_I6, ids_I5, ids_I4, ids_I3, ids_I2, ids_I1, ids_identities,
    ids_constants, round_ids, ks_list, slice_list, lane_list, row_list, round_list, gate_list,
    p_block, p_dot, p_gate, p_cell, p_rows, i_opc, i_cmpc in Hin.
  rewrite ?results_of_app, ?results_of_flat_map in Hin; cbn [results_of flat_map instr_results app i_const i_bin i_cmp] in Hin.
  destruct Hr as [<-|[<-|[<-|[]]]]; notin_hyp Hin.
Qed.

Theorem prologue_phase_run : forall G, exists steps,
  phase_run Index64 cfg context (initial_thread_control (phase_body (rnn_spec dims) phase_op G) env0) M steps
    (ThreadRunning ReturnExit [] (phase_tail3 (rnn_spec dims) phase_op G) prologue_env FinishThread) M /\
  run_events steps = prologue_events.
Proof.
  intros G.
  assert (Pro : exists steps, code_run Index64 cfg context ReturnExit [] (r_prologue dims) (E []) M steps (E (prologue_ids dims)) M /\
    run_events steps = prologue_events) by (eapply run_prologue; eassumption).
  destruct Pro as [steps [Run Events]].
  assert (Bounds : exists more, code_run Index64 cfg context ReturnExit []
      [ScalarInstruction id_lo (index_constant 0) []; ScalarInstruction id_hi (index_constant (z (rd_steps dims))) [];
       ScalarInstruction id_st (index_constant 1) []] (E (prologue_ids dims)) M more prologue_env M /\ run_events more = []).
  { pose proof (c_steps dims Ok tid blk Tid Blk) as Ts.
    assert (F1 := bounds_fresh id_lo (or_introl eq_refl)).
    assert (F2 := bounds_fresh id_hi (or_intror (or_introl eq_refl))).
    assert (F3 := bounds_fresh id_st (or_intror (or_intror (or_introl eq_refl)))).
    eexists; split. 1: unfold prologue_env.
    eapply run_cons_snoc; [eapply run_index_const; [exact checked|lia|unfold_names; rewrite value_kid; reflexivity|exact F1|apply kid_fresh; exact Fresh0]|].
    eapply run_cons_snoc; [eapply run_index_const; [exact checked|lia|unfold_names; rewrite value_kid; reflexivity| |apply kid_fresh; exact Fresh0]|].
    { intros Hin; apply in_app_or in Hin as [Hin|[Hin|[]]]; [exact (F2 Hin)|unfold id_lo, id_hi, kid in Hin; lia]. }
    eapply run_cons_snoc; [eapply run_index_const; [exact checked|lia|unfold_names; rewrite value_kid; reflexivity| |apply kid_fresh; exact Fresh0]|].
    { intros Hin; apply in_app_or in Hin as [Hin|[Hin|[]]]; [apply in_app_or in Hin as [Hin|[Hin|[]]]|].
      + exact (F3 Hin).
      + unfold id_lo, id_st, kid in Hin; lia.
      + unfold id_hi, id_st, kid in Hin; lia. }
    apply run_nil_end. reflexivity. }
  destruct Bounds as [more [Bounds More]].
  exists (steps ++ more); split; [|rewrite run_events_app, Events, More; unfold prologue_events; rewrite app_nil_r; reflexivity].
  pose proof (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Run Bounds (phase_tail3 (rnn_spec dims) phase_op G) FinishThread) as Whole.
  unfold initial_thread_control, phase_body, phase_at, phase_tail1, phase_tail2, prologue_list; cbn [skipn].
  rewrite fold_right_app in Whole |- *; exact Whole.
Qed.
End Phase.
