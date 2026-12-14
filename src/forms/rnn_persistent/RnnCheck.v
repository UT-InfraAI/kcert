(** * The persistent recurrent-layer kernel passes the structural check; its bounds and initialization facts

    [rnn_spec_check]: for straight-line gate and cell bodies ([rnn_bodies_ok]: FP32 instructions only),
    [persistent_spec_check (rnn_spec dims) = true], so [grid_structure_launch_ok] and the phase reduction apply. [rnn_sites_distinct]: the static sites are 1, 2, 3 (block barriers) and 4 (grid).
    [rnn_bounds] .. [rnn_entry]: the bounds fields of [phase_obligations] for [0 < T < 2^31 - 1] ([GridCountedLoop]);
    [rnn_grid_init] / [rnn_phase_init]: the initialization fields from [launch_ready] ([GridInit]); [rnn_obligations]: [phase_obligations] from the plans, the prologue facts and [Ok]. *)

From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome Structured StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import LaunchContext Interleaving Barrier GridRelease.
From Kcert.Spec.machine Require Import ByteMemory ThreadStep Trace Progress PhaseAdmission.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases grid.GridPhaseKernel grid.GridPhasePlan grid.GridCountedLoop grid.GridInit
  phases.PhaseRun.
From Kcert.Forms.rnn_persistent Require Import RnnKernel.
Import ListNotations.

(** ** Straight-line bodies *)
(** Exactly what the source side evaluates with [rs_eval] (M10, [analyses/grid/RnnStep.v]): FP32 instructions. *)
Definition pure_instructionb (i : structured_instruction) : bool :=
  match i with FloatingInstruction _ _ _ => true | _ => false end.
Definition rnn_bodies_ok (dims : rnn_dims) : bool :=
  forallb pure_instructionb (rd_act dims true) && forallb pure_instructionb (rd_act dims false) &&
  forallb pure_instructionb (rd_cell dims).

(** ** List tactics for the structural check *)
Lemma forallb_flat_map_true : forall (A B : Type) (f : B -> bool) (g : A -> list B) l,
  (forall x, forallb f (g x) = true) -> forallb f (flat_map g l) = true.
Proof. intros A B f g l H; induction l as [|x l IH]; [reflexivity|]; cbn; rewrite forallb_app, H, IH; reflexivity. Qed.
Lemma forallb_map_true : forall (A B : Type) (f : B -> bool) (g : A -> B) l,
  (forall x, f (g x) = true) -> forallb f (map g l) = true.
Proof. intros A B f g l H; induction l as [|x l IH]; [reflexivity|]; cbn; rewrite H, IH; reflexivity. Qed.
Lemma plain_if : forall c r t yes no, region_barrier_sites yes = [] -> region_barrier_sites no = [] ->
  plain_instructionb (IfInstruction c r t yes no) = true.
Proof. intros c r t yes no Y N; cbn; rewrite Y, N; reflexivity. Qed.
Lemma block_sites : forall l e, forallb plain_instructionb l = true -> region_barrier_sites (block l e) = region_barrier_sites e.
Proof. intros l e P; unfold block; rewrite fold_barrier_sites, (plain_no_sites _ P); reflexivity. Qed.
Lemma block_sites_end : forall l k v, forallb plain_instructionb l = true -> region_barrier_sites (block l (RegionEnd k v)) = [].
Proof. intros l k v P; rewrite (block_sites _ _ P); reflexivity. Qed.
Lemma pure_plain : forall l, forallb pure_instructionb l = true -> forallb plain_instructionb l = true.
Proof. intros l; apply forallb_impl; intros [] H; try discriminate; reflexivity. Qed.
Lemma plain_segment : forall site i, plain_instructionb i = true -> segment_instructionb site i = true.
Proof. intros site [] H; try exact H; discriminate. Qed.
Lemma plain_grid_sites : forall l, forallb plain_instructionb l = true -> flat_map instruction_grid_sites l = [].
Proof.
  intros l P; induction l as [|i l IH]; [reflexivity|]; cbn in P |- *; apply andb_prop in P as [Pi Pl].
  rewrite (instruction_no_sites_grid _ (proj2 (plain_spec _ Pi))), (IH Pl); reflexivity.
Qed.

Ltac plain_step :=
  match goal with
  | |- forallb _ (_ ++ _) = true => rewrite forallb_app; apply andb_true_intro; split
  | |- forallb _ (flat_map _ _) = true => apply forallb_flat_map_true; intros ?
  | |- forallb _ (map _ _) = true => apply forallb_map_true; intros ?
  | |- forallb ?f (?i :: ?l) = true => change (f i && forallb f l = true); apply andb_true_intro; split
  | |- forallb _ [] = true => reflexivity
  | |- plain_instructionb (IfInstruction _ _ _ _ _) = true => apply plain_if
  | |- region_barrier_sites (RegionEnd _ _) = [] => reflexivity
  | |- region_barrier_sites (block _ _) = [] => apply block_sites_end
  | |- region_barrier_sites (yield _) = [] => reflexivity
  | |- plain_instructionb _ = true => reflexivity
  end.

Section Check.
Variable dims : rnn_dims.
Hypothesis Bodies : rnn_bodies_ok dims = true.

Let act_true : forallb plain_instructionb (rd_act dims true) = true.
Proof. unfold rnn_bodies_ok in Bodies; apply pure_plain; destruct (forallb _ (rd_act dims true)); [reflexivity|discriminate]. Qed.
Let act_false : forallb plain_instructionb (rd_act dims false) = true.
Proof.
  unfold rnn_bodies_ok in Bodies; apply pure_plain; apply andb_prop in Bodies as [B _]; apply andb_prop in B as [_ B]; exact B.
Qed.
Let cell : forallb plain_instructionb (rd_cell dims) = true.
Proof. unfold rnn_bodies_ok in Bodies; apply pure_plain; apply andb_prop in Bodies as [_ B]; exact B. Qed.

Lemma prologue_plain : forallb plain_instructionb (r_prologue dims) = true.
Proof.
  unfold r_prologue, p_identities, p_constants, p_block, p_dot, p_gate, p_cell, p_rows, p_round, p_weights, p_bias,
    guarded_load, i_opc, i_cmpc.
  repeat plain_step.
Qed.

Lemma phase1_plain : forallb plain_instructionb (s_phase1 dims) = true.
Proof.
  unfold s_phase1, s_time, s_gx, s_carry, s_round_load, s_round_store, guarded_load, guarded, i_opc.
  destruct (rd_lstm dims); repeat plain_step.
Qed.
Lemma phase2_plain : forallb plain_instructionb (s_phase2 dims) = true.
Proof. unfold s_phase2, s_chain_step, guarded; repeat plain_step. Qed.
Lemma phase3_plain : forallb plain_instructionb (s_phase3 dims) = true.
Proof.
  unfold s_phase3, s_reduce_step, s_gate_body, guarded; repeat plain_step;
    first [exact act_true|exact act_false].
Qed.
Lemma phase4_plain : forallb plain_instructionb (s_phase4 dims) = true.
Proof.
  unfold s_phase4, s_gate_load, guarded; destruct (rd_lstm dims); repeat plain_step; exact cell.
Qed.

Lemma segment_check : forallb (segment_instructionb 4%N) (r_segment dims) = true.
Proof.
  unfold r_segment; rewrite !forallb_app.
  rewrite !(forallb_impl _ _ _ _ (plain_segment 4%N) phase1_plain), !(forallb_impl _ _ _ _ (plain_segment 4%N) phase2_plain),
    !(forallb_impl _ _ _ _ (plain_segment 4%N) phase3_plain), !(forallb_impl _ _ _ _ (plain_segment 4%N) phase4_plain).
  reflexivity.
Qed.

Theorem rnn_spec_check : persistent_spec_check (rnn_spec dims) = true.
Proof.
  unfold persistent_spec_check; cbn [persistent_prologue persistent_segment persistent_grid rnn_spec].
  rewrite prologue_plain; cbn [barrier_site grid_operation]; rewrite segment_check; cbn [andb].
  assert (Sites : region_grid_sites (persistent_body (rnn_spec dims)) = [4%N]).
  { unfold persistent_body, prologue_at, prologue_list; cbn [skipn]; rewrite fold_grid_sites, flat_map_app.
    cbn [persistent_prologue rnn_spec]; rewrite (plain_grid_sites _ prologue_plain).
    unfold persistent_tail1, persistent_tail2, persistent_tail3, persistent_loop, persistent_loop_body, segment_at, grid_tail.
    cbn [region_grid_sites instruction_grid_sites skipn flat_map app persistent_segment persistent_lower_instruction rnn_spec].
    rewrite fold_grid_sites, (segment_no_grid_sites _ _ segment_check); reflexivity. }
  rewrite Sites; reflexivity.
Qed.

Lemma plain_sites : forall l, forallb plain_instructionb l = true -> flat_map instruction_barrier_sites l = [].
Proof. exact plain_no_sites. Qed.

Theorem rnn_segment_sites : segment_sites (rnn_spec dims) = [1%N; 2%N; 3%N].
Proof.
  unfold segment_sites; cbn [persistent_segment rnn_spec]; unfold r_segment; rewrite !flat_map_app.
  rewrite (plain_sites _ phase1_plain), (plain_sites _ phase2_plain), (plain_sites _ phase3_plain),
    (plain_sites _ phase4_plain); reflexivity.
Qed.

Theorem rnn_sites_distinct : persistent_sites_distinct (rnn_spec dims).
Proof. unfold persistent_sites_distinct; rewrite rnn_segment_sites; reflexivity. Qed.

(** ** Bounds *)
Hypothesis StepsRange : (0 < Z.of_nat (rd_steps dims) < 2 ^ 31 - 1)%Z.
Variable settings : interleaving_settings.
Local Notation T := (Z.of_nat (rd_steps dims)).

Theorem rnn_bounds : persistent_bounds (rnn_spec dims) settings = Some (0%Z, T, 1%Z).
Proof. exact (counted_bounds (rnn_spec dims) settings T eq_refl eq_refl eq_refl StepsRange). Qed.
Theorem rnn_trip : forall G, (G < rd_steps dims)%nat <-> (0 + Z.of_nat G * 1 < T)%Z.
Proof. intros G; lia. Qed.
Theorem rnn_trip_positive : (0 < rd_steps dims)%nat.
Proof. lia. Qed.
Theorem rnn_range : forall G, (G < rd_steps dims)%nat ->
  signed_index_rangeb (launch_index_width (settings_limits settings)) (0 + (Z.of_nat G + 1) * 1)%Z = true.
Proof.
  intros G Lt; apply signed_index_rangeb_spec; unfold signed_index_range.
  pose proof (index_half_bound (launch_index_width (settings_limits settings))); lia.
Qed.
Theorem rnn_phase_op : forall G, eval_scalar (launch_index_width (settings_limits settings)) (counted_phase_op
  (launch_index_width (settings_limits settings)) G) [] =
  Returned (make_bits (launch_index_width (settings_limits settings)) Index (0 + Z.of_nat G * 1)%Z).
Proof. intros G; apply eval_counted_phase_op. Qed.
Theorem rnn_entry : exists vl vu vs,
  eval_scalar (launch_index_width (settings_limits settings)) (persistent_lower_operation (rnn_spec dims)) [] = Returned vl /\
  eval_scalar (launch_index_width (settings_limits settings)) (persistent_upper_operation (rnn_spec dims)) [] = Returned vu /\
  eval_scalar (launch_index_width (settings_limits settings)) (persistent_step_operation (rnn_spec dims)) [] = Returned vs /\
  scalar_arguments_check (launch_index_width (settings_limits settings)) [Index; Index; Index] [vl; vu; vs] = true.
Proof. exact (counted_entry (rnn_spec dims) settings T eq_refl eq_refl eq_refl StepsRange). Qed.

(** ** Initialization *)
Variables (capabilities : barrier_capabilities) (participants : list kernel_participant).
Hypothesis Ready : launch_ready settings capabilities participants.

Theorem rnn_grid_init : forall memory,
  exists st0, initialize_grid settings capabilities (persistent_body (rnn_spec dims)) participants memory = Returned st0.
Proof.
  intros memory; exact (persistent_grid_init _ _ _ Ready _ memory rnn_spec_check rnn_sites_distinct).
Qed.
Theorem rnn_phase_init : forall G memory,
  exists c0, initialize_barriers settings capabilities
    (phase_body (rnn_spec dims) (counted_phase_op (launch_index_width (settings_limits settings))) G) participants memory =
    Returned c0.
Proof.
  intros G memory; exact (persistent_phase_init _ _ _ Ready _ _ G memory rnn_spec_check rnn_sites_distinct).
Qed.

(** ** What remains of [phase_obligations]: the plans, the prologue facts and the invariant *)
Local Notation iw := (launch_index_width (settings_limits settings)).
Theorem rnn_obligations : forall M0 Ep Ok,
  participants <> [] ->
  Ok 0%nat M0 ->
  phase_plans_ok (rnn_spec dims) settings capabilities participants (counted_phase_op iw) (rd_steps dims) Ok ->
  (forall c0 c,
    initialize_barriers settings capabilities (phase_body (rnn_spec dims) (counted_phase_op iw) 0) participants M0 =
      Returned c0 ->
    reachable_collective c0 c -> preludes_ok (rnn_spec dims) (counted_phase_op iw) Ep 0 c) ->
  (forall G M, (0 < G)%nat -> (G < rd_steps dims)%nat -> Ok G M -> forall i p, nth_error participants i = Some p ->
    exists steps, phase_run iw (settings_memory settings)
      (PhysicalContext (settings_limits settings) (participant_context p))
      (initial_thread_control (phase_body (rnn_spec dims) (counted_phase_op iw) G) (participant_environment p)) M steps
      (ThreadRunning ReturnExit [] (phase_tail3 (rnn_spec dims) (counted_phase_op iw) G) (Ep i) FinishThread) M) ->
  phase_obligations (rnn_spec dims) settings capabilities participants M0 0%Z T 1%Z (rd_steps dims)
    (counted_phase_op iw) Ep Ok.
Proof.
  intros M0 Ep Ok Ne Start Plans Pre1 PreG.
  apply (phase_obligations_of_plans _ _ _ _ _ _ _ _ _ _ _ Ok rnn_bounds rnn_trip rnn_trip_positive rnn_range
    rnn_phase_op rnn_entry ltac:(lia) Ne Start (rnn_grid_init M0) (fun G M _ => rnn_phase_init G M) Plans Pre1 PreG).
Qed.
End Check.
