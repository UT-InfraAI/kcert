(** * The prologue field of [rnn_obligations] for phases [G >= 1] (milestone 7, LSTM)

    [range_w] / [range_b]: the layout ranges [RangeW] / [RangeB] of [prologue_phase_run] hold for every thread
    of a launch with [dirs] directions ([blk < dirs * (H/U)]): the W_hh words of a thread lie below
    [dirs * 4H * H] (row [lr = (tid mod 4US) / S < 4U], gate [lr / U < 4], unit [j0 + lr mod U < H] from [U | H],
    column [q*KS + k < H] from [S | H]); its b_hh word lies below [dirs * 4H] (gate role: [tid / (B*U) < 4]).

    [rnn_prologue_later]: the participant instantiation. For a launch that passes [launch_ready] with block
    dimension [NT] and grid dimension [dirs * (H/U)] ([dirs <= 2]), each participant's launch environment binds
    only the argument and scratch views ([launch_fresh]) with its W_hh / b_hh views at ids 0 / 1, and every
    phase-start memory of the invariant [Inv] holds the W_hh / b_hh words [bytesW] / [bytesB] in views of extent
    at least [dirs * 4H * H] / [dirs * 4H]: then in every phase launch [G >= 1] each participant's prologue run
    reaches [phase_tail3 G] with memory unchanged and environment [rnn_Ep i] (= [prologue_env] of the
    participant, independent of [G] and of the memory). [rnn_obligations_lstm] is [rnn_obligations] with that
    field discharged: what remains is the plans, [Inv 0 M0] and the phase-0 prologue fact. *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits ExecutionOutcome RuntimeTypes RuntimeBinding
  Structured StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext Interleaving Barrier GridRelease ThreadStep Trace
  Progress PhaseAdmission.
From Kcert.Analyses.phases Require Import PhaseRun ViewAccess WordMemory.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases grid.GridPhaseKernel grid.GridPhasePlan
  grid.GridCountedLoop grid.GridInit.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnIndex RnnEnv RnnPrologue2 RnnPrologue3 RnnCheck.
Import ListNotations.
Open Scope Z_scope.

(** ** The layout ranges *)
Section Ranges.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_geometry_ok dims.
Variables (tid blk : Z) (dirs : nat).
Hypothesis Tid : 0 <= tid < z (rd_threads dims).
Hypothesis Blk : 0 <= blk < z dirs * z (rd_hidden dims / rd_units dims).

Lemma hidden_units : z (rd_hidden dims) = z (rd_hidden dims / rd_units dims) * z (rd_units dims).
Proof.
  pose proof (dk_units_div _ Ok); pose proof (dk_units _ Ok); unfold z; rewrite <- Nat2Z.inj_mul; f_equal.
  pose proof (Nat.div_mod_eq (rd_hidden dims) (rd_units dims)); lia.
Qed.
Lemma hidden_slices : z (rd_hidden dims) = z (rd_slices dims) * z (r_ks dims).
Proof.
  pose proof (dk_slices_div _ Ok); pose proof (dk_slices _ Ok); unfold z, r_ks; rewrite <- Nat2Z.inj_mul; f_equal.
  pose proof (Nat.div_mod_eq (rd_hidden dims) (rd_slices dims)); lia.
Qed.

Hypothesis Dirs : (dirs <= 2)%nat.
Lemma blk_two : 0 <= blk < 2 * z (rd_hidden dims / rd_units dims).
Proof. unfold z in *; nia. Qed.
Local Notation C := (fun lemma => lemma dims Ok tid blk Tid blk_two).

Lemma blk_parts : 0 <= v_d dims blk < z dirs /\ 0 <= v_j0 dims blk /\ v_j0 dims blk + z (rd_units dims) <= z (rd_hidden dims).
Proof.
  pose proof (C c_hu) as HU; pose proof hidden_units as HS.
  unfold v_d, v_j0, v_jb.
  pose proof (Z.mod_pos_bound blk (z (rd_hidden dims / rd_units dims)) ltac:(lia)).
  pose proof (C c_units) as Upos.
  split; [split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; lia]|].
  split; nia.
Qed.

Theorem range_w : forall k, (k < r_ks dims)%nat ->
  0 <= v_wbase dims tid blk + z k < z dirs * z (r_gates dims * rd_hidden dims * rd_hidden dims).
Proof.
  intros k Hk; destruct blk_parts as [[D0 D1] [J0 J1]].
  pose proof (C c_units) as Upos; pose proof (C c_slices) as Spos; pose proof (C c_ks) as KSpos; pose proof hidden_slices as HSL.
  set (G:=z (r_gates dims)); assert (Gpos:0<G) by (unfold G,r_gates;destruct (rd_lstm dims);reflexivity).
  assert (GUS : z (r_gates dims * rd_units dims * rd_slices dims) = G * z (rd_units dims) * z (rd_slices dims))
    by (unfold G,z; rewrite !Nat2Z.inj_mul; reflexivity).
  assert (GHH : z (r_gates dims * rd_hidden dims * rd_hidden dims) = G * z (rd_hidden dims) * z (rd_hidden dims))
    by (unfold G,z; rewrite !Nat2Z.inj_mul; reflexivity).
  unfold v_wbase, v_wb1, v_qks, v_dghh, v_rowh, v_row, v_row1, v_rowg, v_lrg, v_lru, v_lr, v_tmg, v_q.
  rewrite GHH; rewrite GUS.
  set (U := z (rd_units dims)) in *; set (S := z (rd_slices dims)) in *; set (KS := z (r_ks dims)) in *;
    set (H := z (rd_hidden dims)) in *.
  pose proof (Z.mod_pos_bound tid (G * U * S) ltac:(nia)) as Tmg.
  set (tmg := tid mod (G * U * S)) in *.
  assert (Lr : 0 <= tmg / S < G * U) by (split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; nia]).
  set (lr := tmg / S) in *.
  assert (Lrg : 0 <= lr / U < G) by (split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; nia]).
  pose proof (Z.mod_pos_bound lr U ltac:(lia)) as Lru.
  pose proof (Z.mod_pos_bound tid S ltac:(lia)) as Q.
  set (lrg := lr / U) in *; set (lru := lr mod U) in *; set (q := tid mod S) in *; set (d := v_d dims blk) in *;
    set (j0 := v_j0 dims blk) in *.
  assert (Zk : 0 <= z k < KS) by (unfold KS, z; lia).
  assert (Row : 0 <= lrg * H + j0 + lru + 1 <= G * H) by nia.
  assert (Col : 0 <= q * KS + z k + 1 <= H) by nia.
  assert (Dd : d + 1 <= z dirs) by lia.
  assert (Gcases: G=3 \/ G=4) by (unfold G,r_gates;destruct (rd_lstm dims);tauto || (first [left;reflexivity|right;reflexivity])).
  split; [destruct Gcases as [G3|G4];rewrite ?G3,?G4 in *;nia|].
  assert (Step : (lrg * H + j0 + lru) * H + (q * KS + z k) + 1 <= G * H * H) by (destruct Gcases as [G3|G4];rewrite ?G3,?G4 in *;nia).
  destruct Gcases as [G3|G4];rewrite ?G3,?G4 in *;nia.
Qed.

Theorem range_b : v_pa dims tid = true -> 0 <= v_bidx dims tid blk < z dirs * z (r_gates dims * rd_hidden dims).
Proof.
  intros Pa; destruct blk_parts as [[D0 D1] [J0 J1]].
  pose proof (C c_units) as Upos; pose proof (C c_batch) as Bpos.
  set (G:=z (r_gates dims)); assert (Gpos:0<G) by (unfold G,r_gates;destruct (rd_lstm dims);reflexivity).
  unfold v_pa in Pa; apply Z.ltb_lt in Pa.
  assert (GUB : z (r_gates dims * rd_units dims * rd_batch dims) = G * z (rd_units dims) * z (rd_batch dims))
    by (unfold G,z; rewrite !Nat2Z.inj_mul; reflexivity).
  assert (GH : z (r_gates dims * rd_hidden dims) = G * z (rd_hidden dims))
    by (unfold G,z; rewrite !Nat2Z.inj_mul; reflexivity).
  assert (BU : z (rd_batch dims * rd_units dims) = z (rd_batch dims) * z (rd_units dims))
    by (unfold z; rewrite !Nat2Z.inj_mul; reflexivity).
  rewrite GUB in Pa.
  unfold v_bidx, v_bh1, v_aj, v_dgh, v_agh, v_au, v_ag, v_tdb; rewrite GH, BU.
  set (U := z (rd_units dims)) in *; set (B := z (rd_batch dims)) in *; set (H := z (rd_hidden dims)) in *.
  assert (Ag : 0 <= tid / (B * U) < G) by (split; [apply Z.div_pos; nia|apply Z.div_lt_upper_bound; nia]).
  pose proof (Z.mod_pos_bound (tid / B) U ltac:(lia)) as Au.
  set (ag := tid / (B * U)) in *; set (au := (tid / B) mod U) in *; set (d := v_d dims blk) in *; set (j0 := v_j0 dims blk) in *.
  assert (Gcases: G=3 \/ G=4) by (unfold G,r_gates;destruct (rd_lstm dims);tauto || (first [left;reflexivity|right;reflexivity])).
  split; [destruct Gcases as [G3|G4];rewrite ?G3,?G4 in *;nia|].
  assert (Dd : d + 1 <= z dirs) by lia.
  destruct Gcases as [G3|G4];rewrite ?G3,?G4 in *;nia.
Qed.
End Ranges.

(** ** The participants of a launch *)
Section Field.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_geometry_ok dims.
Variables (settings : interleaving_settings) (capabilities : barrier_capabilities) (participants : list kernel_participant).
Hypothesis Ready : launch_ready settings capabilities participants.
Local Notation limits := (settings_limits settings).
Local Notation cfg := (settings_memory settings).
Local Notation iw := (launch_index_width limits).
Hypothesis width : launch_index_width limits = Index64.
Variable dirs : nat.
Hypothesis Dirs : (dirs <= 2)%nat.
Hypothesis BlockX : dim_x (launch_block (settings_shape settings)) = z (rd_threads dims).
Hypothesis GridX : dim_x (launch_grid (settings_shape settings)) = z dirs * z (rd_hidden dims / rd_units dims).
(** The bindings the loads of W_hh / b_hh return, and the words they read. *)
Variable ld : nat -> nat -> Z -> runtime_binding.
Variables (bytesW bytesB : Z -> list Z).
Hypothesis LdW : forall pos, ld 0 id_whh pos = flat_load_binding Index64 cfg (bytesW pos).
Hypothesis LdB : forall pos, ld 0 id_bhh pos = flat_load_binding Index64 cfg (bytesB pos).
(** Each participant's views of W_hh and b_hh. *)
Variables (dw db : nat -> memref_descriptor) (domw domb : nat -> memory_domain) (basew baseb : nat -> Z) (ew eb : Z).
Hypothesis ExtentW : z dirs * z (r_gates dims * rd_hidden dims * rd_hidden dims) <= ew.
Hypothesis ExtentB : z dirs * z (r_gates dims * rd_hidden dims) <= eb.
Hypothesis Envs : forall i p, nth_error participants i = Some p ->
  launch_fresh (participant_environment p) /\
  participant_environment p id_whh = Some (FloatingMemrefBinding Binary32 (dw i)) /\
  participant_environment p id_bhh = Some (FloatingMemrefBinding Binary32 (db i)).
Variable Inv : nat -> byte_memory -> Prop.
Hypothesis Views : forall G M, Inv G M -> forall i p, nth_error participants i = Some p ->
  view_at Index64 cfg (execution_access_context (PhysicalContext limits (participant_context p))) ReadAccess M (dw i) ew
    (domw i) (basew i) /\
  (forall pos, 0 <= pos < ew -> word_at M (view_allocation (dw i)) pos (bytesW pos)) /\
  view_at Index64 cfg (execution_access_context (PhysicalContext limits (participant_context p))) ReadAccess M (db i) eb
    (domb i) (baseb i) /\
  (forall pos, 0 <= pos < eb -> word_at M (view_allocation (db i)) pos (bytesB pos)).

(** The prologue environment of participant [i]. *)
Definition rnn_Ep (i : nat) : runtime_environment :=
  match nth_error participants i with
  | Some p => prologue_env dims (participant_context p) ld (participant_environment p)
  | None => fun _ => None
  end.

Lemma participant_context_ok : forall i p, nth_error participants i = Some p ->
  check_execution_context Index64 (PhysicalContext limits (participant_context p)) = Returned tt /\
  0 <= gpu_identity_value (participant_context p) GpuThreadId AxisX < z (rd_threads dims) /\
  0 <= gpu_identity_value (participant_context p) GpuBlockId AxisX < z dirs * z (rd_hidden dims / rd_units dims).
Proof.
  intros i p Found.
  pose proof (proj1 (Forall_forall _ _) (ready_contexts _ _ _ Ready) p (nth_error_In _ _ Found)) as Bound.
  pose proof (check_bound_launch_context_sound _ _ _ Bound) as [Shape [_ [_ [Block Thread]]]].
  split; [|split].
  - unfold check_execution_context; rewrite width; cbn [index_width_eqb].
    unfold check_bound_launch_context in Bound; destruct (launch_shape_eqb _ _); [exact Bound|discriminate].
  - destruct Thread as [Tx _]; rewrite Shape, BlockX in Tx; exact Tx.
  - destruct Block as [Bx _]; rewrite Shape, GridX in Bx; exact Bx.
Qed.

Theorem rnn_prologue_later : forall G M, (0 < G)%nat -> (G < rd_steps dims)%nat -> Inv G M ->
  forall i p, nth_error participants i = Some p ->
  exists steps, phase_run iw cfg (PhysicalContext limits (participant_context p))
    (initial_thread_control (phase_body (rnn_spec dims) (counted_phase_op iw) G) (participant_environment p)) M steps
    (ThreadRunning ReturnExit [] (phase_tail3 (rnn_spec dims) (counted_phase_op iw) G) (rnn_Ep i) FinishThread) M.
Proof.
  intros G M _ _ Hinv i p Found.
  destruct (participant_context_ok i p Found) as [Checked [Tid Blk]].
  destruct (Envs i p Found) as [Fresh [VW VB]].
  destruct (Views G M Hinv i p Found) as [RW [WW [RB WB]]].
  assert (Blk2 : 0 <= gpu_identity_value (participant_context p) GpuBlockId AxisX < 2 * z (rd_hidden dims / rd_units dims))
    by (exact (blk_two dims _ dirs Blk Dirs)).
  unfold rnn_Ep; rewrite Found.
  destruct (prologue_phase_run dims Ok cfg limits (participant_context p) Checked width Tid Blk2 ld (participant_environment p)
    Fresh M (dw i) (db i) ew eb (domw i) (domb i) (basew i) (baseb i) bytesW bytesB VW RW WW LdW
    (fun _ k Hk => let R := range_w dims Ok _ _ dirs Tid Blk Dirs k Hk in conj (proj1 R) (Z.lt_le_trans _ _ _ (proj2 R) ExtentW))
    VB RB WB LdB
    (fun Pa => let R := range_b dims Ok _ _ dirs Tid Blk Dirs Pa in conj (proj1 R) (Z.lt_le_trans _ _ _ (proj2 R) ExtentB))
    (counted_phase_op iw) G) as [steps [Run _]].
  exists steps; rewrite width in Run |- *; exact Run.
Qed.

(** [rnn_obligations] with the prologue field of the phases [G >= 1] discharged. *)
Hypothesis StepsRange : (0 < Z.of_nat (rd_steps dims) < 2 ^ 31 - 1)%Z.
Hypothesis Bodies : rnn_bodies_ok dims = true.
Theorem rnn_obligations_lstm : forall M0,
  participants <> [] ->
  Inv 0%nat M0 ->
  phase_plans_ok (rnn_spec dims) settings capabilities participants (counted_phase_op iw) (rd_steps dims) Inv ->
  (forall c0 c,
    initialize_barriers settings capabilities (phase_body (rnn_spec dims) (counted_phase_op iw) 0) participants M0 =
      Returned c0 ->
    reachable_collective c0 c -> preludes_ok (rnn_spec dims) (counted_phase_op iw) rnn_Ep 0 c) ->
  phase_obligations (rnn_spec dims) settings capabilities participants M0 0%Z (Z.of_nat (rd_steps dims)) 1%Z (rd_steps dims)
    (counted_phase_op iw) rnn_Ep Inv.
Proof.
  intros M0 Ne Start Plans Pre1.
  exact (rnn_obligations dims Bodies StepsRange settings capabilities participants Ready M0 rnn_Ep Inv Ne Start Plans Pre1
    rnn_prologue_later).
Qed.
End Field.
