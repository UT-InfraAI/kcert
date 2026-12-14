(** * M11: the persistent LSTM pass (checker and soundness)

    The pass takes an untrusted proposal (the M10 identities certificate [rp_ids], the layer dimensions
    [rp_sd], the source cell record [rp_cell] and the tuning U, BS, NT), builds the kernel dimensions
    [rnn_pass_dims] from the same lists (the strides of [rnn_layout], the cell body literally, each gate body
    renamed canonically to [body_tag] ids), evaluates every decidable condition of the kernel theorem
    ([rnn_dims_okb], [rnn_body_checks], [persistent_spec_check], [rnn_layoutb], [rnn_linkb]) and M10's
    template check [rnn_source_checkb] against the source region, and emits [rnn_spec] of those dimensions.

    [rnn_pass_sound]: an accepted proposal meets every pass-side hypothesis of
    [rnn_lstm_kernel_refines_source] and of [rnn_source_run].
    [rnn_pass_refines_serial]: under P1, the runtime contract and the launch condition [rnn_launch_ok]
    (the runtime's obligation, with [grid_runtime_contract]), every device run of the emitted kernel ends with
    exactly the out and cn words of every successful serial run of the checked source over the same caller
    words. No premise beyond P1, no axiom. *)

From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits ExecutionOutcome RuntimeTypes RuntimeBinding
  Structured StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier HardwareArithmetic GridBarrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents
  Trace MemoryEquivalence AddressBinding Progress PhaseAdmission GridRelease.
From Kcert.Analyses.phases Require Import WordMemory.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases grid.GridPhaseKernel grid.RnnStep
  grid.RnnSourceRun grid.RnnSourcePhases grid.RnnSourceTemplate grid.RnnSourceMain.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun2 RnnBody RnnEnv RnnCheck RnnLinkCell RnnValue
  RnnValueIndex RnnFinalLaunch RnnFinalKernel.
Import ListNotations.
Open Scope nat_scope.

(** ** Decidable forms of the dimension conditions *)

Definition rnn_geometry_okb (kd : RnnKernel.rnn_dims) : bool :=
  (0 <? rd_units kd) && (rd_hidden kd mod rd_units kd =? 0) && (0 <? rd_slices kd) &&
  (rd_hidden kd mod rd_slices kd =? 0) && (0 <? r_ks kd) && (r_ks kd mod 4 =? 0) && (0 <? rd_groups kd) &&
  (rd_batch kd mod rd_groups kd =? 0) && (0 <? rd_batch kd) &&
  (4 * rd_units kd * rd_slices kd * rd_groups kd <=? rd_threads kd) && (4 * rd_units kd * rd_batch kd <=? rd_threads kd) &&
  (0 <? rd_steps kd) &&
  (z (rd_steps kd) <? 2^20)%Z && (z (rd_hidden kd) <? 2^12)%Z && (z (rd_batch kd) <? 2^12)%Z &&
  (z (rd_threads kd) <? 2^12)%Z && (z (rd_gx_t kd) <? 2^24)%Z && (z (rd_gx_b kd) <? 2^24)%Z &&
  (z (rd_out_t kd) <? 2^24)%Z && (z (rd_out_b kd) <? 2^24)%Z.

Lemma rnn_geometry_okb_sound : forall kd, rnn_geometry_okb kd = true -> rnn_geometry_ok kd.
Proof.
  intros kd E; unfold rnn_geometry_okb in E; repeat rewrite andb_true_iff in E.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with
  | H : (_ <? _) = true |- _ => apply Nat.ltb_lt in H
  | H : (_ <? _)%Z = true |- _ => apply Z.ltb_lt in H
  | H : (_ <=? _) = true |- _ => apply Nat.leb_le in H
  | H : (_ =? _) = true |- _ => apply Nat.eqb_eq in H end.
  constructor; assumption.
Qed.

Definition rnn_dims_okb kd := rd_lstm kd && rnn_geometry_okb kd.
Lemma rnn_dims_okb_sound : forall kd, rnn_dims_okb kd=true -> rnn_dims_ok kd.
Proof. intros kd H;apply andb_true_iff in H as [L G];constructor;[exact L|apply rnn_geometry_okb_sound,G]. Qed.

Definition rnn_layoutb (kd : RnnKernel.rnn_dims) (sd : RnnStep.rnn_dims) : bool :=
  (rn_gates sd =? 4) && (rn_hidden sd =? rd_hidden kd) && (rn_batch sd =? rd_batch kd) &&
  (rn_slices sd =? rd_slices kd) && (rn_steps sd =? rd_steps kd) && (rn_dirs sd <=? 2) &&
  (rd_gx_b kd =? rn_dirs sd * (4 * rd_hidden kd)) && (rd_gx_t kd =? rd_batch kd * rd_gx_b kd) &&
  (rd_out_b kd =? rn_dirs sd * rd_hidden kd) && (rd_out_t kd =? rd_batch kd * rd_out_b kd).

Lemma rnn_layoutb_sound : forall kd sd, rnn_layoutb kd sd = true -> rnn_layout kd sd.
Proof.
  intros kd sd E; unfold rnn_layoutb in E; repeat rewrite andb_true_iff in E.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with
  | H : (_ <=? _) = true |- _ => apply Nat.leb_le in H
  | H : (_ =? _) = true |- _ => apply Nat.eqb_eq in H end.
  constructor; assumption.
Qed.

(** ** The link between kernel bodies and source gates, decided *)

Definition instrs_eqb (a b : list structured_instruction) : bool :=
  if list_eq_dec structured_instruction_eq_dec a b then true else false.
Lemma instrs_eqb_sound : forall a b, instrs_eqb a b = true -> a = b.
Proof. intros a b; unfold instrs_eqb; destruct (list_eq_dec _ a b); [auto|discriminate]. Qed.

Fixpoint assoc_nat (pairs : list (nat * nat)) (x : nat) : nat :=
  match pairs with [] => x | (k, v) :: rest => if Nat.eqb k x then v else assoc_nat rest x end.

(** The renaming read off a kernel body and a source body, position by position. *)
Fixpoint body_pairs (kb sb : list structured_instruction) : list (nat * nat) :=
  match kb, sb with
  | FloatingInstruction r _ ops :: kr, FloatingInstruction r' _ ops' :: sr => (r, r') :: combine ops ops' ++ body_pairs kr sr
  | _ :: kr, _ :: sr => body_pairs kr sr
  | _, _ => [] end.

Fixpoint inj_onb (f : nat -> nat) (dom : list nat) : bool :=
  match dom with [] => true
  | x :: rest => forallb (fun y => Nat.eqb x y || negb (Nat.eqb (f x) (f y))) rest && inj_onb f rest end.
Lemma inj_onb_sound : forall f dom, inj_onb f dom = true -> inj_on f dom.
Proof.
  intros f dom; induction dom as [|x rest IH]; intros E a b Ia Ib Eab; [destruct Ia|].
  cbn [inj_onb] in E; apply andb_true_iff in E as [All Rest].
  rewrite forallb_forall in All.
  destruct Ia as [<-|Ia], Ib as [<-|Ib]; [reflexivity| | |exact (IH Rest a b Ia Ib Eab)].
  - specialize (All b Ib); apply orb_true_iff in All as [E|E]; [apply Nat.eqb_eq in E; exact E|].
    rewrite Eab, Nat.eqb_refl in E; discriminate.
  - specialize (All a Ia); apply orb_true_iff in All as [E|E]; [apply Nat.eqb_eq in E; symmetry; exact E|].
    rewrite Eab, Nat.eqb_refl in E; discriminate.
Qed.

Definition gate_fn (kd : RnnKernel.rnn_dims) (g : nat) (gate : rnn_gate) : nat -> nat :=
  assoc_nat ((id_gh, rg_gh gate) :: (id_agx, match rg_gx gate with Some x => x | None => 0 end) ::
    body_pairs (rd_act kd (Nat.eqb g 2)) (rg_body gate)).

Definition gate_linkb (kd : RnnKernel.rnn_dims) (g : nat) (gate : rnn_gate) : bool :=
  let f := gate_fn kd g gate in
  instrs_eqb (rg_body gate) (rename f (rd_act kd (Nat.eqb g 2))) && Nat.eqb (rg_gh gate) (f id_gh) &&
  match rg_gx gate with Some x => Nat.eqb x (f id_agx) | None => false end &&
  Nat.eqb (rg_out gate) (f (rd_act_out kd (Nat.eqb g 2))) &&
  inj_onb f ([id_gh; id_agx] ++ bd_results (rd_act kd (Nat.eqb g 2))).

Lemma gate_linkb_sound : forall kd g gate, gate_linkb kd g gate = true -> gate_link kd g gate.
Proof.
  intros kd g gate E; unfold gate_linkb in E; repeat rewrite andb_true_iff in E.
  destruct E as [[[[Eb Eh] Ex] Eo] Ei].
  exists (gate_fn kd g gate); split; [exact (instrs_eqb_sound _ _ Eb)|].
  split; [apply Nat.eqb_eq; exact Eh|]. split; [destruct (rg_gx gate); [apply Nat.eqb_eq in Ex; rewrite Ex; reflexivity|discriminate]|].
  split; [apply Nat.eqb_eq; exact Eo|exact (inj_onb_sound _ _ Ei)].
Qed.

Definition opt_eqb (a b : option nat) : bool :=
  match a, b with Some x, Some y => Nat.eqb x y | None, None => true | _, _ => false end.
Lemma opt_eqb_sound : forall a b, opt_eqb a b = true -> a = b.
Proof. intros [x|] [y|] E; cbn in E; try discriminate; [apply Nat.eqb_eq in E; subst|]; reflexivity. Qed.
Fixpoint nats_eqb (a b : list nat) : bool :=
  match a, b with [], [] => true | x :: xs, y :: ys => Nat.eqb x y && nats_eqb xs ys | _, _ => false end.
Lemma nats_eqb_sound : forall a b, nats_eqb a b = true -> a = b.
Proof.
  induction a as [|x xs IH]; intros [|y ys] E; cbn in E; try discriminate; [reflexivity|].
  apply andb_true_iff in E as [E1 E2]; apply Nat.eqb_eq in E1; subst; f_equal; exact (IH _ E2).
Qed.

Definition rnn_linkb (kd : RnnKernel.rnn_dims) (cell : rnn_cell) : bool :=
  rd_lstm kd && Nat.eqb (length (rc_gates cell)) 4 &&
  forallb (fun g => gate_linkb kd g (nth g (rc_gates cell) rn_default_gate)) (seq 0 4) &&
  instrs_eqb (rc_body cell) (rd_cell kd) && nats_eqb (rc_acts cell) (map id_aval (seq 0 4)) &&
  match rc_gx cell with [] => true | _ => false end &&
  opt_eqb (rc_c cell) (Some id_cold) && opt_eqb (rc_h cell) None && Nat.eqb (rc_hout cell) (rd_cell_h kd) &&
  opt_eqb (rc_cout cell) (Some (rd_cell_c kd)).

Lemma rnn_linkb_sound : forall kd cell, rnn_linkb kd cell = true -> rnn_link kd cell.
Proof.
  intros kd cell E; unfold rnn_linkb in E; repeat rewrite andb_true_iff in E.
  destruct E as [[[[[[[[[El En] Eg] Eb] Ea] Ex] Ec] Eh] Eho] Eco].
  split; [exact El|]. split; [apply Nat.eqb_eq; exact En|].
  split; [intros g Lg; rewrite forallb_forall in Eg; apply gate_linkb_sound, Eg, in_seq; lia|].
  split; [exact (instrs_eqb_sound _ _ Eb)|]. split; [exact (nats_eqb_sound _ _ Ea)|].
  split; [destruct (rc_gx cell); [reflexivity|discriminate]|].
  split; [exact (opt_eqb_sound _ _ Ec)|]. split; [exact (opt_eqb_sound _ _ Eh)|].
  split; [apply Nat.eqb_eq; exact Eho|exact (opt_eqb_sound _ _ Eco)].
Qed.

Lemma rnn_link_lstm : forall kd cell, rnn_link kd cell -> rt_lstm cell = true.
Proof. intros kd cell L; destruct L as [_ [_ [_ [_ [_ [_ [_ [_ [_ Eco]]]]]]]]]; unfold rt_lstm; rewrite Eco; reflexivity. Qed.

(** ** The proposal and the kernel dimensions built from it *)

Record rnn_proposal := {
  rp_ids : rnn_ids;
  rp_sd : RnnStep.rnn_dims;
  rp_cell : rnn_cell;
  rp_units : nat;
  rp_groups : nat;
  rp_threads : nat;
}.

Fixpoint index_of (x : nat) (l : list nat) : option nat :=
  match l with [] => None | y :: rest => if Nat.eqb x y then Some 0 else option_map S (index_of x rest) end.

(** The canonical kernel names of a gate's ids: gh and gx to the kernel's fixed inputs, the i-th result to the
    [body_tag] id of index [i + 1]. *)
Definition canon (gate : rnn_gate) (x : nat) : nat :=
  if Nat.eqb x (rg_gh gate) then id_gh else
  if opt_eqb (Some x) (rg_gx gate) then id_agx else
  match index_of x (map rs_result (rg_body gate)) with Some i => body_tag + 128 * S i | None => x end.

Definition rnn_pass_dims (p : rnn_proposal) : RnnKernel.rnn_dims :=
  let sd := rp_sd p in let cell := rp_cell p in
  let gate b := nth (if b : bool then 2 else 0) (rc_gates cell) rn_default_gate in
  let gx_b := rn_dirs sd * (4 * rn_hidden sd) in let out_b := rn_dirs sd * rn_hidden sd in
  {| rd_lstm := true; rd_hidden := rn_hidden sd; rd_batch := rn_batch sd; rd_units := rp_units p;
     rd_slices := rn_slices sd; rd_groups := rp_groups p; rd_threads := rp_threads p; rd_steps := rn_steps sd;
     rd_gx_t := rn_batch sd * gx_b; rd_gx_b := gx_b; rd_out_t := rn_batch sd * out_b; rd_out_b := out_b;
     rd_act := fun b => rename (canon (gate b)) (rg_body (gate b));
     rd_act_out := fun b => canon (gate b) (rg_out (gate b));
     rd_cell := rc_body cell; rd_cell_h := rc_hout cell;
     rd_cell_c := match rc_cout cell with Some c => c | None => 0 end |}.

Definition rnn_pass_checkb (p : rnn_proposal) (source : structured_region) : bool :=
  let kd := rnn_pass_dims p in
  rnn_dims_okb kd && rnn_body_checks kd && persistent_spec_check (rnn_spec kd) &&
  rnn_layoutb kd (rp_sd p) && (1 <=? rn_dirs (rp_sd p)) && rnn_linkb kd (rp_cell p) &&
  rnn_source_checkb (rp_ids p) (rp_sd p) (rp_cell p) source.

(** The pass: the persistent kernel of an accepted proposal, nothing otherwise. *)
Definition rnn_pass (p : rnn_proposal) (source : structured_region) : option persistent_spec :=
  if rnn_pass_checkb p source then Some (rnn_spec (rnn_pass_dims p)) else None.

Theorem rnn_pass_sound : forall p source spec, rnn_pass p source = Some spec ->
  let kd := rnn_pass_dims p in
  spec = rnn_spec kd /\ persistent_spec_check spec = true /\
  rnn_dims_ok kd /\ rnn_body_checks kd = true /\ (1 <= rn_dirs (rp_sd p) <= 2) /\ rnn_layout kd (rp_sd p) /\
  rnn_link kd (rp_cell p) /\ rnn_source_checkb (rp_ids p) (rp_sd p) (rp_cell p) source = true /\
  rt_lstm (rp_cell p) = true.
Proof.
  intros p source spec E kd; unfold rnn_pass in E.
  destruct (rnn_pass_checkb p source) eqn:C; [|discriminate]; injection E as <-.
  unfold rnn_pass_checkb in C; repeat rewrite andb_true_iff in C.
  destruct C as [[[[[[Ok Bodies] Spec] Lay] Dirs] Link] Src]; apply Nat.leb_le in Dirs.
  pose proof (rnn_layoutb_sound _ _ Lay) as L.
  split; [reflexivity|]. split; [exact Spec|]. split; [exact (rnn_dims_okb_sound _ Ok)|]. split; [exact Bodies|].
  split; [split; [exact Dirs|exact (ly_dirs _ _ L)]|]. split; [exact L|].
  split; [exact (rnn_linkb_sound _ _ Link)|]. split; [exact Src|exact (rnn_link_lstm _ _ (rnn_linkb_sound _ _ Link))].
Qed.

(** ** Soundness: the grid run ends with the serial source's out and cn words *)

Open Scope Z_scope.

Theorem rnn_pass_refines_serial : forall device, grid_barrier_conformance device ->
  forall (p : rnn_proposal) (source : structured_region) (spec : persistent_spec),
  rnn_pass p source = Some spec ->
  let kd := rnn_pass_dims p in let sd := rp_sd p in let ids := rp_ids p in
  let H := rn_hidden sd in let B := rn_batch sd in let S := rn_slices sd in let N := rn_rows sd in
  let D := rn_dirs sd in let T := rn_steps sd in
  forall (l : grid_launch) (init final : byte_memory)
    (vd : Z -> nat -> memref_descriptor) (dom : Z -> nat -> memory_domain) (base : Z -> nat -> Z)
    (w bias gx h0w c0w : nat -> Z)
    context env m0 fuel expected types vals sfinal
    (Vw Vbias Vgx Vh0 Vc0 Vout Vcn Vhs Vws Vgh : memref_descriptor),
  let cfg := settings_memory (grid_launch_settings l) in
  let a := fun k => view_allocation (vd 0 k) in
  (* the device run: launch shape and runtime contract (the runtime's obligation) *)
  grid_launch_body l = persistent_body spec -> grid_runtime_contract l init ->
  rnn_launch_ok kd D (grid_launch_settings l) (grid_launch_capabilities l) (grid_launch_participants l) init vd dom base ->
  (forall i, word_valid (w i) /\ word_valid (bias i) /\ word_valid (gx i) /\ word_valid (h0w i) /\ word_valid (c0w i)) ->
  words_at cfg init (a id_whh) (D * N * H) w -> words_at cfg init (a id_bhh) (D * N) bias ->
  words_at cfg init (a id_gx) (T * B * D * N) gx -> words_at cfg init (a id_h0) (D * B * H) h0w ->
  words_at cfg init (a id_c0) (D * B * H) c0w ->
  device l init final ->
  (* the serial source run over the same caller words (rnn_source_run's hypotheses, all T steps) *)
  check_execution_context Index64 context = Returned tt ->
  env (ri_w ids) = Some (FloatingMemrefBinding Binary32 Vw) -> env (ri_bias ids) = Some (FloatingMemrefBinding Binary32 Vbias) ->
  env (ri_gx ids) = Some (FloatingMemrefBinding Binary32 Vgx) -> env (ri_h0 ids) = Some (FloatingMemrefBinding Binary32 Vh0) ->
  env (ri_c0 ids) = Some (FloatingMemrefBinding Binary32 Vc0) -> env (ri_out ids) = Some (FloatingMemrefBinding Binary32 Vout) ->
  env (ri_cn ids) = Some (FloatingMemrefBinding Binary32 Vcn) -> env (ri_hs ids) = Some (FloatingMemrefBinding Binary32 Vhs) ->
  env (ri_ws ids) = Some (FloatingMemrefBinding Binary32 Vws) -> env (ri_gh ids) = Some (FloatingMemrefBinding Binary32 Vgh) ->
  env (ri_count ids) = Some (ScalarBinding (Bits Index (Z.of_nat T))) ->
  NoDup [view_allocation Vout; view_allocation Vcn; view_allocation Vhs; view_allocation Vws; view_allocation Vgh] ->
  (forall x, In x [view_allocation Vw; view_allocation Vbias; view_allocation Vgx; view_allocation Vh0; view_allocation Vc0] ->
    ~ In x [view_allocation Vout; view_allocation Vcn; view_allocation Vhs; view_allocation Vws; view_allocation Vgh]) ->
  rs_view cfg context ReadAccess m0 Vw (Z.of_nat (D*N*H)) -> rs_view cfg context ReadAccess m0 Vbias (Z.of_nat (D*N)) ->
  rs_view cfg context ReadAccess m0 Vgx (Z.of_nat (T*B*D*N)) -> rs_view cfg context ReadAccess m0 Vh0 (Z.of_nat (D*B*H)) ->
  rs_view cfg context ReadAccess m0 Vc0 (Z.of_nat (D*B*H)) -> rs_view cfg context ReadAccess m0 Vhs (Z.of_nat (D*B*H)) ->
  rs_view cfg context ReadAccess m0 Vcn (Z.of_nat (D*B*H)) -> rs_view cfg context ReadAccess m0 Vws (Z.of_nat (D*S*N*B)) ->
  rs_view cfg context ReadAccess m0 Vgh (Z.of_nat (D*N*B)) ->
  rs_view cfg context WriteAccess m0 Vhs (Z.of_nat (D*B*H)) -> rs_view cfg context WriteAccess m0 Vcn (Z.of_nat (D*B*H)) ->
  rs_view cfg context WriteAccess m0 Vws (Z.of_nat (D*S*N*B)) -> rs_view cfg context WriteAccess m0 Vgh (Z.of_nat (D*N*B)) ->
  rs_view cfg context WriteAccess m0 Vout (Z.of_nat (T*B*D*H)) ->
  rk_words cfg m0 Vw (D*N*H) w -> rk_words cfg m0 Vbias (D*N) bias -> rk_words cfg m0 Vgx (T*B*D*N) gx ->
  rk_words cfg m0 Vh0 (D*B*H) h0w -> rk_words cfg m0 Vc0 (D*B*H) c0w ->
  eval_region_in_context fuel Index64 cfg context expected types source env m0 = Returned (vals, sfinal) ->
  (forall t d b j, (t < T)%nat -> (d < D)%nat -> (b < B)%nat -> (j < H)%nat -> exists bytes,
    word_at sfinal (view_allocation Vout) (Z.of_nat (rn_out_index sd t b d j)) bytes /\
    word_at final (a id_out) (Z.of_nat (rn_out_index sd t b d j)) bytes) /\
  (forall d b j, (d < D)%nat -> (b < B)%nat -> (j < H)%nat -> exists bytes,
    word_at sfinal (view_allocation Vcn) (Z.of_nat (rn_state_index sd d b j)) bytes /\
    word_at final (a id_cn) (Z.of_nat (rn_state_index sd d b j)) bytes) /\
  words_at cfg final (a id_whh) (D * N * H) w /\ words_at cfg final (a id_bhh) (D * N) bias /\
  words_at cfg final (a id_gx) (T * B * D * N) gx /\ words_at cfg final (a id_h0) (D * B * H) h0w /\
  words_at cfg final (a id_c0) (D * B * H) c0w.
Proof.
  intros device P1 p source spec Pass kd sd ids H B S N D T l init final vd dom base w bias gx h0w c0w
    context env m0 fuel expected types vals sfinal Vw Vbias Vgx Vh0 Vc0 Vout Vcn Vhs Vws Vgh cfg a
    Body Contract L Valid Ww Wb Wg Wh Wc Dev Ctx Ew Eb Eg Eh Ec Eo Ecn Ehs Ews Egh Ecount Nd Sep
    R1 R2 R3 R4 R5 R6 R7 R8 R9 W1 W2 W3 W4 W5 K1 K2 K3 K4 K5 Run.
  destruct (rnn_pass_sound _ _ _ Pass) as [Espec [_ [Ok [Checks [Dirs [Lay [Link [Src Lstm]]]]]]]].
  fold kd in Espec, Ok, Checks, Lay, Link. subst spec.
  destruct (rnn_lstm_kernel_refines_source device P1 kd D sd (rp_cell p) l init final vd dom base w bias gx h0w c0w
    Ok Checks Dirs Lay eq_refl Link Body Contract L Valid Ww Wb Wg Wh Wc Dev) as [Kout [Kcn Kin]].
  destruct (rnn_source_run cfg context ids sd (rp_cell p) source env m0 fuel expected types vals sfinal T
    Vw Vbias Vgx Vh0 Vc0 Vout Vcn Vhs Vws Vgh w bias gx h0w c0w Ctx Src Lstm Ew Eb Eg Eh Ec Eo Ecn Ehs Ews Egh Ecount
    (Nat.le_refl _) Nd Sep R1 R2 R3 R4 R5 R6 R7 R8 R9 W1 W2 W3 W4 W5 K1 K2 K3 K4 K5 Run) as [Sout [Scn _]].
  split; [|split; [|exact Kin]].
  - intros t d b j Lt Ld Lb Lj.
    (* every time row is the step [g] of direction [d] with [rn_time d g = t] *)
    assert (Tm : exists g, (g < T)%nat /\ rn_time sd d g = t).
    { unfold rn_time; destruct (Nat.eqb d 0); [exists t; split; [exact Lt|reflexivity]|].
      exists (T - 1 - t)%nat; split; [lia|]. unfold T in Lt; lia. }
    destruct Tm as [g [Lg <-]].
    eexists; split; [exact (Sout g d b j Lg Ld Lb Lj)|exact (Kout g d b j Lg Ld Lb Lj)].
  - intros d b j Ld Lb Lj; eexists; split; [exact (Scn d b j Ld Lb Lj)|exact (Kcn d b j Ld Lb Lj)].
Qed.
