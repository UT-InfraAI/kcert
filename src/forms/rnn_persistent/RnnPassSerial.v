(** * M11 (B3): the persistent LSTM pass over the scratch-free serial source

    The same pass as [rnn_pass] (RnnPass.v), with the source template check of B3
    ([rnn_serial_checkb], RnnSerialTemplate.v: parameters exactly the kernel's eight views) in place of
    M10's. [rnn_serial_pass_refines]: under P1, the runtime contract and the launch condition, every device
    run of the emitted kernel ends with exactly the out, cn and hn words of every successful serial run of
    the checked source over the same caller words, and the caller's inputs unchanged. No premise beyond
    P1, no axiom. *)

From Stdlib Require Import Lists.List ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits ExecutionOutcome RuntimeTypes RuntimeBinding
  Structured StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier HardwareArithmetic GridBarrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep Interleaving Barrier AccessEvents
  Trace MemoryEquivalence AddressBinding Progress PhaseAdmission GridRelease.
From Kcert.Analyses.phases Require Import WordMemory.
From Kcert.Analyses Require Import grid.GridStructure grid.GridPhases grid.GridPhaseKernel grid.RnnStep
  grid.RnnSourceRun grid.RnnSourcePhases grid.RnnSourceTemplate grid.RnnSerialTemplate grid.RnnSerialMain.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun2 RnnBody RnnEnv RnnCheck RnnLinkCell RnnValue
  RnnValueIndex RnnFinalLaunch RnnFinalKernel RnnPass RnnStageBytes.
From Kcert.Spec.machine Require Import FiniteMemory NormalizedInvocation.
From Kcert.Spec.problem Require Import BaselineSource.
From Kcert.Forms.rnn_persistent Require Import RnnFootPairs.
Import ListNotations.
Open Scope nat_scope.

(** The proposal: the B3 identities certificate, the layer dimensions, the source cell record, the tuning. *)
Record rnn_serial_proposal := {
  rsp_ids : serial_ids;
  rsp_sd : RnnStep.rnn_dims;
  rsp_cell : rnn_cell;
  rsp_units : nat;
  rsp_groups : nat;
  rsp_threads : nat;
}.

(** The kernel dimensions, built exactly as [rnn_pass_dims]. *)
Definition rnn_serial_dims (p : rnn_serial_proposal) : RnnKernel.rnn_dims :=
  rnn_pass_dims {| rp_ids := {| ri_w:=0; ri_bias:=0; ri_gx:=0; ri_h0:=0; ri_c0:=0; ri_out:=0; ri_cn:=0; ri_hs:=0; ri_ws:=0;
      ri_gh:=0; ri_count:=0; ri_zero:=0; ri_one:=0; ri_ks:=0; ri_slices:=0; ri_batch:=0; ri_hidden:=0; ri_rows:=0; ri_dirs:=0;
      ri_last:=0; ri_cells:=0; ri_parts:=0; ri_reds:=0; ri_snb:=0; ri_nb:=0; ri_fzero:=0; ri_pe:=0; ri_ph:=0; ri_pc:=0; ri_g:=0;
      ri_ae:=0; ri_ab:=0; ri_a1:=0; ri_an:=0; ri_a2:=0; ri_aq:=0; ri_ad:=0; ri_adn0:=0; ri_adn:=0; ri_awrow:=0; ri_aqk:=0;
      ri_awbase:=0; ri_adb0:=0; ri_adb:=0; ri_ahrow:=0; ri_ahbase:=0; ri_ak:=0; ri_aacc:=0; ri_awi:=0; ri_ahi:=0; ri_awv:=0;
      ri_ahv:=0; ri_anext:=0; ri_adot:=0; ri_re:=0; ri_rb:=0; ri_rm:=0; ri_rd:=0; ri_rn:=0; ri_r1:=0; ri_r2:=0; ri_r3:=0;
      ri_rbase:=0; ri_rq:=0; ri_racc:=0; ri_roff:=0; ri_ridx:=0; ri_rx:=0; ri_rnext:=0; ri_rtotal:=0; ri_rbv:=0; ri_rgh:=0;
      ri_ce:=0; ri_cj:=0; ri_cr:=0; ri_cb:=0; ri_cd:=0; ri_crv:=0; ri_cz:=0; ri_ct:=0; ri_co1:=0; ri_co2:=0; ri_co3:=0;
      ri_co4:=0; ri_co5:=0; ri_coi:=0; ri_cgxb:=0; ri_cdn:=0; ri_gates:=[] |};
    rp_sd := rsp_sd p; rp_cell := rsp_cell p; rp_units := rsp_units p; rp_groups := rsp_groups p; rp_threads := rsp_threads p |}.

Definition rnn_serial_pass_checkb (p : rnn_serial_proposal) (source : structured_region) : bool :=
  let kd := rnn_serial_dims p in
  rnn_dims_okb kd && rnn_body_checks kd && persistent_spec_check (rnn_spec kd) &&
  rnn_layoutb kd (rsp_sd p) && (1 <=? rn_dirs (rsp_sd p)) && rnn_linkb kd (rsp_cell p) &&
  rnn_serial_checkb (rsp_ids p) (rsp_sd p) (rsp_cell p) source.

Definition rnn_serial_pass (p : rnn_serial_proposal) (source : structured_region) : option persistent_spec :=
  if rnn_serial_pass_checkb p source then Some (rnn_spec (rnn_serial_dims p)) else None.

Theorem rnn_serial_pass_sound : forall p source spec, rnn_serial_pass p source = Some spec ->
  let kd := rnn_serial_dims p in
  spec = rnn_spec kd /\ persistent_spec_check spec = true /\
  rnn_dims_ok kd /\ rnn_body_checks kd = true /\ (1 <= rn_dirs (rsp_sd p) <= 2) /\ rnn_layout kd (rsp_sd p) /\
  rnn_link kd (rsp_cell p) /\ rnn_serial_checkb (rsp_ids p) (rsp_sd p) (rsp_cell p) source = true.
Proof.
  intros p source spec E kd; unfold rnn_serial_pass in E.
  destruct (rnn_serial_pass_checkb p source) eqn:C; [|discriminate]; injection E as <-.
  unfold rnn_serial_pass_checkb in C; repeat rewrite andb_true_iff in C.
  destruct C as [[[[[[Ok Bodies] Spec] Lay] Dirs] Link] Src]; apply Nat.leb_le in Dirs.
  pose proof (rnn_layoutb_sound _ _ Lay) as L.
  split; [reflexivity|]. split; [exact Spec|]. split; [exact (rnn_dims_okb_sound _ Ok)|]. split; [exact Bodies|].
  split; [split; [exact Dirs|exact (ly_dirs _ _ L)]|]. split; [exact L|].
  split; [exact (rnn_linkb_sound _ _ Link)|exact Src].
Qed.

Open Scope Z_scope.

(** Under P1 the grid run ends with the serial source's out, cn and hn words (same bytes), and the caller's
    input words unchanged; the serial run leaves every other allocation unchanged. *)
Theorem rnn_serial_pass_refines : forall device, grid_barrier_conformance device ->
  forall (p : rnn_serial_proposal) (source : structured_region) (spec : persistent_spec),
  rnn_serial_pass p source = Some spec ->
  let kd := rnn_serial_dims p in let sd := rsp_sd p in let ids := rsp_ids p in
  let H := rn_hidden sd in let B := rn_batch sd in let N := rn_rows sd in
  let D := rn_dirs sd in let T := rn_steps sd in
  forall (l : grid_launch) (init final : byte_memory)
    (vd : Z -> nat -> memref_descriptor) (dom : Z -> nat -> memory_domain) (base : Z -> nat -> Z)
    (w bias gx h0w c0w : nat -> Z)
    context env m0 fuel expected types vals sfinal
    (Vw Vbias Vgx Vh0 Vc0 Vout Vcn Vhn : memref_descriptor),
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
  (* the serial source run over the same caller words (rnn_serial_run's hypotheses) *)
  check_execution_context Index64 context = Returned tt ->
  env (si_w ids) = Some (FloatingMemrefBinding Binary32 Vw) -> env (si_bias ids) = Some (FloatingMemrefBinding Binary32 Vbias) ->
  env (si_gx ids) = Some (FloatingMemrefBinding Binary32 Vgx) -> env (si_h0 ids) = Some (FloatingMemrefBinding Binary32 Vh0) ->
  env (si_c0 ids) = Some (FloatingMemrefBinding Binary32 Vc0) -> env (si_out ids) = Some (FloatingMemrefBinding Binary32 Vout) ->
  env (si_cn ids) = Some (FloatingMemrefBinding Binary32 Vcn) -> env (si_hn ids) = Some (FloatingMemrefBinding Binary32 Vhn) ->
  NoDup [view_allocation Vout; view_allocation Vcn; view_allocation Vhn] ->
  (forall x, In x [view_allocation Vw; view_allocation Vbias; view_allocation Vgx; view_allocation Vh0; view_allocation Vc0] ->
    ~ In x [view_allocation Vout; view_allocation Vcn; view_allocation Vhn]) ->
  rs_view cfg context ReadAccess m0 Vw (Z.of_nat (D*N*H)) -> rs_view cfg context ReadAccess m0 Vbias (Z.of_nat (D*N)) ->
  rs_view cfg context ReadAccess m0 Vgx (Z.of_nat (T*B*D*N)) -> rs_view cfg context ReadAccess m0 Vh0 (Z.of_nat (D*B*H)) ->
  rs_view cfg context ReadAccess m0 Vc0 (Z.of_nat (D*B*H)) -> rs_view cfg context ReadAccess m0 Vout (Z.of_nat (T*B*D*H)) ->
  rs_view cfg context ReadAccess m0 Vcn (Z.of_nat (D*B*H)) ->
  rs_view cfg context WriteAccess m0 Vout (Z.of_nat (T*B*D*H)) -> rs_view cfg context WriteAccess m0 Vcn (Z.of_nat (D*B*H)) ->
  rs_view cfg context WriteAccess m0 Vhn (Z.of_nat (D*B*H)) ->
  rk_words cfg m0 Vw (D*N*H) w -> rk_words cfg m0 Vbias (D*N) bias -> rk_words cfg m0 Vgx (T*B*D*N) gx ->
  rk_words cfg m0 Vh0 (D*B*H) h0w -> rk_words cfg m0 Vc0 (D*B*H) c0w ->
  eval_region_in_context fuel Index64 cfg context expected types source env m0 = Returned (vals, sfinal) ->
  (forall t d b j, (t < T)%nat -> (d < D)%nat -> (b < B)%nat -> (j < H)%nat -> exists bytes,
    word_at sfinal (view_allocation Vout) (Z.of_nat (rn_out_index sd t b d j)) bytes /\
    word_at final (a id_out) (Z.of_nat (rn_out_index sd t b d j)) bytes) /\
  (forall d b j, (d < D)%nat -> (b < B)%nat -> (j < H)%nat -> exists bytes,
    word_at sfinal (view_allocation Vcn) (Z.of_nat (rn_state_index sd d b j)) bytes /\
    word_at final (a id_cn) (Z.of_nat (rn_state_index sd d b j)) bytes) /\
  (forall d b j, (d < D)%nat -> (b < B)%nat -> (j < H)%nat -> exists bytes,
    word_at sfinal (view_allocation Vhn) (Z.of_nat (rn_state_index sd d b j)) bytes /\
    word_at final (a id_hn) (Z.of_nat (rn_state_index sd d b j)) bytes) /\
  (forall x, ~ In x [view_allocation Vout; view_allocation Vcn; view_allocation Vhn] -> sfinal x = m0 x) /\
  words_at cfg final (a id_whh) (D * N * H) w /\ words_at cfg final (a id_bhh) (D * N) bias /\
  words_at cfg final (a id_gx) (T * B * D * N) gx /\ words_at cfg final (a id_h0) (D * B * H) h0w /\
  words_at cfg final (a id_c0) (D * B * H) c0w.
Proof.
  intros device P1 p source spec Pass kd sd ids H B N D T l init final vd dom base w bias gx h0w c0w
    context env m0 fuel expected types vals sfinal Vw Vbias Vgx Vh0 Vc0 Vout Vcn Vhn cfg a
    Body Contract L Valid Ww Wb Wg Wh Wc Dev Ctx Ew Eb Eg Eh Ec Eo Ecn Ehn Nd Sep
    R1 R2 R3 R4 R5 R6 R7 W1 W2 W3 K1 K2 K3 K4 K5 Run.
  destruct (rnn_serial_pass_sound _ _ _ Pass) as [Espec [_ [Ok [Checks [Dirs [Lay [Link Src]]]]]]].
  fold kd in Espec, Ok, Checks, Lay, Link. subst spec.
  destruct (rnn_lstm_kernel_refines_source device P1 kd D sd (rsp_cell p) l init final vd dom base w bias gx h0w c0w
    Ok Checks Dirs Lay eq_refl Link Body Contract L Valid Ww Wb Wg Wh Wc Dev) as [Kout [Kcn Kin]].
  pose proof (rnn_lstm_kernel_hn device P1 kd D sd (rsp_cell p) l init final vd dom base w bias gx h0w c0w
    Ok Checks Dirs Lay eq_refl Link Body Contract L Valid Ww Wb Wg Wh Wc Dev) as Khn.
  destruct (rnn_serial_run cfg context ids sd (rsp_cell p) source env m0 fuel expected types vals sfinal
    Vw Vbias Vgx Vh0 Vc0 Vout Vcn Vhn w bias gx h0w c0w Ctx Src Ew Eb Eg Eh Ec Eo Ecn Ehn
    Nd Sep R1 R2 R3 R4 R5 R6 R7 W1 W2 W3 K1 K2 K3 K4 K5 Run) as [Sout [Scn [Shn Sfr]]].
  split; [|split; [|split; [|split; [exact Sfr|exact Kin]]]].
  - intros t d b j Lt Ld Lb Lj.
    assert (Tm : exists g, (g < T)%nat /\ rn_time sd d g = t).
    { unfold rn_time; destruct (Nat.eqb d 0); [exists t; split; [exact Lt|reflexivity]|].
      exists (T - 1 - t)%nat; split; [lia|]. unfold T in Lt; lia. }
    destruct Tm as [g [Lg <-]].
    eexists; split; [exact (Sout g d b j Lg Ld Lb Lj)|exact (Kout g d b j Lg Ld Lb Lj)].
  - intros d b j Ld Lb Lj; eexists; split; [exact (Scn d b j Ld Lb Lj)|exact (Kcn d b j Ld Lb Lj)].
  - intros d b j Ld Lb Lj; eexists; split; [exact (Shn d b j Ld Lb Lj)|exact (Khn d b j Ld Lb Lj)].
Qed.

Theorem rnn_serial_pass_caller_bytes : forall device, grid_barrier_conformance device ->
  forall (p : rnn_serial_proposal) (source : structured_region) (spec : persistent_spec),
  rnn_serial_pass p source = Some spec ->
  let kd := rnn_serial_dims p in let sd := rsp_sd p in let ids := rsp_ids p in
  let H := rn_hidden sd in let B := rn_batch sd in let N := rn_rows sd in
  let D := rn_dirs sd in let T := rn_steps sd in
  forall (l : grid_launch) (init final : byte_memory)
    (vd : Z -> nat -> memref_descriptor) (dom : Z -> nat -> memory_domain) (base : Z -> nat -> Z)
    (w bias gx h0w c0w : nat -> Z)
    context env m0 fuel expected types vals sfinal
    (Vw Vbias Vgx Vh0 Vc0 Vout Vcn Vhn : memref_descriptor),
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
  (* the serial source run over the same caller words (rnn_serial_run's hypotheses) *)
  check_execution_context Index64 context = Returned tt ->
  env (si_w ids) = Some (FloatingMemrefBinding Binary32 Vw) -> env (si_bias ids) = Some (FloatingMemrefBinding Binary32 Vbias) ->
  env (si_gx ids) = Some (FloatingMemrefBinding Binary32 Vgx) -> env (si_h0 ids) = Some (FloatingMemrefBinding Binary32 Vh0) ->
  env (si_c0 ids) = Some (FloatingMemrefBinding Binary32 Vc0) -> env (si_out ids) = Some (FloatingMemrefBinding Binary32 Vout) ->
  env (si_cn ids) = Some (FloatingMemrefBinding Binary32 Vcn) -> env (si_hn ids) = Some (FloatingMemrefBinding Binary32 Vhn) ->
  NoDup [view_allocation Vout; view_allocation Vcn; view_allocation Vhn] ->
  (forall x, In x [view_allocation Vw; view_allocation Vbias; view_allocation Vgx; view_allocation Vh0; view_allocation Vc0] ->
    ~ In x [view_allocation Vout; view_allocation Vcn; view_allocation Vhn]) ->
  rs_view cfg context ReadAccess m0 Vw (Z.of_nat (D*N*H)) -> rs_view cfg context ReadAccess m0 Vbias (Z.of_nat (D*N)) ->
  rs_view cfg context ReadAccess m0 Vgx (Z.of_nat (T*B*D*N)) -> rs_view cfg context ReadAccess m0 Vh0 (Z.of_nat (D*B*H)) ->
  rs_view cfg context ReadAccess m0 Vc0 (Z.of_nat (D*B*H)) -> rs_view cfg context ReadAccess m0 Vout (Z.of_nat (T*B*D*H)) ->
  rs_view cfg context ReadAccess m0 Vcn (Z.of_nat (D*B*H)) ->
  rs_view cfg context WriteAccess m0 Vout (Z.of_nat (T*B*D*H)) -> rs_view cfg context WriteAccess m0 Vcn (Z.of_nat (D*B*H)) ->
  rs_view cfg context WriteAccess m0 Vhn (Z.of_nat (D*B*H)) ->
  rk_words cfg m0 Vw (D*N*H) w -> rk_words cfg m0 Vbias (D*N) bias -> rk_words cfg m0 Vgx (T*B*D*N) gx ->
  rk_words cfg m0 Vh0 (D*B*H) h0w -> rk_words cfg m0 Vc0 (D*B*H) c0w ->
  eval_region_in_context fuel Index64 cfg context expected types source env m0 = Returned (vals, sfinal) ->
  forall input,
  let listed:=fun id=>existsb (fun entry=>Nat.eqb id (entry_identity entry)) (input_caller input) in
  view_allocation Vout=a id_out -> view_allocation Vcn=a id_cn -> view_allocation Vhn=a id_hn ->
  (forall id,listed id=true -> m0 id=init id /\ exists allocation,init id=Some allocation /\ allocation_domain allocation=GlobalDomain) ->
  (forall id,listed id=true -> forall block k,0<=block<z D*z (rd_hidden kd / rd_units kd) ->
    In k shared_ids -> view_allocation (vd block k)<>id) ->
  byte_memory_equiv (caller_result input sfinal) (caller_result input final).
Proof.
  intros device P1 p source spec Pass kd sd ids H B N D T l init final vd dom base w bias gx h0w c0w
    context env m0 fuel expected types vals sfinal Vw Vbias Vgx Vh0 Vc0 Vout Vcn Vhn cfg a
    Body Contract L Valid Ww Wb Wg Wh Wc Dev Ctx Ew Eb Eg Eh Ec Eo Ecn Ehn Nd Sep
    R1 R2 R3 R4 R5 R6 R7 W1 W2 W3 K1 K2 K3 K4 K5 Run input listed Ao Ac Ah Origins Scratch.
  destruct (rnn_serial_pass_sound _ _ _ Pass) as [Espec [_ [Ok [Checks [Dirs [Lay [Link Src]]]]]]].
  fold kd in Espec, Ok, Checks, Lay, Link. subst spec.

  destruct (rnn_lstm_kernel_caller_frame device P1 kd D sd (rsp_cell p) l init final vd dom base w bias gx h0w c0w
    Ok Checks Dirs Lay eq_refl Link Body Contract L Valid Ww Wb Wg Wh Wc Dev) as [canonical[Eq[Headers Frame]]].
  destruct (rnn_serial_run_frame cfg context ids sd (rsp_cell p) source env m0 fuel expected types vals sfinal
    Vw Vbias Vgx Vh0 Vc0 Vout Vcn Vhn w bias gx h0w c0w Ctx Src Ew Eb Eg Eh Ec Eo Ecn Ehn Nd Sep
    R1 R2 R3 R4 R5 R6 R7 W1 W2 W3 K1 K2 K3 K4 K5 Run) as [SerialHeaders SerialFrame].
  destruct (rnn_serial_pass_refines device P1 p source _ Pass l init final vd dom base w bias gx h0w c0w
    context env m0 fuel expected types vals sfinal Vw Vbias Vgx Vh0 Vc0 Vout Vcn Vhn
    Body Contract L Valid Ww Wb Wg Wh Wc Dev Ctx Ew Eb Eg Eh Ec Eo Ecn Ehn Nd Sep
    R1 R2 R3 R4 R5 R6 R7 W1 W2 W3 K1 K2 K3 K4 K5 Run) as [Out[Cn[Hn _]]].
  eapply (rnn_stage_caller_bytes sd kd D vd Vout Vcn Vhn input m0 init sfinal canonical final);
    [exact Ao|exact Ac|exact Ah|exact Origins|exact Scratch|exact SerialHeaders|exact SerialFrame|exact Headers|exact Frame|exact Eq| |].
  - intros t d b j Lt Ld Lb Lj;destruct (Out _ _ _ _ Lt Ld Lb Lj) as [bytes[Serial Device]].
    exists bytes;split;[exact Serial|rewrite Ao;exact Device].
  - intros id [->| ->] d b j Ld Lb Lj.
    + destruct (Cn _ _ _ Ld Lb Lj) as [bytes[Serial Device]];exists bytes;split;[exact Serial|rewrite Ac;exact Device].
    + destruct (Hn _ _ _ Ld Lb Lj) as [bytes[Serial Device]];exists bytes;split;[exact Serial|rewrite Ah;exact Device].
Qed.
