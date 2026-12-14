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
From Kcert.Analyses.grid Require Import RnnGruSerialTemplate RnnGruSerialMain.
From Kcert.Forms.rnn_persistent Require Import RnnPassSerial RnnGruLink RnnGruProposal RnnGruFinalKernel RnnGruStageBytes.
Open Scope Z_scope.
Theorem gru_serial_pass_caller_bytes : forall device, grid_barrier_conformance device ->
  forall (p : rnn_serial_proposal) (pos:gru_hidden_indices) (source : structured_region) (spec : persistent_spec),
  gru_serial_pass p pos source = Some spec ->
  let kd := gru_kernel_dims p in let sd := rsp_sd p in let ids := rsp_ids p in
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
  rs_view cfg context ReadAccess m0 Vout (Z.of_nat (T*B*D*H)) ->

  rs_view cfg context WriteAccess m0 Vout (Z.of_nat (T*B*D*H)) ->
  rs_view cfg context WriteAccess m0 Vhn (Z.of_nat (D*B*H)) ->
  rk_words cfg m0 Vw (D*N*H) w -> rk_words cfg m0 Vbias (D*N) bias -> rk_words cfg m0 Vgx (T*B*D*N) gx ->
  rk_words cfg m0 Vh0 (D*B*H) h0w ->
  eval_region_in_context fuel Index64 cfg context expected types source env m0 = Returned (vals, sfinal) ->
  forall input,
  let listed:=fun id=>existsb (fun entry=>Nat.eqb id (entry_identity entry)) (input_caller input) in
  view_allocation Vout=a id_out -> view_allocation Vhn=a id_hn ->
  (forall id,listed id=true -> m0 id=init id /\ exists allocation,init id=Some allocation /\ allocation_domain allocation=GlobalDomain) ->
  (forall id,listed id=true -> forall block k,0<=block<z D*z (rd_hidden kd / rd_units kd) ->
    In k shared_ids -> view_allocation (vd block k)<>id) ->
  byte_memory_equiv (caller_result input sfinal) (caller_result input final).
Proof.
 intros device P1 p pos source spec Pass kd sd ids H B N D T l init final vd dom base w bias gx h0w c0w
   context env m0 fuel expected types vals sfinal Vw Vbias Vgx Vh0 Vc0 Vout Vcn Vhn cfg a
   Body Contract L Valid Ww Wb Wg Wh Dev Ctx Ew Eb Eg Eh Ec Eo Ecn Ehn Nd Sep
   R1 R2 R3 R4 R6 W1 W3 K1 K2 K3 K4 Run input listed Ao Ah Origins Scratch.
 destruct (gru_serial_pass_sound _ _ _ _ Pass) as [Espec [_ [Ok [Gru [Checks [Dirs [Lay [Link Src]]]]]]]].
 fold kd in Espec,Ok,Gru,Checks,Lay,Link;subst spec.
 destruct (gru_device_result device P1 kd D sd (rsp_cell p) l init final vd dom base w bias gx h0w c0w
    Ok Gru Checks Dirs Lay eq_refl Link Body Contract L Valid Ww Wb Wg Wh Dev)
   as (canonical & Eq & Headers & Frame & Kout & Khn).
 pose proof Src as Tests;unfold gru_serial_check in Tests;repeat rewrite andb_true_iff in Tests.
 destruct Tests as [[[Three Dims] Checked] _];apply Nat.eqb_eq in Three.
 destruct (gru_serial_run cfg context Ctx ids sd (rsp_cell p) Dims pos Three Checked Vw Vbias Vgx Vh0 Vc0 Vout Vcn Vhn
   w bias gx h0w c0w m0 Nd Sep R1 R2 R3 R4 R6 W1 W3 K1 K2 K3 K4 env fuel expected types source vals sfinal
   Src Ew Eb Eg Eh Ec Eo Ecn Ehn Run) as [Hs [Fs [_ [Sout Shn]]]].
 eapply (gru_stage_caller_bytes sd kd D vd Vout Vhn input m0 init sfinal canonical final);
   [exact Ao|exact Ah|exact Origins|exact Scratch|exact Hs|exact Fs|exact Headers|exact Frame|exact Eq| |].
 - intros t d b j Lt Ld Lb Lj;assert (Time:exists g,(g<T)%nat /\ rn_time sd d g=t).
   { unfold rn_time;destruct (Nat.eqb d 0);[exists t;auto|exists (T-1-t)%nat;unfold T in *;split;lia]. }
   destruct Time as [g [Lg <-]];eexists;split;[exact (proj1 (Sout g d b j Lg Ld Lb Lj))|rewrite Ao;exact (Kout g d b j Lg Ld Lb Lj)].
 - intros d b j Ld Lb Lj;eexists;split;[exact (Shn d b j Ld Lb Lj)|rewrite Ah;exact (Khn d b j Ld Lb Lj)].
Qed.
