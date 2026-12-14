(** * Every memory of the source group chain has only global allocations (#1639 step 4, srcB part 3).
    PlanSrcB2's context transport needs [memory_global_domains (mid o)]. The caller memory [M0] is global
    (GlobalMemoryContext.caller_memory_global_domains); [X] does not change memory, and each iteration of the
    identity-free phase bodies keeps the memory global (GroupContext.global_region_context, source context on both
    sides). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.memory Require Import GlobalMemoryContext.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameIndexLoop SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupContext.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Total RunSpec PassCheck StageChain StageChainLe
  SourceFrames PlanSrcIter.
Import ListNotations.
Open Scope Z_scope.

Section Global.
Variables (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Ctx : check_execution_context Index64 context = Returned tt.
Variables (params:list (nat * runtime_type)) (sbody:structured_region) (zpos:nat) (Rm padw:Z) (plan:group_pipeline_plan).
Hypothesis check : group_pipeline_check Index64 params sbody zpos Rm padw = Some plan.
Hypothesis FreeA : gp_identity_freeb (gkf_body1 (gpp_F plan)) = true.
Hypothesis FreeB : gp_identity_freeb (gkf_body2 (gpp_F plan)) = true.
Variables (sfuel:nat) (E0:runtime_environment) (M0 final:byte_memory) (zR:Z) (s mid:nat -> byte_memory).
Hypothesis Chain : gp_chain_le Index64 cfg context plan sfuel E0 M0 final zR s mid.
Hypothesis G0 : memory_global_domains M0.
Local Notation F := (gpp_F plan).
Local Notation D := (gpp_D plan).

Lemma gp_states_global : forall body (states:nat -> byte_memory) n,
  gp_identity_freeb body = true ->
  (forall k, (k < n)%nat -> exists f env, eval_region_in_context f Index64 cfg context YieldExit [] body env (states k) =
     Returned ([], states (S k))) ->
  memory_global_domains (states 0%nat) -> memory_global_domains (states n).
Proof.
  intros body states n Fr Runs G; induction n as [|n IH]; [exact G|].
  destruct (Runs n ltac:(lia)) as [f [env R]].
  exact (proj2 (global_region_context f Index64 cfg context context YieldExit [] body env (states n) [] (states (S n))
    Ctx Ctx Fr (IH (fun k Hk => Runs k ltac:(lia))) R)).
Qed.

Theorem gp_chain_global : forall o, (o <= Z.to_nat zR * Z.to_nat D)%nat ->
  memory_global_domains (s o) /\ ((o < Z.to_nat zR * Z.to_nat D)%nat -> memory_global_domains (mid o)).
Proof.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ check) as [_ [_ [_ [_ [Rm0 [D0 [KA0 [KB0 _]]]]]]]].
  destruct (gp_phase_static _ _ _ _ _ _ _ check) as [Hlo1 [Hhi1 [Hone1 [Hlo2 [Hhi2 [Hone2 [KAD [KBD _]]]]]]]].
  pose proof Chain as Ch; destruct Ch as [E [fP [rP [ER [Pref [S0 [_ [Rows Cols]]]]]]]].
  assert (Mid : forall o, (o < Z.to_nat zR * Z.to_nat D)%nat -> memory_global_domains (s o) ->
            memory_global_domains (mid o) /\ memory_global_domains (s (S o))).
  { intros o Ho Gs.
    destruct (gp_group_coords D o D0) as [Cr Cd].
    assert (Hr : (o / Z.to_nat D < Z.to_nat zR)%nat) by (apply Nat.Div0.div_lt_upper_bound; lia).
    destruct (Rows _ Hr) as [Er0 [fs [rs [mS [Brow Setup]]]]].
    destruct (Cols o Ho) as [Ec [fc [local [rest [l1 [h1 [s1 [rest2 [l2 [h2 [s2 G]]]]]]]]]]].
    destruct G as [Bd [X [L1 [H1 [S1 [Loop1 [L2 [H2 [S2 [Loop2 _]]]]]]]]]].
    rewrite Cr in Brow; rewrite Cd in Bd.
    assert (Rd : 0 <= Z.of_nat o mod D < D) by (apply Z.mod_pos_bound; lia).
    destruct (gp_src_iterations Index64 cfg context F D E0 (gkf_lo1 F) (gkf_hi1 F) (gkf_one1 F) (gkf_i1 F) (gkf_body1 F)
      (gpp_KA plan) Hlo1 Hhi1 Hone1 KA0 KAD (Z.of_nat o / D) (Z.of_nat o mod D) fP rP E M0 Er0 fs rs mS
      (ER (o / Z.to_nat D)%nat) Ec fc (S rest) rest local (s o) l1 h1 s1 (s o) [] (mid o)
      Pref Brow Setup Bd X L1 H1 S1 Loop1 Rd) as [stA [A0 [AN IterA]]].
    destruct (gp_src_iterations Index64 cfg context F D E0 (gkf_lo2 F) (gkf_hi2 F) (gkf_one2 F) (gkf_i2 F) (gkf_body2 F)
      (gpp_KB plan) Hlo2 Hhi2 Hone2 KB0 KBD (Z.of_nat o / D) (Z.of_nat o mod D) fP rP E M0 Er0 fs rs mS
      (ER (o / Z.to_nat D)%nat) Ec fc (S rest) rest2 local (s o) l2 h2 s2 (mid o) [] (s (S o))
      Pref Brow Setup Bd X L2 H2 S2 Loop2 Rd) as [stB [B0 [BN IterB]]].
    assert (GA : memory_global_domains (mid o)).
    { rewrite <- AN; apply (gp_states_global (gkf_body1 F) stA _ FreeA).
      - intros k Hk; destruct (IterA k Hk) as [l [_ [R _]]]; exists rest, l; exact R.
      - rewrite A0; exact Gs. }
    split; [exact GA|].
    rewrite <- BN; apply (gp_states_global (gkf_body2 F) stB _ FreeB).
    - intros k Hk; destruct (IterB k Hk) as [l [_ [R _]]]; exists rest2, l; exact R.
    - rewrite B0; exact GA. }
  induction o as [|o IH]; intros Ho.
  - rewrite S0; split; [exact G0|intros L; exact (proj1 (Mid 0%nat L ltac:(rewrite S0; exact G0)))].
  - destruct (IH ltac:(lia)) as [Gs Gm].
    assert (Gs' : memory_global_domains (s (S o))) by exact (proj2 (Mid o ltac:(lia) Gs)).
    split; [exact Gs'|intros L; exact (proj1 (Mid (S o) L Gs'))].
Qed.
End Global.
