(** * Every memory of the source group chain has the caller memory's headers (#1639 step 4, srcB part 4).
    A completed structured region is a finished thread execution (ThreadCorrespondence.eval_region_thread_execution),
    and thread executions keep every header (StageReduce.thread_execution_headers). [X] does not change memory,
    so along the chain [s o], [mid o] and each phase-B iteration state ([gp_src_groupB]) have [M0]'s headers.
    With [gp_chain_global] this is what PlanSrcB2's [gp_sigB] needs on the source side. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext AddressBinding ThreadStep ThreadCorrespondence.
From Kcert.Analyses.memory Require Import ElementwiseMemoryHeaders.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameIndexLoop SameGroupKeepForm.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Total RunSpec PassCheck StageChain StageChainLe StageReduce
  SourceFrames PlanSrcIter.
Import ListNotations.
Open Scope Z_scope.

Lemma gp_region_headers : forall fuel cfg context body env m m',
  eval_region_in_context fuel Index64 cfg context YieldExit [] body env m = Returned ([], m') -> memory_headers_equal m m'.
Proof.
  intros fuel cfg context body env m m' R.
  exact (thread_execution_headers _ _ _ _ _ _ _
    (eval_region_thread_execution fuel Index64 cfg context YieldExit [] body env m [] m' FinishThread ThreadFinished R eq_refl)).
Qed.

Lemma gp_states_headers : forall cfg context body (states:nat -> byte_memory) n,
  (forall k, (k < n)%nat -> exists f env, eval_region_in_context f Index64 cfg context YieldExit [] body env (states k) =
     Returned ([], states (S k))) ->
  forall k, (k <= n)%nat -> memory_headers_equal (states 0%nat) (states k).
Proof.
  intros cfg context body states n Runs k; induction k as [|k IH]; intros Hk; [intros id; reflexivity|].
  destruct (Runs k ltac:(lia)) as [f [env R]].
  exact (memory_headers_equal_trans _ _ _ (IH ltac:(lia)) (gp_region_headers _ _ _ _ _ _ _ R)).
Qed.

Section Headers.
Variables (cfg:byte_memory_config) (context:thread_execution_context).
Variables (params:list (nat * runtime_type)) (sbody:structured_region) (zpos:nat) (Rm padw:Z) (plan:group_pipeline_plan).
Hypothesis check : group_pipeline_check Index64 params sbody zpos Rm padw = Some plan.
Variables (sfuel:nat) (E0:runtime_environment) (M0 final:byte_memory) (zR:Z) (s mid:nat -> byte_memory).
Hypothesis Chain : gp_chain_le Index64 cfg context plan sfuel E0 M0 final zR s mid.
Local Notation F := (gpp_F plan).
Local Notation D := (gpp_D plan).

Theorem gp_chain_headers : forall o, (o <= Z.to_nat zR * Z.to_nat D)%nat ->
  memory_headers_equal M0 (s o) /\ ((o < Z.to_nat zR * Z.to_nat D)%nat -> memory_headers_equal M0 (mid o)).
Proof.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ check) as [_ [_ [_ [_ [Rm0 [D0 [KA0 [KB0 _]]]]]]]].
  destruct (gp_phase_static _ _ _ _ _ _ _ check) as [Hlo1 [Hhi1 [Hone1 [Hlo2 [Hhi2 [Hone2 [KAD [KBD _]]]]]]]].
  pose proof Chain as Ch; destruct Ch as [E [fP [rP [ER [Pref [S0 [_ [Rows Cols]]]]]]]].
  assert (Mid : forall o, (o < Z.to_nat zR * Z.to_nat D)%nat ->
            memory_headers_equal (s o) (mid o) /\ memory_headers_equal (mid o) (s (S o))).
  { intros o Ho.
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
    split.
    - rewrite <- A0, <- AN; apply (gp_states_headers cfg context (gkf_body1 F) stA (Z.to_nat (gpp_KA plan))); [|lia].
      intros k Hk; destruct (IterA k Hk) as [l [_ [R _]]]; exists rest, l; exact R.
    - rewrite <- B0, <- BN; apply (gp_states_headers cfg context (gkf_body2 F) stB (Z.to_nat (gpp_KB plan))); [|lia].
      intros k Hk; destruct (IterB k Hk) as [l [_ [R _]]]; exists rest2, l; exact R. }
  induction o as [|o IH]; intros Ho.
  - rewrite S0; split; [intros id; reflexivity|intros L].
    rewrite <- S0; exact (proj1 (Mid 0%nat L)).
  - destruct (IH ltac:(lia)) as [Hs Hm].
    destruct (Mid o ltac:(lia)) as [M1 M2].
    assert (Hs' : memory_headers_equal M0 (s (S o)))
      by exact (memory_headers_equal_trans _ _ _ Hs (memory_headers_equal_trans _ _ _ M1 M2)).
    split; [exact Hs'|intros L; exact (memory_headers_equal_trans _ _ _ Hs' (proj1 (Mid (S o) L)))].
Qed.
End Headers.
