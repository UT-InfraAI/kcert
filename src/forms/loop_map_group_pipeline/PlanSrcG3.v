(** * Generic source cell facts for srcA / srcB (#1639 step 4).
    - [gp_listed_sub]: a caller allocation of [listed_memory entries] is the same allocation in
      [listed_memory (entries ++ rest)] (StageFinal.prepared_memory: the kernel memory is of that form).
    - [gp_run_cells_frame]: a body run (SourceBody.gp_body_cell_frame's setting) leaves every cell of an allocation
      that no stored view of the body uses unchanged.
    - [gp_states_cells]: along per-iteration states whose runs leave allocation [A] unchanged, [A]'s cells stay.
    - [gp_chain_cells]: along the fuel-bounded chain, an allocation unchanged by every phase-A and phase-B body run
      ([FrA]/[FrB], for runs in environments extending [E0]) keeps [M0]'s cells in every [s o] and [mid o]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR RuntimeMemory Structured.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext FiniteMemory.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.phases Require Import PhaseRun.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameIndexLoop SameGroupKeepForm.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Total Events StoreEvents SourceBody RunSpec PassCheck StageChain
  StageChainLe SourceFrames PlanSrcIter.
Import ListNotations.
Open Scope Z_scope.

Lemma gp_listed_sub : forall entries rest id, listed_memory entries id <> None ->
  listed_memory entries id = listed_memory (entries ++ rest) id.
Proof.
  unfold listed_memory; induction entries as [|e es IH]; intros rest id N; [cbn in N; contradiction|].
  cbn [app lookup_allocation] in *; destruct (Nat.eqb id (entry_identity e)); [reflexivity|exact (IH rest id N)].
Qed.

Section CellFrame.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Ctx : check_execution_context iw context = Returned tt.

Lemma gp_run_cells_frame : forall Top LV SV body fuel env memory values final A,
  views_ok Top LV SV body -> existing_bindings_preserved Top env ->
  (forall w, SV w -> exists pre x idx rest, gp_split_store w body = Some (pre, (x, idx, rest)) /\
     ~ In w (gp_store_views (gp_prepend pre (RegionEnd YieldExit []))) /\ ~ In w (gp_store_views rest)) ->
  (forall w b d, SV w -> Top w = Some b -> runtime_view_layout b = Some d -> exists E, gp_dense32 d E) ->
  (forall w w' b b' d d', SV w -> SV w' -> Top w = Some b -> Top w' = Some b' -> runtime_view_layout b = Some d ->
     runtime_view_layout b' = Some d' -> view_allocation d = view_allocation d' -> w = w') ->
  (forall w b d, SV w -> Top w = Some b -> runtime_view_layout b = Some d -> view_allocation d <> A) ->
  eval_region_in_context fuel iw cfg context YieldExit [] body env memory = Returned (values, final) ->
  forall off, phase_cell final A off = phase_cell memory A off.
Proof.
  intros Top LV SV body fuel env memory values final A Views Pres Split Dense Distinct NotA Run off.
  destruct (gp_body_cell_frame iw cfg context Ctx Top LV SV body fuel env memory values final Views Pres Split Dense Distinct
    Run A off) as [Same|[w [pre [x [idx [rest [b [d [rem [L1 [m1 [i [Sw [_ [Bw [Lw [Al _]]]]]]]]]]]]]]]]];
    [exact Same|].
  exfalso; exact (NotA w b d Sw Bw Lw (eq_sym Al)).
Qed.
End CellFrame.

Lemma gp_states_cells : forall (states:nat -> byte_memory) n A,
  (forall k, (k < n)%nat -> forall off, phase_cell (states (S k)) A off = phase_cell (states k) A off) ->
  forall k, (k <= n)%nat -> forall off, phase_cell (states k) A off = phase_cell (states 0%nat) A off.
Proof.
  intros states n A Fr k; induction k as [|k IH]; intros Hk off; [reflexivity|].
  rewrite (Fr k ltac:(lia) off); exact (IH ltac:(lia) off).
Qed.

Section ChainCells.
Variables (cfg:byte_memory_config) (context:thread_execution_context).
Variables (params:list (nat * runtime_type)) (sbody:structured_region) (zpos:nat) (Rm padw:Z) (plan:group_pipeline_plan).
Hypothesis check : group_pipeline_check Index64 params sbody zpos Rm padw = Some plan.
Variables (sfuel:nat) (E0:runtime_environment) (M0 final:byte_memory) (zR:Z) (s mid:nat -> byte_memory).
Hypothesis Chain : gp_chain_le Index64 cfg context plan sfuel E0 M0 final zR s mid.
Variable A:nat.
Local Notation F := (gpp_F plan).
Local Notation D := (gpp_D plan).
Hypothesis FrA : forall fuel env m vals m', existing_bindings_preserved E0 env ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (gkf_body1 F) env m = Returned (vals, m') ->
  forall off, phase_cell m' A off = phase_cell m A off.
Hypothesis FrB : forall fuel env m vals m', existing_bindings_preserved E0 env ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (gkf_body2 F) env m = Returned (vals, m') ->
  forall off, phase_cell m' A off = phase_cell m A off.

Theorem gp_chain_cells : forall o, (o <= Z.to_nat zR * Z.to_nat D)%nat -> forall off,
  phase_cell (s o) A off = phase_cell M0 A off /\
  ((o < Z.to_nat zR * Z.to_nat D)%nat -> phase_cell (mid o) A off = phase_cell M0 A off).
Proof.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ check) as [_ [_ [_ [_ [Rm0 [D0 [KA0 [KB0 _]]]]]]]].
  destruct (gp_phase_static _ _ _ _ _ _ _ check) as [Hlo1 [Hhi1 [Hone1 [Hlo2 [Hhi2 [Hone2 [KAD [KBD _]]]]]]]].
  pose proof Chain as Ch; destruct Ch as [E [fP [rP [ER [Pref [S0 [_ [Rows Cols]]]]]]]].
  assert (Mid : forall o, (o < Z.to_nat zR * Z.to_nat D)%nat -> forall off,
            phase_cell (mid o) A off = phase_cell (s o) A off /\ phase_cell (s (S o)) A off = phase_cell (mid o) A off).
  { intros o Ho off.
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
    - rewrite <- A0, <- AN; apply (gp_states_cells stA (Z.to_nat (gpp_KA plan))); [|lia].
      intros k Hk off'; destruct (IterA k Hk) as [l [_ [R [P _]]]]; exact (FrA _ _ _ _ _ P R off').
    - rewrite <- B0, <- BN; apply (gp_states_cells stB (Z.to_nat (gpp_KB plan))); [|lia].
      intros k Hk off'; destruct (IterB k Hk) as [l [_ [R [P _]]]]; exact (FrB _ _ _ _ _ P R off'). }
  induction o as [|o IH]; intros Ho off.
  - rewrite S0; split; [reflexivity|intros L; rewrite <- S0; exact (proj1 (Mid 0%nat L off))].
  - destruct (IH ltac:(lia) off) as [Hs _].
    destruct (Mid o ltac:(lia) off) as [M1 M2].
    assert (Hs' : phase_cell (s (S o)) A off = phase_cell M0 A off) by congruence.
    split; [exact Hs'|intros L; rewrite (proj1 (Mid (S o) L off)); exact Hs'].
Qed.
End ChainCells.
