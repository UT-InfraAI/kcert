(** * The source phase loop of one group, iteration by iteration (#1639 step 3b, item (2), phase A/B agents).
    [gp_src_iterations]: the source's phase loop of group (r, dd) (StageChain.gp_group_run: prefix, row setup,
    column setup [X], then [for iv in [K*dd, K*dd+K)]) is [K] body runs from [states k] to [states (S k)], the
    k-th in the loop environment extended by [iv = K*dd + k], which models the column facts at [iv] and keeps
    every binding of the argument environment [E0]. The kernel's iteration at column offset [o] is related to the
    source iteration [k = o] (GroupRedirect.gr_region_forward / gr_region_effect). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR RuntimeMemory Structured.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep.
From Kcert.Analyses.memory Require Import IndexProvenance RankOneAccess.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameIndexNestForm SameIndexLoop SameGroupRegion SameGroupKeepForm.
From Kcert.Analyses.phases Require Import PhaseRun.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Create Events StoreEvents Inject PassCheck SourceBody SourceFrame.
Import ListNotations.
Open Scope Z_scope.

Section Iter.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Ctx : check_execution_context iw context = Returned tt.
Variable F:group_keep_fused.
Variables (D:Z) (E0:runtime_environment).
Variables (lo hi one ind:nat) (body:structured_region) (K:Z).
Let factsX := affine_prefix_facts [(gkf_d F, affine_row_index)] (gkf_X F).
Let base := affine_prefix_facts ((gkf_row F, affine_row_index) :: affine_prefix_facts [] (gkf_prefix F)) (gkf_setup F).
Let facts := (ind, affine_column_index) :: base.
Hypothesis H_lo : gf_affineb factsX lo K 0 0 = true.
Hypothesis H_hi : gf_affineb factsX hi K 0 K = true.
Hypothesis H_one : literal_isb factsX one 1 = true.
Hypothesis H_K : 0 < K.
Hypothesis H_KD : K * D < scalar_half iw Index.

Theorem gp_src_iterations : forall r dd fP rP E mP Er0 fs rs mS ERr Ec fc rx rest local mX l h s m out m',
  eval_instruction_prefix fP iw cfg context (gkf_prefix F) E0 mP = Returned (rP, (E, mP)) ->
  bind_fresh E (gkf_row F) (ScalarBinding (make_bits iw Index r)) = Returned Er0 ->
  eval_instruction_prefix fs iw cfg context (gkf_setup F) Er0 mS = Returned (rs, (ERr, mS)) ->
  bind_fresh ERr (gkf_d F) (ScalarBinding (make_bits iw Index dd)) = Returned Ec ->
  eval_instruction_prefix fc iw cfg context (gkf_X F) Ec mX = Returned (rx, (local, mX)) ->
  lookup_scalar local lo = Returned l -> lookup_scalar local hi = Returned h -> lookup_scalar local one = Returned s ->
  eval_runtime_for rest iw [] (flat_loop_body iw (eval_region_in_context rest iw cfg context) local ind body) l h s [] m =
    Returned (out, m') ->
  0 <= dd < D ->
  exists states:nat -> byte_memory, states 0%nat = m /\ states (Z.to_nat K) = m' /\
    forall k, (k < Z.to_nat K)%nat -> exists local2,
      bind_fresh local ind (ScalarBinding (make_bits iw Index (K * dd + Z.of_nat k))) = Returned local2 /\
      eval_region_in_context rest iw cfg context YieldExit [] body local2 (states k) = Returned ([], states (S k)) /\
      existing_bindings_preserved E0 local2 /\ affine_environment_models iw r (K * dd + Z.of_nat k) facts local2.
Proof.
  intros r dd fP rP E mP Er0 fs rs mS ERr Ec fc rx rest local mX l h s m out m'
    Pref Brow Setup Bd X Ll Lh Ls Loop Rd.
  pose proof (index_half_modulus iw) as HM.
  assert (KD0 : 0 <= K * dd) by (clear - H_K Rd; nia).
  assert (KD1 : K * dd + K <= K * D) by (clear - H_K Rd; nia).
  assert (Models : forall c, affine_environment_models iw r c base ERr /\ existing_bindings_preserved E0 ERr).
  { intros c.
    destruct (affine_any_facts_sound _ _ _ _ _ r c [] _ _ _ _ _ (gp_models_nil iw r c E0) Pref) as [M1 P1].
    assert (Seed : affine_environment_models iw r c ((gkf_row F, affine_row_index) :: affine_prefix_facts [] (gkf_prefix F)) Er0).
    { apply (affine_bind_seed_sound iw r c _ E); [exact M1|].
      replace (affine_value affine_row_index r c) with r by (rewrite affine_value_row; reflexivity); exact Brow. }
    destruct (affine_any_facts_sound _ _ _ _ _ r c _ _ _ _ _ _ Seed Setup) as [M2 P2].
    split; [exact M2|].
    intros id b B; apply P2; apply (bind_fresh_preserves_existing _ _ _ _ Brow); apply P1; exact B. }
  destruct (affine_any_facts_sound _ _ _ _ _ dd 0 [] _ _ _ _ _ (gp_models_nil iw dd 0 Ec) X) as [_ PX].
  assert (PEc : forall c, existing_bindings_preserved E0 local /\ affine_environment_models iw r c base local).
  { intros c; destruct (Models c) as [M P]; split.
    - intros id b B; apply PX; apply (bind_fresh_preserves_existing _ _ _ _ Bd); apply P; exact B.
    - apply (affine_environment_preserved _ _ _ _ ERr); [exact M|].
      intros id b B; apply PX; apply (bind_fresh_preserves_existing _ _ _ _ Bd); exact B. }
  assert (SX : affine_environment_models iw dd 0 [(gkf_d F, affine_row_index)] Ec).
  { apply (affine_bind_seed_sound iw dd 0 [] ERr); [apply gp_models_nil|].
    replace (affine_value affine_row_index dd 0) with dd by (rewrite affine_value_row; reflexivity); exact Bd. }
  destruct (affine_any_facts_sound _ _ _ _ _ dd 0 _ _ _ _ _ _ SX X) as [MX _].
  pose proof (affine_fact_exact_index _ _ _ _ _ _ _ MX (gf_affineb_sound _ _ _ _ _ H_lo)) as Elo.
  pose proof (affine_fact_exact_index _ _ _ _ _ _ _ MX (gf_affineb_sound _ _ _ _ _ H_hi)) as Ehi.
  pose proof (affine_fact_exact_index _ _ _ _ _ _ _ MX (literal_isb_sound _ _ _ H_one)) as Eone.
  unfold affine_value, affine_literal in Elo, Ehi, Eone; cbn [affine_row affine_column affine_constant] in Elo, Ehi, Eone.
  rewrite ?Z.mul_0_l, ?Z.mul_0_r, ?Z.add_0_r, ?Z.add_0_l in Elo, Ehi, Eone.
  specialize (Elo ltac:(lia)); specialize (Ehi ltac:(lia)); specialize (Eone ltac:(lia)).
  unfold lookup_scalar in Ll, Lh, Ls; rewrite Elo in Ll; rewrite Ehi in Lh; rewrite Eone in Ls.
  injection Ll as <-; injection Lh as <-; injection Ls as <-.
  unfold eval_runtime_for, eval_typed_for in Loop.
  match type of Loop with (if ?c then _ else _) = _ => destruct c; [|discriminate] end.
  cbv beta iota zeta in Loop.
  rewrite (gp_signed_small iw 1) in Loop by lia.
  match type of Loop with (if ?c then _ else _) = _ => destruct c; [|discriminate] end.
  rewrite Z.add_0_r in Loop; rewrite (gp_signed_small iw (K * dd)) in Loop by lia.
  rewrite (gp_signed_small iw (K * dd + K)) in Loop by lia.
  destruct (run_typed_for_loop_run _ _ _ _ _ _ _ _ _ Loop) as [_ [count [states [First [Last Run]]]]].
  assert (Count : count = Z.to_nat K).
  { pose proof (loop_run_stop _ _ _ _ _ _ _ Run) as Stop.
    destruct count as [|c]; [cbn [Z.of_nat] in Stop; lia|].
    pose proof (proj1 (loop_run_steps _ _ _ _ _ _ _ Run c ltac:(lia))) as Below.
    rewrite Nat2Z.inj_succ in Stop; lia. }
  subst count.
  exists states; split; [exact First|split; [exact Last|]].
  intros k Lk.
  destruct (loop_run_steps _ _ _ _ _ _ _ Run k Lk) as [_ Step].
  rewrite Z.mul_1_r in Step.
  destruct (flat_loop_body_returned _ _ _ _ _ _ _ _ Step) as [local2 [Bi Body]].
  exists local2; split; [exact Bi|split; [exact Body|]].
  destruct (PEc (K * dd + Z.of_nat k)) as [P0 Mb].
  split; [intros id b B; apply (bind_fresh_preserves_existing _ _ _ _ Bi); apply P0; exact B|].
  apply (affine_bind_seed_sound iw r (K * dd + Z.of_nat k) base local); [exact Mb|].
  replace (affine_value affine_column_index r (K * dd + Z.of_nat k)) with (K * dd + Z.of_nat k)
    by (rewrite affine_value_column; reflexivity); exact Bi.
Qed.

(** ** Iteration [k]'s stored word is final: later iterations store other words (unit column coefficient,
    distinct allocations of the stored views). *)
Variables (zR:Z) (galloc:nat -> nat) (goff:nat -> Z) (Sv:list nat).
Hypothesis H_D : 0 < D.
Hypothesis H_stores : forall w, In w (gp_store_views body) -> In w Sv.
Hypothesis H_inj : forall w, In w Sv -> gp_injb facts (K * D) body w = true.
Hypothesis H_views : forall w, In w (gp_load_views body) \/ In w (gp_store_views body) ->
  exists b d, E0 w = Some b /\ runtime_view_layout b = Some d.
Hypothesis H_alloc : forall w, In w Sv -> exists b d E, E0 w = Some b /\ runtime_view_layout b = Some d /\
  gp_dense32 d E /\ galloc w = view_allocation d /\ goff w = view_offset d.
Hypothesis H_distinct : forall w w', In w Sv -> In w' Sv -> galloc w = galloc w' -> w = w'.
Hypothesis H_range : forall w a r j, In w Sv -> gp_affine_of facts body w = Some a -> 0 <= r < zR -> 0 <= j < K * D ->
  0 <= affine_value a r j < scalar_modulus iw Index.

Lemma gp_src_other_iter : forall r iv iv' local2 f mu vals mu' w a A off,
  0 <= r < zR -> 0 <= iv' < K * D -> iv <> iv' ->
  existing_bindings_preserved E0 local2 -> affine_environment_models iw r iv' facts local2 ->
  eval_region_in_context f iw cfg context YieldExit [] body local2 mu = Returned (vals, mu') ->
  In w Sv -> gp_affine_of facts body w = Some a -> A = galloc w ->
  4 * (goff w + affine_value a r iv) <= off < 4 * (goff w + affine_value a r iv) + 4 ->
  phase_cell mu' A off = phase_cell mu A off.
Proof.
  intros r iv iv' local2 f mu vals mu' w a A off Rr Riv' Ne P1 Mf Run Iw Aff EA Off.
  assert (Split : forall w, In w Sv -> exists pre x idx rst, gp_split_store w body = Some (pre, (x, idx, rst)) /\
     ~ In w (gp_store_views (gp_prepend pre (RegionEnd YieldExit []))) /\ ~ In w (gp_store_views rst)).
  { intros w0 Iw0; destruct (gp_injb_split _ _ _ _ (H_inj w0 Iw0)) as [pre [x [idx [rst [a0 [Sp [N1 [N2 _]]]]]]]].
    exists pre, x, idx, rst; auto. }
  assert (Dense : forall w b d, In w Sv -> E0 w = Some b -> runtime_view_layout b = Some d -> exists E, gp_dense32 d E).
  { intros w0 b d Iw0 B L; destruct (H_alloc w0 Iw0) as [b' [d' [Ex [B' [L' [De _]]]]]].
    rewrite B in B'; injection B' as <-; rewrite L in L'; injection L' as <-; exists Ex; exact De. }
  assert (Distinct : forall w w' b b' d d', In w Sv -> In w' Sv -> E0 w = Some b -> E0 w' = Some b' ->
     runtime_view_layout b = Some d -> runtime_view_layout b' = Some d' -> view_allocation d = view_allocation d' -> w = w').
  { intros w0 w1 b b' d d' Iw0 Iw1 B B' L L' Al; apply H_distinct; [exact Iw0|exact Iw1|].
    destruct (H_alloc w0 Iw0) as [b1 [d1 [E1 [B1 [L1 [_ [G1 _]]]]]]].
    destruct (H_alloc w1 Iw1) as [b2 [d2 [E2 [B2 [L2 [_ [G2 _]]]]]]].
    rewrite B in B1; injection B1 as <-; rewrite L in L1; injection L1 as <-.
    rewrite B' in B2; injection B2 as <-; rewrite L' in L2; injection L2 as <-; congruence. }
  assert (Views : views_ok E0 (fun _ => True) (fun w => In w Sv) body).
  { split; intros w0 I.
    - split; [exact Logic.I|]; destruct (H_views w0 (or_introl I)) as [b [d [B L]]]; exists b, d; auto.
    - split; [exact (H_stores w0 I)|]; destruct (H_views w0 (or_intror I)) as [b [d [B L]]]; exists b, d; auto. }
  destruct (gp_body_cell_frame iw cfg context Ctx E0 (fun _ => True) (fun w => In w Sv) body f local2 mu vals mu'
    Views P1 Split Dense Distinct Run A off)
    as [Same|[w' [pre [x [idx [rst [b [d [rem [L1 [mm [i [Iw' [Sp [Bw [Lw [Al [Pre [Look Off']]]]]]]]]]]]]]]]]]];
    [exact Same|exfalso].
  destruct (H_alloc w' Iw') as [b1 [d1 [E1 [B1 [L1' [_ [G1 O1]]]]]]].
  rewrite Bw in B1; injection B1 as <-; rewrite Lw in L1'; injection L1' as <-.
  assert (w' = w) as -> by (apply H_distinct; [exact Iw'|exact Iw|congruence]).
  destruct (gp_injb_split _ _ _ _ (H_inj w Iw)) as [pre' [x' [idx' [rst' [a' [Sp' [_ [_ La]]]]]]]].
  rewrite Sp in Sp'; injection Sp' as <- <- <- <-.
  assert (Aff' : gp_affine_of facts body w = Some a') by (unfold gp_affine_of; rewrite Sp; exact La).
  rewrite Aff in Aff'; injection Aff' as <-.
  pose proof (gp_injb_column _ _ _ _ _ (H_inj w Iw) Aff) as Col.
  destruct (affine_any_facts_sound _ _ _ _ _ r iv' _ _ _ _ _ _ Mf Pre) as [ML _].
  pose proof (H_range w a r iv' Iw Aff Rr Riv') as Rg.
  pose proof (affine_fact_exact_index _ _ _ _ _ _ _ ML La Rg) as Ei.
  cbn [lookup_scalars] in Look; unfold lookup_scalar in Look; rewrite Ei in Look; cbn [bind_execution] in Look.
  injection Look as Hi.
  unfold affine_value in Off, Hi; rewrite Col in Off, Hi.
  clear - Off Off' Hi O1 Ne; lia.
Qed.

Theorem gp_src_word_kept : forall r dd local states rest, 0 <= r < zR -> 0 <= dd < D ->
  (forall k, (k < Z.to_nat K)%nat -> exists local2,
     bind_fresh local ind (ScalarBinding (make_bits iw Index (K * dd + Z.of_nat k))) = Returned local2 /\
     eval_region_in_context rest iw cfg context YieldExit [] body local2 (states k) = Returned ([], states (S k)) /\
     existing_bindings_preserved E0 local2 /\ affine_environment_models iw r (K * dd + Z.of_nat k) facts local2) ->
  forall k w a A off, (k < Z.to_nat K)%nat -> In w Sv -> gp_affine_of facts body w = Some a -> A = galloc w ->
    4 * (goff w + affine_value a r (K * dd + Z.of_nat k)) <= off < 4 * (goff w + affine_value a r (K * dd + Z.of_nat k)) + 4 ->
    phase_cell (states (Z.to_nat K)) A off = phase_cell (states (S k)) A off.
Proof.
  intros r dd local states rest Rr Rd Iters k w a A off Lk Iw Aff EA Off.
  assert (Gen : forall n, (S k + n <= Z.to_nat K)%nat -> phase_cell (states (S k + n)%nat) A off = phase_cell (states (S k)) A off).
  { induction n as [|n IH]; intros Le; [rewrite Nat.add_0_r; reflexivity|].
    rewrite Nat.add_succ_r.
    destruct (Iters (S k + n)%nat ltac:(lia)) as [local2 [_ [Run [P1 Mf]]]].
    rewrite (gp_src_other_iter r (K * dd + Z.of_nat k) (K * dd + Z.of_nat (S k + n)) local2 rest _ _ _ w a A off
      Rr ltac:(clear - Le Rd H_K; nia) ltac:(lia) P1 Mf Run Iw Aff EA Off).
    apply IH; lia. }
  replace (Z.to_nat K) with (S k + (Z.to_nat K - S k))%nat by lia.
  apply Gen; lia.
Qed.
End Iter.
