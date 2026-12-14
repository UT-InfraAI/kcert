(** * loop.map_group_pipeline: cell frames of the source phase loops (#1639 part B, frames).
    [gp_loop_cells]: a counted loop without carried values changes a cell only if some iteration does.
    [gp_phase_cells]: one source phase loop of group (r, dd) (the loop of [gp_group_run], after the prefix,
    the row setup and the column setup [X]) changes a cell only inside the word
    [goff w + affine_value a r (K*dd + o)] of a stored view [w], [0 <= o < K], where [a] is the affine index
    of [w]'s single top-level store ([gp_affine_of]). Phase A is [K = KA], phase B [K = KB]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR RuntimeMemory Structured.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep.
From Kcert.Analyses.memory Require Import IndexProvenance RankOneAccess.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameIndexNestForm SameIndexLoop SameGroupRegion SameGroupKeepForm.
From Kcert.Analyses.phases Require Import PhaseRun.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Create Events StoreEvents Inject PassCheck SourceBody.
Import ListNotations.
Open Scope Z_scope.

Lemma gp_signed_small : forall iw z, 0 <= z < scalar_half iw Index -> signed_bits iw Index z = z.
Proof.
  intros iw z R; pose proof (index_half_modulus iw) as H.
  unfold signed_bits; rewrite normalize_bits_small by lia.
  destruct (z >=? scalar_half iw Index) eqn:G; [apply Z.geb_le in G; lia|reflexivity].
Qed.

Lemma gp_injb_split : forall facts width body v, gp_injb facts width body v = true ->
  exists pre x idx rest a, gp_split_store v body = Some (pre, (x, idx, rest)) /\
    ~ In v (gp_store_views (gp_prepend pre (RegionEnd YieldExit []))) /\ ~ In v (gp_store_views rest) /\
    affine_lookup (affine_prefix_facts facts pre) idx = Some a.
Proof.
  intros facts width body v C; unfold gp_injb in C.
  destruct (gp_split_store v body) as [[pre [[x idx] rest]]|] eqn:Sp; [|discriminate].
  repeat rewrite andb_true_iff in C; destruct C as [[NR NP] A].
  apply negb_true_iff in NR, NP.
  destruct (affine_lookup _ idx) as [a|] eqn:La; [|discriminate].
  exists pre, x, idx, rest, a; split; [reflexivity|].
  split; [intro I; apply memb_complete in I; congruence|].
  split; [intro I; apply memb_complete in I; congruence|exact La].
Qed.

Section Loop.
Variables (iw:index_width).

Lemma gp_loop_cells : forall (Q:Z -> nat -> Z -> Prop) (run:region_runner) env ind body hi st, 0 < st ->
  (forall iv m vals m' local, iv < hi ->
     bind_runtime_values env [ind] [ScalarBinding (make_bits iw Index iv)] = Returned local ->
     run YieldExit [] body local m = Returned (vals, m') ->
     forall A off, phase_cell m' A off = phase_cell m A off \/ Q iv A off) ->
  forall fuel iv m out m',
    run_typed_for fuel iw (runtime_arguments_check iw []) (flat_loop_body iw run env ind body) iv hi st [] m =
      Returned (out, m') ->
    forall A off, phase_cell m' A off = phase_cell m A off \/ exists iv', iv <= iv' < hi /\ Q iv' A off.
Proof.
  intros Q run env ind body hi st Pos Body.
  induction fuel as [|fuel IH]; intros iv m out m' R A off; cbn [run_typed_for] in R.
  - destruct (iv <? hi); [discriminate|injection R as _ <-; left; reflexivity].
  - destruct (iv <? hi) eqn:Lt; [|injection R as _ <-; left; reflexivity].
    apply Z.ltb_lt in Lt.
    destruct (signed_index_rangeb iw (iv + st)); [|discriminate].
    unfold flat_loop_body, check_typed_region_result in R.
    destruct (bind_runtime_values env [ind] [ScalarBinding (make_bits iw Index iv)]) as [local|r| |r|r] eqn:Bd;
      cbn [bind_execution app] in R; try discriminate.
    destruct (run YieldExit [] body local m) as [[vals m1]|r| |r|r] eqn:Rn; cbn [bind_execution] in R; try discriminate.
    destruct (runtime_arguments_check iw [] vals) eqn:Ck; [|discriminate]; cbn [bind_execution] in R.
    destruct vals as [|v vals]; [|cbn in Ck; discriminate].
    destruct (IH (iv + st) m1 out m' R A off) as [Same|[iv' [Riv Qiv]]].
    + destruct (Body iv m [] m1 local Lt Bd Rn A off) as [S1|Q1]; [left; congruence|right; exists iv; split; [lia|exact Q1]].
    + right; exists iv'; split; [lia|exact Qiv].
Qed.
End Loop.

Section Phase.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Ctx : check_execution_context iw context = Returned tt.
Variable F:group_keep_fused.
Variables (D zR:Z) (E0:runtime_environment) (galloc:nat -> nat) (goff:nat -> Z).
(** The phase: loop bounds [lo, hi), step [one], induction [ind], body, width [K], stored views [S]. *)
Variables (lo hi one ind:nat) (body:structured_region) (K:Z) (Sv:list nat).
Let factsX := affine_prefix_facts [(gkf_d F, affine_row_index)] (gkf_X F).
Let base := affine_prefix_facts ((gkf_row F, affine_row_index) :: affine_prefix_facts [] (gkf_prefix F)) (gkf_setup F).
Let facts := (ind, affine_column_index) :: base.
Hypothesis H_lo : gf_affineb factsX lo K 0 0 = true.
Hypothesis H_hi : gf_affineb factsX hi K 0 K = true.
Hypothesis H_one : literal_isb factsX one 1 = true.
Hypothesis H_K : 0 < K.
Hypothesis H_D : 0 < D.
Hypothesis H_KD : K * D < scalar_half iw Index.
Hypothesis H_stores : forall w, In w (gp_store_views body) -> In w Sv.
Hypothesis H_inj : forall w, In w Sv -> gp_injb facts (K * D) body w = true.
Hypothesis H_views : forall w, In w (gp_load_views body) \/ In w (gp_store_views body) ->
  exists b d, E0 w = Some b /\ runtime_view_layout b = Some d.
Hypothesis H_alloc : forall w, In w Sv -> exists b d E, E0 w = Some b /\ runtime_view_layout b = Some d /\
  gp_dense32 d E /\ galloc w = view_allocation d /\ goff w = view_offset d.
Hypothesis H_distinct : forall w w', In w Sv -> In w' Sv -> galloc w = galloc w' -> w = w'.
Hypothesis H_range : forall w a r j, In w Sv -> gp_affine_of facts body w = Some a -> 0 <= r < zR -> 0 <= j < K * D ->
  0 <= affine_value a r j < scalar_modulus iw Index.

Definition gp_phase_word (r dd:Z) (A:nat) (off:Z) : Prop :=
  exists w a o, In w Sv /\ gp_affine_of facts body w = Some a /\ 0 <= o < K /\ A = galloc w /\
    4 * (goff w + affine_value a r (K * dd + o)) <= off < 4 * (goff w + affine_value a r (K * dd + o)) + 4.

Lemma gp_models_nil : forall r c env, affine_environment_models iw r c [] env.
Proof. intros r c env id e []. Qed.

Theorem gp_phase_cells : forall r dd fP rP E mP Er0 fs rs mS ERr Ec fc rx rest local mX l h s m out m',
  eval_instruction_prefix fP iw cfg context (gkf_prefix F) E0 mP = Returned (rP, (E, mP)) ->
  bind_fresh E (gkf_row F) (ScalarBinding (make_bits iw Index r)) = Returned Er0 ->
  eval_instruction_prefix fs iw cfg context (gkf_setup F) Er0 mS = Returned (rs, (ERr, mS)) ->
  bind_fresh ERr (gkf_d F) (ScalarBinding (make_bits iw Index dd)) = Returned Ec ->
  eval_instruction_prefix fc iw cfg context (gkf_X F) Ec mX = Returned (rx, (local, mX)) ->
  lookup_scalar local lo = Returned l -> lookup_scalar local hi = Returned h -> lookup_scalar local one = Returned s ->
  eval_runtime_for rest iw [] (flat_loop_body iw (eval_region_in_context rest iw cfg context) local ind body) l h s [] m =
    Returned (out, m') ->
  0 <= r < zR -> 0 <= dd < D ->
  forall A off, phase_cell m' A off = phase_cell m A off \/ gp_phase_word r dd A off.
Proof.
  intros r dd fP rP E mP Er0 fs rs mS ERr Ec fc rx rest local mX l h s m out m'
    Pref Brow Setup Bd X Ll Lh Ls Loop Rr Rd A off.
  pose proof (index_half_modulus iw) as HM.
  assert (KD0 : 0 <= K * dd) by (clear - H_K Rd; nia).
  assert (KD1 : K * dd + K <= K * D) by (clear - H_K Rd; nia).
  (* environments: models and preservation, for any column *)
  assert (Models : forall c, affine_environment_models iw r c base ERr /\ existing_bindings_preserved E0 ERr).
  { intros c.
    destruct (affine_any_facts_sound _ _ _ _ _ r c [] _ _ _ _ _ (gp_models_nil r c E0) Pref) as [M1 P1].
    assert (Seed : affine_environment_models iw r c ((gkf_row F, affine_row_index) :: affine_prefix_facts [] (gkf_prefix F)) Er0).
    { apply (affine_bind_seed_sound iw r c _ E); [exact M1|].
      replace (affine_value affine_row_index r c) with r by (rewrite affine_value_row; reflexivity); exact Brow. }
    destruct (affine_any_facts_sound _ _ _ _ _ r c _ _ _ _ _ _ Seed Setup) as [M2 P2].
    split; [exact M2|].
    intros id b B; apply P2; apply (bind_fresh_preserves_existing _ _ _ _ Brow); apply P1; exact B. }
  destruct (affine_any_facts_sound _ _ _ _ _ dd 0 [] _ _ _ _ _ (gp_models_nil dd 0 Ec) X) as [_ PX].
  assert (PEc : forall c, existing_bindings_preserved E0 local /\ affine_environment_models iw r c base local).
  { intros c; destruct (Models c) as [M P]; split.
    - intros id b B; apply PX; apply (bind_fresh_preserves_existing _ _ _ _ Bd); apply P; exact B.
    - apply (affine_environment_preserved _ _ _ _ ERr); [exact M|].
      intros id b B; apply PX; apply (bind_fresh_preserves_existing _ _ _ _ Bd); exact B. }
  (* loop bounds *)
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
  (* iterations *)
  assert (Split : forall w, In w Sv -> exists pre x idx rst, gp_split_store w body = Some (pre, (x, idx, rst)) /\
     ~ In w (gp_store_views (gp_prepend pre (RegionEnd YieldExit []))) /\ ~ In w (gp_store_views rst)).
  { intros w Iw; destruct (gp_injb_split _ _ _ _ (H_inj w Iw)) as [pre [x [idx [rst [a [Sp [N1 [N2 _]]]]]]]].
    exists pre, x, idx, rst; auto. }
  assert (Dense : forall w b d, In w Sv -> E0 w = Some b -> runtime_view_layout b = Some d -> exists E, gp_dense32 d E).
  { intros w b d Iw B L; destruct (H_alloc w Iw) as [b' [d' [Ex [B' [L' [De _]]]]]].
    rewrite B in B'; injection B' as <-; rewrite L in L'; injection L' as <-; exists Ex; exact De. }
  assert (Distinct : forall w w' b b' d d', In w Sv -> In w' Sv -> E0 w = Some b -> E0 w' = Some b' ->
     runtime_view_layout b = Some d -> runtime_view_layout b' = Some d' -> view_allocation d = view_allocation d' -> w = w').
  { intros w w' b b' d d' Iw Iw' B B' L L' Al; apply H_distinct; [exact Iw|exact Iw'|].
    destruct (H_alloc w Iw) as [b1 [d1 [E1 [B1 [L1 [_ [G1 _]]]]]]].
    destruct (H_alloc w' Iw') as [b2 [d2 [E2 [B2 [L2 [_ [G2 _]]]]]]].
    rewrite B in B1; injection B1 as <-; rewrite L in L1; injection L1 as <-.
    rewrite B' in B2; injection B2 as <-; rewrite L' in L2; injection L2 as <-; congruence. }
  assert (Views : views_ok E0 (fun _ => True) (fun w => In w Sv) body).
  { split; intros w I.
    - split; [exact Logic.I|]; destruct (H_views w (or_introl I)) as [b [d [B L]]]; exists b, d; auto.
    - split; [exact (H_stores w I)|]; destruct (H_views w (or_intror I)) as [b [d [B L]]]; exists b, d; auto. }
  destruct (gp_loop_cells iw (fun iv A off => K * dd <= iv -> gp_phase_word r dd A off)
    (eval_region_in_context rest iw cfg context) local ind body (K * dd + K) 1 ltac:(lia)) with
    (fuel := rest) (iv := K * dd) (m := m) (out := out) (m' := m') (A := A) (off := off) as [Same|[iv [Riv Q]]];
    [|exact Loop|left; exact Same|right; exact (Q (proj1 Riv))].
  intros iv m0 vals m1 local1 Lt Bind Run A1 off1.
  cbn [bind_runtime_values] in Bind.
  destruct (bind_fresh local ind (ScalarBinding (make_bits iw Index iv))) as [local2|e| |e|e] eqn:Bi;
    cbn [bind_execution] in Bind; try discriminate.
  injection Bind as <-.
  destruct (PEc iv) as [P0 Mb].
  assert (P1 : existing_bindings_preserved E0 local2)
    by (intros id b B; apply (bind_fresh_preserves_existing _ _ _ _ Bi); apply P0; exact B).
  assert (Mf : affine_environment_models iw r iv facts local2).
  { apply (affine_bind_seed_sound iw r iv base local); [exact Mb|].
    replace (affine_value affine_column_index r iv) with iv by (rewrite affine_value_column; reflexivity); exact Bi. }
  destruct (gp_body_cell_frame iw cfg context Ctx E0 (fun _ => True) (fun w => In w Sv) body rest local2 m0 vals m1
    Views P1 Split Dense Distinct Run A1 off1)
    as [Same|[w [pre [x [idx [rst [b [d [rem [L1 [mm [i [Iw [Sp [Bw [Lw [Al [Pre [Look Off]]]]]]]]]]]]]]]]]]];
    [left; exact Same|right; intros Lo].
  destruct (gp_injb_split _ _ _ _ (H_inj w Iw)) as [pre' [x' [idx' [rst' [a [Sp' [_ [_ La]]]]]]]].
  rewrite Sp in Sp'; injection Sp' as <- <- <- <-.
  destruct (affine_any_facts_sound _ _ _ _ _ r iv _ _ _ _ _ _ Mf Pre) as [ML _].
  assert (Aff : gp_affine_of facts body w = Some a) by (unfold gp_affine_of; rewrite Sp; exact La).
  pose proof (H_range w a r iv Iw Aff Rr ltac:(lia)) as Rg.
  pose proof (affine_fact_exact_index _ _ _ _ _ _ _ ML La Rg) as Ei.
  cbn [lookup_scalars] in Look; unfold lookup_scalar in Look; rewrite Ei in Look; cbn [bind_execution] in Look.
  injection Look as Hi.
  destruct (H_alloc w Iw) as [b1 [d1 [E1 [B1 [L1' [_ [G1 O1]]]]]]].
  rewrite Bw in B1; injection B1 as <-; rewrite Lw in L1'; injection L1' as <-.
  exists w, a, (iv - K * dd); split; [exact Iw|split; [exact Aff|split; [lia|split; [congruence|]]]].
  replace (K * dd + (iv - K * dd)) with iv by ring; rewrite O1, Hi; exact Off.
Qed.
End Phase.
