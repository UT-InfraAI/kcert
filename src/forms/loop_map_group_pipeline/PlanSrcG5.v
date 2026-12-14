(** * Generic per-cell word facts of a source phase, for srcA's [Scells] / srcB's output words (#1639 step 4).
    For a phase (body [body], induction [ind], width [K], stored views [Sv]) of one group:
    - (i) [PlanSrcIter.gp_src_word_kept]: iteration [k]'s word keeps its value through the later iterations;
    - (ii-a) [gp_src_word_before]: before iteration [k], the earlier iterations of the group leave its word unchanged;
    - [gp_source_word_inj]: the phase words of two groups ([SourceFrames.gp_source_word]) overlap only for the same group
      (gp_injb: column coefficient 1 and row coefficient >= K*D);
    - (ii-b) [gp_wordA_before] / [gp_wordB_before]: along the chain, the phase-A (phase-B) word of group [o] has [M0]'s
      cell in [s o] ([mid o]): other groups write other words and the other phase writes other allocations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.phases Require Import PhaseRun.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameIndexNestForm SameIndexLoop SameGroupSlice SameGroupRegion
  SameGroupKeepForm.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Inject PassCheck StoreEvents StageChain SourceFrame SourceFrames
  PlanSrcIter.
Import ListNotations.
Open Scope Z_scope.

Section WordIter.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Ctx : check_execution_context iw context = Returned tt.
Variable F:group_keep_fused.
Variables (D:Z) (E0:runtime_environment).
Variables (ind:nat) (body:structured_region) (K:Z).
Let base := affine_prefix_facts ((gkf_row F, affine_row_index) :: affine_prefix_facts [] (gkf_prefix F)) (gkf_setup F).
Let facts := (ind, affine_column_index) :: base.
Variables (zR:Z) (galloc:nat -> nat) (goff:nat -> Z) (Sv:list nat).
Hypothesis H_K : 0 < K.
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

Theorem gp_src_word_before : forall r dd local states rest, 0 <= r < zR -> 0 <= dd < D ->
  (forall k, (k < Z.to_nat K)%nat -> exists local2,
     bind_fresh local ind (ScalarBinding (make_bits iw Index (K * dd + Z.of_nat k))) = Returned local2 /\
     eval_region_in_context rest iw cfg context YieldExit [] body local2 (states k) = Returned ([], states (S k)) /\
     existing_bindings_preserved E0 local2 /\ affine_environment_models iw r (K * dd + Z.of_nat k) facts local2) ->
  forall k w a A off, (k < Z.to_nat K)%nat -> In w Sv -> gp_affine_of facts body w = Some a -> A = galloc w ->
    4 * (goff w + affine_value a r (K * dd + Z.of_nat k)) <= off < 4 * (goff w + affine_value a r (K * dd + Z.of_nat k)) + 4 ->
    phase_cell (states k) A off = phase_cell (states 0%nat) A off.
Proof.
  intros r dd local states rest Rr Rd Iters k w a A off Lk Iw Aff EA Off.
  assert (Gen : forall j, (j <= k)%nat -> phase_cell (states j) A off = phase_cell (states 0%nat) A off).
  { induction j as [|j IH]; intros Le; [reflexivity|].
    destruct (Iters j ltac:(lia)) as [local2 [_ [Run [P1 Mf]]]].
    rewrite (gp_src_other_iter iw cfg context Ctx F D E0 ind body K zR galloc goff Sv H_stores H_inj H_views H_alloc
      H_distinct H_range r (K * dd + Z.of_nat k) (K * dd + Z.of_nat j) local2 rest _ _ _ w a A off
      Rr ltac:(clear - Le Lk Rd H_K; nia) ltac:(lia) P1 Mf Run Iw Aff EA Off).
    apply IH; lia. }
  exact (Gen k (Nat.le_refl _)).
Qed.
End WordIter.

Lemma gp_injb_row : forall facts width body v a, gp_injb facts width body v = true ->
  gp_affine_of facts body v = Some a -> width <= affine_row a.
Proof.
  intros facts width body v a J E; unfold gp_injb in J; unfold gp_affine_of in E.
  destruct (gp_split_store v body) as [[pre [[x idx] rest]]|]; [|discriminate].
  rewrite E in J; repeat rewrite andb_true_iff in J; destruct J as [_ [_ Row]]; apply Z.leb_le in Row; exact Row.
Qed.

Theorem gp_source_word_inj : forall plan galloc goff facts body views K b b' A off,
  0 < K -> 0 < gpp_D plan -> 0 <= b -> 0 <= b' ->
  (forall w, In w views -> gp_injb facts (K * gpp_D plan) body w = true) ->
  (forall w w', In w views -> In w' views -> galloc w = galloc w' -> w = w') ->
  gp_source_word plan galloc goff facts body views K b A off -> gp_source_word plan galloc goff facts body views K b' A off ->
  b = b'.
Proof.
  intros plan galloc goff facts body views K b b' A off K0 D0 Hb Hb' Inj Dis
    [w [a [q [Iw [Aw [Rq [EA Off]]]]]]] [w' [a' [q' [Iw' [Aw' [Rq' [EA' Off']]]]]]].
  assert (w' = w) as -> by (apply Dis; [exact Iw'|exact Iw|congruence]).
  rewrite Aw in Aw'; injection Aw' as <-.
  set (D := gpp_D plan) in *.
  pose proof (gp_injb_column _ _ _ _ _ (Inj w Iw) Aw) as Col.
  pose proof (gp_injb_row _ _ _ _ _ (Inj w Iw) Aw) as Row.
  pose proof (Z.mod_pos_bound b D D0) as Mb; pose proof (Z.mod_pos_bound b' D D0) as Mb'.
  pose proof (Z.div_pos b D Hb D0) as Qb; pose proof (Z.div_pos b' D Hb' D0) as Qb'.
  assert (W : affine_value a (b / D) (K * (b mod D) + q) = affine_value a (b' / D) (K * (b' mod D) + q')) by lia.
  assert (M1 : K * (b mod D) <= K * (D - 1)) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (M1' : K * (b' mod D) <= K * (D - 1)) by (apply Z.mul_le_mono_nonneg_l; lia).
  assert (M0 : 0 <= K * (b mod D)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (M0' : 0 <= K * (b' mod D)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (M2 : K * (D - 1) = K * D - K) by ring.
  destruct (gp_inj_value a (K * D) (b / D) (b' / D) (K * (b mod D) + q) (K * (b' mod D) + q') Col Row Qb Qb'
    ltac:(clear - M1 M0 M2 Rq; lia) ltac:(clear - M1' M0' M2 Rq'; lia) W) as [Er Ec].
  assert (Em : b mod D = b' mod D).
  { destruct (Z.lt_trichotomy (b mod D) (b' mod D)) as [L|[E|L]]; [exfalso|exact E|exfalso]; clear - L Ec Rq Rq' K0; nia. }
  rewrite (Z.div_mod b D), (Z.div_mod b' D) by lia; rewrite Er, Em; reflexivity.
Qed.

Section ChainWords.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Ctx : check_execution_context iw context = Returned tt.
Variables (params:list (nat * runtime_type)) (sbody:structured_region) (zpos:nat) (Rm padw:Z) (plan:group_pipeline_plan).
Hypothesis Check : group_pipeline_check iw params sbody zpos Rm padw = Some plan.
Hypothesis Src : gp_source_facts plan.
Hypothesis Inj : gp_injectiveb plan = true.
Local Notation F := (gpp_F plan).
Local Notation D := (gpp_D plan).
Local Notation KA := (gpp_KA plan).
Local Notation KB := (gpp_KB plan).
Variables (E0:runtime_environment) (M0 final:byte_memory) (zR:Z) (s mid:nat -> byte_memory).
Variables (galloc:nat -> nat) (goff:nat -> Z).
Hypothesis Chain : gp_chain iw cfg context plan E0 M0 final zR s mid.
Hypothesis views1 : forall w, In w (gp_load_views (gkf_body1 F)) \/ In w (gp_store_views (gkf_body1 F)) ->
  exists b d, E0 w = Some b /\ runtime_view_layout b = Some d.
Hypothesis views2 : forall w, In w (gp_load_views (gkf_body2 F)) \/ In w (gp_store_views (gkf_body2 F)) ->
  exists b d, E0 w = Some b /\ runtime_view_layout b = Some d.
Hypothesis alloc : forall w, In w (gpp_ts plan ++ gpp_outs plan) -> exists b d E, E0 w = Some b /\
  runtime_view_layout b = Some d /\ gp_dense32 d E /\ galloc w = view_allocation d /\ goff w = view_offset d.
Hypothesis distinct : forall w w', In w (gpp_ts plan ++ gpp_outs plan) -> In w' (gpp_ts plan ++ gpp_outs plan) ->
  galloc w = galloc w' -> w = w'.
Hypothesis ts_outs : forall w, In w (gpp_ts plan) -> ~ In w (gpp_outs plan).
Hypothesis rangeA : forall w a r j, In w (gpp_ts plan) -> gp_affine_of (gp_col_facts F) (gkf_body1 F) w = Some a ->
  0 <= r < zR -> 0 <= j < KA * D -> 0 <= affine_value a r j < scalar_modulus iw Index.
Hypothesis rangeB : forall w a r j, In w (gpp_outs plan) -> gp_affine_of (gp_colB_facts F) (gkf_body2 F) w = Some a ->
  0 <= r < zR -> 0 <= j < KB * D -> 0 <= affine_value a r j < scalar_modulus iw Index.
Local Notation wordA := (gp_source_word plan galloc goff (gp_col_facts F) (gpp_bodyA plan) (gpp_ts plan) KA).
Local Notation wordB := (gp_source_word plan galloc goff (gp_colB_facts F) (gpp_bodyB plan) (gpp_outs plan) KB).

Lemma gp_wordAB_disjoint : forall b b' A off, wordA b A off -> wordB b' A off -> False.
Proof.
  intros b b' A off [w [_ [_ [Iw [_ [_ [EA _]]]]]]] [w' [_ [_ [Iw' [_ [_ [EA' _]]]]]]].
  assert (w = w') as <- by (apply distinct; [apply in_or_app; now left|apply in_or_app; now right|congruence]).
  exact (ts_outs w Iw Iw').
Qed.

Lemma gp_injA : forall w, In w (gpp_ts plan) -> gp_injb (gp_col_facts F) (KA * D) (gpp_bodyA plan) w = true.
Proof.
  intros w I; unfold gp_injectiveb in Inj; apply andb_true_iff in Inj as [HA _]; rewrite forallb_forall in HA; exact (HA w I).
Qed.
Lemma gp_injB : forall w, In w (gpp_outs plan) -> gp_injb (gp_colB_facts F) (KB * D) (gpp_bodyB plan) w = true.
Proof.
  intros w I; unfold gp_injectiveb in Inj; apply andb_true_iff in Inj as [_ HB]; rewrite forallb_forall in HB; exact (HB w I).
Qed.

Theorem gp_word_before : forall o A off, (o < Z.to_nat zR * Z.to_nat D)%nat ->
  (wordA (Z.of_nat o) A off -> phase_cell (s o) A off = phase_cell M0 A off) /\
  (wordB (Z.of_nat o) A off -> phase_cell (mid o) A off = phase_cell M0 A off).
Proof.
  intros o A off Ho.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ Check) as [_ [_ [_ [_ [_ [D0 [KA0 [KB0 _]]]]]]]].
  pose proof Chain as Ch; destruct Ch as [E00 [fP [rP [ER [_ [S0 _]]]]]].
  assert (FA : forall j, (j < Z.to_nat zR * Z.to_nat D)%nat -> phase_cell (mid j) A off = phase_cell (s j) A off \/ wordA (Z.of_nat j) A off).
  { intros j Hj; exact (gp_source_frameA iw cfg context Ctx params sbody zpos Rm padw plan Check Src E0 M0 final zR s mid
      galloc goff Chain views1 alloc distinct rangeA j A off Hj). }
  assert (FB : forall j, (j < Z.to_nat zR * Z.to_nat D)%nat -> phase_cell (s (S j)) A off = phase_cell (mid j) A off \/ wordB (Z.of_nat j) A off).
  { intros j Hj; exact (gp_source_frameB iw cfg context Ctx params sbody zpos Rm padw plan Check Src E0 M0 final zR s mid
      galloc goff Chain views2 alloc distinct rangeB j A off Hj). }
  assert (InjA : forall j, wordA (Z.of_nat j) A off -> wordA (Z.of_nat o) A off -> j = o).
  { intros j W1 W2; apply Nat2Z.inj; exact (gp_source_word_inj plan galloc goff _ _ _ KA (Z.of_nat j) (Z.of_nat o) A off KA0 D0 ltac:(lia) ltac:(lia)
      gp_injA (fun w w' I I' E => distinct w w' (in_or_app _ _ _ (or_introl I)) (in_or_app _ _ _ (or_introl I')) E) W1 W2). }
  assert (InjB : forall j, wordB (Z.of_nat j) A off -> wordB (Z.of_nat o) A off -> j = o).
  { intros j W1 W2; apply Nat2Z.inj; exact (gp_source_word_inj plan galloc goff _ _ _ KB (Z.of_nat j) (Z.of_nat o) A off KB0 D0 ltac:(lia) ltac:(lia)
      gp_injB (fun w w' I I' E => distinct w w' (in_or_app _ _ _ (or_intror I)) (in_or_app _ _ _ (or_intror I')) E) W1 W2). }
  assert (Gen : forall j, (j <= o)%nat -> (forall i, (i < j)%nat -> ~ wordA (Z.of_nat i) A off) ->
            (forall i, (i < j)%nat -> ~ wordB (Z.of_nat i) A off) -> phase_cell (s j) A off = phase_cell M0 A off).
  { induction j as [|j IH]; intros Le NA NB; [rewrite S0; reflexivity|].
    destruct (FB j ltac:(lia)) as [E1|W]; [|exfalso; exact (NB j ltac:(lia) W)].
    destruct (FA j ltac:(lia)) as [E2|W]; [|exfalso; exact (NA j ltac:(lia) W)].
    rewrite E1, E2; apply IH; [lia|intros i Hi; apply NA; lia|intros i Hi; apply NB; lia]. }
  split.
  - intros W; apply Gen; [lia| |].
    + intros i Hi Wi; pose proof (InjA i Wi W); lia.
    + intros i Hi Wi; exact (gp_wordAB_disjoint _ _ _ _ W Wi).
  - intros W.
    assert (So : phase_cell (s o) A off = phase_cell M0 A off).
    { apply Gen; [lia| |].
      + intros i Hi Wi; exact (gp_wordAB_disjoint _ _ _ _ Wi W).
      + intros i Hi Wi; pose proof (InjB i Wi W); lia. }
    destruct (FA o Ho) as [E|Wa]; [rewrite E; exact So|exfalso; exact (gp_wordAB_disjoint _ _ _ _ Wa W)].
Qed.
End ChainWords.
