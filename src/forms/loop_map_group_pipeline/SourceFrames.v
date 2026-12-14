(** * loop.map_group_pipeline: the source frames frameA / frameB on the group chain (#1639 part B, frames).
    For group [o] of [StageChain.gp_chain], the phase-A loop ([s o -> mid o]) changes a cell only inside a
    phase-1 word of block [o] (a kept intermediate [w] at [goff w + affine_value a (o/D) (KA*(o mod D) + q)],
    [0 <= q < KA], [a] the kernel body's affine store index), and the phase-B loop ([mid o -> s (S o)]) only
    inside a phase-2 word (an output, [KB]). These are the [gp_kowns] phase-1/2 disjuncts minus the lane
    ([q mod T]); [StageFrames] wraps them into [gp_kowns]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameIndexNestForm SameGroupSlice SameGroupRegion SameGroupKeepForm.
From Kcert.Spec.ir Require Import RuntimeStructured Structured.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.samefusion Require Import SameIndexLoop.
From Kcert.Analyses.phases Require Import PhaseRun.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Inject PassCheck StoreEvents StageChain SourceFrame.
Import ListNotations.
Open Scope Z_scope.

Lemma gp_dedup_in : forall l x, In x l -> In x (gp_dedup l).
Proof.
  induction l as [|a l IH]; intros x I; [destruct I|]; cbn [gp_dedup].
  destruct (memb a l) eqn:M; destruct I as [<-|I].
  - apply IH; exact (memb_sound _ _ M).
  - apply IH; exact I.
  - left; reflexivity.
  - right; apply IH; exact I.
Qed.

Lemma gp_phase_static : forall iw params body zpos Rm padw plan,
  group_pipeline_check iw params body zpos Rm padw = Some plan ->
  let F := gpp_F plan in let factsX := affine_prefix_facts [(gkf_d F, affine_row_index)] (gkf_X F) in
  gf_affineb factsX (gkf_lo1 F) (gpp_KA plan) 0 0 = true /\ gf_affineb factsX (gkf_hi1 F) (gpp_KA plan) 0 (gpp_KA plan) = true /\
  literal_isb factsX (gkf_one1 F) 1 = true /\
  gf_affineb factsX (gkf_lo2 F) (gpp_KB plan) 0 0 = true /\ gf_affineb factsX (gkf_hi2 F) (gpp_KB plan) 0 (gpp_KB plan) = true /\
  literal_isb factsX (gkf_one2 F) 1 = true /\
  gpp_KA plan * gpp_D plan < scalar_half iw Index /\ gpp_KB plan * gpp_D plan < scalar_half iw Index /\
  gpp_ts plan = gp_dedup (gp_store_views (gkf_body1 F)) /\ gpp_outs plan = gp_dedup (gp_store_views (gkf_body2 F)).
Proof.
  intros iw params body zpos Rm padw plan C; unfold group_pipeline_check in C.
  destruct (group_pipeline_extract iw params body zpos Rm) as [p|] eqn:Ex; [|discriminate].
  destruct (group_pipeline_checkb iw Rm padw p) eqn:Cb; [|discriminate]; injection C as <-.
  assert (Views : gpp_ts p = gp_dedup (gp_store_views (gkf_body1 (gpp_F p))) /\
                  gpp_outs p = gp_dedup (gp_store_views (gkf_body2 (gpp_F p)))).
  { unfold group_pipeline_extract in Ex.
    destruct (describe_group_keep_fused body) as [F|]; [|discriminate].
    destruct (nth_error (map fst params) zpos) as [z|]; [|discriminate].
    destruct (literal_of _ (gkf_dupper F)) as [zD|]; [|discriminate].
    destruct (affine_lookup _ (gkf_lo1 F)) as [e1|]; [|discriminate].
    destruct (affine_lookup _ (gkf_lo2 F)) as [e2|]; [|discriminate].
    destruct (gr_infer _) as [zs|]; [|discriminate].
    destruct (gp_infer_all _ _ _ _ _ _) as [ts|]; [|discriminate].
    destruct (gr_redirect _ _ _ (gkf_body1 F)) as [bA n1].
    destruct (gr_redirect _ _ n1 (gkf_body2 F)) as [bB n2].
    injection Ex as <-; split; reflexivity. }
  unfold group_pipeline_checkb in Cb; repeat rewrite andb_true_iff in Cb.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with H : sk_wfb _ _ _ {| sk_r := 0; sk_d := _; sk_lo := 0; sk_hi := _ |} = true |- _ =>
    unfold sk_wfb in H; cbn [sk_r sk_d sk_lo sk_hi] in H; repeat rewrite andb_true_iff in H end.
  repeat match goal with H : _ /\ _ |- _ => destruct H end.
  repeat match goal with H : (_ <? _) = true |- _ => apply Z.ltb_lt in H | H : (_ <=? _) = true |- _ => apply Z.leb_le in H end.
  cbv zeta; repeat split; try assumption; lia.
Qed.

Lemma gp_group_coords : forall D o, 0 < D ->
  Z.of_nat (o / Z.to_nat D) = Z.of_nat o / D /\ Z.of_nat (o mod Z.to_nat D) = Z.of_nat o mod D.
Proof. intros D o H; rewrite Nat2Z.inj_div, Nat2Z.inj_mod, Z2Nat.id by lia; split; reflexivity. Qed.

Section Frames.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Ctx : check_execution_context iw context = Returned tt.
Variables (params:list (nat * runtime_type)) (sbody:structured_region) (zpos:nat) (Rm padw:Z) (plan:group_pipeline_plan).
Hypothesis Check : group_pipeline_check iw params sbody zpos Rm padw = Some plan.
Hypothesis Src : gp_source_facts plan.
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
Hypothesis rangeA : forall w a r j, In w (gpp_ts plan) -> gp_affine_of (gp_col_facts F) (gkf_body1 F) w = Some a ->
  0 <= r < zR -> 0 <= j < KA * D -> 0 <= affine_value a r j < scalar_modulus iw Index.
Hypothesis rangeB : forall w a r j, In w (gpp_outs plan) -> gp_affine_of (gp_colB_facts F) (gkf_body2 F) w = Some a ->
  0 <= r < zR -> 0 <= j < KB * D -> 0 <= affine_value a r j < scalar_modulus iw Index.

(** The phase-[K] word of block [b] (row [b/D], column [b mod D]) that view [w] stores at offset [q]. *)
Definition gp_source_word (facts:affine_facts) (bodyK:structured_region) (views:list nat) (K b:Z) (A:nat) (off:Z) : Prop :=
  exists w a q, In w views /\ gp_affine_of facts bodyK w = Some a /\ 0 <= q < K /\ A = galloc w /\
    4 * (goff w + affine_value a (b / D) (K * (b mod D) + q)) <= off < 4 * (goff w + affine_value a (b / D) (K * (b mod D) + q)) + 4.

Lemma gp_group_parts : forall o, (o < Z.to_nat zR * Z.to_nat D)%nat ->
  exists fP rP E mP Er0 fs rs mS ERr Ec fc local rest l1 h1 s1 rest2 l2 h2 s2,
    eval_instruction_prefix fP iw cfg context (gkf_prefix F) E0 mP = Returned (rP, (E, mP)) /\
    bind_fresh E (gkf_row F) (ScalarBinding (make_bits iw Index (Z.of_nat o / D))) = Returned Er0 /\
    eval_instruction_prefix fs iw cfg context (gkf_setup F) Er0 mS = Returned (rs, (ERr, mS)) /\
    bind_fresh ERr (gkf_d F) (ScalarBinding (make_bits iw Index (Z.of_nat o mod D))) = Returned Ec /\
    eval_instruction_prefix fc iw cfg context (gkf_X F) Ec (s o) = Returned (S rest, (local, s o)) /\
    lookup_scalar local (gkf_lo1 F) = Returned l1 /\ lookup_scalar local (gkf_hi1 F) = Returned h1 /\
    lookup_scalar local (gkf_one1 F) = Returned s1 /\
    eval_runtime_for rest iw [] (flat_loop_body iw (eval_region_in_context rest iw cfg context) local (gkf_i1 F) (gkf_body1 F))
      l1 h1 s1 [] (s o) = Returned ([], mid o) /\
    lookup_scalar local (gkf_lo2 F) = Returned l2 /\ lookup_scalar local (gkf_hi2 F) = Returned h2 /\
    lookup_scalar local (gkf_one2 F) = Returned s2 /\
    eval_runtime_for rest2 iw [] (flat_loop_body iw (eval_region_in_context rest2 iw cfg context) local (gkf_i2 F) (gkf_body2 F))
      l2 h2 s2 [] (mid o) = Returned ([], s (S o)) /\
    0 <= Z.of_nat o / D < zR /\ 0 <= Z.of_nat o mod D < D.
Proof.
  intros o Ho.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ Check) as [_ [_ [_ [_ [_ [D0 _]]]]]].
  destruct (gp_group_coords D o D0) as [Cr Cd].
  destruct Chain as [E [fP [rP [ER [Pref [_ [_ [Rows Cols]]]]]]]].
  assert (Hr : (o / Z.to_nat D < Z.to_nat zR)%nat).
  { apply Nat.Div0.div_lt_upper_bound; lia. }
  destruct (Rows _ Hr) as [Er0 [fs [rs [mS [Brow Setup]]]]].
  destruct (Cols o Ho) as [Ec [fc [local [rest [l1 [h1 [s1 [rest2 [l2 [h2 [s2
    [Bd [X [L1 [H1 [S1 [Loop1 [L2 [H2 [S2 Loop2]]]]]]]]]]]]]]]]]]]].
  rewrite Cr in Brow; rewrite Cd in Bd.
  exists fP, rP, E, M0, Er0, fs, rs, mS, (ER (o / Z.to_nat D)%nat), Ec, fc, local, rest, l1, h1, s1, rest2, l2, h2, s2.
  repeat (split; [eassumption|]).
  assert (Z.of_nat (o / Z.to_nat D) < zR) by lia.
  split; [rewrite <- Cr; lia|]; split; [apply Z.mod_pos_bound; lia|apply Z.mod_pos_bound; lia].
Qed.

Theorem gp_source_frameA : forall o A off, (o < Z.to_nat zR * Z.to_nat D)%nat ->
  phase_cell (mid o) A off = phase_cell (s o) A off \/
  gp_source_word (gp_col_facts F) (gpp_bodyA plan) (gpp_ts plan) KA (Z.of_nat o) A off.
Proof.
  intros o A off Ho.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ Check) as [_ [_ [_ [_ [_ [D0 [KA0 [KB0 _]]]]]]]].
  destruct (gp_phase_static _ _ _ _ _ _ _ Check) as [Lo1 [Hi1 [One1 [_ [_ [_ [KAD [_ [Ts _]]]]]]]]].
  destruct (gp_group_parts o Ho) as [fP [rP [E [mP [Er0 [fs [rs [mS [ERr [Ec [fc [local [rest [l1 [h1 [s1 [rest2 [l2 [h2 [s2 [Pref [Brow [Setup [Bd [X [L1 [H1 [S1 [Loop1 [_ [_ [_ [_ [Rr Rd]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  destruct (gp_phase_cells iw cfg context Ctx F D zR E0 galloc goff (gkf_lo1 F) (gkf_hi1 F) (gkf_one1 F) (gkf_i1 F)
    (gkf_body1 F) KA (gpp_ts plan) Lo1 Hi1 One1 KA0 D0 KAD
    (fun w I => ltac:(rewrite Ts; exact (gp_dedup_in _ _ I)))
    (fun w I => proj2 (proj1 Src w I))
    views1
    (fun w I => alloc w (in_or_app _ _ _ (or_introl I)))
    (fun w w' I I' => distinct w w' (in_or_app _ _ _ (or_introl I)) (in_or_app _ _ _ (or_introl I')))
    rangeA
    _ _ fP rP E mP Er0 fs rs mS ERr Ec fc (S rest) rest local (s o) l1 h1 s1 (s o) [] (mid o)
    Pref Brow Setup Bd X L1 H1 S1 Loop1 Rr Rd A off) as [Same|[w [a [q [Iw [Aff [Rq [Al Off]]]]]]]];
    [left; exact Same|right].
  exists w, a, q; split; [exact Iw|split; [rewrite <- (proj1 (proj1 Src w Iw)); exact Aff|auto]].
Qed.

Theorem gp_source_frameB : forall o A off, (o < Z.to_nat zR * Z.to_nat D)%nat ->
  phase_cell (s (S o)) A off = phase_cell (mid o) A off \/
  gp_source_word (gp_colB_facts F) (gpp_bodyB plan) (gpp_outs plan) KB (Z.of_nat o) A off.
Proof.
  intros o A off Ho.
  destruct (group_pipeline_check_sound _ _ _ _ _ _ _ Check) as [_ [_ [_ [_ [_ [D0 [KA0 [KB0 _]]]]]]]].
  destruct (gp_phase_static _ _ _ _ _ _ _ Check) as [_ [_ [_ [Lo2 [Hi2 [One2 [_ [KBD [_ Outs]]]]]]]]].
  destruct (gp_group_parts o Ho) as [fP [rP [E [mP [Er0 [fs [rs [mS [ERr [Ec [fc [local [rest [l1 [h1 [s1 [rest2 [l2 [h2 [s2 [Pref [Brow [Setup [Bd [X [_ [_ [_ [_ [L2 [H2 [S2 [Loop2 [Rr Rd]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]].
  destruct (gp_phase_cells iw cfg context Ctx F D zR E0 galloc goff (gkf_lo2 F) (gkf_hi2 F) (gkf_one2 F) (gkf_i2 F)
    (gkf_body2 F) KB (gpp_outs plan) Lo2 Hi2 One2 KB0 D0 KBD
    (fun w I => ltac:(rewrite Outs; exact (gp_dedup_in _ _ I)))
    (fun w I => proj2 (proj2 Src w I))
    views2
    (fun w I => alloc w (in_or_app _ _ _ (or_intror I)))
    (fun w w' I I' => distinct w w' (in_or_app _ _ _ (or_intror I)) (in_or_app _ _ _ (or_intror I')))
    rangeB
    _ _ fP rP E mP Er0 fs rs mS ERr Ec fc (S rest) rest2 local (s o) l2 h2 s2 (mid o) [] (s (S o))
    Pref Brow Setup Bd X L2 H2 S2 Loop2 Rr Rd A off) as [Same|[w [a [q [Iw [Aff [Rq [Al Off]]]]]]]];
    [left; exact Same|right].
  exists w, a, q; split; [exact Iw|split; [rewrite <- (proj1 (proj2 Src w Iw)); exact Aff|auto]].
Qed.
End Frames.
