(** * The kernel prefix run of [loop.map_group_pipeline] (#1639 step 3b, P1/P2 of the run lemma interface). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeTypes
  Structured StructuredIR StaticTypes NormalizedPrimitive.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep AccessEvents Trace KernelArguments.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps.
From Kcert.Analyses.samefusion Require Import SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.row_scan_stage Require Import StagedSteps.
From Kcert.Spec.machine Require Import ThreadStep Memref.
From Kcert.Analyses.phases Require Import WordMemory.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Candidate Total PassCheck CopyRun RunSpec.
Import ListNotations.
Open Scope Z_scope.

(** ** Exact index steps. *)
Lemma gp_eval_const : forall v, 0 <= v < 2^64 ->
  eval_scalar Index64 (scalar_declaration (Constant (normalize_bits Index64 Index v)) [] Index []) [] = Returned (Bits Index v).
Proof.
  intros v R; unfold normalize_bits; rewrite Z.mod_small by (change (scalar_modulus Index64 Index) with (2^64); lia).
  exact (eval_index_constant v ltac:(change (scalar_modulus Index64 Index) with (2^64); lia)).
Qed.

Lemma gp_eval_divu : forall a b, 0 <= a < 2^64 -> 0 < b < 2^64 ->
  eval_scalar Index64 (scalar_declaration (Binary DivU) [Index;Index] Index []) [Bits Index a; Bits Index b]
    = Returned (Bits Index (a / b)).
Proof.
  intros a b A B; unfold eval_scalar; cbn [validate_scalar_operation scalar_arguments_check scalar_declaration
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index a), (value_wfb_index b) by (change (scalar_modulus Index64 Index) with (2^64); lia).
  cbn; replace (b =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  cbn; unfold make_bits, normalize_bits; rewrite Z.mod_small; [reflexivity|].
  change (scalar_modulus Index64 Index) with (2^64); split; [apply Z.div_pos; lia|].
  apply Z.le_lt_trans with a; [apply Z.div_le_upper_bound; nia|lia].
Qed.

Lemma gp_eval_remu : forall a b, 0 <= a < 2^64 -> 0 < b < 2^64 ->
  eval_scalar Index64 (scalar_declaration (Binary RemU) [Index;Index] Index []) [Bits Index a; Bits Index b]
    = Returned (Bits Index (a mod b)).
Proof.
  intros a b A B; unfold eval_scalar; cbn [validate_scalar_operation scalar_arguments_check scalar_declaration
    scalar_operands scalar_instruction scalar_result scalar_properties value_type].
  rewrite (value_wfb_index a), (value_wfb_index b) by (change (scalar_modulus Index64 Index) with (2^64); lia).
  cbn; replace (b =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  cbn; unfold make_bits, normalize_bits; rewrite Z.mod_small; [reflexivity|].
  change (scalar_modulus Index64 Index) with (2^64); pose proof (Z.mod_pos_bound a b ltac:(lia)); lia.
Qed.

Lemma gp_ext_other : forall env id v x, x <> id -> gp_extend env id v x = env x.
Proof. intros env id v x N; unfold gp_extend; apply Nat.eqb_neq in N; rewrite N; reflexivity. Qed.
Lemma gp_ext_same : forall env id v, gp_extend env id v id = Some v.
Proof. intros; unfold gp_extend; rewrite Nat.eqb_refl; reflexivity. Qed.

Lemma gp_holds_preserve : forall iw env env' s, gp_holds iw env s ->
  (forall id, env id <> None -> env' id = env id) -> gp_holds iw env' s.
Proof.
  intros iw env env' s H P id k L; specialize (H id k L).
  destruct k as [b|t|].
  - rewrite P by (rewrite H; discriminate); exact H.
  - destruct H as [v [E R]]; exists v; rewrite P by (rewrite E; discriminate); auto.
  - rewrite P by exact H; exact H.
Qed.

Lemma gp_nodup_app_l : forall (A B:list nat), NoDup (A ++ B) -> NoDup A.
Proof. intros A B H; apply NoDup_app_remove_r in H; exact H. Qed.
Lemma gp_nodup_app_r : forall (A B:list nat), NoDup (A ++ B) -> NoDup B.
Proof. intros A B H; apply NoDup_app_remove_l in H; exact H. Qed.
Lemma gp_nodup_apart : forall (A B:list nat) x, NoDup (A ++ B) -> In x B -> ~ In x A.
Proof.
  induction A as [|a A IH]; intros B x H I; [intros []|].
  inversion H as [|? ? Na Rest]; subst; intros [<-|Ix]; [apply Na; apply in_or_app; right; exact I|exact (IH B x Rest I Ix)].
Qed.


(** ** Straight-line code with fresh, exactly known results. *)
Definition gp_binds (env:runtime_environment) (l:list (nat * runtime_binding)) : runtime_environment :=
  fold_left (fun e b => gp_extend e (fst b) (snd b)) l env.

Lemma gp_binds_app : forall l1 l2 env, gp_binds env (l1 ++ l2) = gp_binds (gp_binds env l1) l2.
Proof. intros; unfold gp_binds; apply fold_left_app. Qed.

Lemma gp_binds_out : forall l env x, ~ In x (map fst l) -> gp_binds env l x = env x.
Proof.
  induction l as [|[y v] l IH]; intros env x N; [reflexivity|].
  change (gp_binds (gp_extend env y v) l x = env x).
  rewrite IH by (intro I; apply N; right; exact I).
  apply gp_ext_other; intro E; apply N; left; cbn; congruence.
Qed.

Lemma gp_binds_in : forall l env x v, NoDup (map fst l) -> In (x, v) l -> gp_binds env l x = Some v.
Proof.
  induction l as [|[y w] l IH]; intros env x v ND I; [destruct I|].
  cbn [map fst] in ND; apply NoDup_cons_iff in ND as [Ny ND].
  change (gp_binds (gp_extend env y w) l x = Some v).
  destruct I as [E|I].
  - injection E as <- <-; rewrite gp_binds_out by exact Ny; apply gp_ext_same.
  - exact (IH _ x v ND I).
Qed.

Lemma gp_binds_in' : forall pre rest env x v, NoDup (map fst (pre ++ rest)) -> In (x, v) pre -> gp_binds env pre x = Some v.
Proof. intros pre rest env x v ND I; rewrite map_app in ND; apply NoDup_app_remove_r in ND; exact (gp_binds_in pre env x v ND I). Qed.

Lemma gp_binds_keep : forall l env x, env x <> None -> (forall y, In y (map fst l) -> env y = None) -> gp_binds env l x = env x.
Proof. intros l env x S F; apply gp_binds_out; intro I; exact (S (F x I)). Qed.

Lemma gp_run_events_none : forall n, run_events (repeat (@None byte_access_event) n) = [].
Proof. induction n as [|n IH]; [reflexivity|exact IH]. Qed.

Section Straight.
Variables (cfg:byte_memory_config) (context:thread_execution_context).
Fixpoint gp_straight (env:runtime_environment) (pre:list (nat * runtime_binding)) (code:list structured_instruction)
    (l:list (nat * runtime_binding)) : Prop :=
  match code, l with
  | [], [] => True
  | i :: c, (id, v) :: l' =>
      (forall m, NoDup (map fst (pre ++ [(id, v)])) -> gp_binds env pre id = None ->
        code_run Index64 cfg context ReturnExit [] [i] (gp_binds env pre) m [None] (gp_extend (gp_binds env pre) id v) m) /\
      gp_straight env (pre ++ [(id, v)]) c l'
  | _, _ => False
  end.

Lemma gp_straight_run : forall code l pre env m, NoDup (map fst (pre ++ l)) -> (forall x, In x (map fst l) -> env x = None) ->
  gp_straight env pre code l ->
  code_run Index64 cfg context ReturnExit [] code (gp_binds env pre) m (repeat None (length l)) (gp_binds env (pre ++ l)) m.
Proof.
  induction code as [|i c IH]; intros l pre env m ND F S; destruct l as [|[id v] l]; cbn [gp_straight] in S; try contradiction.
  - rewrite app_nil_r; apply code_run_nil.
  - destruct S as [Step Rest].
    change (repeat (@None byte_access_event) (length ((id, v) :: l))) with ([@None byte_access_event] ++ repeat None (length l)).
    apply code_run_cons with (middle := gp_binds env (pre ++ [(id, v)])) (middle_memory := m).
    + intros rest; rewrite gp_binds_app; change (gp_binds (gp_binds env pre) [(id, v)]) with (gp_extend (gp_binds env pre) id v).
      apply Step.
      * rewrite map_app in ND |- *; cbn [map fst] in ND |- *.
        apply NoDup_app_remove_r with (l' := map fst l); rewrite <- app_assoc; exact ND.
      * rewrite gp_binds_out; [apply F; left; reflexivity|].
        rewrite map_app in ND; cbn [map fst] in ND; intro I; exact (NoDup_remove_2 _ _ _ ND (in_or_app _ _ _ (or_introl I))).
    + replace (pre ++ (id, v) :: l) with ((pre ++ [(id, v)]) ++ l) by (rewrite <- app_assoc; reflexivity).
      apply IH; [rewrite <- app_assoc; exact ND|intros x I; apply F; right; exact I|exact Rest].
Qed.
End Straight.

Section Run.
Variables (plan:group_pipeline_plan) (T:Z).
Variables (cfg:byte_memory_config) (limits:launch_limits) (launch:launch_context).
Local Notation context := (PhysicalContext limits launch).
Hypothesis checked : check_execution_context Index64 context = Returned tt.
Hypothesis width : launch_index_width limits = Index64.
Local Notation F := (gpp_F plan).
Local Notation N := (gpp_next plan).
Local Notation D := (gpp_D plan).
Variables (params:list (nat * runtime_type)) (block lane rows Rm:Z).
Hypothesis lane_value : gpu_identity_value launch GpuThreadId AxisX = lane.
Hypothesis block_value : gpu_identity_value launch GpuBlockId AxisX = block.
Hypothesis lane_range : 0 <= lane < T.
Hypothesis T_range : 0 < T < 2^62.
Hypothesis D_pos : 0 < D.
Hypothesis block_range : 0 <= block < Rm * D.
Hypothesis grid_range : Rm * D < 2^62.
Hypothesis rows_range : 0 <= rows < 2^64.
Hypothesis total : gp_totalsb Index64 params plan = true.
Hypothesis entries_range : Forall (fun e => 0 <= ge_cr e /\ 0 <= ge_cd e /\ 0 < ge_sz e /\
  ge_cr e * Rm + ge_cd e * D + ge_sz e <= 2^63) (gpp_entriesB plan).
Variable env0 : runtime_environment.
Hypothesis holds0 : gp_holds Index64 env0 (map gp_param_static params).
Hypothesis rows_bound : env0 (gkf_upper F) = Some (ScalarBinding (Bits Index rows)).
Hypothesis fresh0 : forall id, In id (gp_prefix_ids plan Index64) -> env0 id = None.
Hypothesis distinct : NoDup (gp_prefix_ids plan Index64).

Local Notation sb v := (ScalarBinding (Bits Index v)).
Local Notation r := (block / gpp_D plan).
Local Notation dd := (block mod gpp_D plan).
Local Notation act := (block / gpp_D plan <? rows).

Lemma r_range : 0 <= r < Rm.
Proof. clear - D_pos block_range; split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; lia]. Qed.
Lemma dd_range : 0 <= dd < D.
Proof. clear - D_pos; apply Z.mod_pos_bound; lia. Qed.
Lemma Rm_pos : 0 < Rm.
Proof. clear - D_pos block_range; nia. Qed.
Lemma Rm_small : Rm < 2^62.
Proof. clear - D_pos block_range grid_range; nia. Qed.

Lemma gp_step_scalar : forall id op operands env m args v,
  lookup_scalars env operands = Returned args -> eval_scalar Index64 op args = Returned v -> env id = None ->
  code_run Index64 cfg context ReturnExit [] [ScalarInstruction id op operands] env m [None]
    (gp_extend env id (ScalarBinding v)) m.
Proof.
  intros id op operands env m args v L E Fr; apply code_run_single; intros rest.
  eapply (segment_scalar cfg context checked); [exact L|exact E|exact (gp_bind_fresh env id _ Fr)].
Qed.

Lemma gp_step_query : forall id kind value env m,
  gpu_identity_value launch kind AxisX = value -> env id = None ->
  code_run Index64 cfg context ReturnExit [] [sk_query id kind] env m [None]
    (gp_extend env id (ScalarBinding (Bits Index value))) m.
Proof.
  intros id kind value env m V Fr; apply code_run_single; intros rest.
  exact (segment_query_value cfg limits launch checked width ReturnExit [] id kind value rest env m _ V
    (gp_bind_fresh env id _ Fr)).
Qed.

Lemma gk_number_in : forall (l:list gr_entry) k i e, In (i, e) (gk_number k l) -> In e l.
Proof.
  induction l as [|x l IH]; intros k i e H; [contradiction|].
  destruct H as [E|H]; [injection E as _ <-; left; reflexivity|right; exact (IH _ _ _ H)].
Qed.

Lemma ez_range : 0 <= ge_sz (gp_ez plan) < 2^64.
Proof.
  pose proof Rm_pos as Rm0; pose proof entries_range as ER; clear - Rm0 ER D_pos.
  unfold gp_ez; destruct (gpp_entriesB plan) as [|e l]; [cbn; lia|].
  inversion ER as [|? ? [A [B [C E]]] _]; subst; split; [lia|nia].
Qed.

Local Ltac in_any := repeat (first [left; reflexivity | right]).
Local Ltac look ND := cbn [lookup_scalars];
  repeat (erewrite gp_binds_in by (first [eapply (NoDup_app_remove_r _ [_]); exact ND | in_any])); reflexivity.
Local Ltac idx_ok := rewrite ?modulus_value; change (scalar_modulus Index64 Index) with (2^64) in *; lia.

(** *** The launch decomposition [K1]. *)
Definition gp_k1_binds : list (nat * runtime_binding) :=
  [(gk_bid N, sb block); (gk_tid N, sb lane); (gk_cD N, sb D); (gk_cT N, sb T); (gkf_row F, sb r); (gkf_d F, sb dd);
   (gk_active N, ScalarBinding (Bits (Integer W1) (flag_value act))); (gk_zero N, sb 0)].

Lemma gp_k1_run : forall env m, NoDup (gp_k1_ids plan) -> (forall x, In x (gp_k1_ids plan) -> env x = None) ->
  env (gkf_upper F) = Some (sb rows) ->
  code_run Index64 cfg context ReturnExit [] (gp_k1 plan T Index64) env m (repeat None 8) (gp_binds env gp_k1_binds) m.
Proof.
  intros env m ND Fr Up.
  assert (Uk : ~ In (gkf_upper F) (gp_k1_ids plan)) by (intro I; rewrite (Fr _ I) in Up; discriminate).
  pose proof r_range as Rr; pose proof dd_range as Rd; pose proof Rm_pos as Rm0; pose proof Rm_small as RmS.
  apply (gp_straight_run cfg context (gp_k1 plan T Index64) gp_k1_binds [] env m ND Fr).
  unfold gp_k1, gp_k1_binds; cbn [gp_straight app].
  repeat split; intros m' NDp Fp.
  - apply gp_step_query; [exact block_value|exact Fp].
  - apply gp_step_query; [exact lane_value|exact Fp].
  - apply (gp_step_scalar _ _ [] _ m' []); [reflexivity|apply gp_eval_const; lia|exact Fp].
  - apply (gp_step_scalar _ _ [] _ m' []); [reflexivity|apply gp_eval_const; lia|exact Fp].
  - apply (gp_step_scalar _ _ _ _ m' [Bits Index block; Bits Index D]); [look NDp|apply gp_eval_divu; lia|exact Fp].
  - apply (gp_step_scalar _ _ _ _ m' [Bits Index block; Bits Index D]); [look NDp|apply gp_eval_remu; lia|exact Fp].
  - apply (gp_step_scalar _ _ _ _ m' [Bits Index r; Bits Index rows]); [|apply (eval_index_below r rows); idx_ok|exact Fp].
    cbn [lookup_scalars]; erewrite gp_binds_in by (first [eapply (NoDup_app_remove_r _ [_]); exact NDp | in_any]).
    rewrite gp_binds_out by (cbn [map fst]; intro I; apply Uk; unfold gp_k1_ids; cbn [In] in I |- *; tauto).
    rewrite Up; reflexivity.
  - apply (gp_step_scalar _ _ [] _ m' []); [reflexivity|apply gp_eval_const; lia|exact Fp].
Qed.

(** *** The slice bases [B]. *)
Definition gp_base_binds (p:nat * gr_entry) : list (nat * runtime_binding) :=
  let '(i, e) := p in
  [(gk_temp N i 0, sb (ge_cr e)); (gk_temp N i 1, sb (r * ge_cr e)); (gk_temp N i 2, sb (ge_cd e));
   (gk_temp N i 3, sb (dd * ge_cd e)); (ge_base e, sb (r * ge_cr e + dd * ge_cd e))].

Local Ltac nin H := cbn [map fst In]; let I := fresh in intro I; apply H; cbn [map fst In gp_base_binds] in I |- *; tauto.

Lemma gp_base_run : forall i e env m, In e (gpp_entriesB plan) -> NoDup (map fst (gp_base_binds (i, e))) ->
  (forall x, In x (map fst (gp_base_binds (i, e))) -> env x = None) ->
  env (gkf_row F) = Some (sb r) -> env (gkf_d F) = Some (sb dd) ->
  ~ In (gkf_row F) (map fst (gp_base_binds (i, e))) -> ~ In (gkf_d F) (map fst (gp_base_binds (i, e))) ->
  code_run Index64 cfg context ReturnExit [] (sk_base plan Index64 (i, e)) env m (repeat None 5)
    (gp_binds env (gp_base_binds (i, e))) m.
Proof.
  intros i e env m Ie ND Fr Er Ed NR NDd.
  pose proof r_range as Rr; pose proof dd_range as Rd; pose proof Rm_pos as Rm0; pose proof Rm_small as RmS.
  pose proof (proj1 (Forall_forall _ _) entries_range e Ie) as [Cr [Cd [Sz Bd]]].
  assert (M1 : 0 <= r * ge_cr e <= ge_cr e * Rm) by (clear - Rr Cr; nia).
  assert (M2 : 0 <= dd * ge_cd e <= ge_cd e * D) by (clear - Rd Cd; nia).
  assert (C1 : ge_cr e <= ge_cr e * Rm) by (clear - Rm0 Cr; nia).
  assert (C2 : ge_cd e <= ge_cd e * D) by (clear - D_pos Cd; nia).
  assert (DS : D < 2^62) by (clear - Rm0 D_pos grid_range; nia).
  apply (gp_straight_run cfg context (sk_base plan Index64 (i, e)) (gp_base_binds (i, e)) [] env m ND Fr).
  unfold sk_base, gp_base_binds; cbn [gp_straight app].
  repeat split; intros m' NDp Fp.
  - apply (gp_step_scalar _ _ [] _ m' []); [reflexivity|apply gp_eval_const; lia|exact Fp].
  - apply (gp_step_scalar _ _ _ _ m' [Bits Index r; Bits Index (ge_cr e)]); [|apply eval_index_multiply; idx_ok|exact Fp].
    cbn [lookup_scalars]; rewrite (gp_binds_out _ _ (gkf_row F)) by nin NR; rewrite Er; look NDp.
  - apply (gp_step_scalar _ _ [] _ m' []); [reflexivity|apply gp_eval_const; lia|exact Fp].
  - apply (gp_step_scalar _ _ _ _ m' [Bits Index dd; Bits Index (ge_cd e)]); [|apply eval_index_multiply; idx_ok|exact Fp].
    cbn [lookup_scalars]; rewrite (gp_binds_out _ _ (gkf_d F)) by nin NDd; rewrite Ed; look NDp.
  - apply (gp_step_scalar _ _ _ _ m' [Bits Index (r * ge_cr e); Bits Index (dd * ge_cd e)]);
      [look NDp|apply eval_index_add; idx_ok|exact Fp].
Qed.

Lemma gp_bases_ids : forall items, gp_results (flat_map (sk_base plan Index64) items) = map fst (flat_map gp_base_binds items).
Proof.
  induction items as [|[i e] items IH]; [reflexivity|].
  cbn [flat_map]; unfold gp_results in *; rewrite flat_map_app, map_app, IH; reflexivity.
Qed.

Lemma gp_bases_run : forall items env m, (forall p, In p items -> In (snd p) (gpp_entriesB plan)) ->
  NoDup (map fst (flat_map gp_base_binds items)) ->
  (forall x, In x (map fst (flat_map gp_base_binds items)) -> env x = None) ->
  env (gkf_row F) = Some (sb r) -> env (gkf_d F) = Some (sb dd) ->
  ~ In (gkf_row F) (map fst (flat_map gp_base_binds items)) -> ~ In (gkf_d F) (map fst (flat_map gp_base_binds items)) ->
  code_run Index64 cfg context ReturnExit [] (flat_map (sk_base plan Index64) items) env m
    (repeat None (length (flat_map gp_base_binds items))) (gp_binds env (flat_map gp_base_binds items)) m.
Proof.
  induction items as [|[i e] items IH]; intros env m Ins ND Fr Er Ed NR NDd; [apply code_run_nil|].
  cbn [flat_map] in *; rewrite map_app in ND, Fr, NR, NDd.
  rewrite length_app, repeat_app, gp_binds_app.
  apply code_run_app with (middle := gp_binds env (gp_base_binds (i, e))) (middle_memory := m).
  - apply gp_base_run.
    + exact (Ins (i, e) (or_introl eq_refl)).
    + exact (NoDup_app_remove_r _ _ ND).
    + intros x I; apply Fr, in_or_app; left; exact I.
    + exact Er.
    + exact Ed.
    + intro I; apply NR, in_or_app; left; exact I.
    + intro I; apply NDd, in_or_app; left; exact I.
  - apply IH.
    + intros p I; apply Ins; right; exact I.
    + exact (NoDup_app_remove_l _ _ ND).
    + intros x I; rewrite gp_binds_out by exact (gp_nodup_apart _ _ x ND I); apply Fr, in_or_app; right; exact I.
    + rewrite gp_binds_out by (intro I; apply NR, in_or_app; left; exact I); exact Er.
    + rewrite gp_binds_out by (intro I; apply NDd, in_or_app; left; exact I); exact Ed.
    + intro I; apply NR, in_or_app; right; exact I.
    + intro I; apply NDd, in_or_app; right; exact I.
Qed.

(** *** The copy bound [K2]. *)
Definition gp_k2_binds : list (nat * runtime_binding) :=
  [(gk_cSZ N, sb (ge_sz (gp_ez plan))); (gk_zhi N, sb (if act then ge_sz (gp_ez plan) else 0))].

Lemma gp_k2_run : forall env m, NoDup [gk_cSZ N; gk_zhi N] -> env (gk_cSZ N) = None -> env (gk_zhi N) = None ->
  env (gk_active N) = Some (ScalarBinding (Bits (Integer W1) (flag_value act))) -> env (gk_zero N) = Some (sb 0) ->
  ~ In (gk_active N) [gk_cSZ N; gk_zhi N] -> ~ In (gk_zero N) [gk_cSZ N; gk_zhi N] ->
  code_run Index64 cfg context ReturnExit [] (gp_k2 plan Index64) env m (repeat None 2) (gp_binds env gp_k2_binds) m.
Proof.
  intros env m ND F1 F2 Ea Ez Na Nz; pose proof ez_range as Rz.
  apply (gp_straight_run cfg context (gp_k2 plan Index64) gp_k2_binds [] env m ND).
  { intros x [<-|[<-|[]]]; assumption. }
  unfold gp_k2, gp_k2_binds; cbn [gp_straight app].
  repeat split; intros m' NDp Fp.
  - apply (gp_step_scalar _ _ [] _ m' []); [reflexivity|apply gp_eval_const; lia|exact Fp].
  - apply (gp_step_scalar _ _ _ _ m' [Bits (Integer W1) (flag_value act); Bits Index (ge_sz (gp_ez plan)); Bits Index 0]);
      [|apply eval_index_select; idx_ok|exact Fp].
    cbn [lookup_scalars].
    rewrite (gp_binds_out _ _ (gk_active N)) by (cbn [map fst In]; cbn [In] in Na; tauto).
    rewrite (gp_binds_out _ _ (gk_zero N)) by (cbn [map fst In]; cbn [In] in Nz; tauto).
    rewrite Ea, Ez; look NDp.
Qed.

Lemma gk_number_cover : forall (l:list gr_entry) k e, In e l -> exists i, In (i, e) (gk_number k l).
Proof.
  induction l as [|x l IH]; intros k e I; [destruct I|].
  destruct I as [<-|I]; [exists k; left; reflexivity|].
  destruct (IH (S k) e I) as [i Ii]; exists i; right; exact Ii.
Qed.

(** *** P1: the prefix run. *)
Lemma gp_bases_length : forall items, length (flat_map (sk_base plan Index64) items) = length (flat_map gp_base_binds items).
Proof. induction items as [|[i e] items IH]; [reflexivity|cbn [flat_map]; rewrite !length_app, IH; reflexivity]. Qed.

Theorem gp_prefix_run_len : forall m, exists steps envP,
  code_run Index64 cfg context ReturnExit [] (gp_prefix_code plan T Index64) env0 m steps envP m /\
  run_events steps = [] /\ gp_prefix_env plan T params block lane rows env0 envP /\
  length steps = length (gp_prefix_code plan T Index64).
Proof.
  intros m.
  pose proof r_range as Rr; pose proof dd_range as Rd; pose proof Rm_pos as Rm0; pose proof Rm_small as RmS.
  pose proof ez_range as Rz.
  assert (DS : D < 2^62) by (clear - Rm0 D_pos grid_range; nia).
  (* the static environments *)
  pose proof total as Tot0; unfold gp_totalsb in Tot0; apply andb_true_iff in Tot0 as [_ Tot].
  destruct (gp_prefix_senv Index64 params plan) as [s1|] eqn:S1; [|discriminate].
  apply andb_true_iff in Tot as [RowD Tot]; apply negb_true_iff, Nat.eqb_neq in RowD.
  destruct (gp_slookup s1 (gkf_row F)) eqn:Lrow; [discriminate|].
  destruct (gp_slookup s1 (gkf_d F)) eqn:Ld; [discriminate|].
  destruct (gp_totalb Index64 (gp_inner_senv plan s1) (gp_setup_code plan)) as [s2|] eqn:S2; [|discriminate].
  (* the identifier segments *)
  set (items := gk_number 0 (gpp_entriesB plan)).
  set (P := gp_results (gkf_prefix F)).
  set (K1 := gp_k1_ids plan).
  set (S := gp_results (gp_setup_code plan)).
  set (B := gp_results (gp_bases plan Index64)).
  set (K2 := [gk_cSZ N; gk_zhi N]).
  assert (Ids : gp_prefix_ids plan Index64 = P ++ K1 ++ S ++ B ++ K2) by reflexivity.
  assert (Bids : B = map fst (flat_map gp_base_binds items)) by exact (gp_bases_ids items).
  pose proof distinct as D1; rewrite Ids in D1.
  pose proof (NoDup_app_remove_l _ _ D1) as D2; pose proof (NoDup_app_remove_l _ _ D2) as D3;
    pose proof (NoDup_app_remove_l _ _ D3) as D4; pose proof (NoDup_app_remove_l _ _ D4) as D5.
  assert (Fr0 : forall x, In x (P ++ K1 ++ S ++ B ++ K2) -> env0 x = None) by (intros x I; apply fresh0; rewrite Ids; exact I).
  assert (notP : forall x, In x (K1 ++ S ++ B ++ K2) -> ~ In x P) by (intros x I; exact (gp_nodup_apart _ _ x D1 I)).
  assert (notK1 : forall x, In x (S ++ B ++ K2) -> ~ In x K1) by (intros x I; exact (gp_nodup_apart _ _ x D2 I)).
  assert (notS : forall x, In x (B ++ K2) -> ~ In x S) by (intros x I; exact (gp_nodup_apart _ _ x D3 I)).
  assert (notB : forall x, In x K2 -> ~ In x B) by (intros x I; exact (gp_nodup_apart _ _ x D4 I)).
  assert (InK1 : forall x, In x K1 -> In x (K1 ++ S ++ B ++ K2)) by (intros; apply in_or_app; left; assumption).
  assert (InS : forall x, In x S -> In x (S ++ B ++ K2)) by (intros; apply in_or_app; left; assumption).
  assert (InB : forall x, In x B -> In x (B ++ K2)) by (intros; apply in_or_app; left; assumption).
  assert (K1notS : forall x, In x K1 -> ~ In x S) by (intros x I J; exact (notK1 x (InS x J) I)).
  assert (K1notB : forall x, In x K1 -> ~ In x B)
    by (intros x I J; exact (notK1 x (in_or_app _ _ _ (or_intror (InB x J))) I)).
  assert (K1notK2 : forall x, In x K1 -> ~ In x K2)
    by (intros x I J; exact (notK1 x (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror J)))) I)).
  (* P: the source prefix *)
  destruct (gp_total_run Index64 cfg context checked (gkf_prefix F) ReturnExit [] _ s1 env0 m S1 holds0
    (fun id I => Fr0 id (in_or_app _ _ _ (or_introl I)))) as [st1 [e1 [Run1 [Ev1 [Len1 [H1 [Fr1 _]]]]]]].
  fold P in Fr1.
  assert (E1 : forall x, ~ In x P -> e1 x = env0 x) by exact Fr1.
  assert (UpP : ~ In (gkf_upper F) (P ++ K1 ++ S ++ B ++ K2)) by (intro I; rewrite (Fr0 _ I) in rows_bound; discriminate).
  (* K1 *)
  assert (NDK1 : NoDup K1) by exact (NoDup_app_remove_r _ _ D2).
  assert (FK1 : forall x, In x K1 -> e1 x = None)
    by (intros x I; rewrite E1 by exact (notP x (InK1 x I)); apply Fr0; apply in_or_app; right; exact (InK1 x I)).
  assert (Up1 : e1 (gkf_upper F) = Some (sb rows))
    by (rewrite E1 by (intro I; apply UpP; apply in_or_app; left; exact I); exact rows_bound).
  pose proof (gp_k1_run e1 m NDK1 FK1 Up1) as RunK1.
  set (e9 := gp_binds e1 gp_k1_binds) in RunK1.
  assert (V9 : forall x v, In (x, v) gp_k1_binds -> e9 x = Some v) by (intros x v I; exact (gp_binds_in gp_k1_binds e1 x v NDK1 I)).
  assert (E9 : forall x, ~ In x K1 -> e9 x = e1 x) by (intros x I; exact (gp_binds_out gp_k1_binds e1 x I)).
  (* S: the source setup *)
  assert (H9 : gp_holds Index64 e9 (gp_inner_senv plan s1)).
  { assert (H9' : gp_holds Index64 e9 s1).
    { apply (gp_holds_preserve Index64 e1 e9 s1 H1); intros x Nx; apply gp_binds_keep; [exact Nx|exact FK1]. }
    intros id k L; cbn [gp_inner_senv gp_slookup] in L.
    destruct (Nat.eqb (gkf_d F) id) eqn:Ed; [apply Nat.eqb_eq in Ed; subst id; injection L as <-|].
    { exists (Bits Index dd); split; [apply V9; in_any|split; [reflexivity|apply value_wfb_index; idx_ok]]. }
    destruct (Nat.eqb (gkf_row F) id) eqn:Er; [apply Nat.eqb_eq in Er; subst id; injection L as <-|].
    { exists (Bits Index r); split; [apply V9; in_any|split; [reflexivity|apply value_wfb_index; idx_ok]]. }
    exact (H9' id k L). }
  assert (FS : forall x, In x S -> e9 x = None).
  { intros x I; rewrite E9 by (intro J; exact (K1notS x J I)); rewrite E1 by (apply notP; apply in_or_app; right; exact (InS x I)).
    apply Fr0; do 2 (apply in_or_app; right); exact (InS x I). }
  destruct (gp_total_run Index64 cfg context checked (gp_setup_code plan) ReturnExit [] _ s2 e9 m S2 H9 FS)
    as [st3 [eS [RunS [EvS [LenS [HS [FrS _]]]]]]].
  fold S in FrS.
  (* B: the slice bases *)
  assert (NDB : NoDup (map fst (flat_map gp_base_binds items))) by (rewrite <- Bids; exact (NoDup_app_remove_r _ _ D4)).
  assert (ES : forall x, ~ In x S -> eS x = e9 x) by exact FrS.
  assert (FB : forall x, In x B -> eS x = None).
  { intros x I; rewrite ES by (exact (notS x (InB x I))).
    rewrite E9 by (exact (notK1 x (in_or_app _ _ _ (or_intror (InB x I))))).
    rewrite E1 by (apply notP; apply in_or_app; right; apply in_or_app; right; exact (InB x I)).
    apply Fr0; do 2 (apply in_or_app; right); apply in_or_app; right; exact (InB x I). }
  assert (RowK1 : In (gkf_row F) K1) by (unfold K1, gp_k1_ids; in_any).
  assert (DK1 : In (gkf_d F) K1) by (unfold K1, gp_k1_ids; in_any).
  assert (AK1 : In (gk_active N) K1) by (unfold K1, gp_k1_ids; in_any).
  assert (ZK1 : In (gk_zero N) K1) by (unfold K1, gp_k1_ids; in_any).
  assert (VS : forall x v, In (x, v) gp_k1_binds -> In x K1 -> eS x = Some v)
    by (intros x v I J; rewrite ES by exact (K1notS x J); exact (V9 x v I)).
  pose proof (gp_bases_run items eS m ltac:(intros [i e] I; exact (gk_number_in _ _ i e I)) NDB
    (fun x I => FB x (eq_ind_r (fun l => In x l) I Bids))
    (VS (gkf_row F) (sb r) ltac:(in_any) RowK1) (VS (gkf_d F) (sb dd) ltac:(in_any) DK1)
    (fun I => K1notB _ RowK1 (eq_ind_r (fun l => In _ l) I Bids)) (fun I => K1notB _ DK1 (eq_ind_r (fun l => In _ l) I Bids)))
    as RunB.
  set (eB := gp_binds eS (flat_map gp_base_binds items)) in RunB.
  assert (EB : forall x, ~ In x B -> eB x = eS x) by (intros x I; rewrite Bids in I; exact (gp_binds_out _ eS x I)).
  (* K2: the copy bound *)
  assert (FK2 : forall x, In x K2 -> eB x = None).
  { intros x I; rewrite EB by exact (notB x I); rewrite ES by (exact (notS x (in_or_app _ _ _ (or_intror I)))).
    rewrite E9 by (exact (notK1 x (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror I)))))).
    rewrite E1 by (apply notP; do 3 (apply in_or_app; right); exact I).
    apply Fr0; do 4 (apply in_or_app; right); exact I. }
  assert (VB : forall x v, In (x, v) gp_k1_binds -> In x K1 -> eB x = Some v)
    by (intros x v I J; rewrite EB by exact (K1notB x J); exact (VS x v I J)).
  pose proof (gp_k2_run eB m D5 (FK2 (gk_cSZ N) ltac:(in_any)) (FK2 (gk_zhi N) ltac:(in_any)) (VB (gk_active N) _ ltac:(in_any) AK1) (VB (gk_zero N) (sb 0) ltac:(in_any) ZK1)
    (K1notK2 _ AK1) (K1notK2 _ ZK1)) as RunK2.
  set (envP := gp_binds eB gp_k2_binds) in RunK2.
  assert (EP : forall x, ~ In x K2 -> envP x = eB x) by (intros x I; exact (gp_binds_out gp_k2_binds eB x I)).
  (* assembly *)
  exists (st1 ++ repeat None 8 ++ st3 ++ repeat None (length (flat_map gp_base_binds items)) ++ repeat None 2), envP.
  split; [|split; [|split]].
  4: { unfold gp_prefix_code; rewrite !length_app, !repeat_length, Len1, LenS.
       unfold gp_bases; rewrite gp_bases_length; reflexivity. }
  { unfold gp_prefix_code.
    apply code_run_app with (middle := e1) (middle_memory := m); [exact Run1|].
    apply code_run_app with (middle := e9) (middle_memory := m); [exact RunK1|].
    apply code_run_app with (middle := eS) (middle_memory := m); [exact RunS|].
    apply code_run_app with (middle := eB) (middle_memory := m); [exact RunB|exact RunK2]. }
  { rewrite !run_events_app, Ev1, EvS, !gp_run_events_none; reflexivity. }
  assert (VP : forall x v, In (x, v) gp_k1_binds -> In x K1 -> envP x = Some v)
    by (intros x v I J; rewrite EP by exact (K1notK2 x J); exact (VB x v I J)).
  unfold gp_prefix_env, gp_zhi_of, gp_active_of, gp_row_of, gp_col_of, gp_base_of.
  split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split; [|split]]]]]]]]]]].
  - exists s1, s2; split; [exact S1|split; [exact S2|]].
    apply (gp_holds_preserve Index64 eS envP s2 HS); intros x Nx.
    assert (KB : eB x = eS x)
      by (apply gp_binds_keep; [exact Nx|intros y I; apply FB; rewrite Bids; exact I]).
    unfold envP; rewrite gp_binds_keep; [exact KB|rewrite KB; exact Nx|intros y I; apply FK2; exact I].
  - apply VP; [in_any|unfold K1, gp_k1_ids; in_any].
  - apply VP; [in_any|unfold K1, gp_k1_ids; in_any].
  - apply VP; [in_any|unfold K1, gp_k1_ids; in_any].
  - apply VP; [in_any|unfold K1, gp_k1_ids; in_any].
  - apply VP; [in_any|unfold K1, gp_k1_ids; in_any].
  - apply VP; [in_any|unfold K1, gp_k1_ids; in_any].
  - apply VP; [in_any|unfold K1, gp_k1_ids; in_any].
  - apply VP; [in_any|unfold K1, gp_k1_ids; in_any].
  - exact (gp_binds_in gp_k2_binds eB (gk_cSZ N) _ D5 ltac:(in_any)).
  - exact (gp_binds_in gp_k2_binds eB (gk_zhi N) _ D5 ltac:(in_any)).
  - intros e Ie; destruct (gk_number_cover _ 0 e Ie) as [i Ii].
    assert (Bin : In (ge_base e) B) by (rewrite Bids; apply in_map_iff; exists (ge_base e, sb (r * ge_cr e + dd * ge_cd e));
      split; [reflexivity|apply in_flat_map; exists (i, e); split; [exact Ii|cbn [gp_base_binds]; in_any]]).
    rewrite EP by (intro J; exact (notB _ J Bin)).
    unfold eB; rewrite (gp_binds_in _ eS (ge_base e) (sb (r * ge_cr e + dd * ge_cd e)) NDB).
    + rewrite (Z.mul_comm (block / gpp_D plan)), (Z.mul_comm (block mod gpp_D plan)); reflexivity.
    + apply in_flat_map; exists (i, e); split; [exact Ii|cbn [gp_base_binds]; in_any].
  - intros id Nid; rewrite Ids in Nid.
    assert (NI : forall L, In id L -> In id (P ++ K1 ++ S ++ B ++ K2) -> False) by (intros L _ J; exact (Nid J)).
    rewrite EP by (intro J; apply Nid; do 4 (apply in_or_app; right); exact J).
    rewrite EB by (intro J; apply Nid; do 3 (apply in_or_app; right); apply in_or_app; left; exact J).
    rewrite ES by (intro J; apply Nid; do 2 (apply in_or_app; right); apply in_or_app; left; exact J).
    rewrite E9 by (intro J; apply Nid; apply in_or_app; right; apply in_or_app; left; exact J).
    apply E1; intro J; apply Nid; apply in_or_app; left; exact J.
Qed.
Theorem gp_prefix_run : forall m, exists steps envP,
  code_run Index64 cfg context ReturnExit [] (gp_prefix_code plan T Index64) env0 m steps envP m /\
  run_events steps = [] /\ gp_prefix_env plan T params block lane rows env0 envP.
Proof. intros m; destruct (gp_prefix_run_len m) as [steps [envP [R [E [P _]]]]]; exists steps, envP; auto. Qed.

(** *** P2: phase 0 of a thread, the prefix and the staging copy, up to the copy barrier. *)
Variables (ez:gr_entry) (erest:list gr_entry).
Hypothesis ez_head : gpp_entriesB plan = ez :: erest.
Variables (dz dW:memref_descriptor) (Ez:Z) (zdom wdom:memory_domain) (zbase wbase:Z) (zw:Z -> list Z).
Hypothesis z_bind : env0 (gpp_z plan) = Some (FloatingMemrefBinding Binary32 dz).
Hypothesis w_bind : env0 (ge_wview ez) = Some (FloatingMemrefBinding Binary32 dW).
Hypothesis copy_fresh : forall x, In x [gk_e N; gk_g N; gk_v N] -> env0 x = None /\ ~ In x (gp_prefix_ids plan Index64).
Hypothesis copy_distinct : gk_e N <> gk_g N /\ gk_e N <> gk_v N /\ gk_g N <> gk_v N /\
  gpp_z plan <> gk_g N /\ gpp_z plan <> gk_v N /\ gpp_z plan <> gk_e N /\
  ge_wview ez <> gk_g N /\ ge_wview ez <> gk_v N /\ ge_wview ez <> gk_e N /\
  ge_base ez <> gk_e N /\ ge_base ez <> gk_g N /\ ge_base ez <> gk_v N.
Hypothesis z_extent : gp_base_of plan block ez + ge_sz ez <= Ez.
Hypothesis copy_small : Ez + T < 2^62 /\ ge_sz ez + T < 2^62.
Hypothesis copy_apart : view_allocation dz <> view_allocation dW.

Local Notation bz := (gp_base_of plan block ez).
Local Notation hz := (gp_zhi_of plan block rows).

Definition gp_phase0_len (plan:group_pipeline_plan) (T:Z) : nat :=
  (length (gp_prefix_code plan T Index64) + 4 * Z.to_nat (ge_sz (gp_ez plan)) + 1)%nat.

Theorem gp_phase0_run_len : forall m,
  view_at Index64 cfg (execution_access_context context) ReadAccess m dz Ez zdom zbase ->
  view_at Index64 cfg (execution_access_context context) WriteAccess m dW (ge_sz ez) wdom wbase ->
  (forall i, bz <= i < bz + hz -> word_at m (view_allocation dz) i (zw i)) ->
  exists steps envP,
    phase_run Index64 cfg context (initial_thread_control (gp_expected plan T Index64) env0) m steps
      (ThreadRunning ReturnExit [] (gp_after_region plan) envP FinishThread)
      (copy_memory cfg hz T bz dW zw (Z.to_nat (ge_sz ez)) m lane) /\
    run_events steps = copy_events cfg context hz T bz dz dW zdom wdom zbase wbase zw (Z.to_nat (ge_sz ez)) lane /\
    gp_prefix_env plan T params block lane rows env0 envP /\ (length steps <= gp_phase0_len plan T)%nat.
Proof.
  intros m Vz Vw Wz.
  assert (Ez0 : gp_ez plan = ez) by (unfold gp_ez; rewrite ez_head; reflexivity).
  assert (Iez : In ez (gpp_entriesB plan)) by (rewrite ez_head; left; reflexivity).
  pose proof (proj1 (Forall_forall _ _) entries_range ez Iez) as [Cr [Cd [Sz Bd]]].
  pose proof r_range as Rr; pose proof dd_range as Rd.
  destruct (gp_prefix_run_len m) as [steps1 [envP [Run [Ev [Env Len1]]]]].
  pose proof Env as Env'.
  destruct Env' as [_ [_ [Etid [_ [ECT [_ [_ [_ [_ [_ [Ezhi [Ebase Frame]]]]]]]]]]]].
  assert (Nz : ~ In (gpp_z plan) (gp_prefix_ids plan Index64)) by (intro I; rewrite (fresh0 _ I) in z_bind; discriminate).
  assert (Nw : ~ In (ge_wview ez) (gp_prefix_ids plan Index64)) by (intro I; rewrite (fresh0 _ I) in w_bind; discriminate).
  assert (Hb : 0 <= bz) by (unfold gp_base_of, gp_row_of, gp_col_of; clear - Cr Cd Rr Rd; nia).
  assert (Hh : 0 <= hz <= ge_sz ez) by (unfold gp_zhi_of; rewrite Ez0; destruct gp_active_of; lia).
  destruct (copy_fresh (gk_e N) ltac:(in_any)) as [Fe Ne].
  destruct (copy_fresh (gk_g N) ltac:(in_any)) as [Fg Ng].
  destruct (copy_fresh (gk_v N) ltac:(in_any)) as [Fv Nv].
  destruct (copy_segment cfg context checked (gk_tid N) (gk_zhi N) (gk_cT N) (gk_e N) (gk_g N) (gk_v N) (ge_base ez)
    (gpp_z plan) (ge_wview ez) envP lane hz T bz dz dW Ez (ge_sz ez) zdom wdom zbase wbase zw
    Etid Ezhi ECT (Ebase ez Iez) ltac:(rewrite Frame by exact Nz; exact z_bind) ltac:(rewrite Frame by exact Nw; exact w_bind)
    ltac:(rewrite Frame by exact Ne; exact Fe) ltac:(rewrite Frame by exact Ng; exact Fg) ltac:(rewrite Frame by exact Nv; exact Fv)
    copy_distinct ltac:(lia) ltac:(lia) Hh Hb z_extent copy_small copy_apart
    (Z.to_nat (ge_sz ez)) m ReturnExit [] (gp_after_region plan) ltac:(lia) (conj Vz (conj Vw Wz)))
    as [steps2 [Seg [Ev2 [_ Len2]]]].
  exists (steps1 ++ steps2), envP; split; [|split; [rewrite run_events_app, Ev, Ev2; reflexivity|split; [exact Env|]]].
  2: { unfold gp_phase0_len; rewrite Ez0, length_app, Len1; lia. }
  unfold initial_thread_control; rewrite gp_expected_split; unfold gp_rest_region; rewrite fold_right_app.
  cbn [fold_right].
  specialize (Run (RegionDo (sk_copy plan) (gp_after_region plan))).
  rewrite (sk_copy_loop plan ez erest ez_head) in Run |- *.
  exact (segment_trans Index64 cfg context _ _ _ _ _ _ _ _ _ _ _ _ _ Run Seg FinishThread).
Qed.
Theorem gp_phase0_run : forall m,
  view_at Index64 cfg (execution_access_context context) ReadAccess m dz Ez zdom zbase ->
  view_at Index64 cfg (execution_access_context context) WriteAccess m dW (ge_sz ez) wdom wbase ->
  (forall i, bz <= i < bz + hz -> word_at m (view_allocation dz) i (zw i)) ->
  exists steps envP,
    phase_run Index64 cfg context (initial_thread_control (gp_expected plan T Index64) env0) m steps
      (ThreadRunning ReturnExit [] (gp_after_region plan) envP FinishThread)
      (copy_memory cfg hz T bz dW zw (Z.to_nat (ge_sz ez)) m lane) /\
    run_events steps = copy_events cfg context hz T bz dz dW zdom wdom zbase wbase zw (Z.to_nat (ge_sz ez)) lane /\
    gp_prefix_env plan T params block lane rows env0 envP.
Proof.
  intros m Vz Vw Wz; destruct (gp_phase0_run_len m Vz Vw Wz) as [steps [envP [R [E [P _]]]]]; exists steps, envP; auto.
Qed.
End Run.
