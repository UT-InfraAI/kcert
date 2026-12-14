(** * The kernel's phase-A body leaves equal, successful loads of a kept intermediate's word and its workgroup
    duplicate (#1639 step 3b, item (2), phase A). Variants of GroupCopy.dup_triple_step and
    Create.phaseA_creates_pair that also state the loads return (the stored value). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeStructured
  RuntimeMemory StructuredIR RuntimeTypes.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence LaunchContext.
From Kcert.Analyses.memory Require Import IndexProvenance RankOneAccess.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame StructuredBodyCorrespondence RegionComparison.
From Kcert.Analyses.samefusion Require Import InlineRegion SameIndexMemory SameIndexTransport SameIndexForm SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect GroupPairing GroupCells GroupCopy.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Create.
Import ListNotations.
Open Scope Z_scope.

Theorem gp_dup_triple_value : forall iw cfg context fuel1 fuel2 fuel3 run1 run2 run3 T WT base idx x t L m L1 m1 L2 m2 L3 m3
    i b bT vT aT bW vW aW,
  check_execution_context iw context = Returned tt ->
  L idx = Some (ScalarBinding (Bits Index i)) -> L base = Some (ScalarBinding (Bits Index b)) ->
  0 <= b <= i -> i < scalar_modulus iw Index ->
  L T = Some bT -> runtime_view_layout bT = Some vT -> L WT = Some bW -> runtime_view_layout bW = Some vW ->
  view_allocation vT <> view_allocation vW ->
  m (view_allocation vT) = Some aT -> allocation_readable aT = true ->
  m (view_allocation vW) = Some aW -> allocation_readable aW = true ->
  eval_instruction_in_context iw cfg context fuel1 run1 (StoreInstruction T x [idx]) L m = Returned (L1, m1) ->
  eval_instruction_in_context iw cfg context fuel2 run2 (ScalarInstruction t gr_sub_op [idx; base]) L1 m1 = Returned (L2, m2) ->
  eval_instruction_in_context iw cfg context fuel3 run3 (StoreInstruction WT x [t]) L2 m2 = Returned (L3, m3) ->
  existing_bindings_preserved L L3 /\ exists value,
  eval_runtime_memref_load iw cfg (execution_access_context context) m3 bT [Bits Index i] = Returned value /\
  eval_runtime_memref_load iw cfg (execution_access_context context) m3 bW [Bits Index (i - b)] = Returned value.
Proof.
  intros iw cfg context fuel1 fuel2 fuel3 run1 run2 run3 T WT base idx x t L m L1 m1 L2 m2 L3 m3 i b bT vT aT bW vW aW
    Context EI EB Hb Hi ET LT EW LW Diff TA TR WA WR Run1 Run2 Run3.
  unfold eval_instruction_in_context in Run1, Run2, Run3; rewrite Context in Run1, Run2, Run3;
  cbn [bind_execution] in Run1, Run2, Run3.
  (* T[idx] := x *)
  rewrite (lookup_runtime_view_layout _ _ _ _ ET LT) in Run1; cbn [bind_execution] in Run1.
  destruct (lookup_binding L x) as [value|y| |y|y] eqn:Lx; cbn [bind_execution] in Run1; try discriminate.
  cbn [lookup_scalars] in Run1; unfold lookup_scalar in Run1; rewrite EI in Run1; cbn [bind_execution] in Run1.
  destruct (eval_runtime_memref_store iw cfg (execution_access_context context) m bT [Bits Index i] value)
    as [s1|y| |y|y] eqn:S1; cbn [bind_execution] in Run1; try discriminate; injection Run1 as <- <-.
  (* t := idx - base *)
  cbn [lookup_scalars] in Run2; unfold lookup_scalar in Run2; rewrite EI, EB in Run2; cbn [bind_execution] in Run2.
  rewrite (gr_sub_eval iw i b Hb Hi) in Run2; cbn [bind_execution] in Run2.
  destruct (bind_fresh L t (ScalarBinding (Bits Index (i - b)))) as [Lt|y| |y|y] eqn:Bt; cbn [bind_execution] in Run2;
  try discriminate; injection Run2 as <- <-.
  pose proof (bind_fresh_preserves_existing _ _ _ _ Bt) as Pt.
  (* WT[t] := x *)
  rewrite (lookup_runtime_view_layout _ _ _ _ (Pt _ _ EW) LW) in Run3; cbn [bind_execution] in Run3.
  assert (Lx' : lookup_binding Lt x = Returned value).
  { unfold lookup_binding in Lx |- *; destruct (L x) as [bx|] eqn:Bx; [|discriminate]; rewrite (Pt _ _ Bx); exact Lx. }
  rewrite Lx' in Run3; cbn [bind_execution] in Run3.
  cbn [lookup_scalars] in Run3; unfold lookup_scalar in Run3; rewrite (bind_fresh_lookup _ _ _ _ Bt) in Run3;
  cbn [bind_execution] in Run3.
  destruct (eval_runtime_memref_store iw cfg (execution_access_context context) s1 bW [Bits Index (i - b)] value)
    as [s2|y| |y|y] eqn:S2; cbn [bind_execution] in Run3; try discriminate; injection Run3 as <- <-.
  assert (WA1 : s1 (view_allocation vW) = Some aW).
  { rewrite (store_changes_only _ _ _ _ _ _ _ _ _ _ LT (fun E => Diff (eq_sym E)) S1); exact WA. }
  assert (T1 : s1 (view_allocation vT) <> None).
  { destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ LT S1) as [o [a [ty [bits [_ [_ [_ [_ [_ ->]]]]]]]]].
    rewrite replace_allocation_same; discriminate. }
  split; [exact Pt|exists value; split].
  - rewrite <- (runtime_load_index_agree _ _ _ _ _ _ _ _ LT (runtime_store_other_view _ _ _ _ _ _ _ _ _ _ _ LW Diff T1 S2)).
    exact (runtime_store_then_load _ _ _ _ _ _ _ _ _ _ LT TA TR S1).
  - exact (runtime_store_then_load _ _ _ _ _ _ _ _ _ _ LW WA1 WR S2).
Qed.

Theorem gp_creates_value : forall plan e fuel iw cfg context Top L m values m' r k b bT dT bW dW aT aW,
  check_execution_context iw context = Returned tt -> gp_createb plan e = true ->
  existing_bindings_preserved Top L ->
  affine_environment_models iw r k (gp_col_facts (gpp_F plan)) L ->
  0 <= b <= ge_cr e * r + k -> ge_cr e * r + k < scalar_modulus iw Index ->
  Top (ge_base e) = Some (ScalarBinding (Bits Index b)) ->
  Top (ge_view e) = Some bT -> runtime_view_layout bT = Some dT ->
  Top (ge_wview e) = Some bW -> runtime_view_layout bW = Some dW ->
  view_allocation dT <> view_allocation dW ->
  m (view_allocation dT) = Some aT -> allocation_readable aT = true ->
  m (view_allocation dW) = Some aW -> allocation_readable aW = true ->
  (forall v, In v (gp_store_views (gpp_bodyA plan)) -> v <> ge_view e -> v <> ge_wview e ->
     exists bv dv, Top v = Some bv /\ runtime_view_layout bv = Some dv /\
       view_allocation dv <> view_allocation dT /\ view_allocation dv <> view_allocation dW) ->
  eval_region_in_context fuel iw cfg context YieldExit [] (gpp_bodyA plan) L m = Returned (values, m') ->
  exists value,
  eval_runtime_memref_load iw cfg (execution_access_context context) m' bT [Bits Index (ge_cr e * r + k)] = Returned value /\
  eval_runtime_memref_load iw cfg (execution_access_context context) m' bW [Bits Index (ge_cr e * r + k - b)] = Returned value.
Proof.
  intros plan e fuel iw cfg context Top L m values m' r k b bT dT bW dW aT aW C Check Ext Models Hb Hm EB ET LT EW LW
    Diff AT RT AW RW Others Run.
  destruct (gp_createb_sound _ _ Check) as [pre [x [idx [t [rest [Body [NTp [NWp [NT [NW Aff]]]]]]]]]].
  assert (Views : forall v, In v (gp_store_views (gp_prepend pre (RegionEnd YieldExit []))) \/ In v (gp_store_views rest) ->
    In v (gp_store_views (gpp_bodyA plan))).
  { intros v [I|I]; rewrite Body, gp_store_views_prepend; apply in_or_app; [left; exact I|right].
    cbn [gp_store_views app]; right; right; exact I. }
  assert (FrameOf : forall a, (a = view_allocation dT \/ a = view_allocation dW) -> forall R,
    (forall v, In v (gp_store_views R) -> In v (gp_store_views (gpp_bodyA plan)) /\ v <> ge_view e /\ v <> ge_wview e) ->
    store_frame_views Top a (gp_store_views R)).
  { intros a Ha R Sub v I; destruct (Sub v I) as [Ib [N1 N2]].
    destruct (Others v Ib N1 N2) as [bv [dv [Tv [Lv [D1 D2]]]]].
    exists bv, dv; split; [exact Tv|split; [exact Lv|destruct Ha as [->| ->]; assumption]]. }
  rewrite Body in Run; unfold gp_prepend in Run.
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run) as [rem1 [L1 [m1 [Pre Tail]]]].
  destruct (affine_any_facts_sound _ _ _ _ _ _ _ _ _ _ _ _ _ Models Pre) as [Models1 P1].
  assert (Ei : L1 idx = Some (ScalarBinding (Bits Index (ge_cr e * r + k)))).
  { assert (Av : affine_value {| affine_row := ge_cr e; affine_column := 1; affine_constant := 0 |} r k = ge_cr e * r + k)
      by (unfold affine_value; cbn [affine_row affine_column affine_constant]; clear; lia).
    rewrite <- Av; apply (affine_fact_exact_index _ _ _ _ _ _ _ Models1 Aff); rewrite Av; clear - Hb Hm; lia. }
  assert (PreSub : forall v, In v (gp_store_views (gp_prepend pre (RegionEnd YieldExit []))) ->
    In v (gp_store_views (gpp_bodyA plan)) /\ v <> ge_view e /\ v <> ge_wview e).
  { intros v I; split; [apply Views; left; exact I|split; intro E; subst v; contradiction]. }
  pose proof (prefix_store_frame _ _ _ _ _ Top _ _ _ _ _ _ C (FrameOf _ (or_introl eq_refl) _ PreSub) Ext Pre) as FT1.
  pose proof (prefix_store_frame _ _ _ _ _ Top _ _ _ _ _ _ C (FrameOf _ (or_intror eq_refl) _ PreSub) Ext Pre) as FW1.
  change (fold_right RegionDo rest [StoreInstruction (ge_view e) x [idx]; ScalarInstruction t gr_sub_op [idx; ge_base e];
    StoreInstruction (ge_wview e) x [t]]) with
    (RegionDo (StoreInstruction (ge_view e) x [idx]) (RegionDo (ScalarInstruction t gr_sub_op [idx; ge_base e])
      (RegionDo (StoreInstruction (ge_wview e) x [t]) rest))) in Tail.
  change (RegionDo (StoreInstruction (ge_view e) x [idx]) (RegionDo (ScalarInstruction t gr_sub_op [idx; ge_base e])
      (RegionDo (StoreInstruction (ge_wview e) x [t]) rest))) with
    (fold_right RegionDo rest [StoreInstruction (ge_view e) x [idx]; ScalarInstruction t gr_sub_op [idx; ge_base e];
      StoreInstruction (ge_wview e) x [t]]) in Tail.
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Tail) as [rem2 [L3 [m3 [Triple Rest]]]].
  destruct (prefix3_runs _ _ _ _ _ _ _ _ _ _ _ _ Triple) as [f1 [f2 [f3 [La [ma [Lb [mb [R1 [R2 R3]]]]]]]]].
  assert (PL1 : existing_bindings_preserved Top L1) by (intros id bb B; exact (P1 _ _ (Ext _ _ B))).
  rewrite <- FT1 in AT; rewrite <- FW1 in AW.
  destruct (gp_dup_triple_value iw cfg context f1 f2 f3 _ _ _ (ge_view e) (ge_wview e) (ge_base e) idx x t L1 m1 La ma Lb mb L3 m3
    (ge_cr e * r + k) b bT dT aT bW dW aW C Ei (PL1 _ _ EB) Hb Hm (PL1 _ _ ET) LT (PL1 _ _ EW) LW Diff AT RT AW RW R1 R2 R3)
    as [P3 [value [PT PW]]].
  assert (RestSub : forall v, In v (gp_store_views rest) ->
    In v (gp_store_views (gpp_bodyA plan)) /\ v <> ge_view e /\ v <> ge_wview e).
  { intros v I; split; [apply Views; right; exact I|split; intro E; subst v; contradiction]. }
  assert (PL3 : existing_bindings_preserved Top L3) by (intros id bb B; exact (P3 _ _ (PL1 _ _ B))).
  pose proof (region_store_frame _ _ _ _ Top _ _ _ _ _ _ _ _ C (FrameOf _ (or_introl eq_refl) _ RestSub) PL3 Rest) as FT3.
  pose proof (region_store_frame _ _ _ _ Top _ _ _ _ _ _ _ _ C (FrameOf _ (or_intror eq_refl) _ RestSub) PL3 Rest) as FW3.
  rewrite (runtime_load_agree _ _ _ m' m3 _ _ _ LT (allocation_agree_eq _ _ _ FT3)).
  rewrite (runtime_load_agree _ _ _ m' m3 _ _ _ LW (allocation_agree_eq _ _ _ FW3)).
  exists value; split; [exact PT|exact PW].
Qed.

