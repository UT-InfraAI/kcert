(** * One iteration of the staging copy of [loop.map_group_pipeline] (#1639, design 6.1.d step 3).
    The copy loop of the kernel ([Candidate.sk_copy]) runs, for each offset [t] of the staged slice,
<<
    g := arith.addi base e;  v := z[g];  W[e] := v          (e = t, base = CR*r + CD*d)
>>
    [copy_step] shows, for one iteration taken in any thread context, that the two loads leave memory
    unchanged, that the store changes nothing outside the workgroup allocation of [W], and that afterwards
    the source word [z[base + t]] and the workgroup word [W[t]] load to the same outcome (the [zslice] pair
    that [GroupRedirect.gr_region_effect] needs). Later iterations keep the pair by [GroupPairing.pair_frame].
    [dup_triple_step] is the phase A counterpart (SK duplicated store): after
    [T[idx] := x; t := arith.subi idx base; WT[t] := x] the kernel memory holds the same word at [T[i]] and at
    [WT[i - base]], and nothing outside the allocations of [T] and [WT] changed. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes Structured
  RuntimeStructured StructuredIR RuntimeMemory NormalizedPrimitive.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence LaunchContext.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexTransport.
From Kcert.Analyses.groupmap Require Import GroupCells GroupPairing GroupRedirect.
Import ListNotations.
Open Scope Z_scope.

(** The [arith.addi] on [index] the copy loop emits (as decoded: [Candidate.sk_bin _ Add]). *)
Definition gc_add_op : scalar_operation := scalar_declaration (Binary Add) [Index; Index] Index [].

Lemma gc_add_eval : forall iw b t, 0 <= b -> 0 <= t -> b + t < scalar_modulus iw Index ->
  eval_scalar iw gc_add_op [Bits Index b; Bits Index t] = Returned (Bits Index (b + t)).
Proof.
  intros iw b t Hb Ht Hm; unfold eval_scalar; cbn [validate_scalar_operation gc_add_op scalar_declaration
    scalar_instruction scalar_operands scalar_result scalar_properties scalar_shape_check properties_check literal_check].
  cbn [scalar_type_eqb andb scalar_arguments_check value_type value_wfb].
  assert (Wb : (0 <=? b) && (b <? scalar_modulus iw Index) = true)
    by (apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
  assert (Wt : (0 <=? t) && (t <? scalar_modulus iw Index) = true)
    by (apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
  rewrite Wb, Wt; cbn.
  unfold make_bits; rewrite normalize_bits_small by lia; reflexivity.
Qed.

Theorem copy_step : forall iw cfg context fuel1 fuel2 fuel3 run1 run2 run3 g v base e z W L m L1 m1 L2 m2 L3 m3
    b t bz vz bW vW aW,
  check_execution_context iw context = Returned tt ->
  L base = Some (ScalarBinding (Bits Index b)) -> L e = Some (ScalarBinding (Bits Index t)) ->
  0 <= b -> 0 <= t -> b + t < scalar_modulus iw Index ->
  L z = Some bz -> runtime_view_layout bz = Some vz -> L W = Some bW -> runtime_view_layout bW = Some vW ->
  view_allocation vz <> view_allocation vW -> m (view_allocation vz) <> None ->
  m (view_allocation vW) = Some aW -> allocation_readable aW = true ->
  eval_instruction_in_context iw cfg context fuel1 run1 (ScalarInstruction g gc_add_op [base; e]) L m = Returned (L1, m1) ->
  eval_instruction_in_context iw cfg context fuel2 run2 (LoadInstruction v z [g]) L1 m1 = Returned (L2, m2) ->
  eval_instruction_in_context iw cfg context fuel3 run3 (StoreInstruction W v [e]) L2 m2 = Returned (L3, m3) ->
  m1 = m /\ m2 = m /\ existing_bindings_preserved L L3 /\
  eval_runtime_memref_load iw cfg (execution_access_context context) m3 bz [Bits Index (b + t)] =
  eval_runtime_memref_load iw cfg (execution_access_context context) m3 bW [Bits Index t] /\
  (forall other args, view_allocation other <> view_allocation vW -> m (view_allocation other) <> None ->
     index_view_agree iw other args m m3) /\
  (view_strides vW = [1] -> forall t', t' <> t ->
     eval_runtime_memref_load iw cfg (execution_access_context context) m3 bW [Bits Index t'] =
     eval_runtime_memref_load iw cfg (execution_access_context context) m bW [Bits Index t']) /\
  (forall id, id <> view_allocation vW -> m3 id = m id) /\
  (exists aW', m3 (view_allocation vW) = Some aW' /\ allocation_readable aW' = true /\
     allocation_header aW' = allocation_header aW).
Proof.
  intros iw cfg context fuel1 fuel2 fuel3 run1 run2 run3 g v base e z W L m L1 m1 L2 m2 L3 m3 b t bz vz bW vW aW
    Context EB EE Hb Ht Hm EZ LZ EW LW Diff ZPresent WAlloc WRead Run1 Run2 Run3.
  unfold eval_instruction_in_context in Run1, Run2, Run3; rewrite Context in Run1, Run2, Run3;
  cbn [bind_execution] in Run1, Run2, Run3.
  (* g := base + e *)
  cbn [lookup_scalars] in Run1; unfold lookup_scalar in Run1; rewrite EB, EE in Run1; cbn [bind_execution] in Run1.
  rewrite (gc_add_eval iw b t Hb Ht Hm) in Run1; cbn [bind_execution] in Run1.
  destruct (bind_fresh L g (ScalarBinding (Bits Index (b + t)))) as [Lg|x| |x|x] eqn:Bg; cbn [bind_execution] in Run1;
  try discriminate; injection Run1 as <- <-.
  pose proof (bind_fresh_preserves_existing _ _ _ _ Bg) as P1.
  (* v := z[g] *)
  rewrite (lookup_runtime_view_layout _ _ _ _ (P1 _ _ EZ) LZ) in Run2; cbn [bind_execution] in Run2.
  cbn [lookup_scalars] in Run2; unfold lookup_scalar in Run2; rewrite (bind_fresh_lookup _ _ _ _ Bg) in Run2;
  cbn [bind_execution] in Run2.
  destruct (eval_runtime_memref_load iw cfg (execution_access_context context) m bz [Bits Index (b + t)])
    as [value|x| |x|x] eqn:Load; cbn [bind_execution] in Run2; try discriminate.
  destruct (bind_fresh Lg v value) as [Lv|x| |x|x] eqn:Bv; cbn [bind_execution] in Run2; try discriminate.
  injection Run2 as <- <-.
  pose proof (bind_fresh_preserves_existing _ _ _ _ Bv) as P2.
  (* W[e] := v *)
  rewrite (lookup_runtime_view_layout _ _ _ _ (P2 _ _ (P1 _ _ EW)) LW) in Run3; cbn [bind_execution] in Run3.
  destruct (lookup_binding Lv v) as [stored|x| |x|x] eqn:Lb; cbn [bind_execution] in Run3; try discriminate.
  assert (Stored : stored = value).
  { unfold lookup_binding in Lb; rewrite (bind_fresh_lookup _ _ _ _ Bv) in Lb.
    destruct value; try discriminate; injection Lb as <-; reflexivity. }
  subst stored.
  cbn [lookup_scalars] in Run3; unfold lookup_scalar in Run3; rewrite (P2 _ _ (P1 _ _ EE)) in Run3;
  cbn [bind_execution] in Run3.
  destruct (eval_runtime_memref_store iw cfg (execution_access_context context) m bW [Bits Index t] value)
    as [m'|x| |x|x] eqn:Store; cbn [bind_execution] in Run3; try discriminate.
  injection Run3 as <- <-.
  split; [reflexivity|split; [reflexivity|split]].
  { intros id bd E; exact (P2 _ _ (P1 _ _ E)). }
  split.
  - rewrite (runtime_store_then_load _ _ _ _ _ _ _ _ _ _ LW WAlloc WRead Store).
    rewrite <- (runtime_load_index_agree _ _ _ _ _ _ _ _ LZ
      (runtime_store_other_view _ _ _ _ _ _ _ _ _ _ _ LW Diff ZPresent Store)).
    exact Load.
  - split; [|split; [|split]].
    + intros other args Other Present.
      exact (runtime_store_other_view _ _ _ _ _ _ _ _ _ _ _ LW Other Present Store).
    + intros Str t' Ne; exact (unit_stride_store_other _ _ _ _ _ _ _ _ _ _ LW Str (not_eq_sym Ne) Store).
    + intros id Ne; exact (runtime_store_other _ _ _ _ _ _ _ _ _ _ LW Store Ne).
    + destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ LW Store) as [o [a [ty [bits [_ [Aa [_ [_ [_ ->]]]]]]]]].
      rewrite WAlloc in Aa; injection Aa as <-.
      eexists; split; [apply replace_allocation_same|split; [exact WRead|reflexivity]].
Qed.

Lemma store_changes_only : forall iw cfg ctx m binding view args value final other,
  runtime_view_layout binding = Some view -> other <> view_allocation view ->
  eval_runtime_memref_store iw cfg ctx m binding args value = Returned final -> final other = m other.
Proof.
  intros iw cfg ctx m binding view args value final other Layout Diff Store.
  destruct (runtime_store_effect _ _ _ _ _ _ _ _ _ Layout Store) as [o [a [ty [bits [_ [_ [_ [_ [_ ->]]]]]]]]].
  unfold replace_allocation; destruct (Nat.eqb other (view_allocation view)) eqn:E;
  [apply Nat.eqb_eq in E; contradiction|reflexivity].
Qed.

Theorem dup_triple_step : forall iw cfg context fuel1 fuel2 fuel3 run1 run2 run3 T WT base idx x t L m L1 m1 L2 m2 L3 m3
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
  existing_bindings_preserved L L3 /\
  eval_runtime_memref_load iw cfg (execution_access_context context) m3 bT [Bits Index i] =
  eval_runtime_memref_load iw cfg (execution_access_context context) m3 bW [Bits Index (i - b)] /\
  (forall other args, view_allocation other <> view_allocation vT -> view_allocation other <> view_allocation vW ->
     m (view_allocation other) <> None -> index_view_agree iw other args m m3).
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
  split; [exact Pt|split].
  - rewrite (runtime_store_then_load _ _ _ _ _ _ _ _ _ _ LW WA1 WR S2).
    rewrite <- (runtime_load_index_agree _ _ _ _ _ _ _ _ LT (runtime_store_other_view _ _ _ _ _ _ _ _ _ _ _ LW Diff T1 S2)).
    exact (runtime_store_then_load _ _ _ _ _ _ _ _ _ _ LT TA TR S1).
  - intros other args OT OW Present.
    pose proof (runtime_store_other_view _ _ _ _ _ _ _ _ _ _ args LT OT Present S1) as A1.
    assert (P1 : s1 (view_allocation other) <> None).
    { destruct A1 as [a1 [a2 [_ [E2 _]]]]; rewrite E2; discriminate. }
    exact (index_view_agree_trans _ _ _ _ _ _ A1 (runtime_store_other_view _ _ _ _ _ _ _ _ _ _ args LW OW P1 S2)).
Qed.
