(** * Creation of the phase-A pairs of [loop.map_group_pipeline] (#1639, SK kernel).
    [GroupRedirect.dup_pairs] says each pair is created or left unchanged by a kernel run; it does not say that
    column [k] creates the pair at offset [k - KA*d]. This file proves that from the kernel body itself:
    - [affine_any_facts_sound]: affine index facts over ANY instruction prefix (loops and branches only extend the
      environment), so the exact index fact the checker computes over the kernel prefix holds at the split point;
    - [region_store_frame]: a kernel run whose stored views are all bound (at the top) to allocations other than [a]
      leaves allocation [a] unchanged. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeStructured
  StructuredIR RuntimeMemory Structured.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence LaunchContext.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame StructuredBodyCorrespondence RegionComparison.
From Kcert.Analyses.samefusion Require Import InlineRegion.
From Kcert.Analyses.samefusion Require Import SameIndexMemory.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect GroupCopy.
From Kcert.Forms.loop_map_group_pipeline Require Import Form.
Import ListNotations.
Open Scope Z_scope.

Theorem affine_any_instruction_sound : forall instruction iw cfg context fuel run row column facts env memory local final,
  affine_environment_models iw row column facts env ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory = Returned (local, final) ->
  affine_environment_models iw row column (affine_instruction_facts facts instruction) local.
Proof.
  intros instruction iw cfg context fuel run row column facts env memory local final Henv E.
  pose proof (structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ E) as Hpreserve.
  destruct instruction; cbn [affine_instruction_facts]; try (eapply affine_environment_preserved; eassumption).
  destruct (derive_affine_scalar facts operation operands) as [expression|] eqn:Hderive;
    [|eapply affine_environment_preserved; eassumption].
  assert (Hresult : local result = Some (ScalarBinding (make_bits iw Index (affine_value expression row column)))).
  { unfold eval_instruction_in_context in E.
    destruct (check_execution_context _ _) as [[]|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalars env operands) as [values|r| |r|r] eqn:Elookup; cbn [bind_execution] in E; try discriminate.
    destruct (eval_scalar iw operation values) as [value|r| |r|r] eqn:Evalue; cbn [bind_execution] in E; try discriminate.
    pose proof (derive_affine_scalar_value _ _ _ _ _ _ _ _ _ _ Henv Hderive Elookup Evalue) as Hvalue; subst value.
    destruct (bind_fresh _ _ _) as [next|r| |r|r] eqn:Ebind; cbn [bind_execution] in E; try discriminate.
    inversion E; subst; eapply bind_fresh_lookup; exact Ebind. }
  intros id held Hin; destruct Hin as [Epair|Hin].
  - inversion Epair; subst; exact Hresult.
  - eapply Hpreserve; eapply Henv; exact Hin.
Qed.

Theorem affine_any_facts_sound : forall prefix fuel iw cfg context row column facts env memory remaining local final,
  affine_environment_models iw row column facts env ->
  eval_instruction_prefix fuel iw cfg context prefix env memory = Returned (remaining, (local, final)) ->
  affine_environment_models iw row column (affine_prefix_facts facts prefix) local /\ existing_bindings_preserved env local.
Proof.
  induction prefix as [|instruction prefix IH]; intros fuel iw cfg context row column facts env memory remaining local final
    Henv E; cbn [eval_instruction_prefix affine_prefix_facts] in E |- *.
  - injection E as _ <- _; split; [exact Henv|intros id b B; exact B].
  - destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct fuel as [|f]; [discriminate|].
    destruct (eval_instruction_in_context iw cfg context f _ instruction env memory) as [[mid state]|r| |r|r] eqn:Ei;
      cbn [bind_execution] in E; try discriminate.
    destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ (affine_any_instruction_sound _ _ _ _ _ _ _ _ _ _ _ _ _ Henv Ei) E) as [M P].
    split; [exact M|].
    pose proof (structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Ei) as P0.
    intros id b B; exact (P _ _ (P0 _ _ B)).
Qed.

(** ** Unary store frame of a kernel run. *)
Definition store_frame_views (Top:runtime_environment) (a:nat) (views:list nat) :=
  forall v, In v views -> exists b dv, Top v = Some b /\ runtime_view_layout b = Some dv /\ view_allocation dv <> a.

Definition frame_runner (Top:runtime_environment) (a:nat) (run:region_runner) :=
  forall expected types body env memory values final,
    store_frame_views Top a (gp_store_views body) -> existing_bindings_preserved Top env ->
    run expected types body env memory = Returned (values, final) -> final a = memory a.

Lemma store_views_head : forall instruction following,
  gp_store_views (RegionDo instruction following) =
  gp_store_views (RegionDo instruction (RegionEnd YieldExit [])) ++ gp_store_views following.
Proof. intros; cbn [gp_store_views]; rewrite app_nil_r; reflexivity. Qed.

Lemma frame_lookup_view : forall (Top env:runtime_environment) v b dv,
  existing_bindings_preserved Top env -> Top v = Some b -> runtime_view_layout b = Some dv ->
  lookup_runtime_view env v = Returned b.
Proof.
  intros Top env v b dv P T L; unfold lookup_runtime_view; rewrite (P _ _ T).
  destruct b; cbn in L; try discriminate; reflexivity.
Qed.

Theorem instruction_store_frame : forall iw cfg context fuel run Top a instruction env memory local final,
  check_execution_context iw context = Returned tt ->
  store_frame_views Top a (gp_store_views (RegionDo instruction (RegionEnd YieldExit []))) ->
  existing_bindings_preserved Top env -> frame_runner Top a run ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory = Returned (local, final) ->
  final a = memory a.
Proof.
  intros iw cfg context fuel run Top a instruction env memory local final C Views Ext Runner E.
  unfold eval_instruction_in_context in E; rewrite C in E; cbn [bind_execution] in E.
  destruct instruction as [result operation operands|result view indices|view value indices|
      result view dimension|result source ty|result source offsets sizes steps ty|
      result operation operands|operation operands|condition results types yes no|
      lower upper step induction arguments initial results types body|result operation operands|name];
    cbn [gp_store_views app] in Views.
  - destruct (lookup_scalars env operands); cbn [bind_execution] in E; try discriminate.
    destruct (eval_scalar iw operation _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh env result _); cbn [bind_execution] in E; try discriminate.
    injection E as _ <-; reflexivity.
  - destruct (lookup_runtime_view env view); cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalars env indices); cbn [bind_execution] in E; try discriminate.
    destruct (eval_runtime_memref_load _ _ _ _ _ _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh env result _); cbn [bind_execution] in E; try discriminate.
    injection E as _ <-; reflexivity.
  - destruct (Views view (or_introl eq_refl)) as [b [dv [T [L Ne]]]].
    rewrite (frame_lookup_view _ _ _ _ _ Ext T L) in E; cbn [bind_execution] in E.
    destruct (lookup_binding env value); cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalars env indices); cbn [bind_execution] in E; try discriminate.
    destruct (eval_runtime_memref_store _ _ _ _ _ _ _) as [next|r| |r|r] eqn:S; cbn [bind_execution] in E; try discriminate.
    injection E as _ <-; exact (runtime_store_other _ _ _ _ _ _ _ _ _ _ L S (not_eq_sym Ne)).
  - destruct (lookup_runtime_view env view); cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalar env dimension); cbn [bind_execution] in E; try discriminate.
    destruct (eval_runtime_memref_dim _ _ _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh env result _); cbn [bind_execution] in E; try discriminate.
    injection E as _ <-; reflexivity.
  - unfold bind_binding_result in E.
    destruct (eval_runtime_view_cast _ _ _ _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh env result _); cbn [bind_execution] in E; try discriminate.
    injection E as _ <-; reflexivity.
  - unfold bind_binding_result in E.
    destruct (eval_runtime_view_subview _ _ _ _ _ _ _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh env result _); cbn [bind_execution] in E; try discriminate.
    injection E as _ <-; reflexivity.
  - destruct context as [owner|l c]; [discriminate|].
    destruct (lookup_scalars env operands); cbn [bind_execution] in E; try discriminate.
    destruct (eval_gpu_identity _ _ _ _ _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh env result _); cbn [bind_execution] in E; try discriminate.
    injection E as _ <-; reflexivity.
  - discriminate.
  - rewrite app_nil_r in Views.
    destruct (lookup_scalar env condition) as [v|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    unfold bind_instruction_results, eval_runtime_if, eval_typed_if in E.
    destruct (scalar_arguments_check iw [Integer W1] [v]); [|discriminate].
    destruct v as [ty bits|ty]; [|discriminate].
    destruct (Z.eqb bits 0); unfold check_typed_region_result in E.
    + destruct (run YieldExit types no env memory) as [[values state]|r| |r|r] eqn:Eb; cbn [bind_execution] in E;
        try discriminate.
      rewrite <- (Runner _ _ _ _ _ _ _ (fun v I => Views v (in_or_app _ _ _ (or_intror I))) Ext Eb).
      destruct (runtime_arguments_check iw types values); cbn [bind_execution] in E; [|discriminate].
      destruct (bind_runtime_values env results values); cbn [bind_execution] in E; try discriminate.
      injection E as _ <-; reflexivity.
    + destruct (run YieldExit types yes env memory) as [[values state]|r| |r|r] eqn:Eb; cbn [bind_execution] in E;
        try discriminate.
      rewrite <- (Runner _ _ _ _ _ _ _ (fun v I => Views v (in_or_app _ _ _ (or_introl I))) Ext Eb).
      destruct (runtime_arguments_check iw types values); cbn [bind_execution] in E; [|discriminate].
      destruct (bind_runtime_values env results values); cbn [bind_execution] in E; try discriminate.
      injection E as _ <-; reflexivity.
  - rewrite app_nil_r in Views.
    destruct (lookup_scalar env lower) as [lo|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalar env upper) as [hi|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalar env step) as [delta|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (lookup_bindings env initial) as [values|r| |r|r]; cbn [bind_execution] in E; try discriminate.
    destruct (Nat.eqb (length arguments) (length types) && Nat.eqb (length results) (length types)); [|discriminate].
    unfold bind_instruction_results in E.
    match type of E with context [eval_runtime_for fuel iw types ?B lo hi delta values memory] => set (BODY := B) in E end.
    destruct (eval_runtime_for fuel iw types BODY lo hi delta values memory) as [[out state]|r| |r|r] eqn:Ef;
      cbn [bind_execution] in E; try discriminate.
    destruct (eval_runtime_for_transport fuel iw types BODY BODY (fun c => c a = memory a) lo hi delta values memory out state)
      as [_ Fin]; [|reflexivity|exact Ef|].
    { intros index carried current next fin Pc Eb; split; [exact Eb|].
      unfold BODY in Eb; cbn beta in Eb.
      destruct (bind_runtime_values env (induction :: arguments) _) as [bodyenv|r| |r|r] eqn:Bv;
        cbn [bind_execution] in Eb; try discriminate.
      rewrite <- Pc; refine (Runner _ _ _ _ _ _ _ Views _ Eb).
      intros id b B; exact (bind_values_preserves _ _ _ _ Bv _ _ (Ext _ _ B)). }
    destruct (bind_runtime_values env results out); cbn [bind_execution] in E; try discriminate.
    injection E as _ <-; exact Fin.
  - destruct (lookup_bindings env operands); cbn [bind_execution] in E; try discriminate.
    destruct (eval_floating_in _ iw operation _); cbn [bind_execution] in E; try discriminate.
    destruct (bind_fresh env result _); cbn [bind_execution] in E; try discriminate.
    injection E as _ <-; reflexivity.
  - discriminate.
Qed.

Theorem region_store_frame : forall fuel iw cfg context Top a expected types body env memory values final,
  check_execution_context iw context = Returned tt ->
  store_frame_views Top a (gp_store_views body) -> existing_bindings_preserved Top env ->
  eval_region_in_context fuel iw cfg context expected types body env memory = Returned (values, final) ->
  final a = memory a.
Proof.
  induction fuel as [|fuel IH]; intros iw cfg context Top a expected types body env memory values final C Views Ext E;
    cbn [eval_region_in_context] in E; rewrite C in E; cbn [bind_execution] in E; [discriminate|].
  destruct body as [kind ids|instruction following].
  - destruct (exit_eqb kind expected); [|discriminate].
    unfold check_runtime_region_result, check_typed_region_result in E.
    destruct (lookup_bindings env ids); cbn [bind_execution] in E; try discriminate.
    destruct (runtime_arguments_check iw types _); [|discriminate].
    injection E as _ <-; reflexivity.
  - rewrite store_views_head in Views.
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env memory)
      as [[local mid]|r| |r|r] eqn:Ei; cbn [bind_execution] in E; try discriminate.
    rewrite (IH iw cfg context Top a expected types following local mid values final C
      (fun v I => Views v (in_or_app _ _ _ (or_intror I)))
      (fun id b B => structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Ei _ _ (Ext _ _ B)) E).
    exact (instruction_store_frame iw cfg context fuel _ Top a instruction env memory local mid C
      (fun v I => Views v (in_or_app _ _ _ (or_introl I)))
      Ext (fun e t b en m v f Vb Xb Rb => IH iw cfg context Top a e t b en m v f C Vb Xb Rb) Ei).
Qed.

(** A prefix run whose stored views are bound to allocations other than [a] keeps [a]. *)
Theorem prefix_store_frame : forall prefix fuel iw cfg context Top a env memory remaining local final,
  check_execution_context iw context = Returned tt ->
  store_frame_views Top a (gp_store_views (gp_prepend prefix (RegionEnd YieldExit []))) ->
  existing_bindings_preserved Top env ->
  eval_instruction_prefix fuel iw cfg context prefix env memory = Returned (remaining, (local, final)) ->
  final a = memory a.
Proof.
  induction prefix as [|instruction prefix IH]; intros fuel iw cfg context Top a env memory remaining local final C Views Ext E;
    cbn [eval_instruction_prefix] in E.
  - injection E as _ _ <-; reflexivity.
  - rewrite C in E; cbn [bind_execution] in E; destruct fuel as [|f]; [discriminate|].
    cbn [gp_prepend fold_right] in Views; fold (gp_prepend prefix (RegionEnd YieldExit [])) in Views.
    rewrite store_views_head in Views.
    destruct (eval_instruction_in_context iw cfg context f _ instruction env memory) as [[mid state]|r| |r|r] eqn:Ei;
      cbn [bind_execution] in E; try discriminate.
    rewrite (IH _ _ _ _ Top a mid state _ _ _ C (fun v I => Views v (in_or_app _ _ _ (or_intror I)))
      (fun id b B => structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Ei _ _ (Ext _ _ B)) E).
    exact (instruction_store_frame iw cfg context f _ Top a instruction env memory mid state C
      (fun v I => Views v (in_or_app _ _ _ (or_introl I))) Ext
      (fun e t b en m v fin Vb Xb Rb => region_store_frame _ iw cfg context Top a e t b en m v fin C Vb Xb Rb) Ei).
Qed.

(** ** The creation check on the kernel's phase A body: the first store of the kept intermediate is followed by
    the offset subtraction and the workgroup store, the two copies are stored nowhere else, and the index has the
    exact affine fact [CR*row + column] over the kernel prefix. *)
Definition gp_createb (plan:group_pipeline_plan) (e:gr_entry) : bool :=
  match gp_split_store (ge_view e) (gpp_bodyA plan) with
  | Some (pre, (x, idx, RegionDo (ScalarInstruction t op [a; b]) (RegionDo (StoreInstruction w x' [t']) rest))) =>
      scalar_operation_eqb op gr_sub_op && Nat.eqb a idx && Nat.eqb b (ge_base e) && Nat.eqb w (ge_wview e) &&
      Nat.eqb x' x && Nat.eqb t' t &&
      negb (memb (ge_view e) (gp_store_views rest)) && negb (memb (ge_wview e) (gp_store_views rest)) &&
      negb (memb (ge_view e) (gp_store_views (gp_prepend pre (RegionEnd YieldExit [])))) &&
      negb (memb (ge_wview e) (gp_store_views (gp_prepend pre (RegionEnd YieldExit [])))) &&
      match affine_lookup (affine_prefix_facts (gp_col_facts (gpp_F plan)) pre) idx with
      | Some f => (affine_row f =? ge_cr e) && (affine_column f =? 1) && (affine_constant f =? 0)
      | None => false end
  | _ => false end.

Lemma gp_createb_sound : forall plan e, gp_createb plan e = true ->
  exists pre x idx t rest,
    gpp_bodyA plan = gp_prepend pre (RegionDo (StoreInstruction (ge_view e) x [idx])
      (RegionDo (ScalarInstruction t gr_sub_op [idx; ge_base e]) (RegionDo (StoreInstruction (ge_wview e) x [t]) rest))) /\
    ~ In (ge_view e) (gp_store_views (gp_prepend pre (RegionEnd YieldExit []))) /\
    ~ In (ge_wview e) (gp_store_views (gp_prepend pre (RegionEnd YieldExit []))) /\
    ~ In (ge_view e) (gp_store_views rest) /\ ~ In (ge_wview e) (gp_store_views rest) /\
    affine_lookup (affine_prefix_facts (gp_col_facts (gpp_F plan)) pre) idx =
      Some {| affine_row := ge_cr e; affine_column := 1; affine_constant := 0 |}.
Proof.
  intros plan e C; unfold gp_createb in C.
  destruct (gp_split_store (ge_view e) (gpp_bodyA plan)) as [[pre [[x idx] rest0]]|] eqn:Sp; [|discriminate].
  destruct rest0 as [|[t op [|a [|b [|? ?]]]| | | | | | | | | | |] [|[|? ? ?|w x' [|t' [|? ?]]| | | | | | | | |] rest]];
    try discriminate.
  repeat rewrite andb_true_iff in C.
  destruct C as [[[[[[[[[[Eop Ea] Eb] Ew] Ex] Et] NT] NW] NTp] NWp] Aff].
  apply scalar_operation_eqb_spec in Eop; apply Nat.eqb_eq in Ea, Eb, Ew, Ex, Et; subst op a b w x' t'.
  apply negb_true_iff in NT, NW, NTp, NWp.
  pose proof (gp_split_store_sound _ _ _ _ _ _ Sp) as Body.
  exists pre, x, idx, t, rest; split; [exact Body|].
  split; [intro I; apply memb_complete in I; congruence|].
  split; [intro I; apply memb_complete in I; congruence|].
  split; [intro I; apply memb_complete in I; congruence|].
  split; [intro I; apply memb_complete in I; congruence|].
  destruct (affine_lookup _ idx) as [[ar ac ak]|]; [|discriminate].
  cbn in Aff; repeat rewrite andb_true_iff in Aff; destruct Aff as [[Er Ec] Ek].
  apply Z.eqb_eq in Er, Ec, Ek; subst; reflexivity.
Qed.

Lemma prefix3_runs : forall fuel iw cfg context i1 i2 i3 env memory remaining local final,
  eval_instruction_prefix fuel iw cfg context [i1; i2; i3] env memory = Returned (remaining, (local, final)) ->
  exists f1 f2 f3 L1 m1 L2 m2,
    eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context) i1 env memory = Returned (L1, m1) /\
    eval_instruction_in_context iw cfg context f2 (eval_region_in_context f2 iw cfg context) i2 L1 m1 = Returned (L2, m2) /\
    eval_instruction_in_context iw cfg context f3 (eval_region_in_context f3 iw cfg context) i3 L2 m2 = Returned (local, final).
Proof.
  intros fuel iw cfg context i1 i2 i3 env memory remaining local final E; cbn [eval_instruction_prefix] in E.
  destruct (check_execution_context iw context) as [[]|r| |r|r]; cbn [bind_execution] in E; try discriminate.
  destruct fuel as [|f1]; [discriminate|].
  destruct (eval_instruction_in_context iw cfg context f1 _ i1 env memory) as [[L1 m1]|r| |r|r] eqn:E1;
    cbn [bind_execution] in E; try discriminate.
  destruct f1 as [|f2]; [discriminate|].
  destruct (eval_instruction_in_context iw cfg context f2 _ i2 L1 m1) as [[L2 m2]|r| |r|r] eqn:E2;
    cbn [bind_execution] in E; try discriminate.
  destruct f2 as [|f3]; [discriminate|].
  destruct (eval_instruction_in_context iw cfg context f3 _ i3 L2 m2) as [[L3 m3]|r| |r|r] eqn:E3;
    cbn [bind_execution] in E; try discriminate.
  injection E as _ <- <-.
  exists (S (S f3)), (S f3), f3, L1, m1, L2, m2; auto.
Qed.

(** ** Creation: a kernel run of the phase A body with column [k] pairs [T[CR*r + k]] with [WT[CR*r + k - b]]
    ([b] the group base), in the memory at the end of the run. *)
Theorem phaseA_creates_pair : forall plan e fuel iw cfg context Top L m values m' r k b bT dT bW dW aT aW,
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
  eval_runtime_memref_load iw cfg (execution_access_context context) m' bT [Bits Index (ge_cr e * r + k)] =
  eval_runtime_memref_load iw cfg (execution_access_context context) m' bW [Bits Index (ge_cr e * r + k - b)].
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
  destruct (dup_triple_step iw cfg context f1 f2 f3 _ _ _ (ge_view e) (ge_wview e) (ge_base e) idx x t L1 m1 La ma Lb mb L3 m3
    (ge_cr e * r + k) b bT dT aT bW dW aW C Ei (PL1 _ _ EB) Hb Hm (PL1 _ _ ET) LT (PL1 _ _ EW) LW Diff AT RT AW RW R1 R2 R3)
    as [P3 [Pair _]].
  assert (RestSub : forall v, In v (gp_store_views rest) ->
    In v (gp_store_views (gpp_bodyA plan)) /\ v <> ge_view e /\ v <> ge_wview e).
  { intros v I; split; [apply Views; right; exact I|split; intro E; subst v; contradiction]. }
  assert (PL3 : existing_bindings_preserved Top L3) by (intros id bb B; exact (P3 _ _ (PL1 _ _ B))).
  pose proof (region_store_frame _ _ _ _ Top _ _ _ _ _ _ _ _ C (FrameOf _ (or_introl eq_refl) _ RestSub) PL3 Rest) as FT3.
  pose proof (region_store_frame _ _ _ _ Top _ _ _ _ _ _ _ _ C (FrameOf _ (or_intror eq_refl) _ RestSub) PL3 Rest) as FW3.
  rewrite (runtime_load_agree _ _ _ m' m3 _ _ _ LT (allocation_agree_eq _ _ _ FT3)).
  rewrite (runtime_load_agree _ _ _ m' m3 _ _ _ LW (allocation_agree_eq _ _ _ FW3)).
  exact Pair.
Qed.
