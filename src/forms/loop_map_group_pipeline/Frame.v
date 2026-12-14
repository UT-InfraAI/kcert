(** * Allocation frame of kernel region runs (#1639 part B, step 3b).
    A region whose loads and stores all use views bound (in the top environment [Top]) to allocations in [S] runs
    alike from two memories that agree on the allocations of [S]; the final memories agree on [S] and keep every
    other allocation. With [S] the caller allocations, this moves a source run from the caller memory to the
    caller memory extended with the kernel's workgroup allocations (which it keeps unchanged), so the serial
    group step ([SerialGroup.serial_group]) compares memories with the same headers. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  Structured StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext AccessEvents AddressBinding MemoryEquivalence OperationalReplay.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameGroupEffect.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Events.
Import ListNotations.
Open Scope Z_scope.

Section Frame.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Variables (Top:runtime_environment) (Sa:nat -> Prop).
Hypothesis Ctx : check_execution_context iw context = Returned tt.

Definition frame_views (body:structured_region) : Prop :=
  (forall v, In v (gp_load_views body) ->
     exists b d, Top v = Some b /\ runtime_view_layout b = Some d /\ Sa (view_allocation d)) /\
  (forall v, In v (gp_store_views body) ->
     exists b d, Top v = Some b /\ runtime_view_layout b = Some d /\ Sa (view_allocation d)).

Definition frame_agree (m n:byte_memory) := forall id, Sa id -> allocation_agree m n id.
Definition frame_effect (m m' n n':byte_memory) :=
  frame_agree m' n' /\ forall id, ~ Sa id -> m' id = m id /\ n' id = n id.

Lemma frame_effect_refl : forall m n, frame_agree m n -> frame_effect m m n n.
Proof. intros m n A; split; [exact A|intros; split; reflexivity]. Qed.
Lemma frame_effect_trans : forall m m1 m' n n1 n',
  frame_effect m m1 n n1 -> frame_effect m1 m' n1 n' -> frame_effect m m' n n'.
Proof.
  intros m m1 m' n n1 n' [_ O1] [A2 O2]; split; [exact A2|].
  intros id NS; destruct (O1 id NS) as [E1 F1]; destruct (O2 id NS) as [E2 F2]; split; congruence.
Qed.

Lemma frame_views_split : forall instruction following,
  frame_views (RegionDo instruction following) ->
  frame_views (RegionDo instruction (RegionEnd YieldExit [])) /\ frame_views following.
Proof.
  intros instruction following [L S]; cbn [gp_load_views gp_store_views] in L, S.
  split; split; intros v I; cbn [gp_load_views gp_store_views] in I; rewrite ?app_nil_r in I;
    first [apply L; apply in_or_app; now auto | apply S; apply in_or_app; now auto].
Qed.
Lemma frame_views_if : forall c r t yes no,
  frame_views (RegionDo (IfInstruction c r t yes no) (RegionEnd YieldExit [])) -> frame_views yes /\ frame_views no.
Proof.
  intros c r t yes no [L S]; cbn [gp_load_views gp_store_views] in L, S; rewrite app_nil_r in L, S.
  split; split; intros v I; first [apply L; apply in_or_app; now auto | apply S; apply in_or_app; now auto].
Qed.
Lemma frame_views_for : forall lo hi st i args init res types body,
  frame_views (RegionDo (ForInstruction lo hi st i args init res types body) (RegionEnd YieldExit [])) -> frame_views body.
Proof.
  intros lo hi st i args init res types body [L S]; cbn [gp_load_views gp_store_views] in L, S; rewrite app_nil_r in L, S.
  split; intros v I; first [apply L; exact I | apply S; exact I].
Qed.

Lemma frame_agree_after : forall m m' n n', frame_effect m m' n n' -> frame_agree m' n'.
Proof. intros m m' n n' [A _]; exact A. Qed.

Definition region_frame_ok (run1 run2:region_runner) : Prop :=
  forall expected types body env m n values m',
    frame_views body -> existing_bindings_preserved Top env -> frame_agree m n ->
    run1 expected types body env m = Returned (values, m') ->
    exists n', run2 expected types body env n = Returned (values, n') /\ frame_effect m m' n n'.

Lemma loop_frame : forall run1 run2, region_frame_ok run1 run2 ->
  forall env induction arguments types body, frame_views body -> existing_bindings_preserved Top env ->
  forall fuel iv upper step values m n out m',
    frame_agree m n ->
    run_runtime_for fuel iw types (fun iv carried mem =>
      bind_execution (bind_runtime_values env (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: carried))
        (fun local => run1 YieldExit types body local mem)) iv upper step values m = Returned (out, m') ->
    exists n', run_runtime_for fuel iw types (fun iv carried mem =>
      bind_execution (bind_runtime_values env (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: carried))
        (fun local => run2 YieldExit types body local mem)) iv upper step values n = Returned (out, n') /\
      frame_effect m m' n n'.
Proof.
  intros run1 run2 Hrun env induction arguments types body Views P.
  induction fuel as [|fuel IH]; intros iv upper step values m n out m' A R.
  - cbn [run_runtime_for run_typed_for] in R |- *. destruct (iv <? upper); [discriminate|].
    injection R as <- <-; exists n; split; [reflexivity|apply frame_effect_refl; exact A].
  - cbn [run_runtime_for run_typed_for] in R |- *. destruct (iv <? upper); [|injection R as <- <-; exists n;
      split; [reflexivity|apply frame_effect_refl; exact A]].
    destruct (signed_index_rangeb iw (iv + step)); [|discriminate].
    destruct (bind_runtime_values env (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: values))
      as [local|r| |r|r] eqn:Eb; cbn [bind_execution] in R |- *; try discriminate.
    destruct (run1 YieldExit types body local m) as [[ys mid]|r| |r|r] eqn:Er; cbn [bind_execution] in R; try discriminate.
    assert (Pl : existing_bindings_preserved Top local)
      by (intros id b B; exact (InlineRegion.bind_values_preserves _ _ _ _ Eb _ _ (P _ _ B))).
    destruct (Hrun _ _ _ _ _ _ _ _ Views Pl A Er) as [nmid [Er2 E1]].
    rewrite Er2; unfold check_typed_region_result in R |- *; cbn [bind_execution] in R |- *.
    destruct (runtime_arguments_check iw types ys); cbn [bind_execution] in R |- *; [|discriminate].
    destruct (IH (iv + step) upper step ys mid nmid out m' (proj1 E1) R) as [n' [R2 E2]].
    exists n'; split; [exact R2|exact (frame_effect_trans _ _ _ _ _ _ E1 E2)].
Qed.

Lemma instruction_frame : forall run1 run2, region_frame_ok run1 run2 ->
  forall fuel instruction env m n local m',
    frame_views (RegionDo instruction (RegionEnd YieldExit [])) -> existing_bindings_preserved Top env -> frame_agree m n ->
    eval_instruction_in_context iw cfg context fuel run1 instruction env m = Returned (local, m') ->
    exists n', eval_instruction_in_context iw cfg context fuel run2 instruction env n = Returned (local, n') /\
      frame_effect m m' n n'.
Proof.
  intros run1 run2 Hrun fuel instruction env m n local m' Views P A E.
  destruct (memoryfree_instruction instruction) eqn:Free.
  { destruct (memoryfree_instruction_transport _ _ _ _ _ _ _ _ n _ _ Free E) as [-> E2].
    exists n; split; [|apply frame_effect_refl; exact A].
    unfold eval_instruction_in_context in E2 |- *.
    destruct instruction; cbn in Free; try discriminate; exact E2. }
  destruct Views as [LVs SVs].
  destruct instruction as [|res v idx|v x idx| | | | | |condition results branch_types yes no|
      lower upper step induction arguments initial results carried_types body| |]; cbn in Free; try discriminate.
  - cbn [gp_load_views app] in LVs; destruct (LVs v (or_introl eq_refl)) as [b [dv [T [Lb Rv]]]].
    unfold eval_instruction_in_context in E |- *; rewrite Ctx in E |- *; cbn [bind_execution] in E |- *.
    destruct (lookup_runtime_view env v) as [d|r| |r|r] eqn:Ed; cbn [bind_execution] in E |- *; try discriminate.
    pose proof (bound_view Top _ _ _ _ _ P T Lb Ed) as ->.
    destruct (lookup_scalars env idx) as [args|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    rewrite <- (runtime_load_agree _ _ _ m n b dv args Lb (A _ Rv)).
    destruct (eval_runtime_memref_load _ _ _ m b args) as [val|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env res val); cbn [bind_execution] in E |- *; try discriminate.
    injection E as <- <-; exists n; split; [reflexivity|apply frame_effect_refl; exact A].
  - cbn [gp_store_views app] in SVs; destruct (SVs v (or_introl eq_refl)) as [b [dv [T [Lb Wv]]]].
    unfold eval_instruction_in_context in E |- *; rewrite Ctx in E |- *; cbn [bind_execution] in E |- *.
    destruct (lookup_runtime_view env v) as [d|r| |r|r] eqn:Ed; cbn [bind_execution] in E |- *; try discriminate.
    pose proof (bound_view Top _ _ _ _ _ P T Lb Ed) as ->.
    destruct (lookup_binding env x) as [val|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalars env idx) as [args|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_runtime_memref_store _ _ _ m b args val) as [m1|r| |r|r] eqn:S1; cbn [bind_execution] in E; try discriminate.
    injection E as <- <-.
    destruct (runtime_store_agree _ _ _ m n b dv args val m1 Lb (A _ Wv) S1) as [n1 [S2 Ag]].
    rewrite S2; cbn [bind_execution]; exists n1; split; [reflexivity|].
    split.
    + intros id Sid; destruct (Nat.eq_dec id (view_allocation dv)) as [->|Ne]; [exact Ag|].
      unfold allocation_agree; rewrite (runtime_store_other _ _ _ _ _ _ _ _ _ _ Lb S1 Ne),
        (runtime_store_other _ _ _ _ _ _ _ _ _ _ Lb S2 Ne); exact (A id Sid).
    + intros id NS; assert (Ne : id <> view_allocation dv) by (intro Eq; subst id; contradiction).
      split; [exact (runtime_store_other _ _ _ _ _ _ _ _ _ _ Lb S1 Ne)|exact (runtime_store_other _ _ _ _ _ _ _ _ _ _ Lb S2 Ne)].
  - destruct (frame_views_if _ _ _ _ _ (conj LVs SVs)) as [Vy Vn].
    unfold eval_instruction_in_context in E |- *; rewrite Ctx in E |- *; cbn [bind_execution] in E |- *.
    destruct (lookup_scalar env condition) as [value|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    unfold bind_instruction_results, eval_runtime_if, eval_typed_if in E |- *.
    destruct (scalar_arguments_check iw [Integer W1] [value]); [|discriminate].
    destruct value as [ty z|ty]; [|discriminate].
    unfold check_typed_region_result in E |- *.
    destruct (z =? 0); cbn beta in E |- *;
    [pose proof Vn as Vs | pose proof Vy as Vs];
    (match type of E with context [run1 YieldExit branch_types ?R env m] =>
       destruct (run1 YieldExit branch_types R env m) as [[vs mb]|r| |r|r] eqn:Eb end;
     cbn [bind_execution] in E; try discriminate;
     destruct (Hrun _ _ _ _ _ _ _ _ Vs P A Eb) as [nb [Eb2 Ef]];
     rewrite Eb2; cbn [bind_execution];
     destruct (runtime_arguments_check iw branch_types vs); cbn [bind_execution] in E |- *; [|discriminate];
     destruct (bind_runtime_values env results vs); cbn [bind_execution] in E |- *; try discriminate;
     injection E as <- <-; exists nb; split; [reflexivity|exact Ef]).
  - pose proof (frame_views_for _ _ _ _ _ _ _ _ _ (conj LVs SVs)) as Vb.
    unfold eval_instruction_in_context in E |- *; rewrite Ctx in E |- *; cbn [bind_execution] in E |- *.
    destruct (lookup_scalar env lower) as [lo|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalar env upper) as [hi|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalar env step) as [delta|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_bindings env initial) as [values|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (Nat.eqb (length arguments) (length carried_types) && Nat.eqb (length results) (length carried_types));
      [|discriminate].
    unfold bind_instruction_results, eval_runtime_for, eval_typed_for in E |- *.
    destruct (scalar_arguments_check iw [Index; Index; Index] [lo; hi; delta] && runtime_arguments_check iw carried_types values);
      [|discriminate].
    destruct lo as [lot lob|lot]; destruct hi as [hit hib|hit]; destruct delta as [st sb|st]; try discriminate.
    destruct (0 <? signed_bits iw Index sb); [|discriminate].
    match type of E with bind_execution (run_typed_for ?f ?i ?c ?B ?a ?b ?s ?v m) _ = _ =>
      destruct (run_typed_for f i c B a b s v m) as [[out mo]|r| |r|r] eqn:Er; cbn [bind_execution] in E; try discriminate end.
    destruct (loop_frame run1 run2 Hrun env induction arguments carried_types body Vb P fuel _ _ _ values m n out mo A Er)
      as [no [Er2 Ef]].
    change (run_runtime_for fuel iw carried_types) with (run_typed_for fuel iw (runtime_arguments_check iw carried_types)) in Er2.
    rewrite Er2; cbn [bind_execution].
    destruct (bind_runtime_values env results out); cbn [bind_execution] in E |- *; try discriminate.
    injection E as <- <-; exists no; split; [reflexivity|exact Ef].
Qed.

Theorem region_frame : forall fuel,
  region_frame_ok (eval_region_in_context fuel iw cfg context) (eval_region_in_context fuel iw cfg context).
Proof.
  induction fuel as [|fuel IH]; intros expected types body env m n values m' Views P A E;
    cbn [eval_region_in_context] in E |- *; rewrite Ctx in E |- *; cbn [bind_execution] in E |- *; [discriminate|].
  destruct body as [kind ids|instruction following].
  - destruct (exit_eqb kind expected); [|discriminate].
    unfold check_runtime_region_result, check_typed_region_result in E |- *.
    destruct (lookup_bindings env ids); cbn [bind_execution] in E |- *; try discriminate.
    destruct (runtime_arguments_check iw types value); [|discriminate].
    injection E as <- <-; exists n; split; [reflexivity|apply frame_effect_refl; exact A].
  - destruct (frame_views_split _ _ Views) as [Vi Vf].
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env m)
      as [[local mid]|r| |r|r] eqn:Ei; cbn [bind_execution] in E; try discriminate.
    destruct (instruction_frame _ _ IH fuel instruction env m n local mid Vi P A Ei) as [nmid [Ei2 E1]].
    rewrite Ei2; cbn [bind_execution].
    assert (Pl : existing_bindings_preserved Top local)
      by (intros id b B; exact (structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Ei _ _ (P _ _ B))).
    destruct (IH _ _ _ _ _ _ _ _ Vf Pl (proj1 E1) E) as [n' [E2 Ef]].
    exists n'; split; [exact E2|exact (frame_effect_trans _ _ _ _ _ _ E1 Ef)].
Qed.
End Frame.
