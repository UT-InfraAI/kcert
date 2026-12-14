(** * Read locality of kernel region runs (#1639 part B, step 3b).
    A region whose loads read allocations in [Rd] and whose stores write allocations in [Wr] (disjoint from [Rd])
    runs alike from any two memories with the same headers that agree on the cells of [Rd]: the same results, and
    the same effect ([SameGroupEffect.group_effect] with nothing dropped): every cell either keeps its value in
    both runs or ends equal, and cells outside [Wr] keep their values. This relates one iteration run by its
    owner thread (from the block's frozen memory plus the thread's own earlier writes) to the same iteration in
    the canonical serial schedule (from the memory after every earlier iteration): within a phase, no iteration
    writes a cell another iteration of the phase reads. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  Structured StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext AccessEvents AddressBinding MemoryEquivalence OperationalReplay.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameGroupEffect.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Events.
Import ListNotations.
Open Scope Z_scope.

Section Local.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Variables (Top:runtime_environment) (Rd Wr:nat -> Prop).
Hypothesis Ctx : check_execution_context iw context = Returned tt.
Hypothesis Disjoint : forall a, Wr a -> ~ Rd a.

Definition local_views (body:structured_region) : Prop :=
  (forall v, In v (gp_load_views body) ->
     exists b d, Top v = Some b /\ runtime_view_layout b = Some d /\ Rd (view_allocation d)) /\
  (forall v, In v (gp_store_views body) ->
     exists b d, Top v = Some b /\ runtime_view_layout b = Some d /\ Wr (view_allocation d)).

Definition local_effect (m m' n n':byte_memory) := group_effect (fun _ => False) Wr m m' n n'.

Lemma local_views_split : forall instruction following,
  local_views (RegionDo instruction following) ->
  local_views (RegionDo instruction (RegionEnd YieldExit [])) /\ local_views following.
Proof.
  intros instruction following [L S]; cbn [gp_load_views gp_store_views] in L, S.
  split; split; intros v I; cbn [gp_load_views gp_store_views] in I; rewrite ?app_nil_r in I;
    first [apply L | apply S]; apply in_or_app; auto.
Qed.
Lemma local_views_if : forall c r t yes no,
  local_views (RegionDo (IfInstruction c r t yes no) (RegionEnd YieldExit [])) -> local_views yes /\ local_views no.
Proof.
  intros c r t yes no [L S]; cbn [gp_load_views gp_store_views] in L, S; rewrite app_nil_r in L, S.
  split; split; intros v I; first [apply L | apply S]; apply in_or_app; auto.
Qed.
Lemma local_views_for : forall lo hi st i args init res types body,
  local_views (RegionDo (ForInstruction lo hi st i args init res types body) (RegionEnd YieldExit [])) -> local_views body.
Proof.
  intros lo hi st i args init res types body [L S]; cbn [gp_load_views gp_store_views] in L, S; rewrite app_nil_r in L, S.
  split; intros v I; first [apply L | apply S]; exact I.
Qed.

Lemma local_agree_after : forall m m' n n', mem_agree Rd m n -> local_effect m m' n n' -> mem_agree Rd m' n'.
Proof. intros m m' n n' A E; exact (mem_agree_after_effect Rd (fun _ => False) Wr m m' n n' (fun _ _ F => F) A E). Qed.

Lemma headers_of_agree : forall m n, mem_agree Rd m n -> memory_headers_equal m n.
Proof. intros m n [H _] id; exact (H id). Qed.

Definition region_local_ok (run1 run2:region_runner) : Prop :=
  forall expected types body env m n values m',
    local_views body -> existing_bindings_preserved Top env -> mem_agree Rd m n ->
    run1 expected types body env m = Returned (values, m') ->
    exists n', run2 expected types body env n = Returned (values, n') /\ local_effect m m' n n'.

Lemma loop_local : forall run1 run2, region_local_ok run1 run2 ->
  forall env induction arguments types body, local_views body -> existing_bindings_preserved Top env ->
  forall fuel iv upper step values m n out m',
    mem_agree Rd m n ->
    run_runtime_for fuel iw types (fun iv carried mem =>
      bind_execution (bind_runtime_values env (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: carried))
        (fun local => run1 YieldExit types body local mem)) iv upper step values m = Returned (out, m') ->
    exists n', run_runtime_for fuel iw types (fun iv carried mem =>
      bind_execution (bind_runtime_values env (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: carried))
        (fun local => run2 YieldExit types body local mem)) iv upper step values n = Returned (out, n') /\
      local_effect m m' n n'.
Proof.
  intros run1 run2 Hrun env induction arguments types body Views P.
  induction fuel as [|fuel IH]; intros iv upper step values m n out m' A R.
  - cbn [run_runtime_for run_typed_for] in R |- *. destruct (iv <? upper); [discriminate|].
    injection R as <- <-; exists n; split; [reflexivity|apply group_effect_refl].
  - cbn [run_runtime_for run_typed_for] in R |- *. destruct (iv <? upper); [|injection R as <- <-; exists n;
      split; [reflexivity|apply group_effect_refl]].
    destruct (signed_index_rangeb iw (iv + step)); [|discriminate].
    destruct (bind_runtime_values env (induction :: arguments) (ScalarBinding (make_bits iw Index iv) :: values))
      as [local|r| |r|r] eqn:Eb; cbn [bind_execution] in R |- *; try discriminate.
    destruct (run1 YieldExit types body local m) as [[ys mid]|r| |r|r] eqn:Er; cbn [bind_execution] in R; try discriminate.
    assert (Pl : existing_bindings_preserved Top local)
      by (intros id b B; exact (InlineRegion.bind_values_preserves _ _ _ _ Eb _ _ (P _ _ B))).
    destruct (Hrun _ _ _ _ _ _ _ _ Views Pl A Er) as [nmid [Er2 E1]].
    rewrite Er2; unfold check_typed_region_result in R |- *; cbn [bind_execution] in R |- *.
    destruct (runtime_arguments_check iw types ys); cbn [bind_execution] in R |- *; [|discriminate].
    destruct (IH (iv + step) upper step ys mid nmid out m' (local_agree_after _ _ _ _ A E1) R) as [n' [R2 E2]].
    exists n'; split; [exact R2|exact (group_effect_trans _ _ _ _ _ _ _ _ E1 E2)].
Qed.

Lemma instruction_local : forall run1 run2, region_local_ok run1 run2 ->
  forall fuel instruction env m n local m',
    local_views (RegionDo instruction (RegionEnd YieldExit [])) -> existing_bindings_preserved Top env -> mem_agree Rd m n ->
    eval_instruction_in_context iw cfg context fuel run1 instruction env m = Returned (local, m') ->
    exists n', eval_instruction_in_context iw cfg context fuel run2 instruction env n = Returned (local, n') /\
      local_effect m m' n n'.
Proof.
  intros run1 run2 Hrun fuel instruction env m n local m' Views P A E.
  destruct (memoryfree_instruction instruction) eqn:Free.
  { destruct (memoryfree_instruction_transport _ _ _ _ _ _ _ _ n _ _ Free E) as [-> E2].
    exists n; split; [|apply group_effect_refl].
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
    rewrite <- (load_mem_agree _ _ _ Rd m n b dv args Lb A Rv).
    destruct (eval_runtime_memref_load _ _ _ m b args) as [val|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (bind_fresh env res val); cbn [bind_execution] in E |- *; try discriminate.
    injection E as <- <-; exists n; split; [reflexivity|apply group_effect_refl].
  - cbn [gp_store_views app] in SVs; destruct (SVs v (or_introl eq_refl)) as [b [dv [T [Lb Wv]]]].
    unfold eval_instruction_in_context in E |- *; rewrite Ctx in E |- *; cbn [bind_execution] in E |- *.
    destruct (lookup_runtime_view env v) as [d|r| |r|r] eqn:Ed; cbn [bind_execution] in E |- *; try discriminate.
    pose proof (bound_view Top _ _ _ _ _ P T Lb Ed) as ->.
    destruct (lookup_binding env x) as [val|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (lookup_scalars env idx) as [args|r| |r|r]; cbn [bind_execution] in E |- *; try discriminate.
    destruct (eval_runtime_memref_store _ _ _ m b args val) as [m1|r| |r|r] eqn:S1; cbn [bind_execution] in E; try discriminate.
    injection E as <- <-.
    destruct (traced_runtime_store_exists _ _ _ _ _ _ _ _ S1) as [ev Et].
    pose proof (traced_runtime_memref_store_replay _ _ _ _ _ _ _ _ _ _ Et (headers_of_agree _ _ A)) as Et2.
    assert (S2 : eval_runtime_memref_store iw cfg (execution_access_context context) n b args val =
      Returned (apply_event_write n ev)) by (unfold eval_runtime_memref_store, erase_access; rewrite Et2; reflexivity).
    rewrite S2; cbn [bind_execution]; eexists; split; [reflexivity|].
    exact (store_group_effect _ _ _ _ _ _ _ _ _ _ _ (fun _ => False) Wr Lb Wv S1 S2).
  - destruct (local_views_if _ _ _ _ _ (conj LVs SVs)) as [Vy Vn].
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
  - pose proof (local_views_for _ _ _ _ _ _ _ _ _ (conj LVs SVs)) as Vb.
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
    destruct (loop_local run1 run2 Hrun env induction arguments carried_types body Vb P fuel _ _ _ values m n out mo A Er)
      as [no [Er2 Ef]].
    change (run_runtime_for fuel iw carried_types) with (run_typed_for fuel iw (runtime_arguments_check iw carried_types)) in Er2.
    rewrite Er2; cbn [bind_execution].
    destruct (bind_runtime_values env results out); cbn [bind_execution] in E |- *; try discriminate.
    injection E as <- <-; exists no; split; [reflexivity|exact Ef].
Qed.

Theorem region_local : forall fuel,
  region_local_ok (eval_region_in_context fuel iw cfg context) (eval_region_in_context fuel iw cfg context).
Proof.
  induction fuel as [|fuel IH]; intros expected types body env m n values m' Views P A E;
    cbn [eval_region_in_context] in E |- *; rewrite Ctx in E |- *; cbn [bind_execution] in E |- *; [discriminate|].
  destruct body as [kind ids|instruction following].
  - destruct (exit_eqb kind expected); [|discriminate].
    unfold check_runtime_region_result, check_typed_region_result in E |- *.
    destruct (lookup_bindings env ids); cbn [bind_execution] in E |- *; try discriminate.
    destruct (runtime_arguments_check iw types value); [|discriminate].
    injection E as <- <-; exists n; split; [reflexivity|apply group_effect_refl].
  - destruct (local_views_split _ _ Views) as [Vi Vf].
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env m)
      as [[local mid]|r| |r|r] eqn:Ei; cbn [bind_execution] in E; try discriminate.
    destruct (instruction_local _ _ IH fuel instruction env m n local mid Vi P A Ei) as [nmid [Ei2 E1]].
    rewrite Ei2; cbn [bind_execution].
    assert (Pl : existing_bindings_preserved Top local)
      by (intros id b B; exact (structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Ei _ _ (P _ _ B))).
    destruct (IH _ _ _ _ _ _ _ _ Vf Pl (local_agree_after _ _ _ _ A E1) E) as [n' [E2 Ef]].
    exists n'; split; [exact E2|exact (group_effect_trans _ _ _ _ _ _ _ _ E1 Ef)].
Qed.
End Local.
