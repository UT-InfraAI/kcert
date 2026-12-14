(** * Length of barrier-free region segments (#1639 step 3b, phases A and B).
    A successful big-step run of a region with fuel [f] is an actual barrier-free thread run to the region's
    terminator of at most [gp_seg_bound f] steps (a copy of [Events.region_segment] without the event footprints and
    with a length conjunct). With [PlanSegDet.gp_segment_det] every segment of that region to a terminator has
    that length ([gp_seg_len]); [gp_seg_len_hyp] is the [seg_len] hypothesis of PlanIterB2's Section ThreadB in its
    exact form (any region, so phase A uses it too). [gp_seg_bound] is only reasoned about, never evaluated. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  Structured StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame.
From Kcert.Analyses.samefusion Require Import InlineRegion.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun.
From Kcert.Forms.loop_map_group_pipeline Require Import PlanSegDet.
Import ListNotations.
Open Scope Z_scope.

(** gl 0 = 0, gl (S f) = (f+3)*(gl f+2). *)
Fixpoint gp_seg_bound (f:nat) : nat :=
  match f with O => O | S g => ((g + 3) * (gp_seg_bound g + 2))%nat end.

Section Len.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Ctx : check_execution_context iw context = Returned tt.

Lemma primitive_obs : forall instruction fuel run env memory local final,
  primitive_instruction instruction = true ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory = Returned (local, final) ->
  exists obs, forall expected types following k,
    thread_access iw cfg context (ThreadRunning expected types (RegionDo instruction following) env k) memory = Returned obs.
Proof.
  intros instruction fuel run env memory local final Prim E.
  destruct instruction as [res op ops|res v idx|v x idx| | | | | | | |res op ops|name]; cbn in Prim; try discriminate;
    try (exists None; intros; reflexivity).
  - unfold eval_instruction_in_context in E; rewrite Ctx in E; cbn [bind_execution] in E.
    destruct (lookup_runtime_view env v) as [d|r| |r|r] eqn:Ed; cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalars env idx) as [args|r| |r|r] eqn:Ea; cbn [bind_execution] in E; try discriminate.
    destruct (eval_runtime_memref_load _ _ _ _ _ _) as [val|r| |r|r] eqn:Ev; cbn [bind_execution] in E; try discriminate.
    destruct (traced_runtime_load_exists _ _ _ _ _ _ _ Ev) as [ev Et].
    exists (Some ev); intros; cbn [thread_access]; rewrite Ed; cbn [bind_execution]; rewrite Ea; cbn [bind_execution];
      rewrite Et; reflexivity.
  - unfold eval_instruction_in_context in E; rewrite Ctx in E; cbn [bind_execution] in E.
    destruct (lookup_runtime_view env v) as [d|r| |r|r] eqn:Ed; cbn [bind_execution] in E; try discriminate.
    destruct (lookup_binding env x) as [val|r| |r|r] eqn:Ex; cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalars env idx) as [args|r| |r|r] eqn:Ea; cbn [bind_execution] in E; try discriminate.
    destruct (eval_runtime_memref_store _ _ _ _ _ _ _) as [m|r| |r|r] eqn:Ev; cbn [bind_execution] in E; try discriminate.
    destruct (traced_runtime_store_exists _ _ _ _ _ _ _ _ Ev) as [ev Et].
    exists (Some ev); intros; cbn [thread_access]; rewrite Ed; cbn [bind_execution]; rewrite Ex; cbn [bind_execution];
      rewrite Ea; cbn [bind_execution]; rewrite Et; reflexivity.
Qed.

Definition region_len_ok (run:region_runner) (B:nat) : Prop :=
  forall expected types body env memory values final,
    run expected types body env memory = Returned (values, final) ->
    exists steps ids local,
      segment_run iw cfg context expected types body env memory steps (RegionEnd expected ids) local final /\
      lookup_bindings local ids = Returned values /\ runtime_arguments_check iw types values = true /\
      (length steps <= B)%nat.

Lemma loop_len : forall run B p induction arguments types body,
  region_len_ok run B ->
  forall fuel iv upper step values memory out final_memory,
    runtime_arguments_check iw types values = true ->
    run_runtime_for fuel iw types (loop_region_body iw p induction arguments types body run) iv upper step values memory =
      Returned (out, final_memory) ->
    exists steps, (length steps <= fuel * (B + 1))%nat /\ forall continuation final, resume_parent p continuation out = Returned final ->
      exists start, enter_loop iw p induction arguments types body iv upper step values continuation = Returned start /\
        phase_run iw cfg context start memory steps final final_memory.
Proof.
  intros run B p induction arguments types body Hrun.
  induction fuel as [|fuel IH]; intros iv upper step values memory out final_memory Hv Hr.
  - cbn [run_runtime_for run_typed_for] in Hr. destruct (iv <? upper) eqn:Ei; [discriminate|].
    injection Hr as <- <-. exists []; split; [cbn; lia|].
    intros k final Hfinal; exists final; split; [unfold enter_loop; rewrite Hv, Ei; exact Hfinal|constructor].
  - cbn [run_runtime_for run_typed_for] in Hr. destruct (iv <? upper) eqn:Ei.
    + destruct (signed_index_rangeb iw (iv + step)) eqn:Eu; [|discriminate].
      unfold loop_region_body in Hr.
      destruct (bind_runtime_values (resume_environment p) (induction :: arguments)
        (ScalarBinding (make_bits iw Index iv) :: values)) as [local|r| |r|r] eqn:Eb; cbn [bind_execution] in Hr; try discriminate.
      destruct (run YieldExit types body local memory) as [[ys next_memory]|r| |r|r] eqn:Er; cbn [bind_execution] in Hr;
        try discriminate.
      unfold check_typed_region_result in Hr; cbn [bind_execution] in Hr.
      destruct (runtime_arguments_check iw types ys) eqn:Et; cbn [bind_execution] in Hr; try discriminate.
      destruct (IH (iv + step) upper step ys next_memory out final_memory Et Hr) as [rest [Ok Tail]].
      destruct (Hrun _ _ _ _ _ _ _ Er) as [bsteps [ids [blocal [Seg [Look [Typed BOk]]]]]].
      exists (bsteps ++ None :: rest); split.
      { rewrite length_app; cbn [length]; clear - Ok BOk; nia. }
      intros k final Hfinal; destruct (Tail k final Hfinal) as [middle [Em Run]].
      set (saved := {| loop_parent := p; loop_induction := induction; loop_arguments := arguments; loop_types := types;
        loop_region := body; loop_next_index := iv + step; loop_upper := upper; loop_step := step |}).
      exists (ThreadRunning YieldExit types body local (ResumeLoop saved k)).
      split; [unfold enter_loop; rewrite Hv, Ei, Eu, Eb; reflexivity|].
      apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _)); eexists _, _; split; [apply (Seg (ResumeLoop saved k))|].
      econstructor; [|reflexivity|exact Run].
      unfold step_thread; rewrite Ctx; cbn [bind_execution exit_eqb]; rewrite Look; cbn [bind_execution]; rewrite Typed.
      cbn [resume_continuation saved loop_parent loop_induction loop_arguments loop_types loop_region loop_next_index
        loop_upper loop_step].
      rewrite Em; reflexivity.
    + injection Hr as <- <-. exists []; split; [cbn; lia|].
      intros k final Hfinal; exists final; split; [unfold enter_loop; rewrite Hv, Ei; exact Hfinal|constructor].
Qed.

Lemma instruction_len : forall run B, region_len_ok run B ->
  forall fuel expected types instruction following env memory local final,
    eval_instruction_in_context iw cfg context fuel run instruction env memory = Returned (local, final) ->
    exists steps, segment_run iw cfg context expected types (RegionDo instruction following) env memory steps following
      local final /\ (length steps <= (fuel + 2) * (B + 1))%nat.
Proof.
  intros run B Hrun fuel expected types instruction following env memory local final E.
  destruct (primitive_instruction instruction) eqn:Ep.
  - destruct (primitive_obs _ _ _ _ _ _ _ Ep E) as [obs Access].
    exists [obs]; split; [|cbn [length]; clear; nia].
    intros k; econstructor; [|apply Access|constructor].
    rewrite (step_thread_primitive_correspondence iw cfg context expected types instruction following env k memory fuel run
      Ep Ctx), E; reflexivity.
  - destruct instruction as [| | | | | | | |condition results branch_types yes no|
      lower upper step induction arguments initial results carried_types body| |]; cbn in Ep; try discriminate.
    + unfold eval_instruction_in_context in E; rewrite Ctx in E; cbn [bind_execution] in E.
      destruct (lookup_scalar env condition) as [value|r| |r|r] eqn:El; cbn [bind_execution] in E; try discriminate.
      unfold bind_instruction_results in E.
      destruct (eval_runtime_if iw branch_types value (run YieldExit branch_types yes env) (run YieldExit branch_types no env)
        memory) as [[values next_memory]|r| |r|r] eqn:Eif; cbn [bind_execution] in E; try discriminate.
      destruct (bind_runtime_values env results values) as [next_env|r| |r|r] eqn:Eb; cbn [bind_execution] in E;
        try discriminate.
      injection E as <- <-.
      set (parent := {| resume_exit := expected; resume_types := types; resume_results := results;
        resume_region := following; resume_environment := env |}).
      unfold eval_runtime_if, eval_typed_if in Eif.
      destruct (scalar_arguments_check iw [Integer W1] [value]) eqn:Ec; [|discriminate].
      destruct value as [ty z|ty]; [|discriminate].
      apply checked_runtime_result_success in Eif.
      assert (Eif' : run YieldExit branch_types (if z =? 0 then no else yes) env memory = Returned (values, next_memory))
        by (destruct (z =? 0); exact Eif).
      clear Eif; rename Eif' into Eif.
      destruct (Hrun _ _ _ _ _ _ _ Eif) as [bsteps [ids [blocal [Seg [Look [Typed BOk]]]]]].
      exists (None :: bsteps ++ [None]); split; [|cbn [length]; rewrite length_app; cbn [length]; clear - BOk; nia].
      intros k; econstructor.
      * unfold step_thread; rewrite Ctx; cbn [bind_execution]; rewrite El; cbn [bind_execution].
        unfold begin_branch; rewrite Ec; reflexivity.
      * reflexivity.
      * apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _)).
        eexists _, _; split; [apply (Seg (ResumeBranch parent k))|].
        econstructor; [|reflexivity|constructor].
        unfold step_thread; rewrite Ctx; cbn [bind_execution exit_eqb]; rewrite Look; cbn [bind_execution]; rewrite Typed.
        unfold resume_continuation, resume_parent; cbn [resume_environment resume_results resume_exit resume_types
          resume_region parent]; rewrite Eb; reflexivity.
    + unfold eval_instruction_in_context in E; rewrite Ctx in E; cbn [bind_execution] in E.
      destruct (lookup_scalar env lower) as [lo|r| |r|r] eqn:El; cbn [bind_execution] in E; try discriminate.
      destruct (lookup_scalar env upper) as [hi|r| |r|r] eqn:Eh; cbn [bind_execution] in E; try discriminate.
      destruct (lookup_scalar env step) as [delta|r| |r|r] eqn:Es; cbn [bind_execution] in E; try discriminate.
      destruct (lookup_bindings env initial) as [values|r| |r|r] eqn:Ev; cbn [bind_execution] in E; try discriminate.
      destruct (Nat.eqb (length arguments) (length carried_types) && Nat.eqb (length results) (length carried_types))
        eqn:Earity; [|discriminate].
      unfold bind_instruction_results, eval_runtime_for, eval_typed_for in E.
      destruct (scalar_arguments_check iw [Index; Index; Index] [lo; hi; delta] && runtime_arguments_check iw carried_types values)
        eqn:Et; cbn [bind_execution] in E; try discriminate.
      destruct lo as [lot lob|lot]; destruct hi as [hit hib|hit]; destruct delta as [st sb|st]; try discriminate.
      destruct (0 <? signed_bits iw Index sb) eqn:Epositive; [|discriminate].
      set (parent := {| resume_exit := expected; resume_types := types; resume_results := results;
        resume_region := following; resume_environment := env |}).
      change (bind_execution (run_runtime_for fuel iw carried_types
        (loop_region_body iw parent induction arguments carried_types body run)
        (signed_bits iw Index lob) (signed_bits iw Index hib) (signed_bits iw Index sb) values memory)
        (fun '(ys, m) => bind_execution (bind_runtime_values env results ys) (fun next => Returned (next, m))) =
        Returned (local, final)) in E.
      destruct (run_runtime_for fuel iw carried_types (loop_region_body iw parent induction arguments carried_types body run)
        (signed_bits iw Index lob) (signed_bits iw Index hib) (signed_bits iw Index sb) values memory)
        as [[out next_memory]|r| |r|r] eqn:Er; cbn [bind_execution] in E; try discriminate.
      destruct (bind_runtime_values env results out) as [next_env|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
      injection E as <- <-.
      pose proof Et as [_ Hv]%andb_true_iff.
      destruct (loop_len run B parent induction arguments carried_types body Hrun fuel _ _ _ values memory out next_memory
        Hv Er) as [lsteps [Ok Loop]].
      exists (None :: lsteps); split; [|cbn [length]; clear - Ok; nia].
      intros k.
      assert (Hresume : resume_parent parent k out = Returned (ThreadRunning expected types following next_env k))
        by (unfold resume_parent; cbn; rewrite Eb; reflexivity).
      destruct (Loop k _ Hresume) as [start [Estart Run]].
      econstructor; [|reflexivity|exact Run].
      unfold step_thread; rewrite Ctx; cbn -[lookup_scalar lookup_bindings begin_loop]; rewrite El, Eh, Es, Ev.
      cbn -[begin_loop].
      change (bind_execution (begin_loop iw parent induction arguments carried_types body
        (Bits lot lob) (Bits hit hib) (Bits st sb) values k) (fun active => Returned (active, memory)) = Returned (start, memory)).
      assert (Eparentresults : resume_results parent = results) by reflexivity.
      unfold begin_loop; rewrite Eparentresults, Earity, Et; cbn -[enter_loop]; rewrite Epositive, Estart; reflexivity.
Qed.

(** A successful big-step region run with fuel [f] is a barrier-free run to its terminator of length <= gl f. *)
Theorem region_len : forall fuel, region_len_ok (eval_region_in_context fuel iw cfg context) (gp_seg_bound fuel).
Proof.
  induction fuel as [|fuel IH]; intros expected types body env memory values final E;
    cbn [eval_region_in_context] in E; rewrite Ctx in E; cbn [bind_execution] in E; [discriminate|].
  destruct body as [kind ids|instruction following].
  - destruct (exit_eqb kind expected) eqn:Ex; [|discriminate].
    assert (kind = expected) as -> by (destruct kind, expected; cbn in Ex; congruence).
    unfold check_runtime_region_result, check_typed_region_result in E.
    destruct (lookup_bindings env ids) as [vs|r| |r|r] eqn:El; cbn [bind_execution] in E; try discriminate.
    destruct (runtime_arguments_check iw types vs) eqn:Et; [|discriminate].
    injection E as <- <-.
    exists [], ids, env; split; [apply segment_refl|split; [exact El|split; [exact Et|cbn; lia]]].
  - destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env memory)
      as [[local mid]|r| |r|r] eqn:Ei; cbn [bind_execution] in E; try discriminate.
    destruct (instruction_len _ _ IH fuel expected types instruction following env memory local mid Ei) as [s1 [Seg1 L1]].
    destruct (IH _ _ _ _ _ _ _ E) as [s2 [ids [last [Seg2 [Look [Typed L2]]]]]].
    exists (s1 ++ s2), ids, last; split; [eapply segment_trans; [exact Seg1|exact Seg2]|].
    split; [exact Look|split; [exact Typed|]].
    rewrite length_app; cbn [gp_seg_bound]; clear - L1 L2; nia.
Qed.

(** Every segment of a successfully run region to a terminator has at most gl fuel steps. *)
Theorem gp_seg_len : forall fuel expected types R env m v m' stp k ids lc f,
  eval_region_in_context fuel iw cfg context expected types R env m = Returned (v, m') ->
  segment_run iw cfg context expected types R env m stp (RegionEnd k ids) lc f -> (length stp <= gp_seg_bound fuel)%nat.
Proof.
  intros fuel expected types R env m v m' stp k ids lc f Run Seg.
  destruct (region_len fuel _ _ _ _ _ _ _ Run) as [s [ids' [l' [Seg' [_ [_ L]]]]]].
  destruct (gp_segment_det iw cfg context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Seg Seg') as [-> _]; exact L.
Qed.
End Len.

(** PlanIterB2's Section ThreadB [seg_len], exactly, with LB := gl (3*sfuel) (phase A: the same with LA). *)
Theorem gp_seg_len_hyp : forall cfg sfuel, forall ctx R env m v m' stp ids lc,
  check_execution_context Index64 ctx = Returned tt ->
  eval_region_in_context (3 * sfuel) Index64 cfg ctx YieldExit [] R env m = Returned (v, m') ->
  segment_run Index64 cfg ctx YieldExit [] R env m stp (RegionEnd YieldExit ids) lc m' ->
  (length stp <= gp_seg_bound (3 * sfuel))%nat.
Proof. intros cfg sfuel ctx R env m v m' stp ids lc C Run Seg; exact (gp_seg_len Index64 cfg ctx C _ _ _ _ _ _ _ _ _ _ _ _ _ Run Seg). Qed.
