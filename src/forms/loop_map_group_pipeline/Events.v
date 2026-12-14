(** * Event footprints of kernel region runs (#1639 part B, step 3b).
    A successful big-step run of a region is an actual barrier-free thread run ([SegmentRun.segment_run]) to the
    region's terminator. Every event it records reads the allocation of a load view of the region or writes the
    allocation of a store view, as that view is bound in the thread's top environment [Top] (views are never
    rebound: SSA bindings only grow). [LV] / [SV] classify the views; the phase plan's footprint obligations
    ([PhasePlan.plan_local] / [plan_cross]) then reduce to facts about allocations, plus exact cells for the few
    top-level stores split off by [gp_split_store]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  Structured StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame.
From Kcert.Analyses.samefusion Require Import InlineRegion.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun.
From Kcert.Forms.loop_map_group_pipeline Require Import Form.
Import ListNotations.
Open Scope Z_scope.

Section Events.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Variables (Top:runtime_environment) (LV SV:nat -> Prop).
Hypothesis Ctx : check_execution_context iw context = Returned tt.

Definition view_bound v := exists b d, Top v = Some b /\ runtime_view_layout b = Some d.

Definition event_ok (e:byte_access_event) : Prop :=
  exists v b d, Top v = Some b /\ runtime_view_layout b = Some d /\ event_allocation e = view_allocation d /\
    ((event_mode e = ReadAccess /\ LV v) \/ (event_mode e = WriteAccess /\ SV v)) /\
    event_width e = view_element d /\ exists args, resolve_memref_access iw d args = Returned (event_offset e).

Definition views_ok (body:structured_region) : Prop :=
  (forall v, In v (gp_load_views body) -> LV v /\ view_bound v) /\
  (forall v, In v (gp_store_views body) -> SV v /\ view_bound v).

Definition events_ok (steps:list (option byte_access_event)) := forall e, In e (run_events steps) -> event_ok e.

Lemma events_ok_app : forall s t, events_ok s -> events_ok t -> events_ok (s ++ t).
Proof. intros s t A B e I; rewrite run_events_app in I; apply in_app_or in I as [I|I]; [exact (A e I)|exact (B e I)]. Qed.
Lemma events_ok_nil : events_ok [].
Proof. intros e []. Qed.
Lemma events_ok_none : forall s, events_ok s -> events_ok (None :: s).
Proof. intros s A e I; exact (A e I). Qed.

Lemma views_ok_split : forall instruction following,
  views_ok (RegionDo instruction following) ->
  views_ok (RegionDo instruction (RegionEnd YieldExit [])) /\ views_ok following.
Proof.
  intros instruction following [L S]; cbn [gp_load_views gp_store_views] in L, S.
  split; split; intros v I; cbn [gp_load_views gp_store_views] in I; rewrite ?app_nil_r in I;
    first [apply L | apply S]; apply in_or_app; auto.
Qed.
Lemma views_ok_if : forall c r t yes no,
  views_ok (RegionDo (IfInstruction c r t yes no) (RegionEnd YieldExit [])) -> views_ok yes /\ views_ok no.
Proof.
  intros c r t yes no [L S]; cbn [gp_load_views gp_store_views] in L, S; rewrite app_nil_r in L, S.
  split; split; intros v I; first [apply L | apply S]; apply in_or_app; auto.
Qed.
Lemma views_ok_for : forall lo hi st i args init res types body,
  views_ok (RegionDo (ForInstruction lo hi st i args init res types body) (RegionEnd YieldExit [])) -> views_ok body.
Proof.
  intros lo hi st i args init res types body [L S]; cbn [gp_load_views gp_store_views] in L, S; rewrite app_nil_r in L, S.
  split; intros v I; first [apply L | apply S]; exact I.
Qed.

Lemma lookup_runtime_view_env : forall env v d, lookup_runtime_view env v = Returned d -> env v = Some d.
Proof.
  intros env v d E; unfold lookup_runtime_view in E.
  destruct (env v) as [[]|]; try discriminate; injection E as <-; reflexivity.
Qed.

Lemma bound_view : forall env v d b dv, existing_bindings_preserved Top env -> Top v = Some b ->
  runtime_view_layout b = Some dv -> lookup_runtime_view env v = Returned d -> d = b.
Proof.
  intros env v d b dv P T L E; apply lookup_runtime_view_env in E; rewrite (P _ _ T) in E; injection E as ->; reflexivity.
Qed.

(** The observation of one primitive step. *)
Lemma primitive_access : forall instruction fuel run env memory local final,
  primitive_instruction instruction = true -> views_ok (RegionDo instruction (RegionEnd YieldExit [])) ->
  existing_bindings_preserved Top env ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory = Returned (local, final) ->
  exists obs, (forall expected types following k,
    thread_access iw cfg context (ThreadRunning expected types (RegionDo instruction following) env k) memory = Returned obs) /\
    events_ok [obs].
Proof.
  intros instruction fuel run env memory local final Prim [LVs SVs] P E.
  destruct instruction as [res op ops|res v idx|v x idx| | | | | | | |res op ops|name]; cbn in Prim; try discriminate;
    try (exists None; split; [intros; reflexivity|apply events_ok_none, events_ok_nil]).
  - cbn [gp_load_views app] in LVs; destruct (LVs v (or_introl eq_refl)) as [Lv [b [dv [T Lb]]]].
    unfold eval_instruction_in_context in E; rewrite Ctx in E; cbn [bind_execution] in E.
    destruct (lookup_runtime_view env v) as [d|r| |r|r] eqn:Ed; cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalars env idx) as [args|r| |r|r] eqn:Ea; cbn [bind_execution] in E; try discriminate.
    destruct (eval_runtime_memref_load _ _ _ _ _ _) as [val|r| |r|r] eqn:Ev; cbn [bind_execution] in E; try discriminate.
    destruct (traced_runtime_load_exists _ _ _ _ _ _ _ Ev) as [ev Et].
    exists (Some ev); split.
    { intros; cbn [thread_access]; rewrite Ed; cbn [bind_execution]; rewrite Ea; cbn [bind_execution]; rewrite Et; reflexivity. }
    intros e [<-|[]]; pose proof (bound_view _ _ _ _ _ P T Lb Ed) as ->.
    unfold traced_runtime_memref_load in Et; destruct (runtime_view_check b); [|discriminate].
    rewrite Lb in Et.
    destruct (traced_memref_load _ _ _ _ _ _) as [[value event]|r| |r|r] eqn:Tl; cbn [bind_execution] in Et; try discriminate.
    destruct (runtime_load_value b value); cbn [bind_execution] in Et; try discriminate; injection Et as _ <-.
    destruct (traced_memref_load_faithful _ _ _ _ _ _ _ _ Tl) as [_ [[Mode _] [_ [Alloc [Width [_ Off]]]]]].
    exists v, b, dv; split; [exact T|split; [exact Lb|split; [exact Alloc|split; [left; auto|split; [exact Width|exists args; exact Off]]]]].
  - cbn [gp_store_views app] in SVs; destruct (SVs v (or_introl eq_refl)) as [Sv [b [dv [T Lb]]]].
    unfold eval_instruction_in_context in E; rewrite Ctx in E; cbn [bind_execution] in E.
    destruct (lookup_runtime_view env v) as [d|r| |r|r] eqn:Ed; cbn [bind_execution] in E; try discriminate.
    destruct (lookup_binding env x) as [val|r| |r|r] eqn:Ex; cbn [bind_execution] in E; try discriminate.
    destruct (lookup_scalars env idx) as [args|r| |r|r] eqn:Ea; cbn [bind_execution] in E; try discriminate.
    destruct (eval_runtime_memref_store _ _ _ _ _ _ _) as [m|r| |r|r] eqn:Ev; cbn [bind_execution] in E; try discriminate.
    destruct (traced_runtime_store_exists _ _ _ _ _ _ _ _ Ev) as [ev Et].
    exists (Some ev); split.
    { intros; cbn [thread_access]; rewrite Ed; cbn [bind_execution]; rewrite Ex; cbn [bind_execution]; rewrite Ea;
        cbn [bind_execution]; rewrite Et; reflexivity. }
    intros e [<-|[]]; pose proof (bound_view _ _ _ _ _ P T Lb Ed) as ->.
    unfold traced_runtime_memref_store in Et; destruct (runtime_view_check b); [|discriminate].
    rewrite Lb in Et.
    destruct (runtime_store_value b val) as [s|r| |r|r]; cbn [bind_execution] in Et; try discriminate.
    destruct (traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Et) as [_ [[Mode _] [_ [Alloc [Width [_ Off]]]]]].
    exists v, b, dv; split; [exact T|split; [exact Lb|split; [exact Alloc|split; [right; auto|split; [exact Width|exists args; exact Off]]]]].
Qed.

Definition region_segment_ok (run:region_runner) : Prop :=
  forall expected types body env memory values final,
    views_ok body -> existing_bindings_preserved Top env ->
    run expected types body env memory = Returned (values, final) ->
    exists steps ids local,
      segment_run iw cfg context expected types body env memory steps (RegionEnd expected ids) local final /\
      lookup_bindings local ids = Returned values /\ runtime_arguments_check iw types values = true /\
      events_ok steps.

(** Loop iterations from [enter_loop] to the parent's continuation; the steps do not depend on the continuation. *)
Lemma loop_segment : forall run p induction arguments types body,
  region_segment_ok run -> views_ok body -> existing_bindings_preserved Top (resume_environment p) ->
  forall fuel iv upper step values memory out final_memory,
    runtime_arguments_check iw types values = true ->
    run_runtime_for fuel iw types (loop_region_body iw p induction arguments types body run) iv upper step values memory =
      Returned (out, final_memory) ->
    exists steps, events_ok steps /\ forall continuation final, resume_parent p continuation out = Returned final ->
      exists start, enter_loop iw p induction arguments types body iv upper step values continuation = Returned start /\
        phase_run iw cfg context start memory steps final final_memory.
Proof.
  intros run p induction arguments types body Hrun Views Pp.
  induction fuel as [|fuel IH]; intros iv upper step values memory out final_memory Hv Hr.
  - cbn [run_runtime_for run_typed_for] in Hr. destruct (iv <? upper) eqn:Ei; [discriminate|].
    injection Hr as <- <-. exists []; split; [apply events_ok_nil|].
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
      assert (Pl : existing_bindings_preserved Top local)
        by (intros id b B; exact (bind_values_preserves _ _ _ _ Eb _ _ (Pp _ _ B))).
      destruct (Hrun _ _ _ _ _ _ _ Views Pl Er) as [bsteps [ids [blocal [Seg [Look [Typed BOk]]]]]].
      exists (bsteps ++ None :: rest); split; [apply events_ok_app; [exact BOk|apply events_ok_none; exact Ok]|].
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
    + injection Hr as <- <-. exists []; split; [apply events_ok_nil|].
      intros k final Hfinal; exists final; split; [unfold enter_loop; rewrite Hv, Ei; exact Hfinal|constructor].
Qed.

Lemma instruction_segment : forall run, region_segment_ok run ->
  forall fuel expected types instruction following env memory local final,
    views_ok (RegionDo instruction (RegionEnd YieldExit [])) -> existing_bindings_preserved Top env ->
    eval_instruction_in_context iw cfg context fuel run instruction env memory = Returned (local, final) ->
    exists steps, segment_run iw cfg context expected types (RegionDo instruction following) env memory steps following
      local final /\ events_ok steps.
Proof.
  intros run Hrun fuel expected types instruction following env memory local final Views P E.
  destruct (primitive_instruction instruction) eqn:Ep.
  - destruct (primitive_access _ _ _ _ _ _ _ Ep Views P E) as [obs [Access Ok]].
    exists [obs]; split; [|exact Ok].
    intros k; econstructor; [|apply Access|constructor].
    rewrite (step_thread_primitive_correspondence iw cfg context expected types instruction following env k memory fuel run
      Ep Ctx), E; reflexivity.
  - destruct instruction as [| | | | | | | |condition results branch_types yes no|
      lower upper step induction arguments initial results carried_types body| |]; cbn in Ep; try discriminate.
    + destruct (views_ok_if _ _ _ _ _ Views) as [Vy Vn].
      unfold eval_instruction_in_context in E; rewrite Ctx in E; cbn [bind_execution] in E.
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
      assert (Vsel : views_ok (if z =? 0 then no else yes)) by (destruct (z =? 0); assumption).
      destruct (Hrun _ _ _ _ _ _ _ Vsel P Eif) as [bsteps [ids [blocal [Seg [Look [Typed BOk]]]]]].
      exists (None :: bsteps ++ [None]); split; [|apply events_ok_none, events_ok_app; [exact BOk|
        apply events_ok_none, events_ok_nil]].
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
    + pose proof (views_ok_for _ _ _ _ _ _ _ _ _ Views) as Vb.
      unfold eval_instruction_in_context in E; rewrite Ctx in E; cbn [bind_execution] in E.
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
      destruct (loop_segment run parent induction arguments carried_types body Hrun Vb P fuel _ _ _ values memory out next_memory
        Hv Er) as [lsteps [Ok Loop]].
      exists (None :: lsteps); split; [|apply events_ok_none; exact Ok].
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

(** A successful big-step region run is an actual barrier-free run to its terminator, with event footprints. *)
Theorem region_segment : forall fuel, region_segment_ok (eval_region_in_context fuel iw cfg context).
Proof.
  induction fuel as [|fuel IH]; intros expected types body env memory values final Views P E;
    cbn [eval_region_in_context] in E; rewrite Ctx in E; cbn [bind_execution] in E; [discriminate|].
  destruct body as [kind ids|instruction following].
  - destruct (exit_eqb kind expected) eqn:Ex; [|discriminate].
    assert (kind = expected) as -> by (destruct kind, expected; cbn in Ex; congruence).
    unfold check_runtime_region_result, check_typed_region_result in E.
    destruct (lookup_bindings env ids) as [vs|r| |r|r] eqn:El; cbn [bind_execution] in E; try discriminate.
    destruct (runtime_arguments_check iw types vs) eqn:Et; [|discriminate].
    injection E as <- <-.
    exists [], ids, env; split; [apply segment_refl|split; [exact El|split; [exact Et|apply events_ok_nil]]].
  - destruct (views_ok_split _ _ Views) as [Vi Vf].
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env memory)
      as [[local mid]|r| |r|r] eqn:Ei; cbn [bind_execution] in E; try discriminate.
    destruct (instruction_segment _ IH fuel expected types instruction following env memory local mid Vi P Ei) as [s1 [Seg1 Ok1]].
    assert (Pl : existing_bindings_preserved Top local)
      by (intros id b B; exact (structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Ei _ _ (P _ _ B))).
    destruct (IH _ _ _ _ _ _ _ Vf Pl E) as [s2 [ids [last [Seg2 [Look [Typed Ok2]]]]]].
    exists (s1 ++ s2), ids, last; split; [eapply segment_trans; [exact Seg1|exact Seg2]|].
    split; [exact Look|split; [exact Typed|apply events_ok_app; assumption]].
Qed.

End Events.
