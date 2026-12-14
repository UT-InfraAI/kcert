(** * Exact events of the top-level stores of [loop.map_group_pipeline] (#1639 part B, step 3b).
    [Events.region_segment] classifies every event of a kernel region run by allocation only. The phase plan's
    footprint obligations ([PhasePlan.plan_local] / [plan_cross]) also need the exact cell of the few stores that
    several threads make to one allocation: the kept intermediates [T] and their workgroup copies [WT] in phase A,
    the outputs in phase B, and the staged copy [Wz] in the copy loop. This file gives:
    - [prefix_segment]: a big-step instruction-prefix run is an actual barrier-free thread run with classified events;
    - [store_split_events]: for a body [pre; v[idx] := x; rest] where [v] is stored nowhere else, every event is
      classified with [v] removed from the store views, except one write to [v]'s allocation at the offset of the
      index value bound after [pre];
    - [for_events]: the events of a counted loop with no carried values are events of its iterations, each run from
      the parent environment extended by the induction value [lo + j*step < hi]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
  Structured StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep ThreadCorrespondence AccessEvents Trace.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.samefusion Require Import InlineRegion.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun.
From Kcert.Forms.loop_map_group_pipeline Require Import Form Events.
Import ListNotations.
Open Scope Z_scope.

Section StoreEvents.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Ctx : check_execution_context iw context = Returned tt.

Lemma views_ok_prepend : forall Top LV SV pre R,
  views_ok Top LV SV (gp_prepend pre R) ->
  views_ok Top LV SV (gp_prepend pre (RegionEnd YieldExit [])) /\ views_ok Top LV SV R.
Proof.
  intros Top LV SV pre R; induction pre as [|i pre IH]; intros V.
  - split; [split; intros v []|exact V].
  - cbn [gp_prepend fold_right] in V |- *; fold (gp_prepend pre R) in V; fold (gp_prepend pre (RegionEnd YieldExit [])).
    destruct (views_ok_split _ _ _ _ _ V) as [Vi Vf]; destruct (IH Vf) as [Vp VR]; split; [|exact VR].
    destruct Vi as [Li Si]; destruct Vp as [Lp Sp].
    split; intros v I; cbn [gp_load_views gp_store_views] in I, Li, Si; rewrite ?app_nil_r in Li, Si;
      apply in_app_or in I as [I|I]; auto.
Qed.

(** ** Instruction prefixes. *)
Theorem prefix_segment : forall Top LV SV pre fuel expected types following env memory remaining local final,
  views_ok Top LV SV (gp_prepend pre (RegionEnd YieldExit [])) -> existing_bindings_preserved Top env ->
  eval_instruction_prefix fuel iw cfg context pre env memory = Returned (remaining, (local, final)) ->
  exists steps, segment_run iw cfg context expected types (gp_prepend pre following) env memory steps following local final /\
    events_ok iw Top LV SV steps.
Proof.
  intros Top LV SV pre; induction pre as [|i pre IH];
    intros fuel expected types following env memory remaining local final V P E; cbn [eval_instruction_prefix] in E.
  - injection E as _ <- <-; exists []; split; [apply segment_refl|apply events_ok_nil].
  - rewrite Ctx in E; cbn [bind_execution] in E; destruct fuel as [|f]; [discriminate|].
    destruct (eval_instruction_in_context iw cfg context f (eval_region_in_context f iw cfg context) i env memory)
      as [[mid state]|r| |r|r] eqn:Ei; cbn [bind_execution] in E; try discriminate.
    cbn [gp_prepend fold_right] in V |- *; fold (gp_prepend pre (RegionEnd YieldExit [])) in V; fold (gp_prepend pre following).
    destruct (views_ok_split _ _ _ _ _ V) as [Vi Vp].
    destruct (instruction_segment iw cfg context Top LV SV Ctx _ (region_segment iw cfg context Top LV SV Ctx f) f expected
      types i (gp_prepend pre following) env memory mid state Vi P Ei) as [s1 [Seg1 Ok1]].
    assert (Pm : existing_bindings_preserved Top mid)
      by (intros id b B; exact (structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Ei _ _ (P _ _ B))).
    destruct (IH f expected types following mid state remaining local final Vp Pm E) as [s2 [Seg2 Ok2]].
    exists (s1 ++ s2); split; [eapply segment_trans; [exact Seg1|exact Seg2]|apply events_ok_app; assumption].
Qed.

(** ** The exact event of one store. *)
Lemma store_access_exact : forall Top v x idx fuel run env memory local final b dv,
  existing_bindings_preserved Top env -> Top v = Some b -> runtime_view_layout b = Some dv ->
  eval_instruction_in_context iw cfg context fuel run (StoreInstruction v x [idx]) env memory = Returned (local, final) ->
  exists ev args,
    (forall expected types following k, thread_access iw cfg context
       (ThreadRunning expected types (RegionDo (StoreInstruction v x [idx]) following) env k) memory = Returned (Some ev)) /\
    lookup_scalars env [idx] = Returned args /\
    event_mode ev = WriteAccess /\ event_allocation ev = view_allocation dv /\ event_width ev = view_element dv /\
    resolve_memref_access iw dv args = Returned (event_offset ev).
Proof.
  intros Top v x idx fuel run env memory local final b dv P T Lb E.
  unfold eval_instruction_in_context in E; rewrite Ctx in E; cbn [bind_execution] in E.
  destruct (lookup_runtime_view env v) as [d|r| |r|r] eqn:Ed; cbn [bind_execution] in E; try discriminate.
  destruct (lookup_binding env x) as [val|r| |r|r] eqn:Ex; cbn [bind_execution] in E; try discriminate.
  destruct (lookup_scalars env [idx]) as [args|r| |r|r] eqn:Ea; cbn [bind_execution] in E; try discriminate.
  destruct (eval_runtime_memref_store _ _ _ _ _ _ _) as [m|r| |r|r] eqn:Ev; cbn [bind_execution] in E; try discriminate.
  destruct (traced_runtime_store_exists _ _ _ _ _ _ _ _ Ev) as [ev Et].
  exists ev, args; split.
  { intros; cbn [thread_access]; rewrite Ed; cbn [bind_execution]; rewrite Ex; cbn [bind_execution]; rewrite Ea;
      cbn [bind_execution]; rewrite Et; reflexivity. }
  split; [reflexivity|].
  pose proof (bound_view Top _ _ _ _ _ P T Lb Ed) as ->.
  unfold traced_runtime_memref_store in Et; destruct (runtime_view_check b); [|discriminate].
  rewrite Lb in Et.
  destruct (runtime_store_value b val) as [s|r| |r|r]; cbn [bind_execution] in Et; try discriminate.
  destruct (traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Et) as [_ [[Mode _] [_ [Alloc [Width [_ Off]]]]]].
  auto.
Qed.

(** ** A body split at its only store of [v]. *)
Definition exact_store_event (Top:runtime_environment) (v:nat) (args:list scalar_value) (e:byte_access_event) : Prop :=
  event_mode e = WriteAccess /\ exists b dv, Top v = Some b /\ runtime_view_layout b = Some dv /\
    event_allocation e = view_allocation dv /\ event_width e = view_element dv /\
    resolve_memref_access iw dv args = Returned (event_offset e).

Theorem store_split_events : forall Top LV SV pre v x idx rest fuel expected types env memory values final,
  views_ok Top LV SV (gp_prepend pre (RegionDo (StoreInstruction v x [idx]) rest)) ->
  ~ In v (gp_store_views (gp_prepend pre (RegionEnd YieldExit []))) -> ~ In v (gp_store_views rest) ->
  existing_bindings_preserved Top env ->
  eval_region_in_context fuel iw cfg context expected types (gp_prepend pre (RegionDo (StoreInstruction v x [idx]) rest))
    env memory = Returned (values, final) ->
  exists steps ids blocal remaining L1 m1 args,
    segment_run iw cfg context expected types (gp_prepend pre (RegionDo (StoreInstruction v x [idx]) rest)) env memory
      steps (RegionEnd expected ids) blocal final /\
    lookup_bindings blocal ids = Returned values /\ runtime_arguments_check iw types values = true /\
    eval_instruction_prefix fuel iw cfg context pre env memory = Returned (remaining, (L1, m1)) /\
    lookup_scalars L1 [idx] = Returned args /\
    forall e, In e (run_events steps) -> event_ok iw Top LV (fun w => SV w /\ w <> v) e \/ exact_store_event Top v args e.
Proof.
  intros Top LV SV pre v x idx rest fuel expected types env memory values final V Npre Nrest P E.
  set (SV' := fun w => SV w /\ w <> v).
  destruct (views_ok_prepend _ _ _ _ _ V) as [Vpre Vtail].
  destruct (views_ok_split _ _ _ _ _ Vtail) as [Vst Vrest].
  assert (Vpre' : views_ok Top LV SV' (gp_prepend pre (RegionEnd YieldExit []))).
  { destruct Vpre as [L S]; split; [exact L|]; intros w I; destruct (S w I) as [Sw B].
    split; [split; [exact Sw|intro Q; subst w; contradiction]|exact B]. }
  assert (Vrest' : views_ok Top LV SV' rest).
  { destruct Vrest as [L S]; split; [exact L|]; intros w I; destruct (S w I) as [Sw B].
    split; [split; [exact Sw|intro Q; subst w; contradiction]|exact B]. }
  unfold gp_prepend in E.
  destruct (region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ E) as [rem [L1 [m1 [Pre Tail]]]].
  destruct (prefix_segment Top LV SV' pre fuel expected types (RegionDo (StoreInstruction v x [idx]) rest) env memory rem
    L1 m1 Vpre' P Pre) as [s1 [Seg1 Ok1]].
  pose proof (instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ Pre) as P1'.
  assert (P1 : existing_bindings_preserved Top L1) by (intros id b B; exact (P1' _ _ (P _ _ B))).
  destruct rem as [|f]; cbn [eval_region_in_context] in Tail; rewrite Ctx in Tail; cbn [bind_execution] in Tail;
    [discriminate|].
  destruct (eval_instruction_in_context iw cfg context f (eval_region_in_context f iw cfg context)
    (StoreInstruction v x [idx]) L1 m1) as [[L2 m2]|r| |r|r] eqn:Es; cbn [bind_execution] in Tail; try discriminate.
  destruct Vst as [_ Sst]; destruct (Sst v (or_introl eq_refl)) as [_ [b [dv [Tv Lv]]]].
  destruct (store_access_exact Top v x idx f _ L1 m1 L2 m2 b dv P1 Tv Lv Es) as [ev [args [Acc [Args [Mode [Alloc [Width Off]]]]]]].
  assert (P2 : existing_bindings_preserved Top L2)
    by (intros id bb B; exact (structured_instruction_preserves_existing _ _ _ _ _ _ _ _ _ _ Es _ _ (P1 _ _ B))).
  destruct (region_segment iw cfg context Top LV SV' Ctx f expected types rest L2 m2 values final Vrest' P2 Tail)
    as [s3 [ids [blocal [Seg3 [Look [Typed Ok3]]]]]].
  exists (s1 ++ Some ev :: s3), ids, blocal, (S f), L1, m1, args.
  split.
  { eapply segment_trans; [exact Seg1|].
    change (Some ev :: s3) with ([Some ev] ++ s3); eapply segment_trans; [|exact Seg3].
    intros k; econstructor; [|apply Acc|constructor].
    rewrite (step_thread_primitive_correspondence iw cfg context expected types (StoreInstruction v x [idx]) rest L1 k m1 f
      (eval_region_in_context f iw cfg context) eq_refl Ctx), Es; reflexivity. }
  split; [exact Look|split; [exact Typed|split; [exact Pre|split; [exact Args|]]]].
  intros e I; rewrite run_events_app in I; apply in_app_or in I as [I|I]; [left; exact (Ok1 e I)|].
  cbn [run_events flat_map observation_list app] in I; destruct I as [<-|I]; [right|left; exact (Ok3 e I)].
  split; [exact Mode|exists b, dv; auto].
Qed.

(** ** Counted loops without carried values: every event belongs to one iteration. *)
Definition iteration_env (env:runtime_environment) (induction:nat) (iv:Z) (local:runtime_environment) : Prop :=
  bind_runtime_values env [induction] [ScalarBinding (make_bits iw Index iv)] = Returned local.

Definition body_events_ok (run:region_runner) (env:runtime_environment) (induction:nat) (body:structured_region)
    (base upper step:Z) (Q:Z -> runtime_environment -> byte_access_event -> Prop) : Prop :=
  forall j iv local memory values final, iv = base + Z.of_nat j * step -> iv < upper -> iteration_env env induction iv local ->
    run YieldExit [] body local memory = Returned (values, final) ->
    exists steps ids blocal,
      segment_run iw cfg context YieldExit [] body local memory steps (RegionEnd YieldExit ids) blocal final /\
      lookup_bindings blocal ids = Returned values /\ runtime_arguments_check iw [] values = true /\
      forall e, In e (run_events steps) -> Q iv local e.

Definition loop_event (env:runtime_environment) (induction:nat) (base upper step:Z)
    (Q:Z -> runtime_environment -> byte_access_event -> Prop) (e:byte_access_event) : Prop :=
  exists j iv local, iv = base + Z.of_nat j * step /\ iv < upper /\ iteration_env env induction iv local /\ Q iv local e.

Lemma loop_events : forall run p induction body base upper step Q,
  body_events_ok run (resume_environment p) induction body base upper step Q ->
  forall fuel j0 iv memory out final_memory, iv = base + Z.of_nat j0 * step ->
    run_runtime_for fuel iw [] (loop_region_body iw p induction [] [] body run) iv upper step [] memory =
      Returned (out, final_memory) ->
    exists steps, (forall e, In e (run_events steps) -> loop_event (resume_environment p) induction base upper step Q e) /\
      forall continuation final, resume_parent p continuation out = Returned final ->
        exists start, enter_loop iw p induction [] [] body iv upper step [] continuation = Returned start /\
          phase_run iw cfg context start memory steps final final_memory.
Proof.
  intros run p induction body base upper step Q Hb.
  induction fuel as [|fuel IH]; intros j0 iv memory out final_memory Hiv Hr.
  - cbn [run_runtime_for run_typed_for] in Hr. destruct (iv <? upper) eqn:Ei; [discriminate|].
    injection Hr as <- <-. exists []; split; [intros e []|].
    intros k final Hfinal; exists final; split; [unfold enter_loop; cbn [runtime_arguments_check]; rewrite Ei; exact Hfinal|constructor].
  - cbn [run_runtime_for run_typed_for] in Hr. destruct (iv <? upper) eqn:Ei.
    + destruct (signed_index_rangeb iw (iv + step)) eqn:Eu; [|discriminate].
      unfold loop_region_body in Hr.
      destruct (bind_runtime_values (resume_environment p) [induction] [ScalarBinding (make_bits iw Index iv)])
        as [local|r| |r|r] eqn:Eb; cbn [bind_execution] in Hr; try discriminate.
      destruct (run YieldExit [] body local memory) as [[ys next_memory]|r| |r|r] eqn:Er; cbn [bind_execution] in Hr;
        try discriminate.
      unfold check_typed_region_result in Hr; cbn [bind_execution] in Hr.
      destruct (runtime_arguments_check iw [] ys) eqn:Et; cbn [bind_execution] in Hr; try discriminate.
      destruct ys as [|y ys]; [|discriminate].
      destruct (IH (S j0) (iv + step) next_memory out final_memory ltac:(rewrite Hiv; clear; lia) Hr) as [rest [Ok Tail]].
      apply Z.ltb_lt in Ei.
      destruct (Hb j0 iv local memory [] next_memory Hiv Ei Eb Er) as [bsteps [ids [blocal [Seg [Look [Typed BOk]]]]]].
      exists (bsteps ++ None :: rest); split.
      { intros e I; rewrite run_events_app in I; apply in_app_or in I as [I|I].
        - exists j0, iv, local; auto.
        - exact (Ok e I). }
      intros k final Hfinal; destruct (Tail k final Hfinal) as [middle [Em Run]].
      set (saved := {| loop_parent := p; loop_induction := induction; loop_arguments := []; loop_types := [];
        loop_region := body; loop_next_index := iv + step; loop_upper := upper; loop_step := step |}).
      exists (ThreadRunning YieldExit [] body local (ResumeLoop saved k)).
      split; [unfold enter_loop; cbn [runtime_arguments_check]; apply Z.ltb_lt in Ei; rewrite Ei, Eu, Eb; reflexivity|].
      apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _)); eexists _, _; split; [apply (Seg (ResumeLoop saved k))|].
      econstructor; [|reflexivity|exact Run].
      unfold step_thread; rewrite Ctx; cbn [bind_execution exit_eqb]; rewrite Look; cbn [bind_execution]; rewrite Typed.
      cbn [resume_continuation saved loop_parent loop_induction loop_arguments loop_types loop_region loop_next_index
        loop_upper loop_step].
      rewrite Em; reflexivity.
    + injection Hr as <- <-. exists []; split; [intros e []|].
      intros k final Hfinal; exists final; split; [unfold enter_loop; cbn [runtime_arguments_check]; rewrite Ei; exact Hfinal|constructor].
Qed.

(** The loop instruction. *)
Theorem for_events : forall run fuel expected types lower upper step induction body following env memory local final
    lt lob ht hib st sb Q,
  lookup_scalar env lower = Returned (Bits lt lob) -> lookup_scalar env upper = Returned (Bits ht hib) ->
  lookup_scalar env step = Returned (Bits st sb) ->
  body_events_ok run env induction body (signed_bits iw Index lob) (signed_bits iw Index hib) (signed_bits iw Index sb) Q ->
  eval_instruction_in_context iw cfg context fuel run (ForInstruction lower upper step induction [] [] [] [] body) env memory =
    Returned (local, final) ->
  exists steps, segment_run iw cfg context expected types (RegionDo (ForInstruction lower upper step induction [] [] [] [] body)
      following) env memory steps following local final /\
    forall e, In e (run_events steps) -> loop_event env induction (signed_bits iw Index lob) (signed_bits iw Index hib)
      (signed_bits iw Index sb) Q e.
Proof.
  intros run fuel expected types lower upper step induction body following env memory local final lt lob ht hib st sb Q
    El Eh Es Hb E.
  unfold eval_instruction_in_context in E; rewrite Ctx in E; cbn [bind_execution] in E.
  rewrite El, Eh, Es in E; cbn [bind_execution lookup_bindings] in E.
  cbn [length Nat.eqb andb] in E.
  unfold bind_instruction_results, eval_runtime_for, eval_typed_for in E.
  destruct (scalar_arguments_check iw [Index; Index; Index] [Bits lt lob; Bits ht hib; Bits st sb] &&
    runtime_arguments_check iw [] []) eqn:Et; cbn [bind_execution] in E; try discriminate.
  destruct (0 <? signed_bits iw Index sb) eqn:Epositive; [|discriminate].
  set (parent := {| resume_exit := expected; resume_types := types; resume_results := [];
    resume_region := following; resume_environment := env |}).
  change (bind_execution (run_runtime_for fuel iw []
    (loop_region_body iw parent induction [] [] body run)
    (signed_bits iw Index lob) (signed_bits iw Index hib) (signed_bits iw Index sb) [] memory)
    (fun '(ys, m) => bind_execution (bind_runtime_values env [] ys) (fun next => Returned (next, m))) =
    Returned (local, final)) in E.
  destruct (run_runtime_for fuel iw [] (loop_region_body iw parent induction [] [] body run)
    (signed_bits iw Index lob) (signed_bits iw Index hib) (signed_bits iw Index sb) [] memory)
    as [[out next_memory]|r| |r|r] eqn:Er; cbn [bind_execution] in E; try discriminate.
  destruct (bind_runtime_values env [] out) as [next_env|r| |r|r] eqn:Eb; cbn [bind_execution] in E; try discriminate.
  injection E as <- <-.
  destruct (loop_events run parent induction body _ _ _ Q Hb fuel 0 (signed_bits iw Index lob) memory out next_memory
    ltac:(cbn [Z.of_nat]; ring) Er) as [lsteps [Ok Loop]].
  exists (None :: lsteps); split; [|exact Ok].
  intros k.
  assert (Hresume : resume_parent parent k out = Returned (ThreadRunning expected types following next_env k))
    by (unfold resume_parent; cbn [parent resume_environment resume_results resume_exit resume_types resume_region];
        rewrite Eb; reflexivity).
  destruct (Loop k _ Hresume) as [start [Estart Run]].
  econstructor; [|reflexivity|exact Run].
  unfold step_thread; rewrite Ctx; cbn -[lookup_scalar lookup_bindings begin_loop]; rewrite El, Eh, Es.
  cbn -[begin_loop].
  change (bind_execution (begin_loop iw parent induction [] [] body
    (Bits lt lob) (Bits ht hib) (Bits st sb) [] k) (fun active => Returned (active, memory)) = Returned (start, memory)).
  unfold begin_loop; cbn [parent resume_results length Nat.eqb andb]; rewrite Et, Epositive, Estart; reflexivity.
Qed.

End StoreEvents.

(** ** Word cells of events through dense FP32 views (#1639 gap (a)).
    An access through a rank-one, unit-stride [Store32] view at index [i] is the word [view_offset + i]
    of the view's allocation: offset [4 * (view_offset + i)], with [0 <= i < extent]. *)
Definition gp_dense32 (d:memref_descriptor) (E:Z) : Prop :=
  view_element d = Store32 /\ view_extents d = [E] /\ view_strides d = [1].

Lemma gp_decode_length : forall iw args zs, decode_indices iw args = Some zs -> length zs = length args.
Proof.
  intros iw; induction args as [|a rest IH]; intros zs D; [injection D as <-; reflexivity|].
  cbn [decode_indices] in D; destruct a as [t z|t]; [|discriminate]; destruct t; try discriminate.
  destruct (value_wfb iw (Bits Index z)); [|discriminate].
  destruct (decode_indices iw rest) as [zs'|] eqn:Dr; [|discriminate].
  injection D as <-; cbn [length]; rewrite (IH zs' eq_refl); reflexivity.
Qed.

Lemma gp_decode_one : forall iw args i, decode_indices iw args = Some [i] -> args = [Bits Index i].
Proof.
  intros iw args i D; pose proof (gp_decode_length iw args [i] D) as L.
  destruct args as [|a [|a2 rest]]; cbn [length] in L; try discriminate.
  cbn [decode_indices] in D; destruct a as [t z|t]; [|discriminate]; destruct t; try discriminate.
  destruct (value_wfb iw (Bits Index z)); [|discriminate]; injection D as <-; reflexivity.
Qed.

Lemma gp_dense_cell : forall iw d E args off, gp_dense32 d E ->
  resolve_memref_access iw d args = Returned off ->
  exists i, args = [Bits Index i] /\ 0 <= i < E /\ off = 4 * (view_offset d + i).
Proof.
  intros iw d E args off [W [Ex St]] R; unfold resolve_memref_access in R.
  destruct (decode_indices iw args) as [zs|] eqn:Dz; [|discriminate].
  rewrite Ex in R.
  destruct zs as [|i [|z zs]]; cbn [indices_check] in R; [discriminate| |rewrite andb_false_r in R; discriminate].
  destruct ((0 <=? i) && (i <? E) && true) eqn:B; [|discriminate].
  destruct (nonnegative_indexb _ _); [|discriminate].
  injection R as <-; apply andb_true_iff in B as [B _]; apply andb_true_iff in B as [B1 B2].
  apply Z.leb_le in B1; apply Z.ltb_lt in B2.
  exists i; split; [exact (gp_decode_one iw args i Dz)|split; [lia|]].
  unfold memref_byte_offset; rewrite W, St; cbn [dot_indices storage_bytes Z.of_nat]; ring.
Qed.

Lemma gp_event_word : forall iw Top LV SV e,
  event_ok iw Top LV SV e ->
  (forall v b d, Top v = Some b -> runtime_view_layout b = Some d -> LV v \/ SV v -> exists E, gp_dense32 d E) ->
  exists v b d E i, Top v = Some b /\ runtime_view_layout b = Some d /\ gp_dense32 d E /\
    event_allocation e = view_allocation d /\
    ((event_mode e = ReadAccess /\ LV v) \/ (event_mode e = WriteAccess /\ SV v)) /\
    event_width e = Store32 /\ 0 <= i < E /\ event_offset e = 4 * (view_offset d + i).
Proof.
  intros iw Top LV SV e [v [b [d [Tv [Lb [Al [Md [Wd [args Off]]]]]]]]] Dense.
  destruct (Dense v b d Tv Lb ltac:(destruct Md as [[_ L]|[_ S]]; [left|right]; assumption)) as [E De].
  destruct (gp_dense_cell iw d E args _ De Off) as [i [_ [Ri Oi]]].
  exists v, b, d, E, i.
  split; [exact Tv|split; [exact Lb|split; [exact De|split; [exact Al|split; [exact Md|split; [|split; [exact Ri|exact Oi]]]]]]].
  rewrite Wd; exact (proj1 De).
Qed.

Lemma gp_store_word : forall iw Top v args e b dv E,
  exact_store_event iw Top v args e -> Top v = Some b -> runtime_view_layout b = Some dv -> gp_dense32 dv E ->
  exists i, args = [Bits Index i] /\ event_mode e = WriteAccess /\ event_allocation e = view_allocation dv /\
    event_width e = Store32 /\ 0 <= i < E /\ event_offset e = 4 * (view_offset dv + i).
Proof.
  intros iw Top v args e b dv E [Md [b' [dv' [Tv [Lb [Al [Wd Off]]]]]]] T L De.
  rewrite T in Tv; injection Tv as <-; rewrite L in Lb; injection Lb as <-.
  destruct (gp_dense_cell iw dv E args _ De Off) as [i [Ai [Ri Oi]]].
  exists i; split; [exact Ai|split; [exact Md|split; [exact Al|split; [rewrite Wd; exact (proj1 De)|split; [exact Ri|exact Oi]]]]].
Qed.
