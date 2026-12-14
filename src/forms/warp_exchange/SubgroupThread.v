(** * One thread of the subgroup warp program
    [wsx_thread] runs the whole body of one thread when exchange [k] returns
    the word [a k]. The thread reaches every exchange with a known word, reads
    outside the output, and stores at most once. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeTypes RuntimeBinding Structured StructuredIR NormalizedDeclarations.
From Kcert.Spec.ir Require PipelineProgram.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace I32Subgroup.
From Kcert.Analyses Require Import prefix.PurePrefix phases.PhaseRun phases.SegmentRun phases.SegmentFold phases.ScalarSteps
  execution.StridedReductionIteration grid.RnnSourceRun integer.SubgroupSourceExecution integer.SubgroupNativeRecipe integer.NormalizedI32Subgroup
  integer.SourceI32Fold integer.I32SubgroupEpilogue integer.I32SubgroupExecution integer.I32SubgroupRefinement integer.SubgroupOutputObservation
  warpexchange.CodeTransport warpexchange.WarpFill.
From Kcert.Forms Require Import row_scan_stage.StagedThread row_scan_stage.StagedControl warp_exchange.SubgroupBody warp_exchange.SubgroupSource
  warp_exchange.SubgroupSteps warp_exchange.SubgroupFold warp_exchange.SubgroupHead warp_exchange.SubgroupTail.
Import ListNotations.
Open Scope Z_scope.

Local Notation index value:=(ScalarBinding (Bits Index value)).
Local Notation i32 value:=(ScalarBinding (Bits (Integer W32) value)).
Local Notation flag value:=(ScalarBinding (Bits (Integer W1) (flag_value value))).
Local Notation modulus:=(scalar_modulus Index64 Index).

Definition wsb_views recipe := filter (fun id=>negb (Nat.eqb id (epi_output (source_epilogue (subgroup_recipe_source recipe)))))
  (map fst (wsb_parameters recipe)).

(** ** What the check says about the identifiers *)
Record wsx_ids base recipe code next later : Prop := {
  ids_word:wsb_word_code (subgroup_recipe_source recipe)=Some (code,next);
  ids_word_flow:ct_flow (wsb_views recipe) [source_carry (subgroup_recipe_source recipe)] code=Some later;
  ids_yield:In next later;
  ids_root_flow:exists later,ct_flow (wsb_views recipe) [] (source_root_prefix (subgroup_recipe_source recipe))=Some later;
  ids_epilogue_flow:exists later,ct_flow (wsb_views recipe) [] (subgroup_epilogue_prefix (source_epilogue (subgroup_recipe_source recipe)))=Some later;
  ids_chain:wsb_chainb (source_group (subgroup_recipe_source recipe)::source_column (subgroup_recipe_source recipe)::wsb_index_constants (subgroup_recipe_source recipe))
    (source_row_prefix (subgroup_recipe_source recipe)++source_column_prefix (subgroup_recipe_source recipe))=true;
  ids_words:NoDup (source_induction (subgroup_recipe_source recipe)::source_carry (subgroup_recipe_source recipe)::flat_map ct_defines code);
  ids_words_far:forall id,In id (source_induction (subgroup_recipe_source recipe)::source_carry (subgroup_recipe_source recipe)::flat_map ct_defines code) ->
    ~In id (map fst (wsb_parameters recipe)) /\ ~In id (wsb_outer (subgroup_recipe_source recipe)) /\ id<>source_group (subgroup_recipe_source recipe) /\
    id<>source_column (subgroup_recipe_source recipe) /\ (id<base \/ base+24<id)%nat;
  ids_outer:NoDup (wsb_outer (subgroup_recipe_source recipe));
  ids_outer_far:forall id,In id (wsb_outer (subgroup_recipe_source recipe)) -> ~In id (map fst (wsb_parameters recipe)) /\
    id<>source_group (subgroup_recipe_source recipe) /\ id<>source_column (subgroup_recipe_source recipe) /\ (id<base \/ base+24<id)%nat;
  ids_group:~In (source_group (subgroup_recipe_source recipe)) (map fst (wsb_parameters recipe)) /\
    source_group (subgroup_recipe_source recipe)<>source_column (subgroup_recipe_source recipe) /\
    (source_group (subgroup_recipe_source recipe)<base \/ base+24<source_group (subgroup_recipe_source recipe))%nat;
  ids_column:~In (source_column (subgroup_recipe_source recipe)) (map fst (wsb_parameters recipe)) /\
    (source_column (subgroup_recipe_source recipe)<base \/ base+24<source_column (subgroup_recipe_source recipe))%nat;
  ids_own:forall id,(base<=id<=base+24)%nat -> ~In id (map fst (wsb_parameters recipe));
  ids_epilogue:NoDup (wsb_epilogue_ids (subgroup_recipe_source recipe));
  ids_epilogue_far:forall id,In id (wsb_epilogue_ids (subgroup_recipe_source recipe)) -> ~In id (map fst (wsb_parameters recipe)) /\
    ~In id (wsb_outer (subgroup_recipe_source recipe)) /\ id<>source_group (subgroup_recipe_source recipe) /\
    id<>source_column (subgroup_recipe_source recipe) /\ (id<base \/ base+24<id)%nat;
}.
Lemma wsb_own_spec : forall base id,In id (wsb_own base) <-> (base<=id<=base+24)%nat.
Proof.
  intros base id;unfold wsb_own;rewrite in_map_iff;split.
  - intros [k [<- Member]];apply in_seq in Member;lia.
  - intros Range;exists (id-base)%nat;split;[lia|apply in_seq;lia].
Qed.
Lemma wsx_ids_checked : forall base recipe,wsb_syntaxb base recipe=true -> exists code next later,wsx_ids base recipe code next later.
Proof.
  intros base recipe Checked;unfold wsb_syntaxb in Checked;fold (wsb_views recipe) in Checked.
  set (syntax:=subgroup_recipe_source recipe) in *;destruct (wsb_word_code syntax) as [[code next]|] eqn:Word;[|discriminate].
  repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as [[[[[All Words] Far] Chain] Flow] Straight].
  destruct (ct_flow (wsb_views recipe) [source_carry syntax] code) as [later|] eqn:WordFlow;[|discriminate].
  destruct (ct_flow (wsb_views recipe) [] (source_root_prefix syntax)) as [one|] eqn:One;[|discriminate].
  destruct (ct_flow (wsb_views recipe) [] (subgroup_epilogue_prefix _)) as [two|] eqn:Two;[|discriminate].
  apply PipelineProgram.nodup_natb_sound in All,Words;rewrite forallb_forall in Far;apply ct_memb_spec in Flow.
  pose proof (NoDup_app_disjoint _ _ All) as Parameters;apply NoDup_app_remove_l in All.
  pose proof (NoDup_app_disjoint _ _ All) as Outer;pose proof (NoDup_app_remove_r _ _ All) as OuterDistinct;apply NoDup_app_remove_l in All.
  apply NoDup_cons_iff in All as [Group All];apply NoDup_cons_iff in All as [Column All].
  pose proof (NoDup_app_disjoint _ _ All) as Own;apply NoDup_app_remove_l in All.
  assert (OwnFar:forall id,~In id (wsb_own base) -> (id<base \/ base+24<id)%nat) by (intros id Out;rewrite wsb_own_spec in Out;lia).
  exists code,next,later;constructor;fold syntax;try assumption;try (eexists;eassumption).
  - intros id Member;specialize (Far _ Member);apply Bool.negb_true_iff in Far.
    assert (Out:~In id (map fst (wsb_parameters recipe)++wsb_outer syntax++source_group syntax::source_column syntax::wsb_own base))
      by (intros Bad;apply ct_memb_spec in Bad;congruence).
    rewrite !in_app_iff in Out;cbn [In] in Out;repeat split;try (intros Bad;apply Out;auto;fail).
    apply OwnFar;tauto.
  - intros id Member;pose proof (Outer _ Member) as Out;cbn [In] in Out;rewrite in_app_iff in Out;repeat split.
    + intros Bad;exact (Parameters _ Bad (in_or_app _ _ _ (or_introl Member))).
    + intros ->;apply Out;auto.
    + intros ->;apply Out;auto.
    + apply OwnFar;tauto.
  - split;[|split].
    + intros Bad;apply (Parameters _ Bad);apply in_or_app;right;left;reflexivity.
    + intros Same;apply Group;left;symmetry;exact Same.
    + apply OwnFar;intros Bad;apply Group;right;apply in_or_app;auto.
  - split;[|apply OwnFar;intros Bad;apply Column,in_or_app;auto].
    intros Bad;apply (Parameters _ Bad);apply in_or_app;right;right;left;reflexivity.
  - intros id Range Bad;apply wsb_own_spec in Range;apply (Parameters _ Bad);apply in_or_app;right;right;right;apply in_or_app;auto.
  - intros id Member;repeat split.
    + intros Bad;apply (Parameters _ Bad);apply in_or_app;right;right;right;apply in_or_app;auto.
    + intros Bad;apply (Outer _ Bad);right;right;apply in_or_app;auto.
    + intros ->;apply Group;right;apply in_or_app;auto.
    + intros ->;apply Column,in_or_app;auto.
    + apply OwnFar;intros Bad;exact (Own _ Bad Member).
Qed.

Lemma wsx_fold_range : forall terms carry,0<=subgroup_i32_fold terms carry<subgroup_i32_modulus.
Proof. induction terms as [|term terms IH];intros carry;[apply Z.mod_pos_bound;reflexivity|exact (IH _)]. Qed.

Section Thread.
Variable plan:i32_subgroup_plan.
Variable recipe:subgroup_native_recipe.
Variable cfg:byte_memory_config.
Variable source_context:thread_execution_context.
Hypothesis source_checked:check_execution_context Index64 source_context=Returned tt.
Variables entry root:runtime_environment.
Variable snapshot:byte_memory.
Variable view:memref_descriptor.
Variable base:nat.
Local Notation syntax:=(subgroup_recipe_source recipe).
Local Notation ids:=(source_epilogue syntax).
Local Notation forbidden:=(view_allocation view).
Local Notation count:=(wso_count plan).
Local Notation columns:=(subgroup_column_count plan).
Hypothesis syntax_checked:wsb_syntaxb base recipe=true.
Hypothesis global:forall id allocation,snapshot id=Some allocation -> allocation_domain allocation=GlobalDomain.
Hypothesis flat:view_element view=Store32 /\ view_offset view=0 /\ view_strides view=[1].
Hypothesis closed:forall id,~In id (map fst (wsb_parameters recipe)) -> entry id=None.
Hypothesis readable:ct_views forbidden (wsb_views recipe) entry.
Hypothesis root_run:eval_pure_prefix Index64 source_context (source_root_prefix syntax) entry=Returned root.
Hypothesis root_pure:forallb pure_prefix_instruction (source_root_prefix syntax)=true.
Hypothesis row_pure:forallb pure_prefix_instruction (source_row_prefix syntax)=true.
Hypothesis column_pure:forallb pure_prefix_instruction (source_column_prefix syntax)=true.
Variable groups:Z.
Variable initial:Z.
Hypothesis groups_range:0<=groups<modulus.
Hypothesis columns_range:0<columns<modulus.
Hypothesis active_range:groups*columns<modulus.
Hypothesis count_range:Z.of_nat count+32<scalar_half Index64 Index.
Hypothesis initial_range:0<=initial<subgroup_i32_modulus.
Hypothesis root_zero:root (source_zero syntax)=Some (index 0).
Hypothesis root_groups:root (source_groups syntax)=Some (index groups).
Hypothesis root_columns:root (source_columns syntax)=Some (index columns).
Hypothesis root_count:root (source_count syntax)=Some (index (Z.of_nat count)).
Hypothesis root_initial:root (source_initial syntax)=Some (i32 initial).
Hypothesis root_output:root (epi_output ids)=Some (FloatingMemrefBinding Binary32 view).

Variable limits:launch_limits.
Variable launch:launch_context.
Local Notation context:=(PhysicalContext limits launch).
Hypothesis checked:check_execution_context Index64 context=Returned tt.
Hypothesis width:launch_index_width limits=Index64.
Variables block thread:Z.
Variable output:nat.
Hypothesis block_value:gpu_identity_value launch GpuBlockId AxisX=block.
Hypothesis thread_value:gpu_identity_value launch GpuThreadId AxisX=thread.
Hypothesis block_range:0<=block<2147483648.
Hypothesis thread_range:0<=thread<128.
Hypothesis position:Z.of_nat output=block*4+thread/32.
Local Notation active:=(wsh_active groups columns output).
Hypothesis source:active=true -> wso_output plan recipe cfg source_context root snapshot view output.

(** The partial sum of a lane. A warp without an output adds zeros. *)
Definition wsx_partial lane := if active then subgroup_partials (subgroup_source_indices count) (wso_term plan recipe cfg source_context root snapshot output) lane else 0.
Local Notation lane:=(Z.to_nat (thread mod 32)).
Variable a:nat->Z.
Hypothesis answers:forall k,0<=a k<subgroup_i32_modulus.
Local Notation word:=(wsx_word a (wsx_partial lane)).
Local Notation writer:=(active && (thread mod 32=?0)).
Hypothesis total:writer=true -> subgroup_i32_add (word 5%nat) initial=wso_total plan recipe cfg source_context root snapshot output.

Lemma wsx_partial_range : forall lane,0<=wsx_partial lane<subgroup_i32_modulus.
Proof.
  intros lane;clear;unfold wsx_partial,subgroup_partials;destruct active;[apply wsx_fold_range|split;reflexivity||lia].
Qed.

Definition wsx_code := wsb_head base syntax++[wsb_fold base syntax]++flat_map (wsx_round base a) (seq 0 5)++wsb_tail base syntax.
Definition wsx_body := fold_right RegionDo (RegionEnd ReturnExit []) wsx_code.
Local Notation run control steps after final:=(phase_run Index64 cfg context control snapshot steps after final).
Definition wsx_events steps := exists reads,(forall read,In read reads -> event_mode read=ReadAccess /\ event_allocation read<>forbidden) /\
  if writer then exists event,run_events steps=reads++[event] /\ wsx_write plan recipe cfg source_context root snapshot view output event else run_events steps=reads.

Lemma wsx_fold_run : forall env,wsh_at base thread groups columns output env -> ct_views forbidden (wsb_views recipe) env ->
  (forall id value,root id=Some value -> env id=Some value) -> (forall id,(base+11<=id<=base+24)%nat -> env id=None) ->
  (forall code next later,wsx_ids base recipe code next later -> forall id,In id (source_induction syntax::source_carry syntax::flat_map ct_defines code) -> env id=None) ->
  (active=true -> forall parent,subgroup_output_parent syntax source_context root columns output=Returned parent -> forall id value,parent id=Some value -> env id=Some value) ->
  exists steps,code_run Index64 cfg context ReturnExit [] [wsb_fold base syntax] env snapshot steps
    (extend env (wsb_partial base) (i32 (wsx_partial lane))) snapshot /\ ct_reads forbidden steps.
Proof.
  intros env [C32 [Zero [Lane Inbounds]]] Views Old Own Words Parents.
  destruct (wsx_ids_checked _ _ syntax_checked) as [code [next [later Ids]]].
  assert (Small:0<=thread mod 32<32) by (apply Z.mod_pos_bound;lia).
  assert (Branch:exists steps branch yielded,segment_run Index64 cfg context YieldExit [wsb_i32]
      (if active then RegionDo (wsb_for base syntax) (RegionEnd YieldExit [wsb_folded base]) else RegionEnd YieldExit [wsb_zero base]) env snapshot
      steps (RegionEnd YieldExit [yielded]) branch snapshot /\ branch yielded=Some (i32 (wsx_partial lane)) /\ ct_reads forbidden steps).
  { pose proof (wsx_partial_range lane) as PartialRange;unfold wsx_partial in PartialRange |- *;destruct active eqn:Active.
    - destruct (source eq_refl) as [before [parent [Frame [Parent [Iterations _]]]]].
      destruct (wsf_loop syntax cfg source_context context source_checked checked before snapshot forbidden (proj1 Frame) global (wsb_views recipe) code next later
        (ids_word _ _ _ _ _ Ids) (ids_word_flow _ _ _ _ _ Ids) (ids_yield _ _ _ _ _ Ids) (ids_words _ _ _ _ _ Ids) parent env (Parents eq_refl _ Parent) Views
        (Words _ _ _ Ids) count (wso_term plan recipe cfg source_context root snapshot output) Iterations count_range [wsb_folded base]
        (RegionEnd YieldExit [wsb_folded base]) YieldExit [wsb_i32] count lane 0 ltac:(lia) ltac:(split;reflexivity||lia)) as [steps [Loop Reads]].
      rewrite subgroup_source_loop_indices in Loop by lia;rewrite Z2Nat.id in Loop by lia.
      fold (subgroup_partials (subgroup_source_indices count) (wso_term plan recipe cfg source_context root snapshot output) lane) in Loop.
      set (value:=subgroup_partials _ _ lane) in *.
      exists (None::steps),(extend env (wsb_folded base) (i32 value)),(wsb_folded base);split;[|split;[unfold extend;rewrite Nat.eqb_refl;reflexivity|exact Reads]].
      assert (Half:scalar_half Index64 Index=9223372036854775808) by reflexivity.
      unfold wsb_for;eapply segment_for;[exact checked|unfold lookup_scalar;rewrite Lane;reflexivity|unfold lookup_scalar;rewrite (Old _ _ root_count);reflexivity|
        unfold lookup_scalar;rewrite C32;reflexivity|cbn [lookup_bindings];rewrite Zero;reflexivity|reflexivity| |reflexivity|reflexivity| |].
      + cbn [scalar_arguments_check];rewrite !value_wfb_index by (change modulus with 18446744073709551616;lia);reflexivity.
      + rewrite !rs_signed_small by lia;exact Loop.
      + cbn [bind_runtime_values];rewrite bind_fresh_extend by (apply Own;unfold wsb_folded;lia);reflexivity.
    - exists [],env,(wsb_zero base);split;[apply segment_refl|split;[exact Zero|intros event []]]. }
  destruct Branch as [steps [branch [yielded [Run [Value Reads]]]]].
  exists (None::steps++[None]);split.
  - apply code_run_single;intros rest;unfold wsb_fold;eapply segment_choice;[exact checked|exact Inbounds|exact Run|exact Value| |apply Own;unfold wsb_partial;lia].
    exact (proj1 (proj1 (Bool.andb_true_iff _ _) (wsf_types _ (wsx_partial_range lane)))).
  - intros event Member;apply Reads;change (None::steps++[None]) with ([None]++steps++[None]) in Member;rewrite !run_events_app in Member.
    cbn in Member;rewrite app_nil_r in Member;exact Member.
Qed.

(** The code after the rounds, from an environment [env] that holds the last word. *)
Lemma wsx_tail_run : forall env,env (wsb_lane base)=Some (index (thread mod 32)) -> env (wsb_inbounds base)=Some (flag active) ->
  (forall id value,root id=Some value -> env id=Some value) -> env (wsb_sum base 5)=Some (i32 (word 5%nat)) -> ct_views forbidden (wsb_views recipe) env ->
  env (wsb_writer base)=None -> env (wsb_go base)=None -> (forall id,In id (wsb_epilogue_ids syntax) -> env id=None) ->
  (active=true -> forall parent,subgroup_output_parent syntax source_context root columns output=Returned parent -> forall id value,parent id=Some value -> env id=Some value) ->
  exists steps after final,code_run Index64 cfg context ReturnExit [] (wsb_tail base syntax) env snapshot steps after final /\ wsx_events steps.
Proof.
  intros env Lane Inbounds Old Sum Views Writer Go Epilogue Parents.
  destruct (wsx_ids_checked _ _ syntax_checked) as [code [next [later Ids]]].
  assert (Small:0<=thread mod 32<32) by (apply Z.mod_pos_bound;lia).
  destruct (wst_scalar cfg context checked snapshot ReturnExit [] env [] env (wsb_writer base) wsb_index_equal [wsb_lane base;source_zero syntax] _ _
    (wst_extends_refl env) (fun x=>x) Writer (lookup_scalars_two _ _ _ _ _ Lane (Old _ _ root_zero))
    (wst_eval_equal (thread mod 32) 0 ltac:(change modulus with 18446744073709551616;lia) ltac:(split;reflexivity||lia))) as [one [First E]].
  assert (GoNew:~In (wsb_go base) (map fst [(wsb_writer base,flag (thread mod 32=?0))])) by (cbn;unfold wsb_go,wsb_writer;lia).
  destruct (wst_scalar cfg context checked snapshot ReturnExit [] env _ one (wsb_go base) flag_both [wsb_inbounds base;wsb_writer base] _ _
    E GoNew Go (lookup_scalars_two _ _ _ _ _ (wst_extends_old _ _ _ _ _ E Inbounds) (proj1 (proj2 E) _ _ (or_introl eq_refl)))
    (eval_flag_both active (thread mod 32=?0))) as [two [Second E2]].
  assert (Branch:exists steps after final,segment_run Index64 cfg context YieldExit [] (if writer then wsb_store base syntax else RegionEnd YieldExit [])
    two snapshot steps (RegionEnd YieldExit []) after final /\ wsx_events steps).
  { unfold wsx_events;destruct writer eqn:Write.
    - apply Bool.andb_true_iff in Write as [Active _];destruct (source Active) as [before [parent [Frame [Parent [_ Last]]]]].
      destruct (wsx_store plan recipe cfg source_context context checked root snapshot view global flat (wsb_views recipe) (ids_epilogue_flow _ _ _ _ _ Ids)
        (ids_epilogue _ _ _ _ _ Ids) base output parent before Frame Last two
        (fun id value Found=>wst_extends_old _ _ _ _ _ E2 (Parents Active _ Parent _ _ Found))) with (left:=word 5%nat) (right:=initial)
        as [steps [reads [event [local [final [Run [Events [Written Reads]]]]]]]].
      + intros id Member;destruct (Views id Member) as [binding [Found Far]];exists binding;split;[exact (wst_extends_old _ _ _ _ _ E2 Found)|exact Far].
      + intros id Member;destruct (ids_epilogue_far _ _ _ _ _ Ids _ Member) as [_ [_ [_ [_ Far]]]];rewrite (proj1 E2);[exact (Epilogue _ Member)|].
        cbn;unfold wsb_go,wsb_writer;lia.
      + exact (wst_extends_old _ _ _ _ _ E2 (Old _ _ root_output)).
      + exact (wst_extends_old _ _ _ _ _ E2 Sum).
      + exact (wst_extends_old _ _ _ _ _ E2 (Old _ _ root_initial)).
      + apply wsx_word_range,wsx_partial_range.
      + exact initial_range.
      + exact (total eq_refl).
      + exists steps,local,final;split;[exact Run|exists reads;split;[exact Reads|exists event;auto]].
    - exists [],two,snapshot;split;[apply segment_refl|exists [];split;[intros read []|reflexivity]]. }
  destruct Branch as [steps [after [final [Run Events]]]].
  exists ([None]++[None]++None::steps++[None]),two,final;split.
  - unfold wsb_tail;refine (code_run_app _ _ _ _ _ [_] _ _ _ _ _ _ _ _ _ First (code_run_app _ _ _ _ _ [_] [_] _ _ _ _ _ _ _ _ Second _)).
    apply code_run_single;intros rest;eapply segment_guard;[exact checked|apply (proj1 (proj2 E2));left;reflexivity|exact Run].
  - assert (Same:run_events ([None]++[None]++None::steps++[None])=run_events steps).
    { change ([None]++[None]++None::steps++[None]) with ([None;None;None]++steps++[None]);rewrite !run_events_app;cbn;apply app_nil_r. }
    unfold wsx_events;rewrite Same;exact Events.
Qed.

Definition wsx_arrival steps k := exists first rest env next,steps=first++rest /\
  run (ThreadRunning ReturnExit [] wsx_body entry FinishThread) first
    (ThreadRunning ReturnExit [] (RegionDo (ScalarInstruction (wsb_peer base k) (wf_constant (a k)) []) next) env FinishThread) snapshot /\
  env (wsb_sum base k)=Some (i32 (word k)).
Theorem wsx_thread : exists steps final,run (ThreadRunning ReturnExit [] wsx_body entry FinishThread) steps ThreadFinished final /\
  (forall k,(k<5)%nat -> wsx_arrival steps k) /\ wsx_events steps.
Proof.
  destruct (wsx_ids_checked _ _ syntax_checked) as [code [next [later Ids]]].
  destruct (ids_group _ _ _ _ _ Ids) as [GroupFree [GroupColumn GroupFar]],(ids_column _ _ _ _ _ Ids) as [ColumnFree ColumnFar].
  destruct (wsh_head syntax base cfg source_context source_checked limits launch checked width snapshot global forbidden (wsb_views recipe) entry root entry
    root_run root_pure row_pure column_pure (ids_root_flow _ _ _ _ _ Ids) (ids_chain _ _ _ _ _ Ids) (ids_outer _ _ _ _ _ Ids)
    (fun id Member=>proj2 (ids_outer_far _ _ _ _ _ Ids id Member)) GroupFar ColumnFar GroupColumn
    (fun id Member=>closed _ (proj1 (ids_outer_far _ _ _ _ _ Ids id Member))) (closed _ GroupFree) (closed _ ColumnFree)
    (fun id Range=>closed _ (ids_own _ _ _ _ _ Ids id Range)) (fun id value Found=>Found) readable block thread groups columns output
    block_value thread_value block_range thread_range position groups_range columns_range active_range root_groups root_columns)
    as [head [env [Head [HeadReads [Views [Old [At [Frame Parents]]]]]]]].
  assert (OwnOpen:forall id,(base+11<=id<=base+24)%nat -> env id=None).
  { intros id Range;rewrite Frame;[apply closed,(ids_own _ _ _ _ _ Ids);lia| | | |lia].
    - intros Bad;destruct (ids_outer_far _ _ _ _ _ Ids _ Bad) as [_ [_ [_ Far]]];lia.
    - intros ->;lia.
    - intros ->;lia. }
  assert (WordsOpen:forall code next later,wsx_ids base recipe code next later ->
    forall id,In id (source_induction syntax::source_carry syntax::flat_map ct_defines code) -> env id=None).
  { intros c n l I id Member;destruct (ids_words_far _ _ _ _ _ I _ Member) as [Free [Outer [Group [Column Far]]]].
    rewrite Frame;[exact (closed _ Free)|exact Outer|exact Group|exact Column|lia]. }
  destruct (wsx_fold_run env At Views Old OwnOpen WordsOpen Parents) as [fold [Fold FoldReads]].
  set (start:=extend env (wsb_partial base) (i32 (wsx_partial lane))) in *.
  assert (Partial:start (wsb_partial base)=Some (i32 (wsx_partial lane))) by (unfold start,extend;rewrite Nat.eqb_refl;reflexivity).
  assert (Same:forall id,id<>wsb_partial base -> start id=env id) by (intros id Other;unfold start,extend;destruct (Nat.eqb_spec id (wsb_partial base));[contradiction|reflexivity]).
  assert (Open:forall id,(base+15<=id<=base+24)%nat -> start id=None) by (intros id Range;rewrite Same by (unfold wsb_partial;lia);apply OwnOpen;lia).
  pose proof (wsx_rounds_run base cfg context checked snapshot a answers (wsx_partial lane) (wsx_partial_range lane) start Partial Open) as Rounds.
  set (envs:=wsx_env base a (wsx_partial lane) start) in *.
  assert (Last:forall id,(id<base+15 \/ base+24<id)%nat -> id<>wsb_partial base -> envs 5%nat id=env id).
  { intros id Far Other;unfold envs;rewrite wsx_env_old by lia;exact (Same _ Other). }
  assert (Kept:forall id value,env id=Some value -> envs 5%nat id=Some value).
  { intros id value Found;rewrite Last;[exact Found| |intros ->;rewrite OwnOpen in Found by (unfold wsb_partial;lia);discriminate].
    destruct (le_lt_dec (base+15) id);[destruct (le_lt_dec id (base+24));[rewrite OwnOpen in Found by lia;discriminate|lia]|lia]. }
  destruct At as [_ [_ [Lane Inbounds]]].
  destruct (wsx_tail_run (envs 5%nat)) as [tail [after [final [Tail Events]]]].
  { exact (Kept _ _ Lane). }
  { exact (Kept _ _ Inbounds). }
  { intros id value Found;exact (Kept _ _ (Old _ _ Found)). }
  { exact (wsx_env_sum base a (wsx_partial lane) start Partial 5). }
  { intros id Member;destruct (Views id Member) as [binding [Found Far]];exists binding;split;[exact (Kept _ _ Found)|exact Far]. }
  { rewrite Last by (unfold wsb_writer,wsb_partial;lia);apply OwnOpen;unfold wsb_writer;lia. }
  { rewrite Last by (unfold wsb_go,wsb_partial;lia);apply OwnOpen;unfold wsb_go;lia. }
  { intros id Member;destruct (ids_epilogue_far _ _ _ _ _ Ids _ Member) as [Free [Outer [Group [Column Far]]]].
    rewrite Last by (unfold wsb_partial;lia);rewrite Frame;[exact (closed _ Free)|exact Outer|exact Group|exact Column|lia]. }
  { intros Active parent Parent id value Found;exact (Kept _ _ (Parents Active _ Parent _ _ Found)). }
  pose proof (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Head Fold) as Early.
  pose proof (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Early (Rounds 5%nat _ _ (le_n 5))) as Middle.
  pose proof (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Middle Tail) as Whole.
  exists ((((head++fold)++wsx_steps 5)++tail)++[None]),final;split;[|split].
  - unfold wsx_body,wsx_code;rewrite !app_assoc;apply phase_run_app;eexists _,_;split;[exact (Whole _ FinishThread)|].
    econstructor;[unfold step_thread;rewrite checked;reflexivity|reflexivity|constructor].
  - intros k Small;pose proof (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Early (Rounds k ReturnExit [] ltac:(lia))) as Arrive.
    assert (Split:forall A (f:nat->list A),flat_map f (seq 0 5)=flat_map f (seq 0 k)++f k++flat_map f (seq (S k) (4-k))).
    { intros A f;replace 5%nat with (k+S (4-k))%nat by lia;rewrite seq_app,flat_map_app;reflexivity. }
    exists ((head++fold)++wsx_steps k),([None;None]++flat_map (fun _=>[None;None]) (seq (S k) (4-k))++tail++[None]),(envs k).
    eexists;split;[unfold wsx_steps;rewrite (Split _ (fun _=>[None;None]));rewrite <-!app_assoc;reflexivity|split].
    + unfold wsx_body,wsx_code;rewrite (Split _ (wsx_round base a)).
      replace (wsb_head base syntax++[wsb_fold base syntax]++(flat_map (wsx_round base a) (seq 0 k)++wsx_round base a k++flat_map (wsx_round base a) (seq (S k) (4-k)))++wsb_tail base syntax)
        with (((wsb_head base syntax++[wsb_fold base syntax])++flat_map (wsx_round base a) (seq 0 k))++
          (wsx_round base a k++flat_map (wsx_round base a) (seq (S k) (4-k))++wsb_tail base syntax)) by (rewrite <-!app_assoc;reflexivity).
      rewrite fold_right_app;exact (Arrive _ FinishThread).
    + exact (wsx_env_sum base a (wsx_partial lane) start Partial k).
  - destruct Events as [reads [Reads Events]];exists (run_events (head++fold)++reads);split.
    + intros read Member;apply in_app_or in Member as [Member|Member];[|exact (Reads _ Member)].
      rewrite run_events_app in Member;apply in_app_or in Member as [Member|Member];[exact (HeadReads _ Member)|exact (FoldReads _ Member)].
    + assert (All:run_events ((((head++fold)++wsx_steps 5)++tail)++[None])=run_events (head++fold)++run_events tail).
      { rewrite (run_events_app _ [None]),(run_events_app _ tail),(run_events_app _ (wsx_steps 5)),wsx_silent;cbn;rewrite !app_nil_r;reflexivity. }
      rewrite All;destruct writer;[destruct Events as [event [Events Written]];exists event;split;[rewrite Events,app_assoc;reflexivity|exact Written]|
        rewrite Events;reflexivity].
Qed.
End Thread.
