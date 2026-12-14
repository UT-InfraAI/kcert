(** * The index setup of one thread
    Every thread computes the index [output] of its warp's output and whether
    the source has that output. If it does, the thread ends with all values
    that the serial source holds when it computes this output. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeTypes RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep AccessEvents Trace I32Subgroup.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PrefixExecution phases.PhaseRun phases.SegmentRun phases.SegmentFold phases.ScalarSteps
  integer.SubgroupSourceExecution integer.SubgroupSourceCaptures integer.SubgroupCapturedAddress integer.SubgroupOutputObservation
  integer.I32SubgroupEpilogue warpexchange.CodeTransport.
From Kcert.Forms Require Import row_scan_stage.StagedSteps warp_exchange.SubgroupBody warp_exchange.SubgroupSteps.
Import ListNotations.
Open Scope Z_scope.

Local Notation index value:=(ScalarBinding (Bits Index value)).
Local Notation i32 value:=(ScalarBinding (Bits (Integer W32) value)).
Local Notation flag value:=(ScalarBinding (Bits (Integer W1) (flag_value value))).
Local Notation modulus:=(scalar_modulus Index64 Index).

(** ** Straight-line facts *)
Lemma wsh_apart : forall ids,ct_apart ids []=true.
Proof. induction ids as [|id ids IH];[reflexivity|exact IH]. Qed.
Lemma wsh_flow : forall views code later,ct_flow views [] code=Some later -> later=[].
Proof.
  induction code as [|instruction code IH];intros later Flow;cbn [ct_flow] in Flow;[injection Flow as <-;reflexivity|].
  assert (Step:forall next,ct_flow_instruction views [] instruction=Some next -> next=[]).
  { intros next Found;destruct instruction;cbn [ct_flow_instruction] in Found;try discriminate;rewrite wsh_apart in Found.
    - injection Found as <-;reflexivity.
    - destruct (ct_memb _ _);[injection Found as <-;reflexivity|discriminate].
    - injection Found as <-;reflexivity. }
  destruct (ct_flow_instruction views [] instruction) as [next|];[|discriminate];rewrite (Step _ eq_refl) in Flow;exact (IH _ Flow).
Qed.
Lemma wsh_chain_flow : forall views code known,wsb_chainb known code=true -> ct_flow views [] code=Some [].
Proof.
  induction code as [|instruction code IH];intros known Chain;[reflexivity|].
  cbn [wsb_chainb] in Chain;destruct instruction as [id operation operands| | | | | | | | | | |];try discriminate.
  destruct operands as [|a [|b [|]]];try discriminate;apply Bool.andb_true_iff in Chain as [_ Rest].
  cbn [ct_flow ct_flow_instruction];rewrite wsh_apart;exact (IH _ Rest).
Qed.
Lemma wsh_chain_app : forall first second known,wsb_chainb known (first++second)=true -> wsb_chainb known first=true /\
  exists known,wsb_chainb known second=true.
Proof.
  induction first as [|instruction first IH];intros second known Chain;[split;[reflexivity|exists known;exact Chain]|].
  cbn [wsb_chainb app] in Chain |- *;destruct instruction as [id operation operands| | | | | | | | | | |];try discriminate.
  destruct operands as [|a [|b [|]]];try discriminate;apply Bool.andb_true_iff in Chain as [Head Rest].
  destruct (IH _ _ Rest) as [First Second];split;[rewrite Head;exact First|exact Second].
Qed.
Lemma wsh_range : forall value,0<=normalize_bits Index64 Index value<modulus.
Proof. intros value;apply Z.mod_pos_bound;reflexivity. Qed.
Lemma wsh_make : forall value,0<=value<modulus -> make_bits Index64 Index value=Bits Index value.
Proof. intros value Range;unfold make_bits,normalize_bits;rewrite Z.mod_small by exact Range;reflexivity. Qed.

(** Every index constant of the root prefix is bound to an index. *)
Lemma wsh_constants : forall context code env local,eval_pure_prefix Index64 context code env=Returned local ->
  forall id,In id (flat_map (fun instruction=>match instruction with
    | ScalarInstruction id {|scalar_instruction:=Constant _;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|} []=>[id] | _=>[] end) code) ->
  exists value,local id=Some (index value) /\ 0<=value<modulus.
Proof.
  intros context;induction code as [|instruction code IH];intros env local Run id Member;[destruct Member|].
  cbn [eval_pure_prefix] in Run;destruct (eval_pure_instruction Index64 context instruction env) as [middle| | | |] eqn:Step;
    cbn [bind_execution] in Run;try discriminate.
  cbn [flat_map] in Member;apply in_app_or in Member as [Member|Member];[|exact (IH _ _ Run _ Member)].
  destruct instruction as [result operation operands| | | | | | | | | | |];try contradiction.
  destruct operation as [code_ types ty properties];destruct code_ as [value| | | | |];try contradiction;destruct types;try contradiction.
  destruct ty;try contradiction;destruct properties;try contradiction;destruct operands;try contradiction;destruct Member as [<-|[]].
  exists (normalize_bits Index64 Index value);split;[|apply wsh_range].
  eapply pure_prefix_preserves_existing;[exact Run|].
  unfold eval_pure_instruction in Step;destruct (check_execution_context Index64 context);cbn [lookup_scalars bind_execution] in Step;try discriminate.
  destruct (eval_scalar Index64 _ []) as [found| | | |] eqn:Eval;cbn [bind_execution] in Step;try discriminate.
  assert (Value:found=make_bits Index64 Index value).
  { unfold eval_scalar in Eval;destruct (validate_scalar_operation _ _);[|discriminate];cbn in Eval;injection Eval as <-;reflexivity. }
  subst found;unfold bind_fresh in Step;destruct (env result);[discriminate|];injection Step as <-;rewrite Nat.eqb_refl;reflexivity.
Qed.

Lemma wsh_cons : forall cfg context expected types instruction code env memory next more P,
  code_run Index64 cfg context expected types [instruction] env memory [None] next memory ->
  (exists after,code_run Index64 cfg context expected types code next memory more after memory /\ P after) ->
  exists after:runtime_environment,code_run Index64 cfg context expected types (instruction::code) env memory (None::more) after memory /\ P after.
Proof.
  intros cfg context expected types instruction code env memory next more P First [after [Rest Holds]];exists after;split;[|exact Holds].
  exact (code_run_app _ _ _ _ _ [instruction] code _ _ [None] _ _ _ _ _ First Rest).
Qed.

Lemma wsh_step : forall cfg context memory expected types start known env id operation operands arguments value code more P,
  check_execution_context Index64 context=Returned tt ->
  wst_extends start known env -> ~In id (map fst known) -> start id=None ->
  lookup_scalars env operands=Returned arguments -> eval_scalar Index64 operation arguments=Returned value ->
  (forall next,wst_extends start ((id,ScalarBinding value)::known) next ->
    exists after,code_run Index64 cfg context expected types code next memory more after memory /\ P after) ->
  exists after:runtime_environment,
    code_run Index64 cfg context expected types (ScalarInstruction id operation operands::code) env memory (None::more) after memory /\ P after.
Proof.
  intros cfg context memory expected types start known env id operation operands arguments value code more P Checked Extends New Open Lookup Eval Rest.
  destruct (wst_scalar cfg context Checked memory expected types _ _ _ _ _ _ _ _ Extends New Open Lookup Eval) as [next [Run Next]].
  exact (wsh_cons _ _ _ _ _ _ _ _ _ _ _ Run (Rest _ Next)).
Qed.

Section Head.
Variable syntax:subgroup_source_syntax.
Variable base:nat.
Variable cfg:byte_memory_config.
Variable source_context:thread_execution_context.
Hypothesis source_checked:check_execution_context Index64 source_context=Returned tt.
Variable limits:launch_limits.
Variable launch:launch_context.
Local Notation context:=(PhysicalContext limits launch).
Hypothesis checked:check_execution_context Index64 context=Returned tt.
Hypothesis width:launch_index_width limits=Index64.
Variable memory:byte_memory.
Hypothesis global:forall id allocation,memory id=Some allocation -> allocation_domain allocation=GlobalDomain.
Variable forbidden:nat.
Variable views:list nat.
Variables entry root native:runtime_environment.
Hypothesis root_run:eval_pure_prefix Index64 source_context (source_root_prefix syntax) entry=Returned root.
Hypothesis root_pure:forallb pure_prefix_instruction (source_root_prefix syntax)=true.
Hypothesis row_pure:forallb pure_prefix_instruction (source_row_prefix syntax)=true.
Hypothesis column_pure:forallb pure_prefix_instruction (source_column_prefix syntax)=true.
Hypothesis root_flow:exists later,ct_flow views [] (source_root_prefix syntax)=Some later.
Hypothesis chain:wsb_chainb (source_group syntax::source_column syntax::wsb_index_constants syntax)
  (source_row_prefix syntax++source_column_prefix syntax)=true.
Hypothesis outer:NoDup (wsb_outer syntax).
Hypothesis outer_far:forall id,In id (wsb_outer syntax) -> id<>source_group syntax /\ id<>source_column syntax /\ (id<base \/ base+24<id)%nat.
Hypothesis group_far:(source_group syntax<base \/ base+24<source_group syntax)%nat.
Hypothesis column_far:(source_column syntax<base \/ base+24<source_column syntax)%nat.
Hypothesis group_column:source_group syntax<>source_column syntax.
Hypothesis outer_open:forall id,In id (wsb_outer syntax) -> native id=None.
Hypothesis group_open:native (source_group syntax)=None.
Hypothesis column_open:native (source_column syntax)=None.
Hypothesis own_open:forall id,(base<=id<=base+24)%nat -> native id=None.
Hypothesis related:forall id value,entry id=Some value -> native id=Some value.
Hypothesis readable:ct_views forbidden views native.
Variables block thread groups columns:Z.
Variable output:nat.
Hypothesis block_value:gpu_identity_value launch GpuBlockId AxisX=block.
Hypothesis thread_value:gpu_identity_value launch GpuThreadId AxisX=thread.
Hypothesis block_range:0<=block<2147483648.
Hypothesis thread_range:0<=thread<128.
Hypothesis position:Z.of_nat output=block*4+thread/32.
Hypothesis groups_range:0<=groups<modulus.
Hypothesis columns_range:0<columns<modulus.
Hypothesis active_range:groups*columns<modulus.
Hypothesis root_groups:root (source_groups syntax)=Some (index groups).
Hypothesis root_columns:root (source_columns syntax)=Some (index columns).
Definition wsh_active := Z.of_nat output<?groups*columns.

Local Notation run code env steps after:=(code_run Index64 cfg context ReturnExit [] code env memory steps after memory).

Lemma wsh_related_old : forall first second,(forall id value,first id=Some value -> second id=Some value) -> ct_related 0 [] first second.
Proof. intros first second Old;constructor;[intros id value Found _;exact (Old _ _ Found)|intros id []]. Qed.
Lemma wsh_outer_parts : NoDup (flat_map ct_defines (source_root_prefix syntax)) /\
  NoDup (flat_map ct_defines (source_row_prefix syntax++source_column_prefix syntax)) /\
  forall id,In id (flat_map ct_defines (source_root_prefix syntax)) -> ~In id (flat_map ct_defines (source_row_prefix syntax++source_column_prefix syntax)).
Proof.
  unfold wsb_outer in outer;rewrite flat_map_app in outer;split;[exact (NoDup_app_remove_r _ _ outer)|split;[exact (NoDup_app_remove_l _ _ outer)|]].
  exact (NoDup_app_disjoint _ _ outer).
Qed.

(** A pure prefix of the source runs natively from any environment with at least its values. *)
Lemma wsh_pure : forall code first local second,forallb pure_prefix_instruction code=true -> ct_flow views [] code=Some [] ->
  eval_pure_prefix Index64 source_context code first=Returned local -> NoDup (flat_map ct_defines code) ->
  (forall id,In id (flat_map ct_defines code) -> second id=None) -> (forall id value,first id=Some value -> second id=Some value) ->
  ct_views forbidden views second -> exists steps after,run code second steps after /\
    (forall id value,local id=Some value -> after id=Some value) /\ ct_views forbidden views after /\ ct_reads forbidden steps /\
    forall id,~In id (flat_map ct_defines code) -> after id=second id.
Proof.
  intros code first local second Pure Flow Run Distinct Open Old Views.
  pose proof (subgroup_pure_prefix_run _ _ cfg _ _ _ memory source_checked Pure Run) as Prefix.
  destruct (ct_run cfg source_context context memory memory forbidden (fun id _=>eq_refl) checked global 0 views code _ ReturnExit []
    _ _ _ _ _ _ _ Flow Distinct Open (wsh_related_old _ _ Old) Views Prefix) as [_ [steps [after [Code [Related [After [Reads Frame]]]]]]].
  exists steps,after;split;[exact Code|split;[intros id value Found;exact (ct_same _ _ _ _ Related _ _ Found (fun x=>x))|auto]].
Qed.

Definition wsh_known : list (nat*runtime_binding) := [
  (source_column syntax,index (Z.of_nat output mod columns));(source_group syntax,index (Z.of_nat output/columns));
  (wsb_inbounds base,flag wsh_active);(wsb_active base,index (groups*columns));(wsb_output base,index (Z.of_nat output));
  (wsb_blockbase base,index (block*4));(wsb_lane base,index (thread mod 32));(wsb_warp base,index (thread/32));
  (wsb_tid base,index thread);(wsb_bid base,index block);(wsb_zero base,i32 0);(wsb_c4 base,index 4);(wsb_c32 base,index 32)].

Local Ltac known := repeat (first [left;reflexivity|right]).
Local Ltac newid := cbn [map fst In];unfold wsb_c32,wsb_c4,wsb_zero,wsb_bid,wsb_tid,wsb_warp,wsb_lane,wsb_blockbase,wsb_output,wsb_active,wsb_inbounds;lia.
Local Ltac step result E := eapply wsh_step with (value:=result);[exact checked|exact E|newid| | | |clear E;intros ? E].

Lemma wsh_setup : forall start,(forall id value,root id=Some value -> start id=Some value) ->
  start (source_group syntax)=None -> start (source_column syntax)=None -> (forall id,(base<=id<=base+24)%nat -> start id=None) ->
  exists after,run (wsb_setup base syntax) start (repeat None 13) after /\ wst_extends start wsh_known after.
Proof.
  intros start Old Group Column Own;pose proof (wst_extends_refl start) as E.
  assert (Size:modulus=18446744073709551616) by reflexivity.
  assert (Warp:0<=thread/32<4) by (split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
  assert (Lane:0<=thread mod 32<32) by (apply Z.mod_pos_bound;lia).
  assert (Active:0<=groups*columns) by nia.
  pose proof (Old _ _ root_groups) as Groups;pose proof (Old _ _ root_columns) as Columns.
  unfold wsb_setup;cbn [repeat].
  step (Bits Index 32) E;[apply Own;unfold wsb_c32;lia|reflexivity|apply eval_index_constant;lia|].
  step (Bits Index 4) E;[apply Own;unfold wsb_c4;lia|reflexivity|apply eval_index_constant;lia|].
  step (Bits (Integer W32) 0) E;[apply Own;unfold wsb_zero;lia|reflexivity|reflexivity|].
  destruct (wst_extends_bind _ _ _ (wsb_bid base) (index block) E ltac:(newid) (Own (wsb_bid base) ltac:(unfold wsb_bid;lia))) as [a [A EA]];clear E.
  refine (wsh_cons _ _ _ _ _ _ _ _ a _ _ _ _).
  { apply code_run_single;intros rest;apply (segment_query_value cfg limits launch checked width) with (value:=block);[exact block_value|exact A]. }
  destruct (wst_extends_bind _ _ _ (wsb_tid base) (index thread) EA ltac:(newid) (Own (wsb_tid base) ltac:(unfold wsb_tid;lia))) as [b [B E]];clear EA.
  refine (wsh_cons _ _ _ _ _ _ _ _ b _ _ _ _).
  { apply code_run_single;intros rest;apply (segment_query_value cfg limits launch checked width) with (value:=thread);[exact thread_value|exact B]. }
  clear A B.
  step (Bits Index (thread/32)) E;[apply Own;unfold wsb_warp;lia|eapply lookup_scalars_two;apply (proj1 (proj2 E));known|apply wst_eval_divide;lia|].
  step (Bits Index (thread mod 32)) E;[apply Own;unfold wsb_lane;lia|eapply lookup_scalars_two;apply (proj1 (proj2 E));known|apply wst_eval_remainder;lia|].
  step (Bits Index (block*4)) E;[apply Own;unfold wsb_blockbase;lia|eapply lookup_scalars_two;apply (proj1 (proj2 E));known|apply eval_index_multiply;lia|].
  step (Bits Index (Z.of_nat output)) E;[apply Own;unfold wsb_output;lia|eapply lookup_scalars_two;apply (proj1 (proj2 E));known|
    rewrite position;apply eval_index_add;lia|].
  step (Bits Index (groups*columns)) E;[apply Own;unfold wsb_active;lia|
    eapply lookup_scalars_two;eapply wst_extends_old;[exact E|exact Groups|exact E|exact Columns]|apply eval_index_multiply;lia|].
  step (Bits (Integer W1) (flag_value wsh_active)) E;[apply Own;unfold wsb_inbounds;lia|
    eapply lookup_scalars_two;apply (proj1 (proj2 E));known|apply eval_index_below;lia|].
  step (Bits Index (Z.of_nat output/columns)) E;[exact Group|
    eapply lookup_scalars_two;[apply (proj1 (proj2 E));known|eapply wst_extends_old;[exact E|exact Columns]]|apply wst_eval_divide;lia|].
  step (Bits Index (Z.of_nat output mod columns)) E;[exact Column|
    eapply lookup_scalars_two;[apply (proj1 (proj2 E));known|eapply wst_extends_old;[exact E|exact Columns]]|apply wst_eval_remainder;lia|].
  eexists;split;[apply code_run_nil|exact E].
Qed.

Definition wsh_at env := env (wsb_c32 base)=Some (index 32) /\ env (wsb_zero base)=Some (i32 0) /\
  env (wsb_lane base)=Some (index (thread mod 32)) /\ env (wsb_inbounds base)=Some (flag wsh_active).
Theorem wsh_head : exists steps after,run (wsb_head base syntax) native steps after /\ ct_reads forbidden steps /\ ct_views forbidden views after /\
  (forall id value,root id=Some value -> after id=Some value) /\ wsh_at after /\
  (forall id,~In id (wsb_outer syntax) -> id<>source_group syntax -> id<>source_column syntax -> ~(base<=id<=base+10)%nat -> after id=native id) /\
  (wsh_active=true -> forall parent,subgroup_output_parent syntax source_context root columns output=Returned parent ->
    forall id value,parent id=Some value -> after id=Some value).
Proof.
  destruct wsh_outer_parts as [RootDistinct [LaterDistinct Apart]],root_flow as [later RootFlow].
  pose proof (wsh_flow _ _ _ RootFlow) as Empty;subst later.
  assert (RootIn:forall id,In id (flat_map ct_defines (source_root_prefix syntax)) -> In id (wsb_outer syntax))
    by (intros id Member;unfold wsb_outer;rewrite flat_map_app;apply in_or_app;auto).
  assert (LaterIn:forall id,In id (flat_map ct_defines (source_row_prefix syntax++source_column_prefix syntax)) -> In id (wsb_outer syntax))
    by (intros id Member;unfold wsb_outer;rewrite flat_map_app;apply in_or_app;auto).
  destruct (wsh_pure _ _ _ native root_pure RootFlow root_run RootDistinct (fun id Member=>outer_open _ (RootIn _ Member)) related readable)
    as [first [start [Root [Old [Views [Reads Frame]]]]]].
  assert (Kept:forall id,~In id (wsb_outer syntax) -> start id=native id) by (intros id Out;apply Frame;intros Member;exact (Out (RootIn _ Member))).
  destruct (wsh_setup start Old) as [middle [Setup Extends]].
  { rewrite Kept;[exact group_open|intros Member;destruct (outer_far _ Member) as [Far _];exact (Far eq_refl)]. }
  { rewrite Kept;[exact column_open|intros Member;destruct (outer_far _ Member) as [_ [Far _]];exact (Far eq_refl)]. }
  { intros id Range;rewrite Kept;[exact (own_open _ Range)|intros Member;destruct (outer_far _ Member) as [_ [_ Far]];lia]. }
  assert (MiddleOld:forall id value,start id=Some value -> middle id=Some value) by (intros id value Found;exact (wst_extends_old _ _ _ _ _ Extends Found)).
  assert (MiddleViews:ct_views forbidden views middle).
  { intros id Member;destruct (Views id Member) as [binding [Found Far]];exists binding;split;[exact (MiddleOld _ _ Found)|exact Far]. }
  assert (KnownIds:forall id,In id (map fst wsh_known) -> id=source_group syntax \/ id=source_column syntax \/ (base<=id<=base+10)%nat).
  { intros id Member;cbn [map fst wsh_known In] in Member.
    unfold wsb_c32,wsb_c4,wsb_zero,wsb_bid,wsb_tid,wsb_warp,wsb_lane,wsb_blockbase,wsb_output,wsb_active,wsb_inbounds in Member;lia. }
  destruct Extends as [Outside [Known _]].
  assert (LaterOpen:forall id,In id (flat_map ct_defines (source_row_prefix syntax++source_column_prefix syntax)) -> middle id=None).
  { intros id Member;pose proof (LaterIn _ Member) as Outer;destruct (outer_far _ Outer) as [G [C O]].
    rewrite Outside by (intros Bad;destruct (KnownIds _ Bad) as [?|[?|?]];[auto|auto|lia]).
    rewrite Frame by (intros Bad;exact (Apart _ Bad Member));exact (outer_open _ Outer). }
  assert (Tail:exists steps after,run (source_row_prefix syntax++source_column_prefix syntax) middle steps after /\ ct_reads forbidden steps /\
    (forall id,~In id (flat_map ct_defines (source_row_prefix syntax++source_column_prefix syntax)) -> after id=middle id) /\
    (wsh_active=true -> forall parent,subgroup_output_parent syntax source_context root columns output=Returned parent ->
      forall id value,parent id=Some value -> after id=Some value)).
  { assert (Plain:exists steps after,run (source_row_prefix syntax++source_column_prefix syntax) middle steps after /\ ct_reads forbidden steps /\
      (forall id,~In id (flat_map ct_defines (source_row_prefix syntax++source_column_prefix syntax)) -> after id=middle id)).
    { destruct (wst_chain cfg context checked memory _ ReturnExit [] _ middle chain LaterDistinct LaterOpen) as [steps [after [Code [Silent Same]]]].
      - intros id [<-|[<-|Member]].
        + exists (Z.of_nat output/columns);split;[apply Known;right;left;reflexivity|].
          split;[apply Z.div_pos;lia|apply Z.le_lt_trans with (Z.of_nat output);[apply Z.div_le_upper_bound;nia|]].
          change modulus with 18446744073709551616;pose proof (Z.div_le_upper_bound thread 32 4 ltac:(lia) ltac:(lia));lia.
        + exists (Z.of_nat output mod columns);split;[apply Known;left;reflexivity|].
          pose proof (Z.mod_pos_bound (Z.of_nat output) columns ltac:(lia));lia.
        + destruct (wsh_constants _ _ _ _ root_run _ Member) as [value [Found Range]];exists value;split;[exact (MiddleOld _ _ (Old _ _ Found))|exact Range].
      - exists steps,after;split;[exact Code|split;[intros event Member;rewrite Silent in Member;destruct Member|exact Same]]. }
    destruct (subgroup_output_parent syntax source_context root columns output) as [parent| | | |] eqn:Parent;
      try (destruct Plain as [steps [after [Code [Quiet Same]]]];exists steps,after;split;[exact Code|split;[exact Quiet|split;[exact Same|intros _ other Bad;discriminate]]]).
    unfold subgroup_output_parent,subgroup_parent_capture,subgroup_source_capture in Parent.
    assert (OutputRange:0<=Z.of_nat output<modulus).
    { change modulus with 18446744073709551616;pose proof (Z.div_le_upper_bound thread 32 4 ltac:(lia) ltac:(lia));lia. }
    rewrite (wsh_make (Z.of_nat output/columns)),(wsh_make (Z.of_nat output mod columns)) in Parent;
      [|pose proof (Z.mod_pos_bound (Z.of_nat output) columns ltac:(lia));lia|
        split;[apply Z.div_pos;lia|apply Z.le_lt_trans with (Z.of_nat output);[apply Z.div_le_upper_bound;nia|lia]]].
    destruct (bind_fresh root (source_group syntax) _) as [entered| | | |] eqn:Enter;cbn [bind_execution] in Parent;try discriminate.
    destruct (eval_pure_prefix Index64 source_context (source_row_prefix syntax) entered) as [row| | | |] eqn:Row;cbn [bind_execution] in Parent;try discriminate.
    destruct (bind_fresh row (source_column syntax) _) as [placed| | | |] eqn:Place;cbn [bind_execution] in Parent;try discriminate.
    destruct (wsh_chain_app _ _ _ chain) as [RowChain [known ColumnChain]].
    rewrite flat_map_app in LaterDistinct,LaterOpen.
    assert (Bound:forall (first second local:runtime_environment) id value,(forall other found,first other=Some found -> second other=Some found) ->
      second id=Some value -> bind_fresh first id value=Returned local -> forall other found,local other=Some found -> second other=Some found).
    { intros a b local id value Incl Has Bind other found Found;unfold bind_fresh in Bind;destruct (a id);[discriminate|];injection Bind as <-.
      destruct (Nat.eqb_spec other id) as [->|_];[injection Found as <-;exact Has|exact (Incl _ _ Found)]. }
    destruct (wsh_pure _ _ _ middle row_pure (wsh_chain_flow views _ _ RowChain) Row (NoDup_app_remove_r _ _ LaterDistinct)
      (fun id Member=>LaterOpen _ (in_or_app _ _ _ (or_introl Member)))
      (Bound root middle entered (source_group syntax) (index (Z.of_nat output/columns)) (fun other found Found=>MiddleOld _ _ (Old _ _ Found)) (Known _ _ (or_intror (or_introl eq_refl))) Enter) MiddleViews)
      as [one [rowed [RowCode [RowOld [RowViews [RowReads RowFrame]]]]]].
    assert (ColumnNew:~In (source_column syntax) (flat_map ct_defines (source_row_prefix syntax))).
    { intros Member;destruct (outer_far (source_column syntax)) as [_ [Far _]];[apply LaterIn;rewrite flat_map_app;apply in_or_app;auto|exact (Far eq_refl)]. }
    destruct (wsh_pure _ _ _ rowed column_pure (wsh_chain_flow views _ _ ColumnChain) Parent (NoDup_app_remove_l _ _ LaterDistinct))
      as [two [after [ColumnCode [ColumnOld [ColumnViews [ColumnReads ColumnFrame]]]]]].
    { intros id Member;rewrite RowFrame;[apply LaterOpen;apply in_or_app;auto|].
      intros Bad;exact (NoDup_app_disjoint _ _ LaterDistinct _ Bad Member). }
    { refine (Bound row rowed placed (source_column syntax) _ RowOld _ Place);rewrite RowFrame by exact ColumnNew;apply Known;left;reflexivity. }
    { exact RowViews. }
    exists (one++two),after;split;[exact (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ RowCode ColumnCode)|split;[|split]].
    - intros event Member;rewrite run_events_app in Member;apply in_app_or in Member as [Member|Member];[exact (RowReads _ Member)|exact (ColumnReads _ Member)].
    - intros id Out;rewrite flat_map_app,in_app_iff in Out;rewrite ColumnFrame,RowFrame by tauto;reflexivity.
    - intros _ other Same;injection Same as <-;exact ColumnOld. }
  destruct Tail as [last [after [Code [Quiet [Same Parent]]]]].
  assert (Final:forall id value,middle id=Some value -> after id=Some value).
  { intros id value Found;rewrite Same;[exact Found|intros Bad;rewrite (LaterOpen _ Bad) in Found;discriminate]. }
  exists (first++repeat None 13++last),after;split;[|split;[|split;[|split;[|split;[|split]]]]].
  - exact (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Root (code_run_app _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Setup Code)).
  - intros event Member;rewrite !run_events_app in Member;apply in_app_or in Member as [Member|Member];[exact (Reads _ Member)|].
    apply in_app_or in Member as [[]|Member];exact (Quiet _ Member).
  - intros id Member;destruct (MiddleViews id Member) as [binding [Found Far]];exists binding;split;[exact (Final _ _ Found)|exact Far].
  - intros id value Found;exact (Final _ _ (MiddleOld _ _ (Old _ _ Found))).
  - repeat split;apply Final,Known;known.
  - intros id Out Group Column Own;rewrite Same by (intros Bad;exact (Out (LaterIn _ Bad))).
    rewrite Outside by (intros Bad;destruct (KnownIds _ Bad) as [?|[?|?]];auto);exact (Kept _ Out).
  - exact Parent.
Qed.
End Head.
