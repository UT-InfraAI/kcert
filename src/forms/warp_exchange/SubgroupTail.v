(** * The butterfly rounds and the store of one thread
    [a k] is the word that exchange [k] returns to the thread. The rounds add
    the five words to the thread's partial sum. Lane 0 of a warp with an output
    then repeats the epilogue of the serial source and stores once. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeTypes RuntimeBinding RuntimeMemory FloatingBits FloatingValue
  Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence AddressBinding LaunchContext ThreadStep AccessEvents Trace
  OperationalReplay I32Subgroup.
From Kcert.Analyses Require Import prefix.PrefixExecution phases.PhaseRun phases.SegmentRun phases.SegmentFold phases.ScalarSteps
  integer.SubgroupSourceExecution integer.SubgroupNativeRecipe integer.NormalizedI32Subgroup integer.SourceI32Fold integer.I32SubgroupEpilogue
  warpexchange.CodeTransport warpexchange.WarpFill.
From Kcert.Forms Require Import row_scan_stage.StagedThread row_scan_stage.StagedControl warp_exchange.SubgroupBody warp_exchange.SubgroupSource
  warp_exchange.SubgroupSteps warp_exchange.SubgroupFold warp_exchange.SubgroupHead.
Import ListNotations.
Open Scope Z_scope.

Local Notation index value:=(ScalarBinding (Bits Index value)).
Local Notation i32 value:=(ScalarBinding (Bits (Integer W32) value)).
Local Notation flag value:=(ScalarBinding (Bits (Integer W1) (flag_value value))).

(** ** Rounds *)
Section Rounds.
Variable base:nat.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis checked:check_execution_context Index64 context=Returned tt.
Variable memory:byte_memory.
Variable a:nat->Z.
Hypothesis answers:forall k,0<=a k<subgroup_i32_modulus.
Variable partial:Z.
Hypothesis partial_range:0<=partial<subgroup_i32_modulus.
Variable start:runtime_environment.
Hypothesis start_partial:start (wsb_partial base)=Some (i32 partial).
Hypothesis start_open:forall id,(base+15<=id<=base+24)%nat -> start id=None.

Definition wsx_round k := [ScalarInstruction (wsb_peer base k) (wf_constant (a k)) [];wsb_add base k].
Fixpoint wsx_word k := match k with O=>partial | S earlier=>subgroup_i32_add (wsx_word earlier) (a earlier) end.
Fixpoint wsx_env k : runtime_environment := match k with O=>start
  | S earlier=>extend (extend (wsx_env earlier) (wsb_peer base earlier) (i32 (a earlier))) (wsb_sum base (S earlier)) (i32 (wsx_word (S earlier))) end.
Definition wsx_steps k : list (option byte_access_event) := flat_map (fun _=>[None;None]) (seq 0 k).

Lemma wsx_word_range : forall k,0<=wsx_word k<subgroup_i32_modulus.
Proof. destruct k;[exact partial_range|apply wsf_add_range]. Qed.
Lemma wsx_env_sum : forall k,wsx_env k (wsb_sum base k)=Some (i32 (wsx_word k)).
Proof. destruct k;[exact start_partial|cbn [wsx_env];unfold extend;rewrite Nat.eqb_refl;reflexivity]. Qed.
Lemma wsx_env_old : forall k id,(id<base+15 \/ (base+15+k<=id /\ id<base+20) \/ base+20+k<=id)%nat -> (k<=5)%nat -> wsx_env k id=start id.
Proof.
  induction k as [|k IH];intros id Far Small;[reflexivity|cbn [wsx_env];unfold extend,wsb_sum,wsb_peer].
  destruct (Nat.eqb_spec id (base+(20+k)));[lia|destruct (Nat.eqb_spec id (base+(15+k)));[lia|apply IH;lia]].
Qed.
Lemma wsx_round_run : forall k expected types,(k<5)%nat ->
  code_run Index64 cfg context expected types (wsx_round k) (wsx_env k) memory [None;None] (wsx_env (S k)) memory.
Proof.
  intros k expected types Small;refine (code_run_app _ _ _ _ _ [_] [_] _ _ [None] _ _ [None] _ _ _ _);apply code_run_single;intros rest.
  - eapply segment_scalar;[exact checked|reflexivity|apply wst_eval_word,answers|].
    apply bind_fresh_extend;rewrite wsx_env_old by (unfold wsb_peer;lia);apply start_open;unfold wsb_peer;lia.
  - eapply segment_scalar;[exact checked|eapply lookup_scalars_two| |].
    + unfold extend;destruct (Nat.eqb_spec (wsb_sum base k) (wsb_peer base k)) as [Same|_];[|apply wsx_env_sum].
      unfold wsb_sum,wsb_peer,wsb_partial in Same;destruct k;lia.
    + unfold extend;rewrite Nat.eqb_refl;reflexivity.
    + apply wst_eval_word_add;[apply wsx_word_range|apply answers].
    + apply bind_fresh_extend;unfold extend,wsb_sum,wsb_peer;destruct (Nat.eqb_spec (base+(20+k)) (base+(15+k)));[lia|].
      rewrite wsx_env_old by lia;apply start_open;lia.
Qed.
Lemma wsx_rounds_run : forall k expected types,(k<=5)%nat ->
  code_run Index64 cfg context expected types (flat_map wsx_round (seq 0 k)) start memory (wsx_steps k) (wsx_env k) memory.
Proof.
  induction k as [|k IH];intros expected types Small;[apply code_run_nil|].
  unfold wsx_steps;rewrite seq_S,!flat_map_app;eapply code_run_app;[apply IH;lia|].
  cbn [flat_map];rewrite !app_nil_r;apply wsx_round_run;lia.
Qed.
Lemma wsx_silent : forall k,run_events (wsx_steps k)=[].
Proof. intros k;unfold wsx_steps;induction (seq 0 k) as [|x l IH];[reflexivity|exact IH]. Qed.
End Rounds.

(** ** The store *)
Lemma wsx_traced_store : forall cfg owner other before memory view position raw final,
  view_element view=Store32 -> view_offset view=0 -> view_strides view=[1] -> memory_headers_equal before memory ->
  (forall allocation,memory (view_allocation view)=Some allocation -> allocation_domain allocation=GlobalDomain) ->
  eval_runtime_memref_store Index64 cfg owner before (FloatingMemrefBinding Binary32 view) [Bits Index position]
    (FloatingBinding (FloatBits Binary32 raw))=Returned final ->
  exists last event,traced_runtime_memref_store Index64 cfg other memory (FloatingMemrefBinding Binary32 view) [Bits Index position]
    (FloatingBinding (FloatBits Binary32 raw))=Returned (last,event) /\ event_mode event=WriteAccess /\
    event_allocation event=view_allocation view /\ event_offset event=4*position /\
    event_bytes event=encode_integer (config_byte_order cfg) Store32 raw.
Proof.
  intros cfg owner other before memory view position raw final Width Offset Strides Headers Global Store.
  destruct (traced_runtime_store_exists _ _ _ _ _ _ _ _ Store) as [event Traced].
  pose proof (traced_runtime_memref_store_replay _ _ _ _ _ _ _ _ _ _ Traced Headers) as Here;clear Store Traced.
  unfold traced_runtime_memref_store in Here |- *;cbn [runtime_view_layout] in Here |- *.
  destruct (runtime_view_check _);[|discriminate].
  unfold runtime_store_value in Here |- *;destruct (floating_format_eqb Binary32 Binary32 && floating_raw_validb Binary32 raw);[|discriminate].
  cbn [bind_execution] in Here |- *;unfold traced_memref_store,eval_memref_store in Here |- *.
  destruct (admit_descriptor Index64 cfg memory view) as [[]| | | |];cbn [bind_execution] in Here |- *;try discriminate.
  destruct (resolve_memref_access Index64 view [Bits Index position]) as [address| | | |] eqn:Resolve;cbn [bind_execution] in Here |- *;try discriminate.
  assert (Address:address=4*position).
  { unfold resolve_memref_access in Resolve;destruct (decode_indices Index64 [Bits Index position]) as [indices|] eqn:Indices;[|discriminate].
    assert (Same:indices=[position]) by (cbn [decode_indices] in Indices;destruct (value_wfb Index64 (Bits Index position));
      [injection Indices as <-;reflexivity|discriminate]).
    subst indices;destruct (indices_check _ _);[|discriminate];destruct (nonnegative_indexb _ _);[|discriminate].
    injection Resolve as <-;unfold memref_byte_offset;rewrite Width,Offset,Strides;cbn [storage_bytes dot_indices];ring. }
  subst address;rewrite Width in Here |- *;unfold eval_byte_store in Here |- *.
  destruct (scalar_type_eqb _ _ && value_wfb _ _);[|discriminate].
  destruct (memory (view_allocation view)) as [allocation|] eqn:Found;[|discriminate].
  destruct (allocation_validb cfg allocation);[|discriminate].
  assert (Owner:byte_access_check cfg owner WriteAccess allocation (4*position) Store32=byte_access_check cfg other WriteAccess allocation (4*position) Store32)
    by (unfold byte_access_check;rewrite (Global _ eq_refl);reflexivity).
  rewrite Owner in Here;destruct (byte_access_check cfg other _ _ _ _);[|discriminate].
  unfold record_store;rewrite Found;cbn [bind_execution];eexists _,_;repeat split;reflexivity.
Qed.

Section Tail.
Variable plan:i32_subgroup_plan.
Variable recipe:subgroup_native_recipe.
Variable cfg:byte_memory_config.
Variables source_context context:thread_execution_context.
Hypothesis checked:check_execution_context Index64 context=Returned tt.
Variable root:runtime_environment.
Variable snapshot:byte_memory.
Variable view:memref_descriptor.
Local Notation syntax:=(subgroup_recipe_source recipe).
Local Notation ids:=(source_epilogue syntax).
Local Notation forbidden:=(view_allocation view).
Hypothesis global:forall id allocation,snapshot id=Some allocation -> allocation_domain allocation=GlobalDomain.
Hypothesis flat:view_element view=Store32 /\ view_offset view=0 /\ view_strides view=[1].
Variable views:list nat.
Hypothesis epilogue_flow:exists later,ct_flow views [] (subgroup_epilogue_prefix ids)=Some later.
Hypothesis epilogue_distinct:NoDup (wsb_epilogue_ids syntax).
Variable base:nat.
Hypothesis epilogue_far:forall id,In id (wsb_epilogue_ids syntax) -> (id<base \/ base+24<id)%nat.
Variable output:nat.
Variable parent:runtime_environment.
Variable before:byte_memory.
Hypothesis frame:wso_frame snapshot view before.
Hypothesis epilogue:wso_epilogue plan recipe cfg source_context root snapshot view output parent before.
Variable env:runtime_environment.
Hypothesis related:forall id value,parent id=Some value -> env id=Some value.
Hypothesis readable:ct_views forbidden views env.
Hypothesis open:forall id,In id (wsb_epilogue_ids syntax) -> env id=None.
Hypothesis output_view:env (epi_output ids)=Some (FloatingMemrefBinding Binary32 view).
Variables left right:Z.
Hypothesis left_value:env (wsb_sum base 5)=Some (i32 left).
Hypothesis right_value:env (source_initial syntax)=Some (i32 right).
Hypothesis left_range:0<=left<subgroup_i32_modulus.
Hypothesis right_range:0<=right<subgroup_i32_modulus.
Hypothesis total:subgroup_i32_add left right=wso_total plan recipe cfg source_context root snapshot output.

Lemma wsx_headers : memory_headers_equal before snapshot.
Proof.
  destruct frame as [Same [a [b [A [B Header]]]]];intros id;destruct (Nat.eq_dec id forbidden) as [->|Other];[rewrite A,B;cbn;rewrite Header;reflexivity|].
  rewrite (Same _ Other);reflexivity.
Qed.

Definition wsx_write event := event_mode event=WriteAccess /\ event_allocation event=forbidden /\ event_offset event=4*Z.of_nat output /\
  event_bytes event=wso_payload plan recipe cfg source_context root snapshot output.
Theorem wsx_store : exists steps reads event local final,
  segment_run Index64 cfg context YieldExit [] (wsb_store base syntax) env snapshot steps (RegionEnd YieldExit []) local final /\
  run_events steps=reads++[event] /\ wsx_write event /\ forall read,In read reads -> event_mode read=ReadAccess /\ event_allocation read<>forbidden.
Proof.
  destruct epilogue as [after [fuel [remaining [local [raw [allocation [final [Bind [Prefix [Value [Raw [Place [Payload [Present Store]]]]]]]]]]]]]].
  unfold wsb_epilogue_ids in epilogue_distinct,open;apply NoDup_cons_iff in epilogue_distinct as [New Distinct].
  cbn [bind_runtime_values] in Bind;destruct (bind_fresh parent (source_sum syntax) _) as [bound| | | |] eqn:Bound;cbn [bind_execution] in Bind;try discriminate.
  injection Bind as ->.
  assert (Start:ct_related 0 [] parent env) by (constructor;[intros id value Found _;exact (related _ _ Found)|intros id []]).
  destruct (ct_bind _ _ _ _ _ _ _ Start (open _ (or_introl eq_refl)) Bound) as [native [NativeBind Related]].
  destruct epilogue_flow as [later Flow].
  assert (Open:forall id,In id (flat_map ct_defines (subgroup_epilogue_prefix ids)) -> native id=None).
  { intros id Member;rewrite (ct_bind_frame _ _ _ _ NativeBind);[exact (open _ (or_intror Member))|intros [<-|[]];exact (New Member)]. }
  destruct (ct_run cfg source_context context before snapshot forbidden (proj1 frame) checked global 0 views _ fuel YieldExit [] _ _ _ _ _ _ _
    Flow Distinct Open Related (ct_views_bind _ _ _ _ _ _ readable NativeBind) Prefix) as [_ [steps [last [Code [Same [_ [Reads Frame]]]]]]].
  pose proof (wsh_flow _ _ _ Flow) as Later;subst later;destruct flat as [Width [Offset Strides]].
  destruct (wsx_traced_store cfg (execution_access_context source_context) (execution_access_context context) before snapshot view (Z.of_nat output) raw final
    Width Offset Strides wsx_headers (global _) Store) as [written [event [Traced [Mode [Allocation [Where Bytes]]]]]].
  assert (View:last (epi_output ids)=Some (FloatingMemrefBinding Binary32 view)).
  { rewrite Frame,(ct_bind_frame _ _ _ _ NativeBind);[exact output_view| |].
    - intros [Bad|[]];rewrite <-Bad,(open _ (or_introl eq_refl)) in output_view;discriminate.
    - intros Bad;rewrite (open _ (or_intror Bad)) in output_view;discriminate. }
  pose proof (ct_same _ _ _ _ Same _ _ Value (fun x=>x)) as NativeValue;pose proof (ct_same _ _ _ _ Same _ _ Place (fun x=>x)) as NativePlace.
  exists ([None]++steps++[Some event]),(run_events steps),event,last,written;split;[|split;[|split;[|exact Reads]]].
  - unfold wsb_store,subgroup_epilogue_region;eapply segment_trans;[|eapply segment_trans;[exact (Code _)|]].
    + eapply segment_scalar;[exact checked|exact (lookup_scalars_two _ _ _ _ _ left_value right_value)|exact (wst_eval_word_add _ _ left_range right_range)|].
      rewrite total;exact NativeBind.
    + apply segment_primitive;[reflexivity|exact checked| |].
      * unfold eval_instruction_in_context;rewrite checked;cbn [bind_execution].
        unfold lookup_runtime_view;rewrite View;cbn [bind_execution];unfold lookup_binding;rewrite NativeValue;cbn [bind_execution lookup_scalars].
        rewrite NativePlace;cbn [bind_execution];unfold eval_runtime_memref_store,erase_access;rewrite Traced;reflexivity.
      * intros continuation;cbn [thread_access];unfold lookup_runtime_view;rewrite View;cbn [bind_execution];
          unfold lookup_binding;rewrite NativeValue;cbn [bind_execution lookup_scalars].
        rewrite NativePlace;cbn [bind_execution];rewrite Traced;reflexivity.
  - rewrite !run_events_app;reflexivity.
  - split;[exact Mode|split;[exact Allocation|split;[exact Where|rewrite Payload;exact Bytes]]].
Qed.
End Tail.
