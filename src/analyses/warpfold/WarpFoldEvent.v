(** One output: the source column body writes exactly the warp payload of
    its lane folds at the output's four-byte cell. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR StaticStructured FloatingValue RuntimeMemory NormalizedPrimitive.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref.
From Kcert.Analyses.prefix Require Import PrefixExecution PurePrefix PurePrefixCorrespondence.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames StructuredBindingFrame IterationFootprints.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport ReadonlyAllocationLocalTransport.
From Kcert.Analyses.vector Require Import Fp16LoadRunExecution.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution SubgroupSourceCaptures I32SubgroupMemory I32SubgroupEpilogue.
From Kcert.Analyses.warpfold Require Import WarpFoldValues WarpFoldComponent WarpFoldBindings WarpFoldSyntax WarpFoldFold
 WarpFoldIteration WarpFoldFoldRun WarpFoldTail WarpFoldTailRun.
Import ListNotations.
Open Scope Z_scope.

Section Event.
Variable syntax:warp_fold_syntax.
Variable families shared size:nat.
Variable captures:list(nat*Z).
Variable trees epilogue:list structured_instruction.
Variable roots:list nat.
Variable out_base:nat.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable snapshot:byte_memory.

Record wf_source_facts:Prop:={
 wfs_fold:wf_fold_facts syntax families shared size captures;
 wfs_tail:wf_tail_facts syntax families trees epilogue roots;
 wfs_roots:NoDup roots;
 wfs_results:List.length(wf_results syntax)=(wf_lanes*families)%nat;
 wfs_initial:List.length(wf_initial syntax)=(wf_lanes*families)%nat;
 wfs_seeds:forall lane position,(lane<wf_lanes)%nat->In position(wf_positions families lane)->
  nth position(wf_initial syntax)0%nat=nth(wf_lanes*(position/wf_lanes))(wf_initial syntax)0%nat;
 wfs_value:In(wf_value syntax)(runtime_prefix_result_ids epilogue) \/In(wf_value syntax)roots;
 wfs_index:exists operation,In(ScalarInstruction(wf_index syntax)operation[out_base;wf_column syntax])epilogue /\
  scalar_instruction operation=Binary Add /\scalar_result operation=Index;
 wfs_index_result:In(wf_index syntax)(runtime_prefix_result_ids epilogue);
 wfs_base_roots:~In out_base roots /\~In(wf_column syntax)roots /\~In(wf_view syntax)roots;
 wfs_base_epilogue:~In out_base(runtime_prefix_result_ids epilogue) /\~In(wf_column syntax)(runtime_prefix_result_ids epilogue);
 wfs_view_tail:~In(wf_view syntax)(runtime_prefix_result_ids(wf_tail syntax));
 wfs_view_results:~In(wf_view syntax)(wf_results syntax);
 wfs_column_pure:forallb pure_prefix_instruction(wf_column_prefix syntax)=true}.
Hypothesis facts:wf_source_facts.

Definition wf_payload parent(words:list Z):list Z:=
 match bind_runtime_values parent roots(warp_fold_decodes words)with
 | Returned entry=>match eval_pure_prefix Index64 context epilogue entry with
   | Returned env=>match env(wf_value syntax)with
     | Some(FloatingBinding(FloatBits Binary32 raw))=>encode_integer(config_byte_order cfg)Store32 raw
     | _=>[0;0;0;0]end
   | _=>[0;0;0;0]end
 | _=>[0;0;0;0]end.
Definition wf_partials parent count lane:=fold_left(fun words index=>
 wf_update syntax families shared size captures cfg context snapshot parent lane index words)
 (seq 0(Z.to_nat count))(wf_seed_words syntax families parent).
Definition wf_event_payload parent count:=wf_payload parent(wf_root_words families(wf_partials parent count)).

Lemma wf_payload_length:forall parent words,List.length(wf_payload parent words)=4%nat.
Proof.
 intros;unfold wf_payload.
 destruct(bind_runtime_values _ _ _)as[entry| | | |];try reflexivity.
 destruct(eval_pure_prefix _ _ _ _)as[env| | | |];try reflexivity.
 destruct(env(wf_value syntax))as[[| |[format raw|]|]|];try reflexivity;destruct format;try reflexivity.
 apply encode_integer_length.
Qed.

Lemma wf_index_add_value:forall operation a b value,
 scalar_instruction operation=Binary Add->scalar_result operation=Index->
 eval_scalar Index64 operation[Bits Index a;Bits Index b]=Returned value->value=make_bits Index64 Index(a+b).
Proof.
 intros operation a b value Opcode Result Eval;unfold eval_scalar in Eval.
 destruct(validate_scalar_operation Index64 operation);[|discriminate].
 destruct(scalar_arguments_check Index64(scalar_operands operation)[Bits Index a;Bits Index b]);[|discriminate].
 unfold eval_scalar_payload in Eval;rewrite Opcode in Eval;cbn[payload_of eval_binary_payload]in Eval.
 cbn[bind_execution]in Eval;injection Eval as <-;rewrite Result;reflexivity.
Qed.

Theorem wf_event_store_payload:forall column_env parent fuel memory after count base column view,
 check_execution_context Index64 context=Returned tt->
 eval_pure_prefix Index64 context(wf_column_prefix syntax)column_env=Returned parent->
 parent(wf_zero syntax)=Some(ScalarBinding(Bits Index 0))->parent(wf_one syntax)=Some(ScalarBinding(Bits Index 1))->
 parent(wf_count syntax)=Some(ScalarBinding(Bits Index count))->0<=count<scalar_half Index64 Index->
 (forall capture,In capture captures->parent(fst capture)<>None)->
 (forall lane id scale,(lane<wf_lanes)%nat->In id(wf_support syntax shared size lane)->
  In(wf_rename syntax shared size lane id,scale)captures->parent id=wf_lane_parent captures parent lane(wf_rename syntax shared size lane id))->
 (forall id,In id(readonly_prefix_views(wf_shared_part syntax shared++wf_segment_at syntax shared size 0))->
  wf_scope syntax captures id /\id<>wf_induction syntax) ->
 (forall id binding view,In id(readonly_prefix_views(wf_shared_part syntax shared++wf_segment_at syntax shared size 0))->
  parent id=Some binding->runtime_view_layout binding=Some view->one_allocation_agreement memory snapshot(view_allocation view))->
 parent(wf_view syntax)=Some(FloatingMemrefBinding Binary32 view)->view_element view=Store32->view_offset view=0->view_strides view=[1]->
 parent out_base=Some(ScalarBinding(Bits Index base))->parent(wf_column syntax)=Some(ScalarBinding(Bits Index column))->
 0<=base+column<scalar_half Index64 Index->
 eval_region_in_context fuel Index64 cfg context YieldExit[](wf_column_region syntax)column_env memory=Returned([],after)->
 exists allocation,memory(view_allocation view)=Some allocation /\
 after=subgroup_output_memory memory(view_allocation view)allocation
  (write_bytes(allocation_cells allocation)(4*(base+column))(wf_event_payload parent count)).
Proof.
 intros column_env parent fuel memory after count base column view Context Parent Zero One Count CountRange
 CaptureBound Captures Views ViewAgree View Width Offset Strides Base Column Address Run.
 unfold wf_column_region in Run.
 destruct(successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context(wfs_column_pure facts)Run)as[remaining[local[Local Tail]]].
 rewrite Parent in Local;injection Local as <-.
 destruct(subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Tail)as[rest[local[state[Fuel[Fold After]]]]].
 destruct(wf_fold_lanes syntax families shared size captures cfg context snapshot(wfs_fold facts)parent rest memory local state count
  Context Zero One Count CountRange(wfs_seeds facts)(wfs_initial facts)CaptureBound Captures Views ViewAgree Fold)
  as[State[out[Bind[Typed Lanes]]]];subst state.
 unfold wf_after_fold in After.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ After)as[tailfuel[env_tail[tailmemory[TailRun StoreRun]]]].
 rewrite(wff_types _ _ _ _ _(wfs_fold facts))in Typed.
 destruct(wf_tail_execution syntax families trees epilogue roots cfg context(wfs_tail facts)(wfs_roots facts)parent out local
  (wf_partials parent count)rest memory tailfuel env_tail tailmemory Context(wfs_results facts)Bind Typed Lanes TailRun)
  as[TailMemory[entry[payload_env[EntryBind[PayloadRun Agree]]]]];subst tailmemory.
 destruct(subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ StoreRun)as[storefuel[env_store[storememory[StoreFuel[Store Yield]]]]].
 destruct(subgroup_source_empty_end _ _ _ _ _ _ _ _ _ Yield)as[_ AfterMemory];subst after.
 (* The tail environment retains the output's own bindings. *)
 assert(Kept:forall id value,parent id=Some value->env_tail id=Some value).
 { intros id value Known;eapply instruction_prefix_preserves_existing;[exact TailRun|].
   eapply bind_runtime_values_preserves_existing;[exact Bind|exact Known]. }
 (* The stored value and index come from the payload environment. *)
 assert(PayloadFacts:Forall(instruction_fact Index64 cfg context memory payload_env)epilogue).
 { destruct(subgroup_pure_prefix_facts epilogue cfg context entry payload_env memory Context
    (wf_pure_prefix _(wft_epilogue _ _ _ _ _(wfs_tail facts)))(wf_pure_readonly _(wft_epilogue _ _ _ _ _(wfs_tail facts)))PayloadRun)
   as[_ Facts];exact Facts. }
 assert(EntryKept:forall id value,entry id=Some value->payload_env id=Some value)by(eapply pure_prefix_preserves_existing;exact PayloadRun).
 destruct(wfs_base_roots facts)as[BaseNotRoot[ColumnNotRoot ViewNotRoot]].
 assert(PayloadBase:payload_env out_base=Some(ScalarBinding(Bits Index base))).
 { apply EntryKept;rewrite(warp_fold_bind_outside _ _ _ _ EntryBind out_base BaseNotRoot);exact Base. }
 assert(PayloadColumn:payload_env(wf_column syntax)=Some(ScalarBinding(Bits Index column))).
 { apply EntryKept;rewrite(warp_fold_bind_outside _ _ _ _ EntryBind _ ColumnNotRoot);exact Column. }
 destruct(wfs_index facts)as[operation[IndexMember[Opcode Result]]].
 rewrite Forall_forall in PayloadFacts;pose proof(PayloadFacts _ IndexMember)as IndexFact.
 destruct IndexFact as[values[value[Values[Eval IndexBound]]]].
 cbn[lookup_scalars]in Values;rewrite PayloadBase,PayloadColumn in Values;cbn[bind_execution]in Values;injection Values as <-.
 rewrite(wf_index_add_value _ _ _ _ Opcode Result Eval)in IndexBound.
 assert(IndexValue:env_tail(wf_index syntax)=Some(ScalarBinding(Bits Index(base+column)))).
 { rewrite(Agree _(or_introl(wfs_index_result facts))),IndexBound.
   unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
   change(scalar_modulus Index64 Index)with 18446744073709551616;change(scalar_half Index64 Index)with 9223372036854775808 in Address;lia. }
 assert(ViewValue:env_tail(wf_view syntax)=Some(FloatingMemrefBinding Binary32 view))by(apply Kept;exact View).
 unfold eval_instruction_in_context in Store.
 rewrite Context in Store;cbn[bind_execution wf_store]in Store.
 unfold lookup_runtime_view in Store;rewrite ViewValue in Store;cbn[bind_execution]in Store.
 destruct(lookup_binding env_tail(wf_value syntax))as[binding|reason| |reason|reason]eqn:Stored;cbn[bind_execution]in Store;try discriminate.
 cbn[lookup_scalars]in Store;rewrite IndexValue in Store;cbn[bind_execution]in Store.
 destruct(eval_runtime_memref_store Index64 cfg(execution_access_context context)memory(FloatingMemrefBinding Binary32 view)
  [Bits Index(base+column)]binding)as[written|reason| |reason|reason]eqn:Written;cbn[bind_execution]in Store;try discriminate.
 injection Store as _ <-.
 destruct(subgroup_fp32_store_effect _ _ _ _ _ _ _ Width Offset Strides Written)as[raw[allocation[Raw[Range[Present Final]]]]].
 exists allocation;split;[exact Present|rewrite Final].
 f_equal;f_equal.
 unfold wf_event_payload,wf_payload;rewrite EntryBind,PayloadRun.
 unfold lookup_binding in Stored.
 rewrite(Agree _(wfs_value facts))in Stored.
 destruct(payload_env(wf_value syntax))as[[scalar|other_view|[format other|format]|format other_view]|];
 try discriminate;injection Stored as Same;subst binding;try discriminate.
 injection Raw as Format Value;subst;reflexivity.
Qed.
End Event.
