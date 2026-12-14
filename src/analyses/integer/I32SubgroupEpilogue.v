(** Keep the original signed conversion and two rounded FP32 multiplies.
    The epilogue observer executes their original decoded instructions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps NormalizedPrimitive NormalizedTernaryDot StructuredIR RuntimeStructured
 RuntimeBinding RuntimeMemory FloatingOps FloatingCompute FloatingValue ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext TypedStorage TypedMemref MemoryEquivalence.
From Kcert.Analyses Require Import prefix.PrefixExecution readonly.ReadonlyPrefixReadSetTransport
 readonly.ReadonlyAllocationLocalTransport integer.I32SubgroupMemory
 prefix.FloatingPrefixExecution integer.SourceI32Form integer.TernaryDotExecution vector.Fp16LoadRunExecution.
Import ListNotations.
Open Scope Z_scope.

Record subgroup_epilogue_ids:={
 epi_scales:nat;epi_zero:nat;epi_one:nat;epi_sum:nat;
 epi_scale0:nat;epi_scale1:nat;epi_converted:nat;epi_product0:nat;epi_product1:nat;
 epi_output_base:nat;epi_column:nat;epi_output_index:nat;epi_output:nat}.
Definition subgroup_epilogue_prefix ids:=[
 LoadInstruction(epi_scale0 ids)(epi_scales ids)[epi_zero ids];
 LoadInstruction(epi_scale1 ids)(epi_scales ids)[epi_one ids];
 FloatingInstruction(epi_converted ids)(FloatFromInteger true W32 Binary32 NearestEven)[epi_sum ids];
 FloatingInstruction(epi_product0 ids)(FloatBinary Binary32 NearestEven ComputeMultiply)[epi_converted ids;epi_scale0 ids];
 FloatingInstruction(epi_product1 ids)(FloatBinary Binary32 NearestEven ComputeMultiply)[epi_product0 ids;epi_scale1 ids];
 ScalarInstruction(epi_output_index ids)(scalar_declaration(Binary Add)[Index;Index]Index[])[epi_output_base ids;epi_column ids]].
Definition subgroup_epilogue_region ids:=fold_right RegionDo
 (RegionDo(StoreInstruction(epi_output ids)(epi_product1 ids)[epi_output_index ids])(RegionEnd YieldExit[]))
 (subgroup_epilogue_prefix ids).
Definition observe_subgroup_epilogue ids fuel cfg context environment memory:option(list Z):=
 match eval_instruction_prefix fuel Index64 cfg context(subgroup_epilogue_prefix ids)environment memory with
 |Returned(_, (local,_))=>match local(epi_product1 ids)with
   |Some(FloatingBinding(FloatBits Binary32 raw))=>Some(encode_integer(config_byte_order cfg)Store32 raw)
   |_=>None end
 |_=>None end.
Theorem subgroup_epilogue_payload_length:forall ids fuel cfg context environment memory bytes,
 observe_subgroup_epilogue ids fuel cfg context environment memory=Some bytes ->List.length bytes=4%nat /\Forall byte_valid bytes.
Proof.
 intros ids fuel cfg context environment memory bytes Observed;unfold observe_subgroup_epilogue in Observed.
 destruct(eval_instruction_prefix _ _ _ _ _ _ _)as[[remaining[local state]]| | | |];try discriminate.
 destruct(local(epi_product1 ids))as[[| |[format raw|]|]|];try discriminate;destruct format;try discriminate;
 injection Observed as <-;split;[apply encode_integer_length|apply encode_integer_valid].
Qed.
Theorem subgroup_epilogue_input_stability:forall ids fuel cfg context environment memory output allocation cells remaining local,
 readonly_prefix_checkb(subgroup_epilogue_prefix ids)=true ->
 (forall id binding view,In id(readonly_prefix_views(subgroup_epilogue_prefix ids)) ->environment id=Some binding ->
  runtime_view_layout binding=Some view ->view_allocation view<>output) ->
 eval_instruction_prefix fuel Index64 cfg context(subgroup_epilogue_prefix ids)environment memory=Returned(remaining,(local,memory)) ->
 observe_subgroup_epilogue ids fuel cfg context environment(subgroup_output_memory memory output allocation cells)=
 observe_subgroup_epilogue ids fuel cfg context environment memory.
Proof.
 intros ids fuel cfg context environment memory output allocation cells remaining local Checked Separated Prefix.
 destruct(subgroup_output_preserves_prefix(subgroup_epilogue_prefix ids)fuel Index64 cfg context environment memory
  output allocation cells remaining local memory Checked Separated Prefix)as[Memory Replay].
 unfold observe_subgroup_epilogue;rewrite Prefix,Replay;reflexivity.
Qed.

Lemma subgroup_fp32_store_effect:forall cfg context memory view index binding final,
 view_element view=Store32 ->view_offset view=0 ->view_strides view=[1] ->
 eval_runtime_memref_store Index64 cfg context memory(FloatingMemrefBinding Binary32 view)[Bits Index index]binding=Returned final ->
 exists raw allocation,binding=FloatingBinding(FloatBits Binary32 raw) /\0<=raw<4294967296 /\
 memory(view_allocation view)=Some allocation /\
 final=subgroup_output_memory memory(view_allocation view)allocation
  (write_bytes(allocation_cells allocation)(4*index)(encode_integer(config_byte_order cfg)Store32 raw)).
Proof.
 intros cfg context memory view index binding final Width Offset Strides Store.
 rewrite runtime_store_erasure_equation in Store;cbn[runtime_view_check runtime_view_layout]in Store.
 destruct(typed_view_check {|typed_view_kind:=FloatingStorage Binary32;typed_view_layout:=view|});[|discriminate].
 destruct binding as[| |[format raw|format]|];try discriminate.
 cbn[runtime_store_value]in Store.
 destruct(floating_format_eqb format Binary32&&floating_raw_validb format raw)eqn:Value;[|discriminate].
 apply Bool.andb_true_iff in Value as[Format Valid];apply floating_format_eqb_spec in Format;subst format.
 apply floating_raw_validb_spec in Valid;cbn[bind_execution]in Store.
 unfold eval_memref_store in Store.
 destruct(admit_descriptor Index64 cfg memory view)as[[]| | | |];cbn[bind_execution]in Store;try discriminate.
 destruct(resolve_memref_access Index64 view[Bits Index index])as[address| | | |]eqn:Resolve;
  cbn[bind_execution]in Store;try discriminate.
 assert(Address:address=4*index).
 { unfold resolve_memref_access in Resolve.
   destruct(decode_indices Index64[Bits Index index])as[indices|]eqn:Indices;[|discriminate].
   assert(IndicesValue:indices=[index]).
   { cbn[decode_indices]in Indices;destruct(value_wfb Index64(Bits Index index));[injection Indices as <-;reflexivity|discriminate]. }
   subst indices;destruct(indices_check(view_extents view)[index]);[|discriminate].
   destruct(nonnegative_indexb Index64(view_offset view+dot_indices[index](view_strides view)));[|discriminate].
   injection Resolve as <-;unfold memref_byte_offset;rewrite Width,Offset,Strides;cbn[storage_bytes dot_indices];ring. }
 subst address;rewrite Width in Store.
 unfold eval_byte_store in Store;cbn[storage_representation]in Store.
 destruct(scalar_type_eqb _ _&&value_wfb _ _);[|discriminate].
 destruct(memory(view_allocation view))as[allocation|]eqn:Present;[|discriminate].
 destruct(allocation_validb cfg allocation);[|discriminate].
 destruct(byte_access_check cfg context WriteAccess allocation(4*index)Store32);[|discriminate].
 injection Store as <-;exists raw,allocation;change(0<=raw<4294967296)in Valid;
 repeat split;try reflexivity;try exact Present;lia.
Qed.

Lemma subgroup_actual_store_instruction:forall iw cfg context fuel run view value indices env memory local final,
 eval_instruction_in_context iw cfg context fuel run(StoreInstruction view value indices)env memory=Returned(local,final) ->
 local=env /\exists descriptor binding args,lookup_runtime_view env view=Returned descriptor /\
 env value=Some binding /\lookup_scalars env indices=Returned args /\
 eval_runtime_memref_store iw cfg(execution_access_context context)memory descriptor args binding=Returned final.
Proof.
 intros iw cfg context fuel run view value indices env memory local final Store.
 unfold eval_instruction_in_context in Store;destruct(check_execution_context iw context)as[[]| | | |];cbn[bind_execution]in Store;try discriminate.
 destruct(lookup_runtime_view env view)as[descriptor| | | |]eqn:View;cbn[bind_execution]in Store;try discriminate.
 destruct(lookup_binding env value)as[binding| | | |]eqn:Known;cbn[bind_execution]in Store;try discriminate.
 assert(Value:env value=Some binding).
 { unfold lookup_binding in Known;destruct(env value)as[actual|]eqn:Found;[destruct actual|];try discriminate;
   injection Known as <-;reflexivity. }
 cbn[bind_execution]in Store;destruct(lookup_scalars env indices)as[args| | | |]eqn:Args;
 cbn[bind_execution]in Store;try discriminate.
 destruct(eval_runtime_memref_store iw cfg(execution_access_context context)memory descriptor args binding)as[state| | | |]eqn:Write;
 cbn[bind_execution]in Store;try discriminate.
 injection Store as <- <-;split;[reflexivity|exists descriptor,binding,args;auto].
Qed.
Theorem subgroup_epilogue_actual_write:forall ids fuel cfg context env memory values final view index,
 env(epi_output ids)=Some(FloatingMemrefBinding Binary32 view) ->
 view_element view=Store32 ->view_offset view=0 ->view_strides view=[1] ->
 (forall remaining local state,
  eval_instruction_prefix fuel Index64 cfg context(subgroup_epilogue_prefix ids)env memory=Returned(remaining,(local,state)) ->
  local(epi_output_index ids)=Some(ScalarBinding(Bits Index index))) ->
 eval_region_in_context fuel Index64 cfg context YieldExit[](subgroup_epilogue_region ids)env memory=Returned(values,final) ->
 values=[] /\exists bytes allocation,
 observe_subgroup_epilogue ids fuel cfg context env memory=Some bytes /\memory(view_allocation view)=Some allocation /\
 final=subgroup_output_memory memory(view_allocation view)allocation(write_bytes(allocation_cells allocation)(4*index)bytes).
Proof.
 intros ids fuel cfg context env memory values final view index View Width Offset Strides Index Run.
 unfold subgroup_epilogue_region in Run.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)as[remaining[local[state[Prefix Tail]]]].
 assert(Memory:state=memory).
 { eapply(readonly_prefix_memory(subgroup_epilogue_prefix ids));[reflexivity|exact Prefix]. }
 subst state.
 destruct remaining as[|rest];cbn[eval_region_in_context]in Tail;
  destruct(check_execution_context Index64 context)as[[]| | | |];cbn[bind_execution]in Tail;try discriminate.
 destruct(eval_instruction_in_context Index64 cfg context rest(eval_region_in_context rest Index64 cfg context)
 (StoreInstruction(epi_output ids)(epi_product1 ids)[epi_output_index ids])local memory)
 as[[after written]| | | |]eqn:Store;cbn[bind_execution]in Tail;try discriminate.
 destruct(subgroup_actual_store_instruction _ _ _ _ _ _ _ _ _ _ _ _ Store)as[Same[descriptor[binding[args[KnownView[Value[Args Write]]]]]]];subst after.
 pose proof(instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ Prefix _ _ View)as Output.
 unfold lookup_runtime_view in KnownView;rewrite Output in KnownView;injection KnownView as <-.
 cbn[lookup_scalars]in Args;rewrite(Index _ _ _ Prefix)in Args;cbn[bind_execution]in Args;injection Args as <-.
 destruct(subgroup_fp32_store_effect _ _ _ _ _ _ _ Width Offset Strides Write)as[raw[allocation[Binding[Valid[Present Written]]]]];subst binding.
 destruct rest;cbn[eval_region_in_context]in Tail;
  destruct(check_execution_context Index64 context)as[[]| | | |];cbn[bind_execution]in Tail;try discriminate.
 injection Tail as <- <-;split;[reflexivity|exists(encode_integer(config_byte_order cfg)Store32 raw),allocation].
 split;[unfold observe_subgroup_epilogue;rewrite Prefix,Value;reflexivity|split;assumption].
Qed.

(** The address is derived from the original final add, rather than supplied
    as an annotation on the store. *)
Theorem subgroup_epilogue_index_value:forall ids fuel cfg context env memory remaining local final base column,
 env(epi_output_base ids)=Some(ScalarBinding(Bits Index base)) ->
 env(epi_column ids)=Some(ScalarBinding(Bits Index column)) ->
 eval_instruction_prefix fuel Index64 cfg context(subgroup_epilogue_prefix ids)env memory=
  Returned(remaining,(local,final)) ->
 local(epi_output_index ids)=Some(ScalarBinding(make_bits Index64 Index(base+column))).
Proof.
 intros ids fuel cfg context env memory remaining local final base column Base Column Run.
 destruct(readonly_run_facts Index64 cfg context(subgroup_epilogue_prefix ids)env memory local final
  ltac:(repeat constructor)(source_i32_prefix_run _ _ _ _ _ _ _ _ _ _ Run))
  as[Memory[Preserved[Facts Fresh]]].
 assert(Fact:instruction_fact Index64 cfg context memory local
  (ScalarInstruction(epi_output_index ids)(scalar_declaration(Binary Add)[Index;Index]Index[])
   [epi_output_base ids;epi_column ids])).
 { rewrite Forall_forall in Facts;apply Facts;unfold subgroup_epilogue_prefix;do 5 right;left;reflexivity. }
 assert(Recipe:dot_recipe_fact cfg context memory local
  (DotScalarRecipe(epi_output_index ids)(Binary Add)[Index;Index]Index[epi_output_base ids;epi_column ids])).
 { destruct Fact as[args[value[Args[Value Bound]]]];
   exists(scalar_declaration(Binary Add)[Index;Index]Index[]),args,value;repeat split;try reflexivity;assumption. }
 eapply dot_binary_fact_payload;[exact Recipe|apply Preserved;exact Base|apply Preserved;exact Column|reflexivity].
Qed.
