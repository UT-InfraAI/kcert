(** Source byte observations for the existing checked sixteen-product dot.
    This connects the actual scalar instruction run to a carry-independent
    readonly contribution, before distributing iterations across lanes. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeMemory StructuredIR
 ExecutionOutcome NormalizedPrimitive NormalizedVector NormalizedTernaryDot.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedMemory LaunchContext I32Subgroup.
From Kcert.Analyses Require Import vector.Fp16LoadRunExecution prefix.PrefixExecution prefix.FloatingPrefixExecution
 integer.TernaryDotExecution integer.PackedTernaryDecode integer.PackedTernaryDot
 integer.I32SubgroupArithmetic integer.I32SubgroupRefinement integer.SourceI32Fold integer.SourceI32Form.
Import ListNotations.
Open Scope Z_scope.

Fixpoint source_dot_read_bytes count cfg context memory descriptor base offset:option(list Z):=
 match count with
 |O=>Some[]
 |S rest=>match eval_runtime_memref_load Index64 cfg(execution_access_context context)memory
   (MemrefBinding descriptor)[Bits Index(base+Z.of_nat offset)]with
   |Returned(ScalarBinding(Bits(Integer W8)value))=>match source_dot_read_bytes rest cfg context memory descriptor base(S offset)with
     |Some bytes=>Some(value::bytes)|None=>None end
   |_=>None end end.
Lemma source_dot_byte_load:forall cfg context memory descriptor args binding,
 view_element descriptor=Store8 ->
 eval_runtime_memref_load Index64 cfg context memory(MemrefBinding descriptor)args=Returned binding ->
 exists value,binding=ScalarBinding(Bits(Integer W8)value) /\0<=value<256.
Proof.
 intros cfg context memory descriptor args binding Width Run;rewrite runtime_integer_load_compatibility in Run.
 destruct(eval_memref_load Index64 cfg context memory descriptor args)as[scalar| | | |]eqn:Load;
  cbn[bind_execution]in Run;try discriminate;injection Run as <-.
 unfold eval_memref_load in Load.
 destruct(admit_descriptor Index64 cfg memory descriptor)as[[]| | | |];cbn[bind_execution]in Load;try discriminate.
 destruct(resolve_memref_access Index64 descriptor args)as[address| | | |];cbn[bind_execution]in Load;try discriminate.
 rewrite Width in Load;destruct(byte_load_container _ _ _ _ _ _ _ _ Load)as[raw[Value Range]];subst scalar.
 exists raw;split;[reflexivity|exact Range].
Qed.
Theorem source_dot_actual_byte_observation:forall lanes cfg context memory env inputs previous offset descriptor base,
 (offset+List.length lanes<=16)%nat ->0<=base ->base+16<=18446744073709551616 ->
 view_element descriptor=Store8 ->env(dot_view inputs)=Some(MemrefBinding descriptor) ->
 env(dot_index inputs)=Some(ScalarBinding(Bits Index base)) ->
 Forall(dot_recipe_fact cfg context memory env)(dot_all_lane_recipes inputs previous offset lanes) ->
 exists bytes,source_dot_read_bytes(List.length lanes)cfg context memory descriptor base offset=Some bytes /\
 Forall2(dot_loaded_byte env)lanes bytes.
Proof.
 induction lanes as[|lane lanes IH];intros cfg context memory env inputs previous offset descriptor base
  Count Base Bound Width View Index Facts.
 - exists[];split;[reflexivity|constructor].
 - cbn[dot_all_lane_recipes]in Facts;apply Forall_app in Facts as[Head Tail].
   destruct(dot_lane_actual_read cfg context memory env inputs previous offset lane base
    ltac:(cbn in Count;lia)ltac:(cbn in Count;lia)Head Index)
    as[binding[value[KnownView[Load Byte]]]].
   unfold lookup_runtime_view in KnownView;rewrite View in KnownView;injection KnownView as <-.
   destruct(source_dot_byte_load _ _ _ _ _ _ Width Load)as[raw[Value Range]];subst value.
   destruct(IH _ _ _ _ _ (dot_lane_sum lane)(S offset)descriptor base ltac:(cbn in Count;lia)
    Base Bound Width View Index Tail)as[bytes[Read Loaded]].
   exists(raw::bytes);split.
   + cbn[List.length source_dot_read_bytes];rewrite Load,Read;reflexivity.
   + constructor;[split;assumption|exact Loaded].
Qed.

Definition source_dot_region (dot:normalized_ternary_dot) instructions inputs lanes:=fold_right RegionDo
 (RegionEnd YieldExit[dot_final_id(dot_accumulator inputs)lanes])instructions.
Theorem source_dot_region_value:forall dot inputs lanes cfg context types instructions decoded env memory
 fuel values final descriptor base word initial,
 decode_ternary_dot dot=Some(inputs,lanes) ->
 decode_normalized_primitive_sequence Index64 types(ternary_dot_body dot)=Some(instructions,decoded) ->
 view_element descriptor=Store8 ->env(dot_view inputs)=Some(MemrefBinding descriptor) ->
 env(dot_index inputs)=Some(ScalarBinding(Bits Index base)) ->0<=base ->base+16<=18446744073709551616 ->
 env(dot_word inputs)=Some(source_i32_binding word) ->0<=word<4294967296 ->
 env(dot_mask inputs)=Some(source_i32_binding 3) ->env(dot_bias inputs)=Some(source_i32_binding 2) ->
 env(dot_accumulator inputs)=Some(source_i32_binding initial) ->0<=initial<4294967296 ->
 eval_region_in_context fuel Index64 cfg context YieldExit[ScalarType(Integer W32)]
  (source_dot_region dot instructions inputs lanes)env memory=Returned(values,final) ->
 exists bytes,source_dot_read_bytes 16 cfg context memory descriptor base 0=Some bytes /\
 values=[source_i32_binding(subgroup_i32_add initial(ternary_i32_fold(dot_source_terms word 0 bytes)0))] /\final=memory.
Proof.
 intros dot inputs lanes cfg context types instructions decoded env memory fuel values final descriptor base word initial
  Shape Decode Width View Index Base Bound Word WordRange Mask Bias Initial InitialRange Run.
 unfold source_dot_region in Run.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)as[remaining[local[state[Prefix Yield]]]].
 destruct(ternary_dot_actual_execution _ _ _ _ _ _ _ _ _ _ _ _ Shape Decode
  (source_i32_prefix_run _ _ _ _ _ _ _ _ _ _ Prefix))as[Memory[Preserved Facts]];subst state.
 destruct(source_dot_actual_byte_observation lanes cfg context memory local inputs(dot_accumulator inputs)0 descriptor base
  ltac:(rewrite(ternary_dot_has_sixteen_lanes _ _ _ Shape);lia)Base Bound Width
  (Preserved _ _ View)(Preserved _ _ Index)Facts)as[bytes[Read Loaded]].
 rewrite(ternary_dot_has_sixteen_lanes _ _ _ Shape)in Read.
 pose proof(dot_all_lanes_actual_sum lanes cfg context memory local inputs(dot_accumulator inputs)0 bytes word initial
  ltac:(rewrite(ternary_dot_has_sixteen_lanes _ _ _ Shape);lia)WordRange InitialRange Facts Loaded
  (Preserved _ _ Word)(Preserved _ _ Mask)(Preserved _ _ Bias)(Preserved _ _ Initial))as Result.
 destruct(yield_one_returned _ _ _ _ _ _ _ _ _ _ Yield)as[value[Value[Values Last]]].
 rewrite Result in Value;injection Value as <-.
 exists bytes;split;[exact Read|split;[|exact Last]].
 rewrite Values;f_equal;f_equal;f_equal.
 unfold source_i32_binding;f_equal;f_equal.
 change(subgroup_i32_fold(dot_source_terms word 0 bytes)initial=
  subgroup_i32_add initial(subgroup_i32_fold(dot_source_terms word 0 bytes)0)).
 apply subgroup_fold_add_initial.
Qed.
