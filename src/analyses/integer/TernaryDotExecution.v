(** The recognizer's recipes come from the actual primitive decoder. A
    successful scalar run supplies their evaluation facts in its final
    environment and reads the memory that existed on entry. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeMemory
 StructuredIR StaticTypes StaticStructured NormalizedTypes NormalizedPrimitive NormalizedVector NormalizedFp16LoadRun NormalizedTernaryDot.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.vector Require Import Fp16LoadRunExecution.
From Kcert.Analyses.execution Require Import IterationFootprints.
From Kcert.Analyses.integer Require Import PackedTernaryDecode PackedTernaryDot.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

Lemma dot_decoded_recipe : forall types source instruction final,
 decode_normalized_primitive Index64 types source=Some (instruction,final) ->
 dot_primitive_recipe source=dot_recipe_of_instruction instruction.
Proof.
 intros types source instruction final Decode.
 unfold decode_normalized_primitive in Decode;unfold dot_primitive_recipe.
 destruct (Nat.eqb (primitive_region_count source) 0);[|discriminate].
 destruct (lookup_named (primitive_name source) primitive_codes) as [code|];[|discriminate].
 destruct (decode_annotations Index64 (primitive_operands source)) as [inputs|];[|discriminate].
 destruct (decode_annotations Index64 (primitive_results source)) as [outputs|];[|discriminate].
 destruct (operand_typesb types (map fst (primitive_operands source)) inputs);[|discriminate].
 destruct (construct_code Index64 code (primitive_attributes source) (primitive_static_site source)
   (map fst (primitive_operands source)) inputs (map fst (primitive_results source)) outputs) as [built|];[|discriminate].
 destruct (check_instruction Index64 types built) as [next|];[|discriminate].
 destruct (operand_typesb next (map fst (primitive_results source)) outputs);[|discriminate].
 injection Decode as <- _;reflexivity.
Qed.

Lemma dot_decoded_sequence_recipes : forall body types instructions final recipes,
 decode_normalized_primitive_sequence Index64 types body=Some (instructions,final) ->
 dot_recipes body=Some recipes ->
 Forall2 (fun instruction recipe=>dot_recipe_of_instruction instruction=Some recipe) instructions recipes.
Proof.
 induction body as [|head rest IH];intros types instructions final recipes Decode Recipes;
  cbn [decode_normalized_primitive_sequence] in Decode;cbn [dot_recipes] in Recipes.
 - injection Decode as <- _;injection Recipes as <-;constructor.
 - destruct (decode_normalized_primitive Index64 types head) as [[instruction middle]|] eqn:Head;[|discriminate].
   destruct (decode_normalized_primitive_sequence Index64 middle rest) as [[following last]|] eqn:Rest;[|discriminate].
   destruct (dot_primitive_recipe head) as [first|] eqn:First;[|discriminate].
   destruct (dot_recipes rest) as [tail|] eqn:Tail;[|discriminate].
   injection Decode as <- _;injection Recipes as <-;constructor.
   + rewrite <- (dot_decoded_recipe _ _ _ _ Head);exact First.
   + eapply IH;[exact Rest|reflexivity].
Qed.

Definition dot_recipe_fact cfg context memory (env:runtime_environment) recipe : Prop := match recipe with
 | DotScalarRecipe id opcode inputs result operands=>exists operation values value,
   scalar_instruction operation=opcode /\ scalar_operands operation=inputs /\ scalar_result operation=result /\
   lookup_scalars env operands=Returned values /\ eval_scalar Index64 operation values=Returned value /\
   env id=Some (ScalarBinding value)
 | DotLoadRecipe id view index=>exists binding values value,
   lookup_runtime_view env view=Returned binding /\ lookup_scalars env [index]=Returned values /\
   eval_runtime_memref_load Index64 cfg (execution_access_context context) memory binding values=Returned value /\
   env id=Some value
 end.
Lemma dot_recipe_readonly : forall instruction recipe,
 dot_recipe_of_instruction instruction=Some recipe -> readonly_instruction instruction.
Proof. intros instruction recipe Recipe;destruct instruction;cbn in Recipe|-*;try discriminate;try exact I. Qed.
Lemma dot_instruction_recipe_fact : forall cfg context memory env instruction recipe,
 dot_recipe_of_instruction instruction=Some recipe ->
 instruction_fact Index64 cfg context memory env instruction -> dot_recipe_fact cfg context memory env recipe.
Proof.
 intros cfg context memory env instruction recipe Recipe Fact;destruct instruction;
  cbn in Recipe,Fact;try discriminate.
 - injection Recipe as <-;cbn;destruct Fact as [values [value [Values [Eval Bound]]]].
   exists operation,values,value;repeat split;try reflexivity;assumption.
 - destruct indices as [|index [|extra rest]];try discriminate.
   injection Recipe as <-;exact Fact.
Qed.
Theorem dot_actual_run_facts : forall cfg context body types instructions decoded recipes env memory final last,
 decode_normalized_primitive_sequence Index64 types body=Some (instructions,decoded) ->
 dot_recipes body=Some recipes ->
 run_executes Index64 cfg context instructions env memory final last ->
 last=memory /\ existing_bindings_preserved env final /\ Forall (dot_recipe_fact cfg context memory final) recipes.
Proof.
 intros cfg context body types instructions decoded recipes env memory final last Decode Recipes Executes.
 pose proof (dot_decoded_sequence_recipes _ _ _ _ _ Decode Recipes) as Corresponds.
 assert (Readonly:Forall readonly_instruction instructions).
 { clear Decode Recipes Executes.
   induction Corresponds as [|instruction recipe instructions recipes Recipe Rest IH].
   - exact (Forall_nil readonly_instruction).
   - apply Forall_cons;[eapply dot_recipe_readonly;exact Recipe|exact IH]. }
 destruct (readonly_run_facts _ _ _ _ _ _ _ _ Readonly Executes) as [Memory [Preserved [Facts _]]].
 split;[exact Memory|split;[exact Preserved|]].
 clear Executes Readonly Decode Recipes;induction Corresponds;[constructor|].
 inversion Facts;subst;constructor;[eapply dot_instruction_recipe_fact;eassumption|apply IHCorresponds;assumption].
Qed.

Fixpoint dot_all_lane_recipes inputs previous offset lanes := match lanes with
 | []=>[]
 | lane::rest=>dot_lane_recipes inputs previous offset lane++
   dot_all_lane_recipes inputs (dot_lane_sum lane) (S offset) rest end.
Lemma dot_recipes_append : forall first second one two,
 dot_recipes first=Some one -> dot_recipes second=Some two -> dot_recipes (first++second)=Some (one++two).
Proof.
 induction first as [|head rest IH];intros second one two First Second;cbn in First|-*.
 - injection First as <-;exact Second.
 - destruct (dot_primitive_recipe head) as [recipe|];[|discriminate].
   destruct (dot_recipes rest) as [tail|] eqn:Tail;[|discriminate].
   injection First as <-;rewrite (IH _ _ _ eq_refl Second);reflexivity.
Qed.
Theorem dot_checked_recipes : forall count inputs previous offset body lanes,
 decode_dot_lanes count inputs previous offset body=Some lanes ->
 dot_recipes body=Some (dot_all_lane_recipes inputs previous offset lanes).
Proof.
 induction count;intros inputs previous offset body lanes Decode.
 - change ((match body with []=>Some []|_=>None end)=Some lanes) in Decode.
   destruct body;[injection Decode as <-;reflexivity|discriminate].
 - change ((match dot_lane_ids (firstn 10 body) with
     | Some lane=>if dot_lane_checkedb inputs previous offset (firstn 10 body) lane then
       match decode_dot_lanes count inputs (dot_lane_sum lane) (S offset) (skipn 10 body) with
       | Some rest=>Some (lane::rest)|None=>None end else None|None=>None end)=Some lanes) in Decode.
   destruct (dot_lane_ids (firstn 10 body)) as [lane|];[|discriminate].
   destruct (dot_lane_checkedb inputs previous offset (firstn 10 body) lane) eqn:Checked;[|discriminate].
   destruct (decode_dot_lanes count inputs (dot_lane_sum lane) (S offset) (skipn 10 body)) as [rest|] eqn:Rest;[|discriminate].
   injection Decode as <-;cbn [dot_all_lane_recipes].
   rewrite <- (firstn_skipn 10 body).
   eapply dot_recipes_append;[eapply dot_checked_lane_recipes;exact Checked|eapply IHcount;exact Rest].
Qed.
Theorem ternary_dot_actual_execution : forall dot inputs lanes cfg context types instructions decoded env memory final last,
 decode_ternary_dot dot=Some (inputs,lanes) ->
 decode_normalized_primitive_sequence Index64 types (ternary_dot_body dot)=Some (instructions,decoded) ->
 run_executes Index64 cfg context instructions env memory final last ->
 last=memory /\ existing_bindings_preserved env final /\
 Forall (dot_recipe_fact cfg context memory final) (dot_all_lane_recipes inputs (dot_accumulator inputs) 0 lanes).
Proof.
 intros dot inputs lanes cfg context types instructions decoded env memory final last Shape Decode Executes.
 unfold decode_ternary_dot in Shape.
 destruct (dot_initial_inputs (ternary_dot_body dot)) as [found|];[|discriminate].
 destruct (dot_viewb (dot_view_type found) && dot_inputs_not_definedb found (ternary_dot_body dot));[|discriminate].
 destruct (decode_dot_lanes 16 found (dot_accumulator found) 0 (ternary_dot_body dot)) as [results|] eqn:Results;[|discriminate].
 injection Shape as <- <-;eapply dot_actual_run_facts;[exact Decode|eapply dot_checked_recipes;exact Results|exact Executes].
Qed.

Lemma dot_scalar_fact_payload : forall cfg context memory env id opcode inputs result operands values answer,
 dot_recipe_fact cfg context memory env (DotScalarRecipe id opcode inputs result operands) ->
 lookup_scalars env operands=Returned values ->
 eval_scalar_payload Index64 (scalar_declaration opcode inputs result []) values=Returned (PayloadBits answer) ->
 env id=Some (ScalarBinding (make_bits Index64 result answer)).
Proof.
 intros cfg context memory env id opcode inputs result operands values answer
  [operation [actual [value [Opcode [Inputs [Result [Values [Eval Bound]]]]]]]] Args Payload.
 rewrite Args in Values;injection Values as <-.
 unfold eval_scalar in Eval;destruct (validate_scalar_operation Index64 operation);[|discriminate].
 destruct (scalar_arguments_check Index64 (scalar_operands operation) values);[|discriminate].
 assert (Same:eval_scalar_payload Index64 operation values=
  eval_scalar_payload Index64 (scalar_declaration opcode inputs result []) values).
 { unfold eval_scalar_payload;rewrite Opcode,Result;reflexivity. }
 rewrite Same,Payload in Eval;cbn [bind_execution pack_scalar] in Eval.
 injection Eval as <-;rewrite Result in Bound;exact Bound.
Qed.
Lemma dot_binary_fact_payload : forall cfg context memory env id opcode ty first second x y answer,
 dot_recipe_fact cfg context memory env (DotScalarRecipe id (Binary opcode) [ty;ty] ty [first;second]) ->
 env first=Some (ScalarBinding (Bits ty x)) -> env second=Some (ScalarBinding (Bits ty y)) ->
 eval_binary_payload Index64 ty opcode (PayloadBits x) (PayloadBits y)=Returned (PayloadBits answer) ->
 env id=Some (ScalarBinding (make_bits Index64 ty answer)).
Proof.
 intros cfg context memory env id opcode ty first second x y answer Fact First Second Payload.
 eapply dot_scalar_fact_payload with (values:=[Bits ty x;Bits ty y]);[exact Fact| |exact Payload].
 cbn [lookup_scalars];rewrite First,Second;reflexivity.
Qed.
Lemma dot_shift_constant_range : forall offset,
 (offset<16)%nat -> 0<=2*(Z.of_nat offset/4)+8*(Z.of_nat offset mod 4)<32.
Proof.
 intros offset Bound;pose proof (Z.mod_pos_bound (Z.of_nat offset) 4 ltac:(lia)).
 assert (0<=Z.of_nat offset/4) by (apply Z.div_pos;lia).
 assert (Z.of_nat offset/4<4) by (apply Z.div_lt_upper_bound;lia).
 lia.
Qed.
Lemma dot_shift_word_canonical : forall word shift,
 0<=word<4294967296 -> 0<=shift ->
 normalize_bits Index64 (Integer W32) (Z.shiftr word shift)=Z.shiftr word shift.
Proof.
 intros word shift Word Shift;apply normalize_bits_small.
 change (0<=Z.shiftr word shift<4294967296).
 rewrite Z.shiftr_div_pow2 by lia;pose proof (Z.pow_pos_nonneg 2 shift ltac:(lia) ltac:(lia)).
 split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;nia].
Qed.
Theorem dot_lane_actual_sum : forall cfg context memory env inputs previous offset lane byte word accumulator,
 (offset<16)%nat -> 0<=byte<256 -> 0<=word<4294967296 ->
 Forall (dot_recipe_fact cfg context memory env) (dot_lane_recipes inputs previous offset lane) ->
 env (dot_word inputs)=Some (ScalarBinding (Bits (Integer W32) word)) ->
 env (dot_mask inputs)=Some (ScalarBinding (Bits (Integer W32) 3)) ->
 env (dot_bias inputs)=Some (ScalarBinding (Bits (Integer W32) 2)) ->
 env (dot_lane_byte lane)=Some (ScalarBinding (Bits (Integer W8) byte)) ->
 env previous=Some (ScalarBinding (Bits (Integer W32) accumulator)) ->
 env (dot_lane_sum lane)=Some (ScalarBinding (Bits (Integer W32)
   (ternary_i32_add accumulator (signed_bits Index64 (Integer W8) byte*
     (Z.shiftr word (2*(Z.of_nat offset/4)+8*(Z.of_nat offset mod 4)) mod 4-2))))).
Proof.
 intros cfg context memory env inputs previous offset lane byte word accumulator Offset Byte Word Facts
  WordBinding Mask Bias ByteBinding Accumulator.
 unfold dot_lane_recipes in Facts.
 inversion Facts as [|? ? IndexConstant F1];subst.
 inversion F1 as [|? ? ShiftConstant F2];subst.
 inversion F2 as [|? ? IndexAdd F3];subst.
 inversion F3 as [|? ? Load F4];subst.
 inversion F4 as [|? ? Extend F5];subst.
 inversion F5 as [|? ? Shift F6];subst.
 inversion F6 as [|? ? Masked F7];subst.
 inversion F7 as [|? ? Subtract F8];subst.
 inversion F8 as [|? ? Product F9];subst.
 inversion F9 as [|? ? Sum F10];subst.
 set (shift:=2*(Z.of_nat offset/4)+8*(Z.of_nat offset mod 4)) in *.
 assert (ShiftRange:0<=shift<32) by (apply dot_shift_constant_range;exact Offset).
 assert (ShiftValue:env (dot_lane_shift_constant lane)=Some (ScalarBinding (Bits (Integer W32) shift))).
 { pose proof (dot_scalar_fact_payload _ _ _ _ _ _ _ _ _ [] _ ShiftConstant eq_refl eq_refl) as Value.
   unfold make_bits in Value;rewrite normalize_bits_idempotent,normalize_bits_small in Value by (change (0<=shift<4294967296);lia).
   exact Value. }
 assert (Wide:env (dot_lane_wide lane)=Some (ScalarBinding
  (make_bits Index64 (Integer W32) (signed_bits Index64 (Integer W8) byte)))).
 { eapply dot_scalar_fact_payload with (values:=[Bits (Integer W8) byte]);[exact Extend| |reflexivity].
   cbn [lookup_scalars];rewrite ByteBinding;reflexivity. }
 pose proof (dot_binary_fact_payload _ _ _ _ _ _ _ _ _ _ _ (Z.shiftr word shift) Shift WordBinding ShiftValue ltac:(change ((if shift <? 32 then Returned (PayloadBits (Z.shiftr word shift)) else Returned PayloadPoison)=Returned (PayloadBits (Z.shiftr word shift)));assert (Small:(shift <? 32)=true) by (apply Z.ltb_lt;lia);rewrite Small;reflexivity)) as Shifted.
 unfold make_bits in Shifted;rewrite dot_shift_word_canonical in Shifted by lia.
 assert (Code:env (dot_lane_code lane)=Some (ScalarBinding (Bits (Integer W32) (Z.shiftr word shift mod 4)))).
 { pose proof (dot_binary_fact_payload _ _ _ _ _ _ _ _ _ _ _ _ Masked Shifted Mask eq_refl) as Value.
   unfold make_bits in Value.
   replace 3 with (Z.ones 2) in Value by reflexivity;rewrite Z.land_ones in Value by lia.
   rewrite normalize_bits_small in Value;[exact Value|].
   pose proof (Z.mod_pos_bound (Z.shiftr word shift) 4 ltac:(lia));change (0<=Z.shiftr word shift mod 4<4294967296);lia. }
 pose proof (dot_binary_fact_payload _ _ _ _ _ _ _ _ _ _ _ _ Subtract Code Bias eq_refl) as Signed.
 unfold make_bits in Wide,Signed.
 pose proof (dot_binary_fact_payload _ _ _ _ _ _ _ _ _ _ _ _ Product Wide Signed eq_refl) as Multiplied.
 unfold make_bits in Multiplied.
 change (env (dot_lane_product lane)=Some (ScalarBinding (Bits (Integer W32)
   (ternary_source_byte_product byte (Z.shiftr word shift mod 4))))) in Multiplied.
 rewrite ternary_source_byte_product_exact in Multiplied by (try exact Byte;apply Z.mod_pos_bound;lia).
 pose proof (dot_binary_fact_payload _ _ _ _ _ _ _ _ _ _ _ _ Sum Accumulator Multiplied eq_refl) as Added.
 unfold make_bits,normalize_bits in Added.
 change (env (dot_lane_sum lane)=Some (ScalarBinding (Bits (Integer W32)
  ((accumulator+(signed_bits Index64 (Integer W8) byte*(Z.shiftr word shift mod 4-2)) mod 4294967296) mod 4294967296)))) in Added.
 rewrite Z.add_mod_idemp_r in Added by lia;exact Added.
Qed.

Definition dot_loaded_byte env lane byte :=
 env (dot_lane_byte lane)=Some (ScalarBinding (Bits (Integer W8) byte)) /\ 0<=byte<256.
Fixpoint dot_source_terms word offset bytes := match bytes with
 | []=>[]
 | byte::rest=>signed_bits Index64 (Integer W8) byte*
   (Z.shiftr word (2*(Z.of_nat offset/4)+8*(Z.of_nat offset mod 4)) mod 4-2)::dot_source_terms word (S offset) rest end.
Fixpoint dot_final_id previous lanes := match lanes with
 | []=>previous|lane::rest=>dot_final_id (dot_lane_sum lane) rest end.
Theorem dot_all_lanes_actual_sum : forall lanes cfg context memory env inputs previous offset bytes word accumulator,
 (offset+List.length lanes<=16)%nat -> 0<=word<4294967296 -> 0<=accumulator<4294967296 ->
 Forall (dot_recipe_fact cfg context memory env) (dot_all_lane_recipes inputs previous offset lanes) ->
 Forall2 (dot_loaded_byte env) lanes bytes ->
 env (dot_word inputs)=Some (ScalarBinding (Bits (Integer W32) word)) ->
 env (dot_mask inputs)=Some (ScalarBinding (Bits (Integer W32) 3)) ->
 env (dot_bias inputs)=Some (ScalarBinding (Bits (Integer W32) 2)) ->
 env previous=Some (ScalarBinding (Bits (Integer W32) accumulator)) ->
 env (dot_final_id previous lanes)=Some (ScalarBinding (Bits (Integer W32)
   (ternary_i32_fold (dot_source_terms word offset bytes) accumulator))).
Proof.
 induction lanes as [|lane lanes IH];intros cfg context memory env inputs previous offset bytes word accumulator
  Length Word Acc Facts Bytes WordBinding Mask Bias Initial.
 - inversion Bytes;subst;cbn;rewrite Z.mod_small by exact Acc;exact Initial.
 - inversion Bytes as [|? byte ? rest Loaded Following];subst.
   destruct Loaded as [ByteBinding Byte].
   cbn [dot_all_lane_recipes] in Facts;apply Forall_app in Facts as [Head Tail].
   pose proof (dot_lane_actual_sum cfg context memory env inputs previous offset lane byte word accumulator ltac:(cbn in Length;lia) Byte Word Head WordBinding Mask Bias ByteBinding Initial) as Sum.
   cbn [dot_final_id dot_source_terms ternary_i32_fold].
   eapply IH;try eassumption;[cbn in Length;lia|unfold ternary_i32_add;apply Z.mod_pos_bound;lia].
Qed.

Definition dot_packet_bytes activation :=
 map (fun lane=>Z.shiftr activation (8*Z.of_nat lane) mod 256) [0%nat;1%nat;2%nat;3%nat].
Lemma dot_signed_packet_byte : forall activation shift,
 signed_bits Index64 (Integer W8) (Z.shiftr activation shift mod 256)=ternary_signed_byte activation shift.
Proof.
 intros activation shift;unfold signed_bits,ternary_signed_byte.
 change ((if (Z.shiftr activation shift mod 256) mod 256 >=? 128
  then (Z.shiftr activation shift mod 256) mod 256-256 else (Z.shiftr activation shift mod 256) mod 256)=
  (if Z.shiftr activation shift mod 256 <? 128 then Z.shiftr activation shift mod 256 else Z.shiftr activation shift mod 256-256)).
 rewrite Z.mod_mod by lia.
 destruct (Z.shiftr activation shift mod 256 <? 128) eqn:Small.
 - apply Z.ltb_lt in Small;assert (Large:(Z.shiftr activation shift mod 256 >=? 128)=false) by (rewrite Z.geb_leb;apply Z.leb_gt;lia).
   rewrite Large;reflexivity.
 - apply Z.ltb_ge in Small;assert (Large:(Z.shiftr activation shift mod 256 >=? 128)=true) by (rewrite Z.geb_leb;apply Z.leb_le;lia).
   rewrite Large;reflexivity.
Qed.
Theorem dot_native_four_packets_matches_scalar_terms : forall a b c d word accumulator,
 native_ternary_dot_packets [(a,0);(b,2);(c,4);(d,6)] word accumulator=
 ternary_i32_fold (dot_source_terms word 0 (dot_packet_bytes a++dot_packet_bytes b++dot_packet_bytes c++dot_packet_bytes d)) accumulator.
Proof.
 intros;rewrite native_ternary_dot_packets_exact.
 unfold scalar_ternary_dot_terms,ternary_scalar_group,dot_packet_bytes.
 cbn [flat_map map fst snd app dot_source_terms Z.of_nat].
 rewrite !dot_signed_packet_byte;reflexivity.
Qed.
Theorem ternary_dot_native_matches_actual_run : forall dot inputs lanes cfg context types instructions decoded env memory final last a b c d word accumulator,
 decode_ternary_dot dot=Some (inputs,lanes) ->
 decode_normalized_primitive_sequence Index64 types (ternary_dot_body dot)=Some (instructions,decoded) ->
 run_executes Index64 cfg context instructions env memory final last ->
 Forall2 (dot_loaded_byte final) lanes (dot_packet_bytes a++dot_packet_bytes b++dot_packet_bytes c++dot_packet_bytes d) ->
 0<=word<4294967296 -> 0<=accumulator<4294967296 ->
 env (dot_word inputs)=Some (ScalarBinding (Bits (Integer W32) word)) ->
 env (dot_mask inputs)=Some (ScalarBinding (Bits (Integer W32) 3)) ->
 env (dot_bias inputs)=Some (ScalarBinding (Bits (Integer W32) 2)) ->
 env (dot_accumulator inputs)=Some (ScalarBinding (Bits (Integer W32) accumulator)) ->
 last=memory /\ final (dot_final_id (dot_accumulator inputs) lanes)=Some (ScalarBinding (Bits (Integer W32)
   (native_ternary_dot_packets [(a,0);(b,2);(c,4);(d,6)] word accumulator))).
Proof.
 intros dot inputs lanes cfg context types instructions decoded env memory final last a b c d word accumulator
  Shape Decode Executes Bytes Word Acc WordBinding Mask Bias Initial.
 destruct (ternary_dot_actual_execution _ _ _ _ _ _ _ _ _ _ _ _ Shape Decode Executes) as [Memory [Preserved Facts]].
 split;[exact Memory|];rewrite dot_native_four_packets_matches_scalar_terms.
 eapply dot_all_lanes_actual_sum;try eassumption.
 - rewrite (ternary_dot_has_sixteen_lanes _ _ _ Shape);lia.
 - apply Preserved;exact WordBinding.
 - apply Preserved;exact Mask.
 - apply Preserved;exact Bias.
 - apply Preserved;exact Initial.
Qed.

(** The byte inputs in the arithmetic theorem are the original source loads,
    at their derived consecutive indices, in the original memory. *)
Theorem dot_lane_actual_read : forall cfg context memory env inputs previous offset lane index,
 (offset<16)%nat -> 0<=index+Z.of_nat offset<18446744073709551616 ->
 Forall (dot_recipe_fact cfg context memory env) (dot_lane_recipes inputs previous offset lane) ->
 env (dot_index inputs)=Some (ScalarBinding (Bits Index index)) ->
 exists binding value,
 lookup_runtime_view env (dot_view inputs)=Returned binding /\
 eval_runtime_memref_load Index64 cfg (execution_access_context context) memory binding [Bits Index (index+Z.of_nat offset)]=Returned value /\
 env (dot_lane_byte lane)=Some value.
Proof.
 intros cfg context memory env inputs previous offset lane index Offset Range Facts Base.
 unfold dot_lane_recipes in Facts.
 inversion Facts as [|? ? Constant F1];subst.
 inversion F1 as [|? ? Shift F2];subst.
 inversion F2 as [|? ? Add F3];subst.
 inversion F3 as [|? ? Load F4];subst.
 assert (OffsetValue:env (dot_lane_index_constant lane)=Some (ScalarBinding (Bits Index (Z.of_nat offset)))).
 { pose proof (dot_scalar_fact_payload _ _ _ _ _ _ _ _ _ [] _ Constant eq_refl eq_refl) as Value.
   unfold make_bits in Value;rewrite normalize_bits_idempotent,normalize_bits_small in Value by (change (0<=Z.of_nat offset<18446744073709551616);lia).
   exact Value. }
 pose proof (dot_binary_fact_payload _ _ _ _ _ _ _ _ _ _ _ _ Add Base OffsetValue eq_refl) as Address.
 unfold make_bits in Address;rewrite normalize_bits_small in Address by exact Range.
 destruct Load as [binding [values [value [View [Values [Read Bound]]]]]].
 cbn [lookup_scalars] in Values;rewrite Address in Values;cbn [bind_execution] in Values;injection Values as <-.
 exists binding,value;repeat split;assumption.
Qed.
