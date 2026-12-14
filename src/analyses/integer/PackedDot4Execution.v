(** The generic packed dot's arithmetic is derived from its actual decoded
    scalar run. The words are values, so no byte-load alias or transport
    premise is needed. Native PTX/compiler correspondence stays external. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding
 RuntimeMemory StructuredIR NormalizedPrimitive NormalizedVector NormalizedPackedDot4 NormalizedTernaryDot.
From Kcert.Spec.machine Require Import LaunchContext ByteMemory.
From Kcert.Analyses.integer Require Import PackedTernaryDecode PackedTernaryDot TernaryDotExecution.
From Kcert.Analyses.vector Require Import Fp16LoadRunExecution.
From Kcert.Analyses.execution Require Import IterationFootprints.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

Theorem pd4_checked_recipes : forall count inputs previous offset body lanes,
 decode_pd4_lanes count inputs previous offset body=Some lanes ->
 dot_recipes body=Some (pd4_all_recipes inputs previous offset lanes).
Proof.
 induction count;intros inputs previous offset body lanes Decode.
 - change ((match body with []=>Some []|_=>None end)=Some lanes) in Decode.
   destruct body;[injection Decode as <-;reflexivity|discriminate].
 - cbn [decode_pd4_lanes] in Decode.
   destruct (pd4_lane_ids (firstn 9 body)) as [lane|];[|discriminate].
   destruct (pd4_lane_checkedb inputs previous offset (firstn 9 body) lane) eqn:Checked;[|discriminate].
   destruct (decode_pd4_lanes count inputs (pd4_sum lane) (S offset) (skipn 9 body)) as [rest|] eqn:Rest;[|discriminate].
   injection Decode as <-;cbn [pd4_all_recipes].
   rewrite <- (firstn_skipn 9 body) at 1.
   eapply dot_recipes_append;[eapply pd4_checked_lane_recipes;exact Checked|eapply IHcount;exact Rest].
Qed.
Theorem packed_dot4_actual_execution : forall dot inputs lanes cfg context types instructions decoded env memory final last,
 decode_packed_dot4 dot=Some (inputs,lanes) ->
 decode_normalized_primitive_sequence Index64 types (packed_dot4_body dot)=Some (instructions,decoded) ->
 run_executes Index64 cfg context instructions env memory final last ->
 last=memory /\ existing_bindings_preserved env final /\
 Forall (dot_recipe_fact cfg context memory final) (pd4_all_recipes inputs (pd4_accumulator inputs) 0 lanes).
Proof.
 intros dot inputs lanes cfg context types instructions decoded env memory final last Shape Decode Executes.
 unfold decode_packed_dot4 in Shape.
 destruct (pd4_initial_inputs (packed_dot4_body dot)) as [found|];[|discriminate].
 destruct (forallb _ _);[|discriminate].
 destruct (decode_pd4_lanes 4 found (pd4_accumulator found) 0 (packed_dot4_body dot)) as [results|] eqn:Results;[|discriminate].
 injection Shape as <- <-;eapply dot_actual_run_facts;
 [exact Decode|eapply pd4_checked_recipes;exact Results|exact Executes].
Qed.

Lemma pd4_extract_signed_byte : forall cfg context memory env input shift_id shifted_id byte_id signed_id word shift,
 0<=word<4294967296 -> 0<=shift<32 ->
 env input=Some (ScalarBinding (Bits (Integer W32) word)) ->
 env shift_id=Some (ScalarBinding (Bits (Integer W32) shift)) ->
 dot_recipe_fact cfg context memory env (DotScalarRecipe shifted_id (Binary ShiftRightU)
   [Integer W32;Integer W32] (Integer W32) [input;shift_id]) ->
 dot_recipe_fact cfg context memory env (DotScalarRecipe byte_id (Cast Truncate)
   [Integer W32] (Integer W8) [shifted_id]) ->
 dot_recipe_fact cfg context memory env (DotScalarRecipe signed_id (Cast ExtendS)
   [Integer W8] (Integer W32) [byte_id]) ->
 env signed_id=Some (ScalarBinding (make_bits Index64 (Integer W32) (ternary_signed_byte word shift))).
Proof.
 intros cfg context memory env input shift_id shifted_id byte_id signed_id word shift Word Shift
  Input ShiftBinding Shifted Truncated Extended.
 pose proof (dot_binary_fact_payload _ _ _ _ _ _ _ _ _ _ _ (Z.shiftr word shift)
  Shifted Input ShiftBinding ltac:(change ((if shift <? 32 then Returned (PayloadBits (Z.shiftr word shift)) else Returned PayloadPoison)=Returned (PayloadBits (Z.shiftr word shift)));assert (Small:(shift <? 32)=true) by (apply Z.ltb_lt;lia);rewrite Small;reflexivity)) as ShiftValue.
 unfold make_bits in ShiftValue;rewrite dot_shift_word_canonical in ShiftValue by lia.
 assert (Byte:env byte_id=Some (ScalarBinding (Bits (Integer W8) (Z.shiftr word shift mod 256)))).
 { eapply dot_scalar_fact_payload with (values:=[Bits (Integer W32) (Z.shiftr word shift)]);
   [exact Truncated|cbn [lookup_scalars];rewrite ShiftValue;reflexivity|reflexivity]. }
 pose proof (dot_scalar_fact_payload cfg context memory env signed_id (Cast ExtendS)
  [Integer W8] (Integer W32) [byte_id] [Bits (Integer W8) (Z.shiftr word shift mod 256)]
  (signed_bits Index64 (Integer W8) (Z.shiftr word shift mod 256)) Extended
  ltac:(cbn [lookup_scalars];rewrite Byte;reflexivity) eq_refl) as Signed.
 rewrite dot_signed_packet_byte in Signed;exact Signed.
Qed.
Lemma pd4_normalized_product : forall a b,
 normalize_bits Index64 (Integer W32)
  (normalize_bits Index64 (Integer W32) a*normalize_bits Index64 (Integer W32) b)=
 normalize_bits Index64 (Integer W32) (a*b).
Proof. intros;change (((a mod 4294967296)*(b mod 4294967296)) mod 4294967296=(a*b) mod 4294967296).
 rewrite <- Z.mul_mod by lia;reflexivity. Qed.
Theorem pd4_lane_actual_sum : forall cfg context memory env inputs previous offset lane a b accumulator,
 (offset<4)%nat -> 0<=a<4294967296 -> 0<=b<4294967296 ->
 Forall (dot_recipe_fact cfg context memory env) (pd4_lane_recipes inputs previous offset lane) ->
 env (pd4_left inputs)=Some (ScalarBinding (Bits (Integer W32) a)) ->
 env (pd4_right inputs)=Some (ScalarBinding (Bits (Integer W32) b)) ->
 env previous=Some (ScalarBinding (Bits (Integer W32) accumulator)) ->
 env (pd4_sum lane)=Some (ScalarBinding (Bits (Integer W32)
   (ternary_i32_add accumulator (ternary_signed_byte a (8*Z.of_nat offset)*ternary_signed_byte b (8*Z.of_nat offset))))).
Proof.
 intros cfg context memory env inputs previous offset lane a b accumulator Offset A B Facts Left Right Initial.
 unfold pd4_lane_recipes in Facts.
 inversion Facts as [|? ? Constant F1];subst.
 inversion F1 as [|? ? LeftShift F2];subst.
 inversion F2 as [|? ? LeftTrunc F3];subst.
 inversion F3 as [|? ? LeftExtend F4];subst.
 inversion F4 as [|? ? RightShift F5];subst.
 inversion F5 as [|? ? RightTrunc F6];subst.
 inversion F6 as [|? ? RightExtend F7];subst.
 inversion F7 as [|? ? Product F8];subst.
 inversion F8 as [|? ? Sum F9];subst.
 set (shift:=8*Z.of_nat offset) in *.
 assert (ShiftRange:0<=shift<32) by (unfold shift;lia).
 assert (ShiftValue:env (pd4_shift lane)=Some (ScalarBinding (Bits (Integer W32) shift))).
 { pose proof (dot_scalar_fact_payload _ _ _ _ _ _ _ _ _ [] _ Constant eq_refl eq_refl) as Value.
   unfold make_bits in Value;rewrite normalize_bits_idempotent,normalize_bits_small in Value
     by (change (0<=shift<4294967296);lia);exact Value. }
 pose proof (pd4_extract_signed_byte _ _ _ _ _ _ _ _ _ a shift A ShiftRange Left ShiftValue LeftShift LeftTrunc LeftExtend) as WideLeft.
 pose proof (pd4_extract_signed_byte _ _ _ _ _ _ _ _ _ b shift B ShiftRange Right ShiftValue RightShift RightTrunc RightExtend) as WideRight.
 unfold make_bits in WideLeft,WideRight.
 pose proof (dot_binary_fact_payload _ _ _ _ _ _ _ _ _ _ _ _ Product WideLeft WideRight eq_refl) as Multiplied.
 unfold make_bits in Multiplied;rewrite pd4_normalized_product in Multiplied.
 pose proof (dot_binary_fact_payload _ _ _ _ _ _ _ _ _ _ _ _ Sum Initial Multiplied eq_refl) as Added.
 unfold make_bits,normalize_bits in Added.
 change (env (pd4_sum lane)=Some (ScalarBinding (Bits (Integer W32)
  ((accumulator+(ternary_signed_byte a shift*ternary_signed_byte b shift) mod 4294967296) mod 4294967296)))) in Added.
 rewrite Z.add_mod_idemp_r in Added by lia;exact Added.
Qed.
Fixpoint pd4_final_id previous lanes:=match lanes with []=>previous|lane::rest=>pd4_final_id (pd4_sum lane) rest end.
Fixpoint pd4_terms a b offset count:=match count with
 | O=>[]|S rest=>ternary_signed_byte a (8*Z.of_nat offset)*ternary_signed_byte b (8*Z.of_nat offset)::pd4_terms a b (S offset) rest end.
Theorem pd4_all_lanes_actual_sum : forall lanes cfg context memory env inputs previous offset a b accumulator,
 (offset+List.length lanes<=4)%nat -> 0<=a<4294967296 -> 0<=b<4294967296 -> 0<=accumulator<4294967296 ->
 Forall (dot_recipe_fact cfg context memory env) (pd4_all_recipes inputs previous offset lanes) ->
 env (pd4_left inputs)=Some (ScalarBinding (Bits (Integer W32) a)) ->
 env (pd4_right inputs)=Some (ScalarBinding (Bits (Integer W32) b)) ->
 env previous=Some (ScalarBinding (Bits (Integer W32) accumulator)) ->
 env (pd4_final_id previous lanes)=Some (ScalarBinding (Bits (Integer W32)
   (ternary_i32_fold (pd4_terms a b offset (List.length lanes)) accumulator))).
Proof.
 induction lanes as [|lane lanes IH];intros cfg context memory env inputs previous offset a b accumulator
  Length A B Acc Facts Left Right Initial.
 - cbn;rewrite Z.mod_small by exact Acc;exact Initial.
 - cbn [pd4_all_recipes] in Facts;apply Forall_app in Facts as [Head Tail].
   pose proof (pd4_lane_actual_sum _ _ _ _ _ _ offset lane a b accumulator ltac:(cbn in Length;lia)
     A B Head Left Right Initial) as Sum.
   cbn [pd4_final_id List.length pd4_terms ternary_i32_fold].
   eapply IH;try eassumption;[cbn in Length;lia|unfold ternary_i32_add;apply Z.mod_pos_bound;lia].
Qed.
Theorem packed_dot4_native_matches_actual_run : forall dot inputs lanes cfg context types instructions decoded env memory final last a b accumulator,
 decode_packed_dot4 dot=Some (inputs,lanes) ->
 decode_normalized_primitive_sequence Index64 types (packed_dot4_body dot)=Some (instructions,decoded) ->
 run_executes Index64 cfg context instructions env memory final last ->
 0<=a<4294967296 -> 0<=b<4294967296 -> 0<=accumulator<4294967296 ->
 env (pd4_left inputs)=Some (ScalarBinding (Bits (Integer W32) a)) ->
 env (pd4_right inputs)=Some (ScalarBinding (Bits (Integer W32) b)) ->
 env (pd4_accumulator inputs)=Some (ScalarBinding (Bits (Integer W32) accumulator)) ->
 last=memory /\ existing_bindings_preserved env final /\
 final (pd4_final_id (pd4_accumulator inputs) lanes)=Some (ScalarBinding (Bits (Integer W32) (dp4a_signed_word a b accumulator))).
Proof.
 intros dot inputs lanes cfg context types instructions decoded env memory final last a b accumulator
  Shape Decode Executes A B Acc Left Right Initial.
 destruct (packed_dot4_actual_execution _ _ _ _ _ _ _ _ _ _ _ _ Shape Decode Executes) as [Memory [Preserved Facts]].
 pose proof (packed_dot4_has_four_lanes _ _ _ Shape) as Length.
 pose proof (pd4_all_lanes_actual_sum lanes cfg context memory final inputs (pd4_accumulator inputs) 0 a b accumulator
  ltac:(rewrite Length;lia) A B Acc Facts (Preserved _ _ Left) (Preserved _ _ Right) (Preserved _ _ Initial)) as Sum.
 rewrite Length in Sum.
 change (final (pd4_final_id (pd4_accumulator inputs) lanes)=Some (ScalarBinding (Bits (Integer W32) (dp4a_signed_word a b accumulator)))) in Sum.
 auto.
Qed.
