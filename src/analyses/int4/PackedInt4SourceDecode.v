(** Recognize both integer decode chains in actual scalar execution history. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding ExecutionOutcome.
From Kcert.Analyses Require Import correspondence.SourceBinaryProvenance rewrite.ScalarReplayFacts int4.PackedInt4Decode int4.PackedInt4SourceBits correspondence.SourceLoadedBits readonly.ReadonlyLoadFacts.
Import ListNotations.
Open Scope Z_scope.
Record source_int4_lane:={
 source_int4_word:nat;source_int4_zero:nat;source_int4_shift:nat;source_int4_zero_shift:nat;
 source_int4_mask:nat;source_int4_zero_mask:nat;
 source_int4_word_shifted:nat;source_int4_zero_shifted:nat;
 source_int4_word_nibble:nat;source_int4_zero_nibble:nat
}.
Definition decode_source_int4_lane history result:=
 match decode_source_binary history Sub result with Some(word_nibble,zero_nibble)=>
 match decode_source_binary history And word_nibble,decode_source_binary history And zero_nibble with
 |Some(word_shifted,mask),Some(zero_shifted,zero_mask)=>
 match decode_source_binary history ShiftRightU word_shifted,decode_source_binary history ShiftRightU zero_shifted with
 |Some(word,shift),Some(zero,zero_shift)=>Some{|source_int4_word:=word;source_int4_zero:=zero;
 source_int4_shift:=shift;source_int4_zero_shift:=zero_shift;source_int4_mask:=mask;source_int4_zero_mask:=zero_mask;
 source_int4_word_shifted:=word_shifted;source_int4_zero_shifted:=zero_shifted;
 source_int4_word_nibble:=word_nibble;source_int4_zero_nibble:=zero_nibble|}
 |_,_=>None end|_,_=>None end|None=>None end.
Theorem decoded_source_int4_lane_fields:forall history result lane,
 decode_source_int4_lane history result=Some lane->
 decode_source_binary history Sub result=Some(source_int4_word_nibble lane,source_int4_zero_nibble lane)/\
 decode_source_binary history And(source_int4_word_nibble lane)=Some(source_int4_word_shifted lane,source_int4_mask lane)/\
 decode_source_binary history And(source_int4_zero_nibble lane)=Some(source_int4_zero_shifted lane,source_int4_zero_mask lane)/\
 decode_source_binary history ShiftRightU(source_int4_word_shifted lane)=Some(source_int4_word lane,source_int4_shift lane)/\
 decode_source_binary history ShiftRightU(source_int4_zero_shifted lane)=Some(source_int4_zero lane,source_int4_zero_shift lane).
Proof.
 intros history result lane Decode;unfold decode_source_int4_lane in Decode.
 destruct(decode_source_binary history Sub result)as[[wn zn]|]eqn:Subtract;[|discriminate].
 destruct(decode_source_binary history And wn)as[[ws wm]|]eqn:WordMask;[|discriminate].
 destruct(decode_source_binary history And zn)as[[zs zm]|]eqn:ZeroMask;[|discriminate].
 destruct(decode_source_binary history ShiftRightU ws)as[[word shift]|]eqn:WordShift;[|discriminate].
 destruct(decode_source_binary history ShiftRightU zs)as[[zero zero_shift]|]eqn:ZeroShift;[|discriminate].
 injection Decode as <-;repeat split;assumption.
Qed.
Theorem source_word_shift_exact:forall history result word_id shift_id iw env word shift,
 decode_source_binary history ShiftRightU result=Some(word_id,shift_id)->scalar_execution_models iw history env->
 env word_id=Some(ScalarBinding(Bits(Integer W32)word))->env shift_id=Some(ScalarBinding(Bits(Integer W32)shift))->
 value_well_formed iw(Bits(Integer W32)word)->0<=shift<32->
 env result=Some(ScalarBinding(Bits(Integer W32)(Z.shiftr word shift))).
Proof.
 intros history result word_id shift_id iw env word shift Decode Models Word Shift Valid Range.
 pose proof(source_binary_evaluated_bits history ShiftRightU result word_id shift_id iw env word shift(Z.shiftr word shift)
 Decode Models Word Shift)as Source.
 assert(Payload:eval_binary_payload iw(Integer W32)ShiftRightU(PayloadBits word)(PayloadBits shift)=Returned(PayloadBits(Z.shiftr word shift))).
 { change((if shift<?32 then Returned(PayloadBits(Z.shiftr word shift))else Returned PayloadPoison)=Returned(PayloadBits(Z.shiftr word shift))).
   assert(Guard:(shift<?32)=true)by(apply Z.ltb_lt;lia);rewrite Guard;reflexivity. }
 specialize(Source Payload);rewrite(int4_source_shift_raw iw word shift Valid ltac:(lia))in Source;exact Source.
Qed.
Theorem source_word_mask_exact:forall history result shifted_id mask_id iw env word shift,
 decode_source_binary history And result=Some(shifted_id,mask_id)->scalar_execution_models iw history env->
 env shifted_id=Some(ScalarBinding(Bits(Integer W32)(Z.shiftr word shift)))->env mask_id=Some(ScalarBinding(Bits(Integer W32)15))->
 env result=Some(ScalarBinding(Bits(Integer W32)(int4_nibble word shift))).
Proof.
 intros history result shifted_id mask_id iw env word shift Decode Models Word Mask.
 pose proof(source_binary_evaluated_bits history And result shifted_id mask_id iw env(Z.shiftr word shift)15(int4_nibble word shift)
 Decode Models Word Mask)as Source.
 assert(Payload:eval_binary_payload iw(Integer W32)And(PayloadBits(Z.shiftr word shift))(PayloadBits 15)=Returned(PayloadBits(int4_nibble word shift))).
 { unfold eval_binary_payload;rewrite int4_source_mask_exact;reflexivity. }
 specialize(Source Payload);rewrite int4_source_nibble_raw in Source;exact Source.
Qed.
Theorem source_int4_lane_exact:forall history result lane iw env word zero shift,
 decode_source_int4_lane history result=Some lane->scalar_execution_models iw history env->
 env(source_int4_word lane)=Some(ScalarBinding(Bits(Integer W32)word))->
 env(source_int4_zero lane)=Some(ScalarBinding(Bits(Integer W32)zero))->
 env(source_int4_shift lane)=Some(ScalarBinding(Bits(Integer W32)shift))->
 env(source_int4_zero_shift lane)=Some(ScalarBinding(Bits(Integer W32)shift))->
 env(source_int4_mask lane)=Some(ScalarBinding(Bits(Integer W32)15))->
 env(source_int4_zero_mask lane)=Some(ScalarBinding(Bits(Integer W32)15))->
 value_well_formed iw(Bits(Integer W32)word)->value_well_formed iw(Bits(Integer W32)zero)->0<=shift<32->
 env result=Some(ScalarBinding(make_bits iw(Integer W32)(int4_nibble word shift-int4_nibble zero shift))).
Proof.
 intros history result lane iw env word zero shift Decode Models Word Zero Shift ZeroShift Mask ZeroMask WordValid ZeroValid Range.
 destruct(decoded_source_int4_lane_fields _ _ _ Decode)as[Subtract[FirstMask[SecondMask[FirstShift SecondShift]]]].
 pose proof(source_word_shift_exact _ _ _ _ _ _ _ _ FirstShift Models Word Shift WordValid Range)as WordBits.
 pose proof(source_word_shift_exact _ _ _ _ _ _ _ _ SecondShift Models Zero ZeroShift ZeroValid Range)as ZeroBits.
 pose proof(source_word_mask_exact _ _ _ _ _ _ _ _ FirstMask Models WordBits Mask)as WordNibble.
 pose proof(source_word_mask_exact _ _ _ _ _ _ _ _ SecondMask Models ZeroBits ZeroMask)as ZeroNibble.
 eapply source_binary_evaluated_bits;[exact Subtract|exact Models|exact WordNibble|exact ZeroNibble|reflexivity].
Qed.
Theorem source_binary_first_loaded_word:forall history loads result first second fact iw cfg context memory env code,
 decode_source_binary history code result=Some(first,second)->scalar_execution_models iw history env->
 find_source_load_definition loads first=Some fact->source_load_models iw cfg context memory loads env->
 exists word,env first=Some(ScalarBinding(Bits(Integer W32)word))/\value_well_formed iw(Bits(Integer W32)word).
Proof.
 intros history loads result first second fact iw cfg context memory env code Decode Models Found Loads.
 destruct(source_binary_operands_typed _ _ _ _ _ _ _ Decode Models)as[lhs[rhs[First[Second[LeftType[LeftValid Right]]]]]].
 destruct(source_loaded_scalar_bits _ _ _ _ _ _ _ _ _ Found Loads First)as[width[bits[Value Valid]]].
 subst lhs;cbn[value_type]in LeftType;injection LeftType as ->;exists bits;auto.
Qed.
