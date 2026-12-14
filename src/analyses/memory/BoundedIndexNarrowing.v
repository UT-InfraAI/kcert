(** derive all local narrowing bounds from scoped source facts. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality LaunchContext.
From Kcert.Analyses Require Import affine.UnsignedIntegerRanges memory.BoundedIndexArithmetic memory.RankOneAccess admission.IntegerRangeAdmission prefix.PurePrefix base.BoundedEnvironment base.BoundedBindingDomain.
Import ListNotations.
Open Scope Z_scope.

Definition source_index_range_lookup facts id := match admission_lookup facts id with
  | Some (AdmissionIndex lower upper)=>Some (lower,upper) | _=>None end.
Lemma source_index_range_lookup_sound : forall iw cfg context base facts env id lower upper,
  source_index_range_lookup facts id=Some (lower,upper) ->
  admission_environment_models iw cfg context base facts env ->
  exists bits,env id=Some (ScalarBinding (Bits Index bits)) /\
    value_well_formed iw (Bits Index bits) /\ lower<=bits<upper.
Proof.
  intros iw cfg context base facts env id lower upper Checked Models.
  unfold source_index_range_lookup in Checked.
  destruct (admission_lookup facts id) as [[ty|lo hi|storage extent read write|format|
    format extent read write|actual literal|actual lo hi]|] eqn:Found;try discriminate.
  inversion Checked;subst lo hi;specialize (Models id);rewrite Found in Models.
  destruct Models as [binding [Binding [bits [Value Rest]]]];subst binding;exists bits;auto.
Qed.

Lemma bind_scalar_above_bound : forall bound fresh env value,
  (bound<=fresh)%nat -> environment_absent_above fresh env ->
  exists after,bind_fresh env fresh (ScalarBinding value)=Returned after /\
    after fresh=Some (ScalarBinding value) /\ environments_agree_below bound env after /\
    environment_absent_above (S fresh) after.
Proof.
  intros bound fresh env value Bound Absent.
  assert (Missing:env fresh=None) by (apply Absent;lia).
  exists (fun id=>if Nat.eqb id fresh then Some (ScalarBinding value) else env id).
  assert (Bind:bind_fresh env fresh (ScalarBinding value)=
    Returned (fun id=>if Nat.eqb id fresh then Some (ScalarBinding value) else env id))
    by (unfold bind_fresh;rewrite Missing;reflexivity).
  split;[exact Bind|split;[cbn;rewrite Nat.eqb_refl;reflexivity|split]].
  - eapply fresh_binding_preserves_below;eassumption.
  - intros id Above;destruct (Nat.eqb id fresh) eqn:Equal;
      [apply Nat.eqb_eq in Equal;lia|apply Absent;lia].
Qed.

Definition narrow_index_binary_prefix width code result first second fresh :=
  [ScalarInstruction fresh (bounded_index_cast_operation width) [first];
   ScalarInstruction (fresh+1)%nat (bounded_index_cast_operation width) [second];
   ScalarInstruction (fresh+2)%nat (unsigned_integer_binary_operation width code) [fresh;(fresh+1)%nat];
   ScalarInstruction result (unsigned_index_widen_operation width) [(fresh+2)%nat]].

Lemma bind_scalar_below_absent_bound : forall bound env id value after,
  (id<bound)%nat -> environment_absent_above bound env ->
  bind_fresh env id value=Returned after -> environment_absent_above bound after.
Proof.
  intros bound env id value after Below Absent Bound other Above.
  rewrite (bind_fresh_frame env id value after other Bound ltac:(lia));apply Absent;exact Above.
Qed.

Definition derive_index_binary_narrow iw facts width code first second :=
  match source_index_range_lookup facts first,source_index_range_lookup facts second with
  | Some (lower,upper),Some (divisor,divisor_end)=>
      if (0<=?lower) && (lower<?upper) && (upper<=?scalar_half iw Index) &&
         (upper<=?scalar_modulus iw (Integer width)) &&
         (0<=?divisor) && (divisor<?divisor_end) && (divisor_end<=?scalar_half iw Index) &&
         (divisor_end<=?scalar_modulus iw (Integer width)) then
        match unsigned_integer_binary_interval code lower upper divisor divisor_end with
        | Some (result_lower,result_upper)=>
            if (0<=?result_lower) && (result_lower<?result_upper) &&
              (result_upper<=?scalar_half iw Index) && (result_upper<=?scalar_modulus iw (Integer width))
            then Some (result_lower,result_upper) else None
        | None=>None end
      else None
  | _,_=>None end.

Theorem derived_index_binary_narrow_correspondence : forall iw cfg context base facts env width code first second lower upper,
  derive_index_binary_narrow iw facts width code first second=Some (lower,upper) ->
  admission_environment_models iw cfg context base facts env ->
  exists left right,
    env first=Some (ScalarBinding (Bits Index left)) /\
    env second=Some (ScalarBinding (Bits Index right)) /\
    value_well_formed iw (Bits Index left) /\ value_well_formed iw (Bits Index right) /\
    value_well_formed iw (Bits (Integer width) left) /\ value_well_formed iw (Bits (Integer width) right) /\
    value_well_formed iw (Bits Index (unsigned_integer_binary_value code left right)) /\
    value_well_formed iw (Bits (Integer width) (unsigned_integer_binary_value code left right)) /\
    lower<=unsigned_integer_binary_value code left right<upper /\
    eval_scalar iw (unsigned_index_binary_operation code) [Bits Index left;Bits Index right]=
      Returned (Bits Index (unsigned_integer_binary_value code left right)) /\
    eval_scalar iw (unsigned_integer_binary_operation width code)
      [Bits (Integer width) left;Bits (Integer width) right]=
      Returned (Bits (Integer width) (unsigned_integer_binary_value code left right)).
Proof.
  intros iw cfg context base facts env width code first second lower upper Checked Models.
  unfold derive_index_binary_narrow in Checked.
  destruct (source_index_range_lookup facts first) as [[alo ahi]|] eqn:First;[|discriminate].
  destruct (source_index_range_lookup facts second) as [[blo bhi]|] eqn:Second;[|discriminate].
  destruct ((0<=?alo) && (alo<?ahi) && (ahi<=?scalar_half iw Index) &&
    (ahi<=?scalar_modulus iw (Integer width)) && (0<=?blo) && (blo<?bhi) &&
    (bhi<=?scalar_half iw Index) && (bhi<=?scalar_modulus iw (Integer width))) eqn:Inputs;[|discriminate].
  destruct (unsigned_integer_binary_interval code alo ahi blo bhi) as [[rlo rhi]|] eqn:Interval;[|discriminate].
  destruct ((0<=?rlo) && (rlo<?rhi) && (rhi<=?scalar_half iw Index) &&
    (rhi<=?scalar_modulus iw (Integer width))) eqn:Result;[|discriminate].
  inversion Checked;subst rlo rhi.
  repeat rewrite Bool.andb_true_iff in Inputs.
  repeat rewrite Bool.andb_true_iff in Result.
  destruct Inputs as [[[[[[[ALower AOrder] AIndex] AWidth] BLower] BOrder] BIndex] BWidth].
  destruct Result as [[[RLower ROrder] RIndex] RWidth].
  apply Z.leb_le in ALower,AIndex,AWidth,BLower,BIndex,BWidth,RLower,RIndex,RWidth.
  apply Z.ltb_lt in AOrder,BOrder,ROrder.
  destruct (source_index_range_lookup_sound _ _ _ _ _ _ _ _ _ First Models)
    as [left [Left [LeftValid LeftRange]]].
  destruct (source_index_range_lookup_sound _ _ _ _ _ _ _ _ _ Second Models)
    as [right [Right [RightValid RightRange]]].
  destruct (unsigned_integer_binary_interval_sound _ _ _ _ _ _ _ _ _
    ALower AOrder BLower BOrder LeftRange RightRange Interval) as [Supported [Positive Range]].
  assert (LeftNarrow:value_well_formed iw (Bits (Integer width) left)) by (unfold value_well_formed;lia).
  assert (RightNarrow:value_well_formed iw (Bits (Integer width) right)) by (unfold value_well_formed;lia).
  assert (ResultIndex:value_well_formed iw (Bits Index (unsigned_integer_binary_value code left right))).
  { unfold value_well_formed;pose proof (index_half_modulus iw);lia. }
  assert (ResultNarrow:value_well_formed iw (Bits (Integer width) (unsigned_integer_binary_value code left right)))
    by (unfold value_well_formed;lia).
  destruct (nonwrapping_unsigned_index_integer_correspondence iw width code left right
    Supported Positive LeftValid RightValid LeftNarrow RightNarrow ResultIndex ResultNarrow) as [Wide Narrow].
  exists left,right;repeat (split;[assumption|]);assumption.
Qed.

Theorem narrow_index_binary_prefix_correspondence : forall iw cfg context base facts env target width code
    first second result fresh bound lower upper local,
  derive_index_binary_narrow iw facts width code first second=Some (lower,upper) ->
  admission_environment_models iw cfg (execution_access_context context) base facts env ->
  check_execution_context iw context=Returned tt ->
  (first<bound)%nat -> (second<bound)%nat -> (result<bound)%nat -> (bound<=fresh)%nat ->
  environments_agree_below bound env target -> environment_absent_above fresh target ->
  eval_pure_instruction iw context (ScalarInstruction result (unsigned_index_binary_operation code) [first;second]) env=
    Returned local ->
  exists after,eval_pure_prefix iw context (narrow_index_binary_prefix width code result first second fresh) target=
    Returned after /\ environments_agree_below bound local after /\ environment_absent_above (fresh+3)%nat after.
Proof.
  intros iw cfg context base facts env target width code first second result fresh bound lower upper local
    Checked Models Context FirstBound SecondBound ResultBound Bound Agree Absent Source.
  destruct (derived_index_binary_narrow_correspondence _ _ _ _ _ _ _ _ _ _ _ _ Checked Models)
    as [left [right [Left [Right [LeftValid [RightValid [LeftNarrow [RightNarrow
      [ResultIndex [ResultNarrow [Range [Wide Narrow]]]]]]]]]]]].
  unfold eval_pure_instruction in Source;rewrite Context in Source;cbn [bind_execution] in Source.
  cbn [lookup_scalars] in Source;rewrite Left,Right in Source;cbn [bind_execution] in Source;rewrite Wide in Source;
    cbn [bind_execution] in Source.
  destruct (bind_scalar_above_bound bound fresh target (Bits (Integer width) left) Bound Absent)
    as [one [BindOne [One [AgreeOne AbsentOne]]]].
  assert (AgreeFirst:environments_agree_below bound env one)
    by (eapply environments_agree_below_trans;eassumption).
  destruct (bind_scalar_above_bound bound (fresh+1)%nat one (Bits (Integer width) right) ltac:(lia)
    ltac:(replace (fresh+1)%nat with (S fresh) by lia;exact AbsentOne))
    as [two [BindTwo [Two [AgreeTwo AbsentTwo]]]].
  assert (AgreeSecond:environments_agree_below bound env two)
    by (eapply environments_agree_below_trans;eassumption).
  assert (FirstStill:two fresh=Some (ScalarBinding (Bits (Integer width) left))).
  { rewrite (bind_fresh_frame one (fresh+1)%nat (ScalarBinding (Bits (Integer width) right)) two fresh BindTwo ltac:(lia));exact One. }
  destruct (bind_scalar_above_bound bound (fresh+2)%nat two
    (Bits (Integer width) (unsigned_integer_binary_value code left right)) ltac:(lia)
    ltac:(replace (fresh+2)%nat with (S (fresh+1)) by lia;exact AbsentTwo))
    as [three [BindThree [Three [AgreeThree AbsentThree]]]].
  assert (AgreeThird:environments_agree_below bound env three)
    by (eapply environments_agree_below_trans;eassumption).
  destruct (bounded_bind_fresh bound env three result
    (ScalarBinding (Bits Index (unsigned_integer_binary_value code left right))) local AgreeThird ResultBound Source)
    as [after [BindResult ResultAgree]].
  exists after;split;[|split;[exact ResultAgree|]].
  - cbn [eval_pure_prefix narrow_index_binary_prefix];unfold eval_pure_instruction;
      rewrite Context;cbn [bind_execution].
    cbn [lookup_scalars];rewrite <-(Agree _ FirstBound),Left;cbn [bind_execution].
    rewrite (bounded_index_narrow_value _ _ _ LeftValid LeftNarrow);cbn [bind_execution];rewrite BindOne;cbn [bind_execution].
    rewrite <-(AgreeFirst _ SecondBound),Right;cbn [bind_execution].
    rewrite (bounded_index_narrow_value _ _ _ RightValid RightNarrow);cbn [bind_execution];rewrite BindTwo;cbn [bind_execution].
    rewrite FirstStill,Two;cbn [bind_execution].
    rewrite Narrow;cbn [bind_execution];rewrite BindThree;cbn [bind_execution].
    rewrite Three;cbn [bind_execution].
    rewrite (bounded_index_widen_value _ _ _ ResultIndex ResultNarrow);cbn [bind_execution];rewrite BindResult;reflexivity.
  - eapply (bind_scalar_below_absent_bound (fresh+3)%nat three result
      (ScalarBinding (Bits Index (unsigned_integer_binary_value code left right))) after);
      [lia| |exact BindResult].
    replace (fresh+3)%nat with (S (fresh+2)) by lia;exact AbsentThree.
Qed.
