(** Source control values from executed literals or generated caller facts. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory Memref LaunchContext.
From Kcert.Analyses Require Import prefix.PrefixExecution prefix.PurePrefix prefix.ConstantPrefixBindings correspondence.SourcePrefixAffine execution.StructuredBindingFrame memory.RankOneAccess.
Import ListNotations.
Open Scope Z_scope.

Inductive original_index_origin :=
 | OriginalLiteralIndex (literal:Z)
 | OriginalAdmittedIndex (lower upper:Z).
Definition original_index_lower origin:=match origin with OriginalLiteralIndex value=>value|OriginalAdmittedIndex lower _=>lower end.
Definition original_index_upper origin:=match origin with OriginalLiteralIndex value=>value+1|OriginalAdmittedIndex _ upper=>upper end.
Definition original_index_originb iw facts prefix id origin:=match origin with
 | OriginalLiteralIndex literal=>prefix_has_index_constant prefix id literal &&nonnegative_indexb iw literal
 | OriginalAdmittedIndex lower upper=>match admission_lookup facts id with
   | Some(AdmissionIndex actual_lower actual_upper)=>Z.eqb lower actual_lower&&Z.eqb upper actual_upper&&
       (0<=?lower)&&(upper<=?scalar_half iw Index)
   | _=>false end end.

Theorem original_index_origin_bounds:forall iw facts prefix id origin,
 original_index_originb iw facts prefix id origin=true ->
 0<=original_index_lower origin /\original_index_upper origin<=scalar_half iw Index+1.
Proof.
 intros iw facts prefix id[value|lower upper]Checked;cbn[original_index_originb]in Checked.
 - apply andb_true_iff in Checked as[Literal Range];apply nonnegative_indexb_spec in Range;cbn;unfold nonnegative_index in Range;lia.
 - destruct(admission_lookup facts id)as[[ty|lo hi|width extent readable writable|format|format extent readable writable|width literal|width lo hi]|]eqn:Fact;
   try discriminate;repeat rewrite andb_true_iff in Checked;destruct Checked as[[[Lower Upper]Positive]Range].
   apply Z.leb_le in Positive,Range;cbn;lia.
Qed.
Theorem actual_original_index_origin:forall iw cfg context facts prefix id origin fuel initial memory remaining local final,
 admission_environment_models iw cfg(execution_access_context context)memory facts initial ->
 forallb pure_prefix_instruction prefix=true ->original_index_originb iw facts prefix id origin=true ->
 eval_instruction_prefix fuel iw cfg context prefix initial memory=Returned(remaining,(local,final))->
 exists value,local id=Some(ScalarBinding(Bits Index value)) /\
 0<=value<scalar_half iw Index /\original_index_lower origin<=value<original_index_upper origin.
Proof.
 intros iw cfg context facts prefix id[value|lower upper]fuel initial memory remaining local final Models Pure Checked Prefix.
 - cbn[original_index_originb]in Checked;apply andb_true_iff in Checked as[Literal Range].
   apply nonnegative_indexb_spec in Range;unfold nonnegative_index in Range.
   pose proof(checked_actual_source_index_constant _ _ _ _ _ _ _ _ _ _ _ _ Pure Literal Prefix)as Binding.
   unfold make_bits in Binding;rewrite normalize_bits_small in Binding by(pose proof(index_half_modulus iw);lia).
   exists value;split;[exact Binding|]. split;[exact Range|cbn;lia].
 - cbn[original_index_originb]in Checked.
   destruct(admission_lookup facts id)as[[ty|lo hi|width extent readable writable|format|format extent readable writable|width literal|width lo hi]|]eqn:Fact;
     try discriminate.
   repeat rewrite andb_true_iff in Checked;destruct Checked as[[[Lower Upper]Positive]Range].
   apply Z.eqb_eq in Lower,Upper;subst lo hi;apply Z.leb_le in Positive,Range.
   specialize(Models id);rewrite Fact in Models.
   destruct Models as[binding[Binding[value[Actual[Valid Bounds]]]]];subst binding.
   exists value;split;[eapply instruction_prefix_preserves_existing;[exact Prefix|exact Binding]|].
   split;[lia|exact Bounds].
Qed.

Theorem original_zero_unit_bounds:forall iw env lower upper step value,
 env lower=Some(ScalarBinding(Bits Index 0))->env upper=Some(ScalarBinding(Bits Index value))->
 env step=Some(ScalarBinding(Bits Index 1))->0<=value<scalar_half iw Index ->
 lookup_scalars env[lower;upper;step]=Returned[Bits Index 0;Bits Index value;Bits Index 1] /\
 scalar_arguments_check iw[Index;Index;Index][Bits Index 0;Bits Index value;Bits Index 1]=true.
Proof.
 intros iw env lower upper step value Lower Upper Step Range;split.
 - cbn[lookup_scalars];rewrite Lower,Upper,Step;reflexivity.
 - assert(Valid:value_wfb iw(Bits Index value)=true).
   { apply value_wfb_spec;cbn[value_well_formed];pose proof(index_half_modulus iw);lia. }
   destruct iw;cbn[scalar_arguments_check scalar_type_eqb value_type];rewrite Valid;reflexivity.
Qed.

Lemma index_half_exceeds_256:forall iw,256<scalar_half iw Index.
Proof. intros[];vm_compute;reflexivity. Qed.
