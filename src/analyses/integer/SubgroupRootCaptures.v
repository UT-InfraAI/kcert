(** Checked root literals and caller types derive the reduction's captures. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome NormalizedTernaryDot NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory LaunchContext I32Subgroup.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import prefix.PurePrefix execution.IterationControl
 integer.NormalizedI32Subgroup integer.SubgroupSourceWord integer.SubgroupNativeRecipe integer.SubgroupSourceRecipe integer.SubgroupSourceExecution
 integer.SubgroupSourceCaptures integer.SubgroupCallerViews integer.SubgroupObservedTerm.
Import ListNotations.
Open Scope Z_scope.
Theorem subgroup_dimensions_source_bounds:forall plan,
 subgroup_native_dimensions_checkb plan=true ->
 0<subgroup_column_count plan /\subgroup_column_count plan<=subgroup_output_count plan /\
 subgroup_output_count plan<2147483648 /\0<=subgroup_word_count plan /\
 16*subgroup_word_count plan<9223372036854775808 /\
 0<=Z.of_nat(Z.to_nat(subgroup_word_count plan))<scalar_half Index64 Index.
Proof.
 intros plan Checked;unfold subgroup_native_dimensions_checkb in Checked.
 repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as[[[[[[Columns Outputs]Size]ModColumns]ModBlock]Words]Bound].
 apply Z.ltb_lt in Columns,Size,Bound;apply Z.leb_le in Outputs,Words.
 rewrite Z2Nat.id by exact Words;change(scalar_half Index64 Index)with 9223372036854775808;repeat split;lia.
Qed.
Theorem subgroup_recipe_root_literal:forall function plan recipe(cfg:byte_memory_config)context entry root(memory:byte_memory)id ty value,
 subgroup_check_native_recipe function plan=Some recipe ->
 check_execution_context Index64 context=Returned tt ->
 eval_pure_prefix Index64 context(source_root_prefix(subgroup_recipe_source recipe))entry=Returned root ->
 subgroup_source_has_constant(source_root_prefix(subgroup_recipe_source recipe))id ty value=true ->
 root id=Some(ScalarBinding(make_bits Index64 ty value)).
Proof.
 intros function plan recipe cfg context entry root memory id ty value Checked Context Run Literal.
 destruct(subgroup_native_recipe_source_execution _ _ _ Checked)as[Decode Controls].
 destruct(subgroup_source_function_checked _ _ _ Decode)as[Decoded[Body[Constants[Row Column]]]].
 eapply(subgroup_source_literal_capture(source_root_prefix(subgroup_recipe_source recipe))cfg context entry root memory id ty value);[exact Context|
 apply subgroup_source_constants_pure;exact Constants|apply subgroup_source_constants_readonly;exact Constants|
 exact Run|apply subgroup_source_has_constant_checked;exact Literal].
Qed.
Theorem subgroup_recipe_root_word_captures:forall function plan recipe cfg context entry root(memory:byte_memory)parameters schema values entries,
 subgroup_check_native_recipe function plan=Some recipe ->parameters=decoded_function_parameters(subgroup_recipe_decoded recipe) ->
 input_contract_valid Index64 cfg(map snd parameters)schema values entries ->parameter_environment parameters values entry ->
 check_execution_context Index64 context=Returned tt ->
 eval_pure_prefix Index64 context(source_root_prefix(subgroup_recipe_source recipe))entry=Returned root ->
 subgroup_word_captures(subgroup_recipe_word recipe)root(Z.to_nat(subgroup_word_count plan)).
Proof.
 intros function plan recipe cfg context entry root memory parameters schema values entries Checked ParametersEq Contract Parameters Context Run.
 pose proof(subgroup_native_recipe_source_checks _ _ _ Checked)as Checks.
 unfold subgroup_native_source_checks in Checks;repeat rewrite Bool.andb_true_iff in Checks.
 destruct Checks as[[[[[Roots Address]Row]Epilogue]Word]Inputs].
 unfold subgroup_native_root_checks in Roots;repeat rewrite Bool.andb_true_iff in Roots.
 destruct Roots as[[[[[[Dimensions Count]Initial]Scales]Output]Position]Captures].
 assert(RootParameters:parameter_environment parameters values root).
 { eapply parameter_environment_preserved;[eapply pure_prefix_preserves_existing;exact Run|exact Parameters]. }
 rewrite <-ParametersEq in Captures.
 destruct(subgroup_recipe_word recipe)as[source|dot types wordbase wordindex weights columns source]eqn:Kind.
 - cbn[subgroup_word_captures].
   destruct(subgroup_caller_integer_view _ _ _ _ _ _ _ _ _ Contract RootParameters Captures)
   as[descriptor[View[Width Layout]]];exists descriptor;auto.
 - cbn in Captures;repeat rewrite Bool.andb_true_iff in Captures.
   destruct Captures as[[[[Weights Activation]Columns]Mask]Bias].
   destruct(subgroup_caller_integer_view _ _ _ _ _ _ _ _ _ Contract RootParameters Weights)
   as[wordview[WeightView[WordWidth WordLayout]]].
   destruct(subgroup_caller_integer_view _ _ _ _ _ _ _ _ _ Contract RootParameters Activation)
   as[activation[ActivationView[ActivationWidth ActivationLayout]]].
   cbn[subgroup_word_captures];exists activation,wordview.
   split;[exact ActivationView|split;[exact ActivationWidth|split;[exact WeightView|split;[exact WordWidth|]]]].
   split.
   + exact(subgroup_recipe_root_literal function plan recipe cfg context entry root memory columns Index 16 Checked Context Run Columns).
   + split.
     * exact(subgroup_recipe_root_literal function plan recipe cfg context entry root memory
       (dot_mask(subgroup_dot_inputs source))(Integer W32)3 Checked Context Run Mask).
     * split.
       -- exact(subgroup_recipe_root_literal function plan recipe cfg context entry root memory
        (dot_bias(subgroup_dot_inputs source))(Integer W32)2 Checked Context Run Bias).
       -- destruct(subgroup_dimensions_source_bounds _ Dimensions)as[_[_[_[Nonnegative[Bound Rest]]]]].
          rewrite Z2Nat.id by exact Nonnegative;lia.
Qed.

Theorem subgroup_word_captures_preserved:forall word count root parent,
 (forall id value,root id=Some value ->parent id=Some value) ->
 subgroup_word_captures word root count ->subgroup_word_captures word parent count.
Proof.
 intros word count root parent Kept Captures;destruct word as[source|dot types wordbase wordindex weights columns source];
 cbn[subgroup_word_captures]in Captures|-*.
 - destruct Captures as[descriptor[View Width]];exists descriptor;split;[apply Kept;exact View|exact Width].
 - destruct Captures as[activation[wordview[Activation[ActivationWidth[Weights[WordWidth[Columns[Mask[Bias Bounds]]]]]]]]].
   exists activation,wordview;repeat split;try assumption;apply Kept;assumption.
Qed.
Theorem subgroup_recipe_root_loop_values:forall function plan recipe(cfg:byte_memory_config)context entry root(memory:byte_memory),
 subgroup_check_native_recipe function plan=Some recipe ->
 check_execution_context Index64 context=Returned tt ->
 eval_pure_prefix Index64 context(source_root_prefix(subgroup_recipe_source recipe))entry=Returned root ->
 let syntax:=subgroup_recipe_source recipe in
 root(source_zero syntax)=Some(ScalarBinding(Bits Index 0)) /\
 root(source_one syntax)=Some(ScalarBinding(Bits Index 1)) /\
 root(source_count syntax)=Some(ScalarBinding(Bits Index(Z.of_nat(Z.to_nat(subgroup_word_count plan))))) /\
 root(source_initial syntax)=Some(SourceI32Fold.source_i32_binding(subgroup_native_initial_bits plan)) /\
 0<=subgroup_native_initial_bits plan<subgroup_i32_modulus /\
 0<=Z.of_nat(Z.to_nat(subgroup_word_count plan))<scalar_half Index64 Index.
Proof.
 intros function plan recipe cfg context entry root memory Checked Context Run syntax.
 destruct(subgroup_native_recipe_source_execution _ _ _ Checked)as[Decode Controls].
 unfold subgroup_source_controls_checkb in Controls;repeat rewrite Bool.andb_true_iff in Controls.
 destruct Controls as[[Zero One]Columns].
 pose proof(subgroup_native_recipe_source_checks _ _ _ Checked)as Checks.
 unfold subgroup_native_source_checks in Checks;repeat rewrite Bool.andb_true_iff in Checks.
 destruct Checks as[[[[[Roots Address]Row]Epilogue]Word]Inputs].
 unfold subgroup_native_root_checks in Roots;repeat rewrite Bool.andb_true_iff in Roots.
 destruct Roots as[[[[[[Dimensions Count]Initial]Scales]Output]Position]Captures].
 destruct(subgroup_dimensions_source_bounds _ Dimensions)as[_[_[_[Words[Bound Range]]]]].
 assert(InitialRange:0<=subgroup_native_initial_bits plan<subgroup_i32_modulus).
 { unfold subgroup_native_initial_bits;apply normalize_bits_range. }
 split.
 - exact(subgroup_recipe_root_literal function plan recipe cfg context entry root memory(source_zero syntax)Index 0 Checked Context Run Zero).
 - split.
   + exact(subgroup_recipe_root_literal function plan recipe cfg context entry root memory(source_one syntax)Index 1 Checked Context Run One).
   + split.
     * rewrite Z2Nat.id by exact Words.
       pose proof(subgroup_recipe_root_literal function plan recipe cfg context entry root memory(source_count syntax)Index
        (subgroup_word_count plan)Checked Context Run Count)as Value.
       unfold make_bits in Value;rewrite normalize_bits_small in Value by(change(0<=subgroup_word_count plan<18446744073709551616);lia).
       exact Value.
     * split.
       -- pose proof(subgroup_recipe_root_literal function plan recipe cfg context entry root memory(source_initial syntax)(Integer W32)
          (subgroup_native_initial_bits plan)Checked Context Run Initial)as Value.
          unfold make_bits in Value;rewrite normalize_bits_small in Value by exact InitialRange;exact Value.
       -- split;assumption.
Qed.
