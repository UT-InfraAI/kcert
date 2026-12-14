(** A native plan is tied to a reconstructed, decoded scalar reference and
    to one of the two source-derived word-execution certificates. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar StaticTypes NormalizedTypes NormalizedPrimitive NormalizedVector
 NormalizedTernaryDot NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteEncoding.
From Kcert.Analyses Require Import integer.NormalizedI32Subgroup integer.SubgroupSourceRecipe
 integer.SubgroupSourceExecution integer.SubgroupSourceWord integer.SubgroupCapturedAddress
 integer.SubgroupInputPositions integer.SubgroupCallerViews integer.I32SubgroupEpilogue integer.SourceI32Form integer.SourceTernaryIteration readonly.ReadonlyPrefixReadSetTransport.
Import ListNotations.
Definition subgroup_canonical_dot dot:normalized_ternary_dot:={|ternary_dot_fresh_base:=ternary_dot_fresh_base dot;
 ternary_dot_body:=map subgroup_primitive_shape(ternary_dot_body dot)|}.
Definition subgroup_dot_input_types inputs:option type_environment:=
 let annotations:=[(dot_view inputs,dot_view_type inputs);(dot_index inputs,NormalizedIndex);
  (dot_word inputs,dot_i32);(dot_mask inputs,dot_i32);(dot_bias inputs,dot_i32);(dot_accumulator inputs,dot_i32)]in
 match decode_annotations Index64 annotations with
 |Some types=>Some(fold_right(fun pair next=>fun id=>if Nat.eqb id(fst pair)then Some(snd pair)else next id)
  empty_type_environment(combine(map fst annotations)types))|None=>None end.
Inductive subgroup_native_word_recipe:=
 |SubgroupNativeLoad(source:subgroup_source_load_plan)
 |SubgroupNativeDot(dot:normalized_ternary_dot)(types:type_environment)
  (wordbase wordindex weights columns:nat)(source:subgroup_source_dot_plan).
Definition subgroup_check_native_word function plan syntax:option subgroup_native_word_recipe:=
 match subgroup_word_dot(subgroup_fold plan)with
 |None=>match subgroup_check_source_load syntax with Some source=>Some(SubgroupNativeLoad source)|None=>None end
 |Some original=>let dot:=subgroup_canonical_dot original in
  match decode_ternary_dot dot with
  |Some(inputs,_)=>match function_parameters function with
   |_::(weights,_)::_=>match subgroup_word_prefix(subgroup_fold plan)with
    |indexop::_=>match subgroup_dot_input_types inputs with
     |Some types=>match primitive_operands indexop with
      |(wordbase,_)::_=>match primitive_results indexop with
       |[(wordindex,_)]=>match subgroup_check_source_dot syntax dot types wordbase wordindex weights(subgroup_columns plan)with
        |Some source=>Some(SubgroupNativeDot dot types wordbase wordindex weights(subgroup_columns plan)source)|None=>None end
       |_=>None end
      |_=>None end
     |None=>None end
    |_=>None end
   |_=>None end
  |None=>None end end.
Definition subgroup_activation_view_ids word:=match word with
 |SubgroupNativeLoad _=>[]
 |SubgroupNativeDot _ _ _ _ _ _ source=>[dot_view(subgroup_dot_inputs source)]end.
Definition subgroup_native_word_prefix syntax word:=match word with
 |SubgroupNativeLoad source=>source_i32_prefix(subgroup_load_form source)
 |SubgroupNativeDot dot types wordbase wordindex weights columns source=>
  subgroup_dot_word_prefix syntax source wordbase wordindex weights columns end.
Definition subgroup_native_initial_bits plan:=normalize_bits Index64(Integer W32)
 (match subgroup_constant_value(subgroup_root plan)(subgroup_word_initial(subgroup_fold plan))dot_i32 with
 |Some value=>value|None=>0%Z end).
Definition subgroup_native_dimensions_checkb plan:=
 (0<?subgroup_column_count plan)%Z&&(subgroup_column_count plan<=?subgroup_output_count plan)%Z&&
 (subgroup_output_count plan<?2147483648)%Z&&
 Z.eqb(subgroup_output_count plan mod subgroup_column_count plan)%Z 0&&
 Z.eqb(subgroup_output_count plan mod 4)%Z 0&&
 (0<=?subgroup_word_count plan)%Z&&(16*subgroup_word_count plan<?9223372036854775808)%Z.
Definition subgroup_native_root_checks parameters plan syntax word:=
 subgroup_native_dimensions_checkb plan&&
 subgroup_source_has_constant(source_root_prefix syntax)(source_count syntax)Index(subgroup_word_count plan)&&
 subgroup_source_has_constant(source_root_prefix syntax)(source_initial syntax)(Integer W32)(subgroup_native_initial_bits plan)&&
 subgroup_caller_fp32_viewb parameters(epi_scales(source_epilogue syntax))&&
 subgroup_caller_fp32_viewb parameters(epi_output(source_epilogue syntax))&&
 (match nth_error parameters 3 with Some(id,_)=>Nat.eqb id(epi_output(source_epilogue syntax))|None=>false end)&&
 (match word with
 |SubgroupNativeLoad source=>subgroup_caller_integer_viewb parameters(subgroup_load_view source)Store32
 |SubgroupNativeDot dot types wordbase wordindex weights columns source=>
  subgroup_caller_integer_viewb parameters weights Store32&&
  subgroup_caller_integer_viewb parameters(dot_view(subgroup_dot_inputs source))Store8&&
  subgroup_source_has_constant(source_root_prefix syntax)columns Index 16&&
  subgroup_source_has_constant(source_root_prefix syntax)(dot_mask(subgroup_dot_inputs source))(Integer W32)3&&
  subgroup_source_has_constant(source_root_prefix syntax)(dot_bias(subgroup_dot_inputs source))(Integer W32)2
 end).
Definition subgroup_capture_arithmetic_checkb syntax:=
 forallb readonly_prefix_primitiveb(source_row_prefix syntax)&&forallb readonly_prefix_primitiveb(source_column_prefix syntax).
Definition subgroup_native_source_checks parameters plan syntax word:=
 subgroup_native_root_checks parameters plan syntax word&&subgroup_capture_address_checkb syntax&&
 subgroup_capture_arithmetic_checkb syntax&&
 readonly_prefix_checkb(subgroup_epilogue_prefix(source_epilogue syntax))&&
 readonly_prefix_checkb(subgroup_native_word_prefix syntax word)&&
 subgroup_parameter_read_views_checkb parameters 3
  (readonly_prefix_views(subgroup_native_word_prefix syntax word)++
   readonly_prefix_views(subgroup_epilogue_prefix(source_epilogue syntax))++subgroup_activation_view_ids word).
Record subgroup_native_recipe:={subgroup_recipe_reference:normalized_function;subgroup_recipe_decoded:decoded_function;
 subgroup_recipe_source:subgroup_source_syntax;subgroup_recipe_word:subgroup_native_word_recipe}.
Definition subgroup_check_native_recipe function plan:=match subgroup_reference_checked function plan with
 |Some(reference,decoded,syntax)=>match subgroup_check_native_word function plan syntax with
  |Some word=>if subgroup_native_source_checks(decoded_function_parameters decoded)plan syntax word then Some{|subgroup_recipe_reference:=reference;subgroup_recipe_decoded:=decoded;
   subgroup_recipe_source:=syntax;subgroup_recipe_word:=word|}else None|None=>None end
 |None=>None end.
Definition subgroup_native_recipe_checkb function plan:=match subgroup_check_native_recipe function plan with Some _=>true|None=>false end.
Theorem subgroup_native_recipe_checked:forall function plan recipe,
 subgroup_check_native_recipe function plan=Some recipe ->
 subgroup_reference_checked function plan=Some(subgroup_recipe_reference recipe,subgroup_recipe_decoded recipe,subgroup_recipe_source recipe) /\
 subgroup_check_native_word function plan(subgroup_recipe_source recipe)=Some(subgroup_recipe_word recipe).
Proof.
 intros function plan recipe Checked;unfold subgroup_check_native_recipe in Checked.
 destruct(subgroup_reference_checked _ _)as[[[reference decoded]syntax]|]eqn:Reference;[|discriminate].
 destruct(subgroup_check_native_word _ _ _)as[word|]eqn:Word;[|discriminate].
 destruct(subgroup_native_source_checks(decoded_function_parameters decoded)plan syntax word);[|discriminate].
 injection Checked as <-;cbn;auto.
Qed.
Theorem subgroup_native_recipe_source_execution:forall function plan recipe,
 subgroup_check_native_recipe function plan=Some recipe ->
 subgroup_decode_source_function(subgroup_recipe_reference recipe)=
 Some(subgroup_recipe_decoded recipe,subgroup_recipe_source recipe) /\
 subgroup_source_controls_checkb(subgroup_recipe_source recipe)(subgroup_column_count plan)=true.
Proof.
 intros function plan recipe Checked.
 destruct(subgroup_native_recipe_checked _ _ _ Checked)as[Reference Word].
 destruct(subgroup_reference_has_decoded_execution _ _ _ _ _ Reference)as[Reconstruct[Decode Controls]];auto.
Qed.
Definition subgroup_native_word_valid syntax word:=match word with
 |SubgroupNativeLoad source=>subgroup_check_source_load syntax=Some source
 |SubgroupNativeDot dot types wordbase wordindex weights columns source=>
  subgroup_check_source_dot syntax dot types wordbase wordindex weights columns=Some source end.
Theorem subgroup_native_word_checked:forall function plan syntax word,
 subgroup_check_native_word function plan syntax=Some word ->subgroup_native_word_valid syntax word.
Proof.
 intros function plan syntax word Checked;unfold subgroup_check_native_word in Checked.
 destruct(subgroup_word_dot(subgroup_fold plan))as[original|].
 - cbv zeta in Checked.
   destruct(decode_ternary_dot(subgroup_canonical_dot original))as[[inputs lanes]|];[|discriminate].
   destruct(function_parameters function)as[|activation parameters];[discriminate|].
   destruct parameters as[|[weights weighttype]parameters];[discriminate|].
   destruct(subgroup_word_prefix(subgroup_fold plan))as[|indexop following];[discriminate|].
   destruct(subgroup_dot_input_types inputs)as[types|];[|discriminate].
   destruct(primitive_operands indexop)as[|[wordbase basetype]operands];[discriminate|].
   destruct(primitive_results indexop)as[|[wordindex indextype]results];[discriminate|].
   destruct results;[|discriminate].
   destruct(subgroup_check_source_dot _ _ _ _ _ _ _)as[source|]eqn:Source;[|discriminate].
   injection Checked as <-;exact Source.
 - destruct(subgroup_check_source_load syntax)as[source|]eqn:Source;[|discriminate].
   injection Checked as <-;exact Source.
Qed.
Definition subgroup_module_recipe_checkb source plan:=match module_items source with
 |[GpuModuleItem gpu]=>match gpu_module_functions gpu with
  |[function]=>subgroup_native_recipe_checkb function plan|_=>false end
 |_=>false end.

Theorem subgroup_native_recipe_source_checks:forall function plan recipe,
 subgroup_check_native_recipe function plan=Some recipe ->
 subgroup_native_source_checks(decoded_function_parameters(subgroup_recipe_decoded recipe))plan(subgroup_recipe_source recipe)(subgroup_recipe_word recipe)=true.
Proof.
 intros function plan recipe Checked;unfold subgroup_check_native_recipe in Checked.
 destruct(subgroup_reference_checked _ _)as[[[reference decoded]syntax]|];[|discriminate].
 destruct(subgroup_check_native_word _ _ _)as[word|];[|discriminate].
 destruct(subgroup_native_source_checks(decoded_function_parameters decoded)plan syntax word)eqn:Valid;[|discriminate].
 injection Checked as <-;exact Valid.
Qed.
