(** The native contribution is an observation of the accepted source body.
    Typed views and literal captures, rather than a term callback, discharge
    both source-body summaries. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR NormalizedTernaryDot ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref.
From Kcert.Analyses Require Import integer.SourceI32Fold integer.SourceI32Form integer.SourceI32Load
 integer.SourceTernaryIteration integer.SubgroupSourceExecution integer.SubgroupSourceOutput
 integer.SubgroupSourceWord integer.SubgroupNativeRecipe integer.SubgroupInputSnapshot
 readonly.ReadonlyPrefixReadSetTransport readonly.ReadonlyAllocationLocalTransport.
Import ListNotations.
Definition subgroup_observed_term syntax word cfg context parent memory index:=match word with
 |SubgroupNativeLoad source=>source_i32_observed_value(subgroup_load_form source)
  (List.length(source_i32_prefix(subgroup_load_form source)))cfg context parent(source_induction syntax)memory index
 |SubgroupNativeDot dot types wordbase wordindex weights columns source=>
  match parent(dot_view(subgroup_dot_inputs source))with
  |Some(MemrefBinding activation)=>source_ternary_term(subgroup_dot_inputs source)
   (subgroup_dot_word_prefix syntax source wordbase wordindex weights columns)
   (List.length(subgroup_dot_word_prefix syntax source wordbase wordindex weights columns))
   cfg context parent(source_induction syntax)activation memory index
  |_=>0%Z end end.
Definition subgroup_word_captures word parent count:=match word with
 |SubgroupNativeLoad source=>exists descriptor,
  parent(subgroup_load_view source)=Some(MemrefBinding descriptor) /\view_element descriptor=Store32
 |SubgroupNativeDot dot types wordbase wordindex weights columns source=>exists activation wordview,
  parent(dot_view(subgroup_dot_inputs source))=Some(MemrefBinding activation) /\view_element activation=Store8 /\
  parent weights=Some(MemrefBinding wordview) /\view_element wordview=Store32 /\
  parent columns=Some(ScalarBinding(Bits Index 16)) /\
  parent(dot_mask(subgroup_dot_inputs source))=Some(source_i32_binding 3) /\
  parent(dot_bias(subgroup_dot_inputs source))=Some(source_i32_binding 2) /\
  (16*Z.of_nat count<=9223372036854775808)%Z end.
Theorem subgroup_observed_term_summary:forall syntax word fuel cfg context parent count memory,
 subgroup_native_word_valid syntax word ->subgroup_word_captures word parent count ->
 source_i32_iteration_summary count(subgroup_source_fold_body syntax fuel cfg context parent)
  (subgroup_observed_term syntax word cfg context parent memory)memory.
Proof.
 intros syntax word fuel cfg context parent count memory Valid Captures.
 destruct word as[source|dot types wordbase wordindex weights columns source];cbn[subgroup_word_captures]in Captures;
  cbn[subgroup_native_word_valid]in Valid.
 - destruct Captures as[descriptor[View Width]].
   change(source_i32_iteration_summary count(subgroup_source_fold_body syntax fuel cfg context parent)
    (source_i32_observed_value(subgroup_load_form source)(List.length(source_i32_prefix(subgroup_load_form source)))
    cfg context parent(source_induction syntax)memory)memory).
   eapply subgroup_source_load_summary;[exact Valid|exact View|exact Width].
 - destruct Captures as[activation[wordview[Activation[ActivationWidth[Weights[WordWidth[Columns[Mask[Bias Bounds]]]]]]]]].
   unfold subgroup_observed_term;rewrite Activation.
   eapply subgroup_source_dot_summary;[exact Valid|exact Activation|exact ActivationWidth|exact Weights|exact WordWidth|
   exact Columns|exact Mask|exact Bias|exact Bounds].
Qed.
Definition subgroup_observed_carry word:=match word with
 |SubgroupNativeLoad source=>source_i32_carry(subgroup_load_form source)
 |SubgroupNativeDot _ _ _ _ _ _ source=>dot_accumulator(subgroup_dot_inputs source)end.
Definition subgroup_observer_input_frame syntax word parent first second:=
 forall index env,bind_runtime_values parent[source_induction syntax;subgroup_observed_carry word]
  [ScalarBinding(make_bits Index64 Index(Z.of_nat index));source_i32_binding 0]=Returned env ->
  prefix_load_allocations_agree(subgroup_native_word_prefix syntax word)env first second.
Definition subgroup_activation_input_frame word parent first second:=match word with
 |SubgroupNativeLoad _=>True
 |SubgroupNativeDot _ _ _ _ _ _ source=>forall activation,
  parent(dot_view(subgroup_dot_inputs source))=Some(MemrefBinding activation) ->
  one_allocation_agreement first second(view_allocation activation)end.
Theorem subgroup_observed_term_snapshot:forall syntax word cfg context parent first second,
 readonly_prefix_checkb(subgroup_native_word_prefix syntax word)=true ->
 subgroup_observer_input_frame syntax word parent first second ->subgroup_activation_input_frame word parent first second ->
 forall index,subgroup_observed_term syntax word cfg context parent first index=
  subgroup_observed_term syntax word cfg context parent second index.
Proof.
 intros syntax word cfg context parent first second Checked Prefix Activation index.
 destruct word as[source|dot types wordbase wordindex weights columns source].
 - unfold subgroup_observed_term,source_i32_observed_value.
   rewrite(subgroup_i32_term_snapshot(subgroup_load_form source)
    (List.length(source_i32_prefix(subgroup_load_form source)))cfg context parent(source_induction syntax)index first second Checked
    ltac:(intros env Bound;exact(Prefix index env Bound)));reflexivity.
 - unfold subgroup_observed_term.
   destruct(parent(dot_view(subgroup_dot_inputs source)))as[binding|]eqn:View;
   [destruct binding as[scalar|activation|floating|format descriptor]|];try reflexivity.
   unfold source_ternary_term.
   rewrite(subgroup_ternary_term_snapshot(subgroup_dot_inputs source)
    (subgroup_dot_word_prefix syntax source wordbase wordindex weights columns)
    (List.length(subgroup_dot_word_prefix syntax source wordbase wordindex weights columns))cfg context parent
    (source_induction syntax)activation index first second Checked(Activation activation View)
    ltac:(intros env Bound;exact(Prefix index env Bound)));reflexivity.
Qed.
Theorem subgroup_observed_snapshot_summary:forall syntax word fuel cfg context parent count memory snapshot,
 subgroup_native_word_valid syntax word ->subgroup_word_captures word parent count ->
 readonly_prefix_checkb(subgroup_native_word_prefix syntax word)=true ->
 subgroup_observer_input_frame syntax word parent memory snapshot ->subgroup_activation_input_frame word parent memory snapshot ->
 source_i32_iteration_summary count(subgroup_source_fold_body syntax fuel cfg context parent)
  (subgroup_observed_term syntax word cfg context parent snapshot)memory.
Proof.
 intros syntax word fuel cfg context parent count memory snapshot Valid Captures Checked Prefix Activation index initial values final
 InBounds InitialRange Run.
 destruct(subgroup_observed_term_summary _ _ _ _ _ _ _ _ Valid Captures index initial values final InBounds InitialRange Run)
 as[Values Memory].
 rewrite(subgroup_observed_term_snapshot _ _ _ _ _ _ _ Checked Prefix Activation index)in Values;split;assumption.
Qed.
