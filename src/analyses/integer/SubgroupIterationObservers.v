(** Fixed-budget observations for both accepted readonly source bodies.
    Derive the subgroup iteration summary for the packed source K-word loop.
    The prefix is the source index addition, word load, and activation index
    multiplication. The contribution observer executes that same prefix. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps NormalizedPrimitive NormalizedVector NormalizedTernaryDot
 RuntimeBinding RuntimeMemory RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext I32Subgroup.
From Kcert.Analyses Require Import halfdot.HalfDotForm halfdot.HalfDotPrefixTransport
 prefix.PrefixExecution prefix.FloatingPrefixExecution vector.Fp16LoadRunExecution
 integer.TernaryDotExecution integer.PackedTernaryDecode integer.SourceI32Fold integer.SourceI32Form
 integer.SourceI32Load integer.SourceTernaryFold integer.SourceTernaryIteration integer.SubgroupObserverFuel readonly.ReadonlyPrefixReadSetTransport.
Import ListNotations.
Open Scope Z_scope.
Theorem subgroup_ternary_minimal_summary:forall dot inputs lanes instructions types decoded
 induction wordbase wordindex weights columns fuel cfg context parent count memory activation wordview,
 decode_ternary_dot dot=Some(inputs,lanes) ->
 decode_normalized_primitive_sequence Index64 types(ternary_dot_body dot)=Some(instructions,decoded) ->
 let prefix:=source_ternary_prefix inputs induction wordbase wordindex weights columns in
 forallb(half_dot_prefix_instructionb(dot_accumulator inputs))prefix=true ->
 dot_word inputs<>dot_accumulator inputs ->dot_index inputs<>dot_accumulator inputs ->
 parent(dot_view inputs)=Some(MemrefBinding activation) ->view_element activation=Store8 ->
 parent weights=Some(MemrefBinding wordview) ->view_element wordview=Store32 ->
 parent columns=Some(ScalarBinding(Bits Index 16)) ->
 parent(dot_mask inputs)=Some(source_i32_binding 3) ->parent(dot_bias inputs)=Some(source_i32_binding 2) ->
 16*Z.of_nat count<=9223372036854775808 ->
 source_i32_iteration_summary count
  (source_ternary_loop_body dot inputs lanes instructions prefix fuel cfg context parent induction)
  (source_ternary_term inputs prefix(List.length prefix)cfg context parent induction activation memory)memory.
Proof.
 intros dot inputs lanes instructions types decoded induction wordbase wordindex weights columns fuel cfg context parent count memory activation wordview
  Shape Decode prefix Checked WordDifferent BaseDifferent Activation ActivationWidth Weights WordWidth Columns Mask Bias Bounds
  index initial values final InBounds InitialRange Run.
 unfold source_ternary_loop_body in Run;cbn[bind_runtime_values]in Run.
 destruct(bind_fresh parent induction(ScalarBinding(make_bits Index64 Index(Z.of_nat index))))
  as[first| | | |]eqn:Induction;cbn[bind_execution]in Run;try discriminate.
 destruct(bind_fresh first(dot_accumulator inputs)(source_i32_binding initial))as[env| | | |]eqn:Carry;
  cbn[bind_execution bind_runtime_values]in Run;try discriminate.
 assert(Parent:forall id value,parent id=Some value ->env id=Some value).
 { intros id value Bound;eapply bind_fresh_preserves_known;[exact Carry|eapply bind_fresh_preserves_known;[exact Induction|exact Bound]]. }
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)as[remaining[local[state[Prefix Tail]]]].
 assert(Readonly:Forall readonly_instruction prefix).
 { unfold prefix,source_ternary_prefix;repeat constructor. }
 destruct(readonly_run_facts _ _ _ _ _ _ _ _ Readonly(source_i32_prefix_run _ _ _ _ _ _ _ _ _ _ Prefix))
  as[Memory[Preserved[Facts Fresh]]];subst state.
 assert(Kept:forall id value,parent id=Some value ->local id=Some value)by(intros;apply Preserved,Parent;assumption).
 assert(WordFact:instruction_fact Index64 cfg context memory local(LoadInstruction(dot_word inputs)weights[wordindex])).
 { rewrite Forall_forall in Facts;apply Facts;unfold prefix,source_ternary_prefix;cbn;auto. }
 destruct WordFact as[binding[args[value[View[Args[Load Word]]]]]].
 unfold lookup_runtime_view in View;rewrite(Kept _ _ Weights)in View;injection View as <-.
 destruct(source_i32_memory_load_bits _ _ _ _ _ _ WordWidth Load)as[raw[Value WordRange]];subst value.
 assert(Multiply:instruction_fact Index64 cfg context memory local
  (ScalarInstruction(dot_index inputs)source_ternary_index_mul[induction;columns])).
 { rewrite Forall_forall in Facts;apply Facts;unfold prefix,source_ternary_prefix;cbn;auto. }
 assert(Recipe:dot_recipe_fact cfg context memory local
  (DotScalarRecipe(dot_index inputs)(Binary Mul)[Index;Index]Index[induction;columns])).
 { destruct Multiply as[operands[value[Operands[Value Bound]]]];
   exists source_ternary_index_mul,operands,value;repeat split;try reflexivity;assumption. }
 assert(IndexRange:0<=Z.of_nat index<18446744073709551616)by lia.
 assert(IndexValue:local induction=Some(ScalarBinding(Bits Index(Z.of_nat index)))).
 { eapply Preserved;pose proof(bind_fresh_lookup _ _ _ _ Induction)as Known.
   unfold make_bits in Known;rewrite normalize_bits_small in Known by exact IndexRange.
   eapply bind_fresh_preserves_known;[exact Carry|exact Known]. }
 pose proof(dot_binary_fact_payload _ _ _ _ _ _ _ _ _ (Z.of_nat index)16(Z.of_nat index*16)
  Recipe IndexValue(Kept _ _ Columns)eq_refl)as Base.
 unfold make_bits in Base;rewrite normalize_bits_small in Base by(change(0<=Z.of_nat index*16<18446744073709551616);lia).
 assert(Initial:local(dot_accumulator inputs)=Some(source_i32_binding initial))
  by(apply Preserved;eapply bind_fresh_lookup;exact Carry).
 destruct(source_dot_region_value dot inputs lanes cfg context types instructions decoded local memory remaining values final
  activation(Z.of_nat index*16)raw initial Shape Decode ActivationWidth
  (Kept _ _ Activation)Base ltac:(lia)ltac:(lia)Word WordRange(Kept _ _ Mask)(Kept _ _ Bias)Initial InitialRange Tail)
  as[bytes[Read[Values Memory]]].
 destruct(source_i32_bindings_except _ _ _ _ _ _ _ Induction Carry)as[zero[Zero Agree]].
 destruct(half_dot_prefix_transport _ _ _ _ _ _ _ _ _ _ _ _ Checked Agree Prefix)
  as[after[Other[Same[OriginalCarry ZeroCarry]]]].
 assert(Observed:observe_source_ternary_term inputs prefix fuel cfg context parent induction activation index memory=
  Some(ternary_i32_fold(dot_source_terms raw 0 bytes)0)).
 { unfold observe_source_ternary_term;rewrite Zero,Other.
   rewrite <-(Same _ WordDifferent),<-(Same _ BaseDifferent),Word,Base,Read;reflexivity. }
 pose proof(subgroup_ternary_observer_minimal inputs prefix fuel cfg context parent induction activation index memory
  (ternary_i32_fold(dot_source_terms raw 0 bytes)0)eq_refl Observed)as Minimal.
 unfold source_ternary_term;rewrite Minimal;split;assumption.
Qed.

Theorem subgroup_i32_load_minimal_summary:forall form prefix view indices fuel cfg context parent induction count memory descriptor,
 source_i32_formb form=true ->
 source_i32_prefix form=prefix++[LoadInstruction(source_i32_term form)view indices] ->
 parent view=Some(MemrefBinding descriptor) ->view_element descriptor=Store32 ->
 source_i32_iteration_summary count(source_i32_loop_body form fuel cfg context parent induction)
  (source_i32_observed_value form(List.length(source_i32_prefix form))cfg context parent induction memory)memory.
Proof.
 intros form prefix view indices fuel cfg context parent induction count memory descriptor Checked Shape View Width
  index initial values final InBounds InitialRange Run.
 unfold source_i32_loop_body in Run;cbn[bind_runtime_values]in Run.
 destruct(bind_fresh parent induction(ScalarBinding(make_bits Index64 Index(Z.of_nat index))))
  as[first| | | |]eqn:Induction;cbn[bind_execution]in Run;try discriminate.
 destruct(bind_fresh first(source_i32_carry form)(source_i32_binding initial))as[env| | | |]eqn:Carry;
  cbn[bind_execution bind_runtime_values]in Run;try discriminate.
 assert(EnvironmentView:env view=Some(MemrefBinding descriptor)).
 { eapply bind_fresh_preserves_known;[exact Carry|eapply bind_fresh_preserves_known;[exact Induction|exact View]]. }
 unfold source_i32_form_region in Run.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)as[remaining[local[state[Prefix Tail]]]].
 assert(PrefixChecked:forallb(half_dot_prefix_instructionb(source_i32_carry form))(source_i32_prefix form)=true)
  by(exact(proj2(proj1(Bool.andb_true_iff _ _)Checked))).
 assert(Readonly:Forall(readonly_instruction)(source_i32_prefix form)).
 { apply Forall_forall;intros instruction Member.
   rewrite forallb_forall in PrefixChecked;specialize(PrefixChecked instruction Member).
   destruct instruction;cbn[half_dot_prefix_instructionb half_dot_prefix_ids]in PrefixChecked;try discriminate;exact I. }
 destruct(readonly_run_facts _ _ _ _ _ _ _ _ Readonly(source_i32_prefix_run _ _ _ _ _ _ _ _ _ _ Prefix))
  as[Memory[Preserved[Facts Fresh]]];subst state.
 assert(LoadFact:instruction_fact Index64 cfg context memory local(LoadInstruction(source_i32_term form)view indices)).
 { rewrite Forall_forall in Facts;apply Facts;rewrite Shape;apply in_or_app;right;left;reflexivity. }
 destruct LoadFact as[binding[args[value[KnownView[Args[Load Term]]]]]].
 unfold lookup_runtime_view in KnownView;rewrite(Preserved _ _ EnvironmentView)in KnownView;injection KnownView as <-.
 destruct(source_i32_memory_load_bits _ _ _ _ _ _ Width Load)as[raw[Value Range]];subst value.
 destruct(source_i32_bindings_except _ _ _ _ _ _ _ Induction Carry)as[zero[Zero Agree]].
 destruct(half_dot_prefix_transport _ _ _ _ _ _ _ _ _ _ _ _ PrefixChecked Agree Prefix)
  as[after[Other[Same[OriginalCarry ZeroCarry]]]].
 assert(Different:source_i32_term form<>source_i32_carry form).
 { apply Bool.andb_true_iff in Checked as[Different _];apply Bool.negb_true_iff,Nat.eqb_neq in Different;exact Different. }
 assert(Observed:observe_source_i32_term form fuel cfg context parent induction index memory=Some raw).
 { unfold observe_source_i32_term;rewrite Zero,Other;rewrite <-(Same _ Different),Term;reflexivity. }
 assert(Primitive:forallb readonly_prefix_primitiveb(source_i32_prefix form)=true).
 { apply forallb_forall;intros instruction Member;rewrite forallb_forall in PrefixChecked.
   specialize(PrefixChecked instruction Member);destruct instruction;cbn in PrefixChecked|-*;try discriminate;reflexivity. }
 pose proof(subgroup_i32_observer_minimal form fuel cfg context parent induction index memory raw Primitive Observed)as Minimal.
 unfold source_i32_observed_value;rewrite Minimal.
 eapply source_i32_tail_value;[|exact Term|exact Tail].
 eapply Preserved;apply(bind_fresh_lookup _ _ _ _ Carry).
Qed.
