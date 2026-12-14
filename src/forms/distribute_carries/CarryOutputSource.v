(** Recover the actual full-carry loop, static tail, and final reduction from
    one reached source output body. All intermediate readonly phases retain
    the original caller memory; the suffix remains an actual source execution. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR StaticTypes ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.readonly Require Import ReadonlyRegion.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Forms.distribute_carries Require Import CarryComponentExecution.
From Kcert.Analyses.execution Require Import TerminalValueLoopExecution.
From Kcert.Analyses.memory Require Import RankOneAccess.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus.
Import ListNotations.

Record carry_column_program:={
 carry_column_prefix:list structured_instruction;
 carry_column_lower:nat;carry_column_upper:nat;carry_column_stride:nat;
 carry_column_induction:nat;carry_column_arguments:list nat;carry_column_initial:list nat;
 carry_column_results:list nat;carry_column_types:list runtime_type;carry_column_loop_body:structured_region;
 carry_column_tail:list structured_instruction;
 carry_column_reduction:structured_region;
 carry_column_seed:nat
}.
Definition carry_column_instruction program:=ForInstruction(carry_column_lower program)(carry_column_upper program)
 (carry_column_stride program)(carry_column_induction program)(carry_column_arguments program)(carry_column_initial program)
 (carry_column_results program)(carry_column_types program)(carry_column_loop_body program).
Definition carry_column_body program:=fold_right RegionDo
 (RegionDo(carry_column_instruction program)(fold_right RegionDo(carry_column_reduction program)(carry_column_tail program)))
 (carry_column_prefix program).
Record checked_carry_column_source source count ty program:={
 carry_column_source_syntax:source=carry_column_body program;
 carry_column_prefix_readonly:forallb readonly_instructionb(carry_column_prefix program)=true;
 carry_column_loop_readonly:readonly_regionb(carry_column_loop_body program)=true;
 carry_column_tail_readonly:forallb readonly_instructionb(carry_column_tail program)=true;
 carry_column_uniform_types:carry_column_types program=repeat ty count;
 carry_column_uniform_seeds:carry_column_initial program=repeat(carry_column_seed program)count;
 carry_column_argument_count:List.length(carry_column_arguments program)=count;
 carry_column_result_count:List.length(carry_column_results program)=count
}.
Definition certify_carry_column_source source count ty program:option(checked_carry_column_source source count ty program).
Proof.
 destruct(structured_region_eq_dec source(carry_column_body program))as[Syntax|Different];[|exact None].
 destruct(forallb readonly_instructionb(carry_column_prefix program))eqn:Prefix;[|exact None].
 destruct(readonly_regionb(carry_column_loop_body program))eqn:Body;[|exact None].
 destruct(forallb readonly_instructionb(carry_column_tail program))eqn:Tail;[|exact None].
 destruct(list_equalb runtime_type_eqb(carry_column_types program)(repeat ty count))eqn:Types;[|exact None].
 apply(list_equalb_spec _ _ runtime_type_eqb_spec)in Types.
 destruct(list_eq_dec Nat.eq_dec(carry_column_initial program)(repeat(carry_column_seed program)count))as[Seeds|Different];[|exact None].
 destruct(Nat.eq_dec(List.length(carry_column_arguments program))count)as[Arguments|Different];[|exact None].
 destruct(Nat.eq_dec(List.length(carry_column_results program))count)as[Results|Different];[|exact None].
 exact(Some{|carry_column_source_syntax:=Syntax;carry_column_prefix_readonly:=Prefix;carry_column_loop_readonly:=Body;
   carry_column_tail_readonly:=Tail;carry_column_uniform_types:=Types;carry_column_uniform_seeds:=Seeds;
   carry_column_argument_count:=Arguments;carry_column_result_count:=Results|}).
Defined.
Lemma known_repeated_bindings:forall count environment id value,
 environment id=Some value->lookup_bindings environment(repeat id count)=Returned(repeat value count).
Proof.
 induction count;intros environment id value Known;cbn[repeat lookup_bindings];[reflexivity|].
 rewrite Known;cbn[bind_execution];rewrite(IHcount environment id value Known);reflexivity.
Qed.

Theorem actual_carry_column_execution:forall source count ty program(checked:checked_carry_column_source source count ty program)
 fuel iw cfg context environment memory values final full seed,
 check_execution_context iw context=Returned tt->
 environment(carry_column_lower program)=Some(ScalarBinding(Bits Index 0))->
 environment(carry_column_upper program)=Some(ScalarBinding(Bits Index full))->
 environment(carry_column_stride program)=Some(ScalarBinding(Bits Index 1))->
 environment(carry_column_seed program)=Some seed->(0<=full<scalar_half iw Index)%Z->
 eval_region_in_context fuel iw cfg context YieldExit[]source environment memory=Returned(values,final)->
 exists prefix_fuel parent loop_fuel after_loop full_values reduction_fuel reduction_environment,
 eval_instruction_prefix fuel iw cfg context(carry_column_prefix program)environment memory=Returned(prefix_fuel,(parent,memory))/\
 run_runtime_for loop_fuel iw(repeat ty count)
   (ordinary_terminal_loop_body loop_fuel iw cfg context parent(carry_column_induction program)
     (carry_column_arguments program)(repeat ty count)(carry_column_loop_body program))
   0 full 1(repeat seed count)memory=Returned(full_values,memory)/\
 bind_runtime_values parent(carry_column_results program)full_values=Returned after_loop/\
 eval_instruction_prefix loop_fuel iw cfg context(carry_column_tail program)after_loop memory=
   Returned(reduction_fuel,(reduction_environment,memory))/\
 eval_region_in_context reduction_fuel iw cfg context YieldExit[](carry_column_reduction program)
   reduction_environment memory=Returned(values,final)/\
 eval_instruction_in_context iw cfg context loop_fuel(eval_region_in_context loop_fuel iw cfg context)
   (carry_column_instruction program)parent memory=Returned(after_loop,memory).
Proof.
 intros source count ty program checked fuel iw cfg context environment memory values final full seed
 Context Lower Upper Stride Seed Range Run.
 rewrite(carry_column_source_syntax _ _ _ _ checked)in Run;unfold carry_column_body in Run.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Run)as[prefix_fuel[parent[prefix_memory[Prefix Following]]]].
 assert(PrefixMemory:prefix_memory=memory).
 { eapply readonly_structured_prefix_memory;[exact(carry_column_prefix_readonly _ _ _ _ checked)|exact Prefix]. }
 subst prefix_memory.
 destruct(successful_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Following)
   as[loop_fuel[after_loop[loop_memory[Fuel[Loop Tail]]]]].
 assert(LoopMemory:loop_memory=memory).
 { eapply readonly_instruction_memory with(instruction:=carry_column_instruction program);
   [exact(carry_column_loop_readonly _ _ _ _ checked)| |exact Loop].
   intros;eapply readonly_region_memory;eassumption. }
 subst loop_memory.
 assert(ParentLower:parent(carry_column_lower program)=Some(ScalarBinding(Bits Index 0)))by
   (eapply instruction_prefix_preserves_existing;[exact Prefix|exact Lower]).
 assert(ParentUpper:parent(carry_column_upper program)=Some(ScalarBinding(Bits Index full)))by
   (eapply instruction_prefix_preserves_existing;[exact Prefix|exact Upper]).
 assert(ParentStride:parent(carry_column_stride program)=Some(ScalarBinding(Bits Index 1)))by
   (eapply instruction_prefix_preserves_existing;[exact Prefix|exact Stride]).
 assert(ParentSeed:parent(carry_column_seed program)=Some seed)by
   (eapply instruction_prefix_preserves_existing;[exact Prefix|exact Seed]).
 assert(Initial:lookup_bindings parent(carry_column_initial program)=Returned(repeat seed count)).
 { rewrite(carry_column_uniform_seeds _ _ _ _ checked);apply known_repeated_bindings;exact ParentSeed. }
 unfold carry_column_instruction in Loop;rewrite(carry_column_uniform_types _ _ _ _ checked)in Loop.
 destruct(actual_bound_terminal_loop_runtime_result loop_fuel iw cfg context(carry_column_lower program)(carry_column_upper program)
   (carry_column_stride program)(carry_column_induction program)(carry_column_arguments program)(carry_column_initial program)
   (carry_column_results program)(repeat ty count)(carry_column_loop_body program)parent memory after_loop
   0 full 1(repeat seed count)Context ParentLower ParentUpper ParentStride Initial Loop)
   as[full_values[Full Bound]].
 assert(ZeroRange:(0<=0<scalar_half iw Index)%Z)by(destruct iw;vm_compute;split;congruence).
 assert(OneRange:(0<=1<scalar_half iw Index)%Z)by(destruct iw;vm_compute;split;congruence).
 rewrite(signed_nonnegative_index iw 0 ZeroRange),(signed_nonnegative_index iw full Range),
   (signed_nonnegative_index iw 1 OneRange)in Full.
 destruct(region_prefix_returned _ _ _ _ _ _ _ _ _ _ _ _ Tail)
   as[reduction_fuel[reduction_environment[tail_memory[TailRun Reduction]]]].
 assert(TailMemory:tail_memory=memory).
 { eapply readonly_structured_prefix_memory;[exact(carry_column_tail_readonly _ _ _ _ checked)|exact TailRun]. }
 subst tail_memory.
 exists prefix_fuel,parent,loop_fuel,after_loop,full_values,reduction_fuel,reduction_environment.
 repeat split;try assumption.
 unfold carry_column_instruction;rewrite(carry_column_uniform_types _ _ _ _ checked);exact Loop.
Qed.
