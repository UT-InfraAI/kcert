(** Finite source check and local certificate for [loop.reindex] mode
    [interchange] (issue #1640). The source is a carry-free perfect nest
    [for i = 0 to A step 1 { for j = 0 to B step 1 { body } }] whose bounds are
    read from the admission facts, whose body is straight-line, and whose
    accesses pass [interchange_footprint_check] under the stage's input
    contract. The candidate must equal [interchange_runtime_instruction] of the
    source. Both nests then return the same environment and equivalent
    memories ([interchange_instruction_joint], [interchange_footprint_law],
    [interchange_iterations_independent]). *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence MemoryTotality FiniteMemory KernelArguments LaunchContext.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.StructuredBodyCorrespondence execution.StructuredEquality
 execution.IterationFootprints memory.IndexProvenance memory.RankOneAccess mapping.NestedOwnership
 reindex.IterationPermutation reindex.InterchangeNest reindex.InterchangeJoint reindex.InterchangeFootprint reindex.EquivReplacement.
From Kcert.Forms.loop_tile_ordered Require Import Eligibility.
From Kcert.Forms.loop_reindex Require Import CoalesceChecked.
Import ListNotations.
Open Scope Z_scope.

(** Affine facts at the body entry: the two inductions and the exact index constants. *)
Definition interchange_constant_seed facts(pair:nat*admission_fact):affine_facts:=
 match tile_index_fact facts(fst pair)with
 |Some(lower,upper)=>if upper=?lower+1 then[(fst pair,affine_literal lower)]else[]
 |None=>[] end.
Definition interchange_affine_seeds facts outer inner:affine_facts:=
 (outer,affine_row_index)::(inner,affine_column_index)::flat_map(interchange_constant_seed facts)facts.

Fixpoint nat_nodupb(ids:list nat):bool:=match ids with[]=>true|x::rest=>negb(existsb(Nat.eqb x)rest)&&nat_nodupb rest end.
Lemma nat_nodupb_sound : forall ids,nat_nodupb ids=true->NoDup ids.
Proof.
 induction ids as[|x rest IH];intros Check;cbn in Check;[constructor|].
 apply andb_true_iff in Check;destruct Check as[Fresh Rest];constructor;[|exact(IH Rest)].
 intros Member;apply negb_true_iff in Fresh;rewrite<-not_true_iff_false in Fresh;apply Fresh,existsb_exists.
 exists x;split;[exact Member|apply Nat.eqb_refl].
Qed.

Definition reindex_interchange_source_check iw parameters schema facts bound instruction:bool:=
 match coalesce_source_parts instruction with
 |Some(lower,upper,step,outer,inner_lower,inner_upper,inner_step,inner,body)=>
  match tile_index_fact facts upper,tile_index_fact facts inner_upper with
  |Some(rows_lower,rows_end),Some(width_lower,width_end)=>
   coalesce_exact_fact facts lower 0&&coalesce_exact_fact facts step 1&&
   coalesce_exact_fact facts inner_lower 0&&coalesce_exact_fact facts inner_step 1&&
   (0<=?rows_lower)&&(0<=?width_lower)&&(rows_end<=?scalar_half iw Index)&&(width_end<=?scalar_half iw Index)&&
   Nat.ltb outer bound&&Nat.ltb inner bound&&bounded_structured_regionb bound body&&nat_nodupb(map fst parameters)&&
   match interchange_region_accesses parameters(interchange_affine_seeds facts outer inner)body with
   |Some accesses=>interchange_footprint_check schema(rows_end-2)(width_end-2)(scalar_half iw Index)accesses
   |None=>false end
  |_,_=>false end
 |None=>false end.

Lemma interchange_region_accesses_leaf : forall parameters body afacts accesses,
 interchange_region_accesses parameters afacts body=Some accesses->nested_leaf_regionb body=true.
Proof.
 intros parameters body;induction body as[kind ids|instruction following IH];intros afacts accesses Walk;cbn in Walk|-*.
 - destruct kind;[|discriminate];destruct ids;[reflexivity|discriminate].
 - destruct(interchange_instruction_access parameters afacts instruction)as[head|]eqn:Head;[|discriminate].
   destruct(interchange_region_accesses parameters(affine_instruction_facts afacts instruction)following)as[rest|]eqn:Rest;[|discriminate].
   rewrite(interchange_instruction_leaf _ _ _ _ Head),(IH _ _ Rest);reflexivity.
Qed.

Lemma attached_parameters_bound : forall parameters values arguments env,NoDup(map fst parameters)->
 attach_arguments parameters values=Returned arguments->existing_bindings_preserved(argument_environment arguments)env->
 forall position id ty,nth_error parameters position=Some(id,ty)->exists value,nth_error values position=Some value /\env id=Some value.
Proof.
 intros parameters values arguments env Ids Attach Preserve position id ty Param.
 destruct(attach_arguments_exact _ _ _ Attach)as[Signature Values].
 assert(ArgumentIds:NoDup(argument_ids arguments)).
 { rewrite<-Signature in Ids;unfold argument_signature in Ids;rewrite map_map in Ids;exact Ids. }
 rewrite<-Signature in Param;unfold argument_signature in Param.
 rewrite nth_error_map in Param;destruct(nth_error arguments position)as[argument|]eqn:Argument;[|discriminate].
 injection Param as <- <-;exists(argument_binding argument);split.
 - rewrite<-Values,nth_error_map,Argument;reflexivity.
 - apply Preserve,lookup_argument_member;[exact ArgumentIds|eapply nth_error_In;exact Argument].
Qed.

Lemma interchange_seeds_model : forall iw cfg ctx base facts env outer inner rows width i j,
 admission_environment_models iw cfg ctx base facts env->interchange_guard env outer inner rows width(i,j)=true->
 Z.of_nat i<scalar_half iw Index->Z.of_nat j<scalar_half iw Index->
 affine_environment_models iw(Z.of_nat i)(Z.of_nat j)(interchange_affine_seeds facts outer inner)(interchange_env env outer inner(i,j)).
Proof.
 intros iw cfg ctx base facts env outer inner rows width i j Models Guard I J.
 apply interchange_guard_spec in Guard;destruct Guard as[_[_[Distinct[OuterFresh InnerFresh]]]].
 pose proof(index_half_modulus iw)as Half.
 intros x e Member;destruct Member as[Pair|[Pair|Member]].
 - injection Pair as<-<-;unfold interchange_env;cbn[fst snd].
   destruct(Nat.eqb_spec outer inner)as[Same|_];[contradiction|rewrite Nat.eqb_refl].
   rewrite affine_value_row;unfold make_bits;rewrite normalize_bits_small by lia;reflexivity.
 - injection Pair as<-<-;unfold interchange_env;cbn[fst snd];rewrite Nat.eqb_refl.
   rewrite affine_value_column;unfold make_bits;rewrite normalize_bits_small by lia;reflexivity.
 - apply in_flat_map in Member;destruct Member as[[key fact][_ Seed]].
   unfold interchange_constant_seed in Seed;cbn[fst]in Seed.
   destruct(tile_index_fact facts key)as[[lower upper]|]eqn:Fact;[|contradiction].
   destruct(upper=?lower+1)eqn:Exact;[|contradiction].
   destruct Seed as[Pair|[]];injection Pair as<-<-;apply Z.eqb_eq in Exact;subst upper.
   destruct(tile_index_fact_models _ _ _ _ _ _ _ _ _ Fact Models)as[bits[Binding[Valid Range]]].
   assert(bits=lower)by lia;subst bits.
   unfold interchange_env;destruct(Nat.eqb_spec key inner)as[->|_];[congruence|].
   destruct(Nat.eqb_spec key outer)as[->|_];[congruence|].
   rewrite Binding;unfold affine_value,affine_literal;cbn[affine_row affine_column affine_constant].
   replace(0*Z.of_nat i+0*Z.of_nat j+lower)with lower by ring.
   unfold make_bits;rewrite normalize_bits_small;[reflexivity|unfold value_well_formed in Valid;lia].
Qed.

Theorem checked_reindex_interchange_joint : forall iw parameters schema facts bound source candidate,
 reindex_interchange_source_check iw parameters schema facts bound source=true->
 interchange_runtime_instruction source=Some candidate->
 forall cfg context base env memory first_fuel second_fuel local final other last,
 check_execution_context iw context=Returned tt->
 admission_environment_models iw cfg(execution_access_context context)base facts env->
 contract_environment iw parameters schema cfg env->
 eval_instruction_in_context iw cfg context first_fuel(eval_region_in_context first_fuel iw cfg context)source env memory=Returned(local,final)->
 eval_instruction_in_context iw cfg context second_fuel(eval_region_in_context second_fuel iw cfg context)candidate env memory=Returned(other,last)->
 local=other /\byte_memory_equiv final last.
Proof.
 intros iw parameters schema facts bound source candidate Check Decoded cfg context base env memory first_fuel second_fuel local final other last
 Context Models[values[entries[arguments[Contract[Attach Preserve]]]]]Source Target.
 unfold reindex_interchange_source_check in Check.
 destruct(coalesce_source_parts source)as[[[[[[[[[lower upper]step]outer]inner_lower]inner_upper]inner_step]inner]body]|]eqn:Parts;[|discriminate].
 destruct(tile_index_fact facts upper)as[[rows_lower rows_end]|]eqn:RowsFact;[|discriminate].
 destruct(tile_index_fact facts inner_upper)as[[width_lower width_end]|]eqn:WidthFact;[|discriminate].
 destruct(interchange_region_accesses parameters(interchange_affine_seeds facts outer inner)body)as[accesses|]eqn:Walk;
 [|rewrite!andb_false_r in Check;discriminate].
 repeat rewrite andb_true_iff in Check.
 destruct Check as[[[[[[[[[[[[Lower Step]InnerLower]InnerStep]RowsLower]WidthLower]RowsEnd]WidthEnd]Outer]Inner]Bounded]Ids]Footprint].
 apply Z.leb_le in RowsLower,WidthLower,RowsEnd,WidthEnd;apply Nat.ltb_lt in Outer,Inner.
 rewrite(coalesce_source_parts_sound _ _ _ _ _ _ _ _ _ _ Parts)in Decoded,Source.
 cbn in Decoded;injection Decoded as<-.
 destruct(tile_index_fact_models _ _ _ _ _ _ _ _ _ RowsFact Models)as[rows[RowsBinding[_ RowsRange]]].
 destruct(tile_index_fact_models _ _ _ _ _ _ _ _ _ WidthFact Models)as[width[WidthBinding[_ WidthRange]]].
 assert(Rows:0<=rows<scalar_half iw Index)by lia.
 assert(Width:0<=width<scalar_half iw Index)by lia.
 pose proof(attached_parameters_bound parameters values arguments env(nat_nodupb_sound _ Ids)Attach Preserve)as Bound.
 assert(Seeds:forall p,interchange_guard env outer inner(Z.to_nat rows)(Z.to_nat width)p=true->
  affine_environment_models iw(Z.of_nat(fst p))(Z.of_nat(snd p))(interchange_affine_seeds facts outer inner)(interchange_env env outer inner p)).
 { intros[i j]Guard;cbn[fst snd].
   pose proof Guard as Spec;apply interchange_guard_spec in Spec;destruct Spec as[I[J _]].
   exact(interchange_seeds_model iw cfg _ base facts env outer inner _ _ i j Models Guard ltac:(lia)ltac:(lia)). }
 pose proof(interchange_footprint_law iw cfg parameters schema values entries Contract(rows_end-2)(width_end-2)accesses Footprint outer
  context body env inner(Z.to_nat rows)(Z.to_nat width)(interchange_affine_seeds facts outer inner)Bound Seeds Walk ltac:(lia)ltac:(lia))as Law.
 pose proof(interchange_iterations_independent iw cfg parameters schema values entries Contract(rows_end-2)(width_end-2)accesses Footprint
  (Z.to_nat rows)(Z.to_nat width)ltac:(lia)ltac:(lia))as Independent.
 exact(interchange_instruction_joint iw cfg context bound first_fuel second_fuel lower upper step outer inner_lower inner_upper inner_step inner body
  env memory rows width _ _ local final other last Context(interchange_region_accesses_leaf _ _ _ _ Walk)Bounded
  (coalesce_exact_fact_models _ _ _ _ _ _ _ _ Lower Models)(coalesce_exact_fact_models _ _ _ _ _ _ _ _ Step Models)
  (coalesce_exact_fact_models _ _ _ _ _ _ _ _ InnerLower Models)(coalesce_exact_fact_models _ _ _ _ _ _ _ _ InnerStep Models)
  RowsBinding WidthBinding Rows Width Law Independent Source Target).
Qed.

(** The local certificate consumed by [certify_reindex_equiv_step]. *)
Definition reindex_interchange_local_checker iw parameters schema(bound:nat)facts source candidate:
 option(equiv_instruction_rewrite iw(fun _=>True)parameters schema facts source candidate).
Proof.
 destruct(reindex_interchange_source_check iw parameters schema facts bound source)eqn:Check;[|exact None].
 destruct(interchange_runtime_instruction source)as[expected|]eqn:Decoded;[|exact None].
 destruct(structured_instruction_eq_dec expected candidate)as[Equal|Different];[|exact None];subst expected.
 refine(Some{|equiv_instruction_joint:=_|}).
 intros cfg context base env memory first_fuel second_fuel local final other last _ Context Models Caller _ First Second.
 exact(checked_reindex_interchange_joint iw parameters schema facts bound source candidate Check Decoded cfg context base env memory
  first_fuel second_fuel local final other last Context Models Caller First Second).
Defined.
