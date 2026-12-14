(** Finite value equality and adjacent bit-slice checks use actual source facts. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Analyses Require Import memory.IndexProvenance affine.EuclideanAffine affine.AffineScalarEvaluation affine.AffineIndexEquality rewrite.ScalarReplayFacts execution.StructuredEquality execution.RegionComparison execution.IterationFootprints.
Import ListNotations.
Open Scope Z_scope.
Definition source_binding_aliases(aliases:list(nat*nat))(env:runtime_environment):=forall first second,In(first,second)aliases->
 exists value,env first=Some value/\env second=Some value.
Theorem source_binding_aliases_empty:forall env,source_binding_aliases[]env.
Proof. intros env first second Member;contradiction. Qed.
Theorem source_binding_aliases_frame:forall aliases before after,
 source_binding_aliases aliases before->existing_bindings_preserved before after->source_binding_aliases aliases after.
Proof.
 intros aliases before after Aliases Frame first second Member.
 destruct(Aliases _ _ Member)as[value[First Second]];exists value;split;eapply Frame;eassumption.
Qed.
Definition typed_affine_equalb facts first second:=
 match typed_affine_lookup facts first,typed_affine_lookup facts second with
 |Some(ty,lhs),Some(other,rhs)=>scalar_type_eqb ty other&&affine_index_equalb lhs rhs
 |_,_=>false end.
Theorem typed_affine_equalb_sound:forall facts first second row column env,
 typed_affine_equalb facts first second=true->typed_affine_models row column facts env->env first=env second.
Proof.
 intros facts first second row column env Checked Models;unfold typed_affine_equalb in Checked.
 destruct(typed_affine_lookup facts first)as[[ty lhs]|]eqn:First;[|discriminate].
 destruct(typed_affine_lookup facts second)as[[other rhs]|]eqn:Second;[|discriminate].
 apply Bool.andb_true_iff in Checked as[Types Equal];apply scalar_type_eqb_spec in Types;apply affine_index_equalb_spec in Equal.
 subst other rhs;rewrite(Models _ _ _ First),(Models _ _ _ Second);reflexivity.
Qed.
Fixpoint source_alias_parent(aliases:list(nat*nat))(id:nat):option nat:=match aliases with
 |[]=>None|(original,result)::rest=>if Nat.eqb result id then Some original else source_alias_parent rest id end.
Theorem source_alias_parent_sound:forall aliases id original env,
 source_alias_parent aliases id=Some original->source_binding_aliases aliases env->env id=env original.
Proof.
 induction aliases as[|[first second]rest IH];intros id original env Found Models;[discriminate|].
 cbn[source_alias_parent]in Found;destruct(Nat.eqb second id)eqn:Same.
 - injection Found as <-;apply Nat.eqb_eq in Same;subst second.
   destruct(Models first id ltac:(left;reflexivity))as[value[Original Result]];congruence.
 - eapply IH;[exact Found|intros first' second' Member;apply Models;right;exact Member].
Qed.
Fixpoint source_alias_root fuel aliases id:=match fuel with
 |0%nat=>id|S rest=>match source_alias_parent aliases id with Some original=>source_alias_root rest aliases original|None=>id end end.
Theorem source_alias_root_sound:forall fuel aliases id env,
 source_binding_aliases aliases env->env id=env(source_alias_root fuel aliases id).
Proof.
 induction fuel as[|fuel IH];intros aliases id env Models;[reflexivity|].
 cbn[source_alias_root];destruct(source_alias_parent aliases id)as[original|]eqn:Parent;[|reflexivity].
 rewrite(source_alias_parent_sound _ _ _ _ Parent Models);apply IH;exact Models.
Qed.
Definition source_value_equalb facts aliases first second:=
 Nat.eqb(source_alias_root(List.length aliases)aliases first)(source_alias_root(List.length aliases)aliases second)||typed_affine_equalb facts first second.
Theorem source_value_equalb_sound:forall facts aliases first second row column env,
 source_value_equalb facts aliases first second=true->typed_affine_models row column facts env->
 source_binding_aliases aliases env->env first=env second.
Proof.
 intros facts aliases first second row column env Checked Models Aliases.
 unfold source_value_equalb in Checked;apply Bool.orb_true_iff in Checked as[Same|Affine].
 - apply Nat.eqb_eq in Same;rewrite(source_alias_root_sound(List.length aliases)aliases first env Aliases),Same.
   symmetry;apply source_alias_root_sound;exact Aliases.
 - eapply typed_affine_equalb_sound;eassumption.
Qed.
Fixpoint source_operands_equalb facts aliases first second:=match first,second with
 |[],[]=>true|a::rest,b::tail=>source_value_equalb facts aliases a b&&source_operands_equalb facts aliases rest tail
 |_,_=>false end.
Theorem source_operands_equalb_sound:forall first second facts aliases row column env,
 source_operands_equalb facts aliases first second=true->typed_affine_models row column facts env->
 source_binding_aliases aliases env->lookup_scalars env first=lookup_scalars env second.
Proof.
 induction first as[|a rest IH];intros[|b tail]facts aliases row column env Checked Models Aliases;cbn in Checked;try discriminate;[reflexivity|].
 apply Bool.andb_true_iff in Checked as[Head Tail].
 cbn[lookup_scalars];rewrite(source_value_equalb_sound _ _ _ _ _ _ _ Head Models Aliases),
 (IH _ _ _ _ _ _ Tail Models Aliases);reflexivity.
Qed.
Fixpoint find_source_scalar_replay history facts aliases operation operands:=match history with
 |[]=>None|definition::rest=>
 if scalar_operation_eqb(replay_source_operation definition)operation&&
 source_operands_equalb facts aliases(replay_source_operands definition)operands then Some(replay_source_result definition)
 else find_source_scalar_replay rest facts aliases operation operands end.
Theorem find_source_scalar_replay_sound:forall history facts aliases operation operands result iw row column env,
 find_source_scalar_replay history facts aliases operation operands=Some result->
 scalar_execution_models iw history env->typed_affine_models row column facts env->source_binding_aliases aliases env->
 exists args value,lookup_scalars env operands=Returned args/\eval_scalar iw operation args=Returned value/\env result=Some(ScalarBinding value).
Proof.
 induction history as[|definition rest IH];intros facts aliases operation operands result iw row column env Checked History Models Aliases;[discriminate|].
 cbn[find_source_scalar_replay]in Checked;destruct(_&&_)eqn:Guard.
 - injection Checked as <-;apply Bool.andb_true_iff in Guard as[Operation Operands].
   apply scalar_operation_eqb_spec in Operation.
   destruct(History definition ltac:(left;reflexivity))as[args[value[Args[Eval Binding]]]].
   exists args,value;split;[|split;[rewrite <-Operation;exact Eval|exact Binding]].
   rewrite <-(source_operands_equalb_sound _ _ _ _ _ _ _ Operands Models Aliases);exact Args.
 - eapply IH;[exact Checked|intros x Member;apply History;right;exact Member|exact Models|exact Aliases].
Qed.
Definition typed_affine_constantb facts id ty number:=match typed_affine_lookup facts id with
 |Some(actual,expression)=>scalar_type_eqb actual ty&&affine_index_equalb expression(affine_literal number)|None=>false end.
Theorem typed_affine_constantb_sound:forall facts id ty number row column env,
 typed_affine_constantb facts id ty number=true->typed_affine_models row column facts env->
 env id=Some(ScalarBinding(Bits ty number)).
Proof.
 intros facts id ty number row column env Checked Models;unfold typed_affine_constantb in Checked.
 destruct(typed_affine_lookup facts id)as[[actual expression]|]eqn:Fact;[|discriminate].
 apply Bool.andb_true_iff in Checked as[Types Value];apply scalar_type_eqb_spec in Types;apply affine_index_equalb_spec in Value;subst actual expression.
 rewrite(Models _ _ _ Fact);unfold affine_value,affine_literal;cbn;f_equal;f_equal;f_equal;ring.
Qed.
Definition typed_affine_bit_pairb box facts low high:=match typed_affine_lookup facts low,typed_affine_lookup facts high with
 |Some(ty,lhs),Some(other,rhs)=>scalar_type_eqb ty(Integer W32)&&scalar_type_eqb other(Integer W32)&&affine_bit_slice_pairb box lhs rhs
 |_,_=>false end.
Theorem typed_affine_bit_pairb_sound:forall box facts low high row column env,
 typed_affine_bit_pairb box facts low high=true->affine_box_contains box row column->typed_affine_models row column facts env->
 exists shift,env low=Some(ScalarBinding(Bits(Integer W32)shift))/\
 env high=Some(ScalarBinding(Bits(Integer W32)(shift+16)))/\0<=shift<16.
Proof.
 intros box facts low high row column env Checked Box Models;unfold typed_affine_bit_pairb in Checked.
 destruct(typed_affine_lookup facts low)as[[ty lhs]|]eqn:Low;[|discriminate].
 destruct(typed_affine_lookup facts high)as[[other rhs]|]eqn:High;[|discriminate].
 repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as[[LowType HighType]Checked].
 apply scalar_type_eqb_spec in LowType,HighType;subst ty other.
 destruct(affine_bit_slice_pairb_sound _ _ _ _ _ Checked Box)as[Offset Range].
 exists(affine_value lhs row column);split;[exact(Models _ _ _ Low)|split;[rewrite(Models _ _ _ High),Offset;reflexivity|exact Range]].
Qed.
