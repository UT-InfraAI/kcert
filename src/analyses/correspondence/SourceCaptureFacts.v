(** Captures export exact affine values and aliases to unchanged parent bindings.
    Internal scalar definitions stay local to the capture. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import memory.IndexProvenance affine.AffineScalarEvaluation affine.AffineValueRelations correspondence.SourceScalarState execution.IterationFootprints execution.StructuredBindingFrame execution.RuntimeResultReadFrames.
Import ListNotations.
Definition source_export_one parent inner defined result operand:source_scalar_state:=
 {|source_affine:=match typed_affine_lookup(source_affine inner)operand with
 |Some value=>(result,value)::source_affine parent|None=>source_affine parent end;
 source_scalars:=source_scalars parent;source_loads:=[];
 source_aliases:=if existsb(Nat.eqb operand)defined then source_aliases parent else(operand,result)::source_aliases parent|}.
Theorem source_export_one_sound:forall iw row column cfg context parent inner defined result operand base env inside value memory local,
 source_scalar_models iw row column cfg context parent env memory->typed_affine_models row column(source_affine inner)inside->
 (forall id,~In id defined->inside id=base id)->existing_bindings_preserved base env->
 inside operand=Some value->bind_fresh env result value=Returned local->
 source_scalar_models iw row column cfg context(source_export_one parent inner defined result operand)local memory.
Proof.
 intros iw row column cfg context parent inner defined result operand base env inside value memory local Models Inner Outside Parent Value Bind.
 pose proof(bind_fresh_preserves_existing _ _ _ _ Bind)as Frame.
 pose proof(source_drop_loads_frame iw row column cfg context parent env memory local memory Models Frame)as[Affine[Scalars[Loads Aliases]]].
 unfold source_scalar_models,source_export_one;cbn;split.
 - destruct(typed_affine_lookup(source_affine inner)operand)as[[ty expression]|]eqn:Fact;[|exact Affine].
   pose proof(Inner _ _ _ Fact)as Known;rewrite Value in Known;injection Known as ValueExact;subst value.
   eapply typed_affine_models_extend;[exact Affine|eapply bind_fresh_lookup;exact Bind].
 - split;[exact Scalars|split;[intros fact Member;contradiction|]].
   destruct(existsb(Nat.eqb operand)defined)eqn:Defined;[exact Aliases|].
   assert(External:~In operand defined).
   { intro Member;assert(Check:existsb(Nat.eqb operand)defined=true).
     { apply existsb_exists;exists operand;split;[exact Member|apply Nat.eqb_refl]. } congruence. }
   assert(Known:base operand=Some value)by(rewrite <-(Outside _ External);exact Value).
   intros first second[New|Old].
   + inversion New;subst;exists value;split.
     * eapply Frame;eapply Parent;exact Known.
     * eapply bind_fresh_lookup;exact Bind.
   + exact(Aliases _ _ Old).
Qed.
Fixpoint source_export_values parent inner defined results operands:option source_scalar_state:=match results,operands with
 |[],[]=>Some parent
 |result::following,operand::tail=>source_export_values(source_export_one parent inner defined result operand)inner defined following tail
 |_,_=>None end.
Theorem source_export_values_sound:forall results operands parent inner defined after iw row column cfg context base env inside values memory local,
 source_export_values parent inner defined results operands=Some after->
 source_scalar_models iw row column cfg context parent env memory->typed_affine_models row column(source_affine inner)inside->
 (forall id,~In id defined->inside id=base id)->existing_bindings_preserved base env->
 lookup_bindings inside operands=Returned values->bind_runtime_values env results values=Returned local->
 source_scalar_models iw row column cfg context after local memory.
Proof.
 induction results as[|result following IH];intros[|operand tail]parent inner defined after iw row column cfg context base env inside values memory local
 Export Models Inner Outside Parent Values Bind;cbn[source_export_values]in Export;try discriminate.
 - injection Export as <-;cbn[lookup_bindings]in Values;injection Values as <-;cbn[bind_runtime_values]in Bind;injection Bind as <-;exact Models.
 - cbn[lookup_bindings]in Values;unfold lookup_binding in Values.
   destruct(inside operand)as[value|]eqn:Value;cbn[bind_execution]in Values;try discriminate.
   destruct(lookup_bindings inside tail)as[remaining|reason| |reason|reason]eqn:Tail;
   cbn[bind_execution]in Values;try discriminate;injection Values as <-.
   cbn[bind_runtime_values]in Bind.
   destruct(bind_fresh env result value)as[next|reason| |reason|reason]eqn:First;
   cbn[bind_execution]in Bind;try discriminate.
   eapply IH;[exact Export| |exact Inner|exact Outside| |exact Tail|exact Bind].
   + eapply source_export_one_sound;[exact Models|exact Inner|exact Outside|exact Parent|exact Value|exact First].
   + intros id held Known;eapply bind_fresh_preserves_existing;[exact First|eapply Parent;exact Known].
Qed.
