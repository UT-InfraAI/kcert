(** Exact exported SSA facts, independent of scoped control admission. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission.
Import ListNotations.
Fixpoint admission_copy_exports facts results source operands:option admission_facts:=match results,operands with
 |[],[]=>Some facts
 |id::rest,operand::following=>match admission_lookup source operand with
 |Some fact=>match admission_bind facts id fact with Some next=>admission_copy_exports next rest source following|None=>None end
 |None=>None end
 |_,_=>None end.
Theorem admission_copy_exports_sound:forall results operands facts source next iw cfg context base env inner values,
 admission_copy_exports facts results source operands=Some next->
 admission_environment_models iw cfg context base facts env->admission_environment_models iw cfg context base source inner->
 lookup_bindings inner operands=Returned values->
 exists local,bind_runtime_values env results values=Returned local/\admission_environment_models iw cfg context base next local.
Proof.
 induction results as[|id rest IH];intros[|operand following]facts source next iw cfg context base env inner values Copy Models Inner Values;
 cbn[admission_copy_exports]in Copy;try discriminate.
 - injection Copy as <-;cbn[lookup_bindings]in Values;injection Values as <-;exists env;auto.
 - destruct(admission_lookup source operand)as[fact|]eqn:Fact;[|discriminate].
   destruct(admission_bind facts id fact)as[bound|]eqn:Bind;[|discriminate].
   pose proof(Inner operand)as Known;rewrite Fact in Known;destruct Known as[binding[Known Meaning]].
   cbn[lookup_bindings]in Values;unfold lookup_binding in Values;rewrite Known in Values;cbn[bind_execution]in Values.
   destruct(lookup_bindings inner following)as[tail|reason| |reason|reason]eqn:Tail;cbn[bind_execution]in Values;try discriminate.
   injection Values as <-.
   destruct(admission_bind_sound _ _ _ _ _ _ _ _ _ _ Bind Models Meaning)as[first[First FirstModels]].
   destruct(IH following _ _ _ _ _ _ _ _ inner tail Copy FirstModels Inner Tail)as[local[Last LastModels]].
   exists local;split;[cbn[bind_runtime_values];rewrite First;cbn[bind_execution];exact Last|exact LastModels].
Qed.
