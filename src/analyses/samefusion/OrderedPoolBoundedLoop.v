From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome RuntimeBinding RuntimeTypes Scalar Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory.
Import ListNotations.
Open Scope Z_scope.

(** Successful read-only iteration coupling needs an agreement proof only
    at indices the admitted half-open loop can actually reach. *)
Theorem opc_bounded_typed_for_lockstep (A : Type) (body other : typed_loop_body A) check iw
    fuel other_fuel lower iv upper step init memory other_memory words final other_words other_final :
  lower <= iv -> 0 < step ->
  (forall index carry written next other_written other_next,
    lower <= index < upper ->
    body index carry memory = Returned (written,next) ->
    other index carry other_memory = Returned (other_written,other_next) ->
    written = other_written /\ next = memory /\ other_next = other_memory) ->
  run_typed_for fuel iw check body iv upper step init memory = Returned (words,final) ->
  run_typed_for other_fuel iw check other iv upper step init other_memory = Returned (other_words,other_final) ->
  words = other_words /\ final = memory /\ other_final = other_memory.
Proof.
  revert other_fuel iv init words final other_words other_final.
  induction fuel as [|fuel IH]; intros [|other_fuel] iv init words final other_words other_final
    Low Step Match Run Other; cbn [run_typed_for] in Run,Other;
    destruct (iv <? upper) eqn:Live; try discriminate;
    try (injection Run as <- <-; injection Other as <- <-; auto).
  destruct (signed_index_rangeb iw (iv+step)); [|discriminate].
  unfold check_typed_region_result in Run,Other.
  destruct (body iv init memory) as [[written next]| | | |] eqn:Source;
    cbn [bind_execution] in Run; try discriminate.
  destruct (other iv init other_memory) as [[other_written other_next]| | | |] eqn:Target;
    cbn [bind_execution] in Other; try discriminate.
  apply Z.ltb_lt in Live.
  destruct (Match iv init written next other_written other_next ltac:(lia) Source Target) as [<- [-> ->]].
  destruct (check written); cbn [bind_execution] in Run,Other; try discriminate.
  apply (IH other_fuel (iv+step) written words final other_words other_final); [lia|exact Step|exact Match|exact Run|exact Other].
Qed.
