(** Group contiguous virtual participants without changing their execution order.
    A phase constructor can reuse this rule for its canonical execution. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome.
Fixpoint execute_participant_range{State}(step:nat->State->execution_outcome State)count first state:=
 match count with O=>Returned state|S rest=>bind_execution(step first state)
 (fun next=>execute_participant_range step rest(S first)next)end.
Fixpoint execute_participant_groups{State}(step:nat->State->execution_outcome State)groups width first state:=
 match groups with O=>Returned state|S rest=>bind_execution(execute_participant_range step width first state)
 (fun next=>execute_participant_groups step rest width(first+width)next)end.
Theorem execute_participant_range_append:forall State(step:nat->State->execution_outcome State)first_count second_count first state,
 execute_participant_range step(first_count+second_count)first state=
 bind_execution(execute_participant_range step first_count first state)
 (fun next=>execute_participant_range step second_count(first+first_count)next).
Proof.
 intros State step first_count;induction first_count as[|first_count IH];intros second_count first state.
 - cbn[execute_participant_range bind_execution];rewrite Nat.add_0_r;reflexivity.
 - cbn[Nat.add execute_participant_range].
   destruct(step first state)as[next|reason| |reason|reason];cbn[bind_execution];try reflexivity.
   rewrite IH;replace(S first+first_count)with(first+S first_count)by lia;reflexivity.
Qed.
Theorem grouped_participant_execution_is_exact:forall State(step:nat->State->execution_outcome State)groups width first state,
 execute_participant_groups step groups width first state=
 execute_participant_range step(groups*width)first state.
Proof.
 intros State step groups;induction groups as[|groups IH];intros width first state;[reflexivity|].
 cbn[execute_participant_groups Nat.mul].
 rewrite(execute_participant_range_append State step width(groups*width)first state).
 destruct(execute_participant_range step width first state)as[next|reason| |reason|reason];cbn[bind_execution];try reflexivity;apply IH.
Qed.
