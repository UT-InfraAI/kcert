(** A successful single-carry FP32 loop whose body returns
    [step index acc] and leaves memory unchanged computes the left fold of
    [step] over its index range. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeTypes Structured RuntimeStructured FloatingBits
 FloatingValue.
From Kcert.Spec.machine Require Import ByteMemory.
Import ListNotations.
Open Scope Z_scope.

Definition tc_word_binding raw := FloatingBinding (FloatBits Binary32 raw).
Fixpoint tc_zfold (step:Z->Z->Z) (iv:Z) (count:nat) (acc:Z) : Z := match count with
  | O=>acc | S rest=>tc_zfold step (iv+1) rest (step iv acc) end.

Theorem tc_unit_fold : forall (P:Z->Prop) fuel iw types body upper (step:Z->Z->Z) memory iv seed values final,
  (forall index acc,P acc -> P (step index acc)) ->
  (forall index acc returned next,iv<=index<upper -> P acc ->
    body index [tc_word_binding acc] memory=Returned (returned,next) ->
    returned=[tc_word_binding (step index acc)] /\ next=memory) ->
  P seed ->
  run_runtime_for fuel iw types body iv upper 1 [tc_word_binding seed] memory=Returned (values,final) ->
  values=[tc_word_binding (tc_zfold step iv (Z.to_nat (upper-iv)) seed)] /\ final=memory.
Proof.
  intros P;induction fuel as [|fuel IH];intros iw types body upper step memory iv seed values final Keep Body Seed Run;
    unfold run_runtime_for in Run;cbn [run_typed_for] in Run.
  - destruct (iv<?upper) eqn:Active;[discriminate|].
    injection Run as <- <-;apply Z.ltb_ge in Active.
    replace (Z.to_nat (upper-iv)) with O by lia;split;reflexivity.
  - destruct (iv<?upper) eqn:Active.
    + apply Z.ltb_lt in Active.
      destruct (signed_index_rangeb iw (iv+1));[|discriminate].
      destruct (body iv [tc_word_binding seed] memory) as [[returned next]|reason| |reason|reason] eqn:Iteration;
        cbn [check_typed_region_result bind_execution] in Run;try discriminate.
      destruct (runtime_arguments_check iw types returned);cbn [bind_execution] in Run;[|discriminate].
      destruct (Body iv seed returned next ltac:(lia) Seed Iteration) as [-> ->].
      destruct (IH iw types body upper step memory (iv+1) (step iv seed) values final Keep
        ltac:(intros;apply Body;[lia|assumption|assumption]) (Keep _ _ Seed) Run) as [Values Final].
      split;[|exact Final].
      replace (Z.to_nat (upper-iv)) with (S (Z.to_nat (upper-(iv+1)))) by lia.
      exact Values.
    + injection Run as <- <-;apply Z.ltb_ge in Active.
      replace (Z.to_nat (upper-iv)) with O by lia;split;reflexivity.
Qed.
Lemma tc_zfold_seq : forall step count iv acc,
  tc_zfold step (Z.of_nat iv) count acc=fold_left (fun a t=>step (Z.of_nat t) a) (seq iv count) acc.
Proof.
  intros step count;induction count;intros iv acc;[reflexivity|].
  cbn [tc_zfold seq fold_left];rewrite <-IHcount;f_equal;lia.
Qed.
