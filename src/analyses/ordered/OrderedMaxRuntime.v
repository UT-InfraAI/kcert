(** * Exact ordered maximum in the shared typed runtime, including poison. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding RuntimeTypes
  FloatingOps FloatingConversions FloatingCompute ExecutionOutcome.
From Kcert.Analyses Require Import ordered.OrderedMaxValue.
Import ListNotations.
Open Scope Z_scope.

Definition max_word := option Z.
Definition max_flag := option bool.
Definition max_word_valid (word:max_word) :=
  match word with Some raw=>floating_raw_validb Binary32 raw=true | None=>True end.
Definition max_word_binding (word:max_word) := FloatingBinding
  (match word with Some raw=>FloatBits Binary32 raw | None=>FloatPoison Binary32 end).
Definition max_flag_value (flag:max_flag) :=
  match flag with Some bit=>Bits (Integer W1) (if bit then 1 else 0) | None=>Poison (Integer W1) end.
Definition max_flag_binding flag := ScalarBinding (max_flag_value flag).
Definition max_compare predicate (first second:max_word) : max_flag :=
  match first,second with Some a,Some b=>Some (floating_compare_result predicate
    (SpecFloat.SFcompare (floating_compute_decode Binary32 a) (floating_compute_decode Binary32 b)))
  | _,_=>None end.
Definition max_select (condition:max_flag) (yes no:max_word) : max_word :=
  match condition with Some true=>yes | Some false=>no | None=>None end.
(* A select, rather than an eager OR, lets a defined last NaN override an
   earlier poisoned accumulator exactly as the original chain does. *)
Definition max_choose (unordered greater:max_flag) : max_flag :=
  match unordered with Some true=>Some true | Some false=>greater | None=>None end.
Definition max_choose_operation :=
  {|scalar_instruction:=Select;scalar_operands:=[Integer W1;Integer W1;Integer W1];
    scalar_result:=Integer W1;scalar_properties:=[]|}.

Lemma max_word_checked : forall iw word,
  max_word_valid word -> runtime_binding_check iw (FloatingType Binary32) (max_word_binding word)=true.
Proof. intros iw [raw|] H;cbn in *;[rewrite H|];reflexivity. Qed.
Lemma max_flag_checked : forall iw flag,
  runtime_binding_check iw (ScalarType (Integer W1)) (max_flag_binding flag)=true.
Proof. intros iw [[|]|];reflexivity. Qed.
Lemma max_word_from_checked : forall iw binding,
  runtime_binding_check iw (FloatingType Binary32) binding=true ->
  exists word,binding=max_word_binding word /\ max_word_valid word.
Proof.
  intros iw [integer|view|[format raw|format]|format view] H;cbn in H;try discriminate;
    destruct format;try discriminate.
  - exists (Some raw);split;[reflexivity|exact H].
  - exists None;split;[reflexivity|exact I].
Qed.
Lemma max_compare_eval : forall iw predicate a b,
  max_word_valid a -> max_word_valid b ->
  eval_floating iw (FloatCompare Binary32 predicate) [max_word_binding a;max_word_binding b]=
    Returned (max_flag_binding (max_compare predicate a b)).
Proof.
  intros iw predicate a b Ha Hb;apply eval_floating_checked_payload.
  - reflexivity.
  - cbn [floating_operation_operands runtime_arguments_check].
    rewrite (max_word_checked _ _ Ha),(max_word_checked _ _ Hb);reflexivity.
  - destruct a as [a|],b as [b|];cbn [eval_floating_payload max_word_binding max_compare
      floating_compute_compare] in *;try reflexivity.
    unfold floating_compute_compare;change (floating_raw_validb Binary32 a=true) in Ha;
      change (floating_raw_validb Binary32 b=true) in Hb;rewrite Ha,Hb;cbn.
    destruct (floating_compare_result predicate _);reflexivity.
  - apply max_flag_checked.
Qed.
Lemma max_select_valid : forall condition yes no,
  max_word_valid yes -> max_word_valid no -> max_word_valid (max_select condition yes no).
Proof. intros [[|]|] yes no Hy Hn;assumption || exact I. Qed.
Lemma max_select_eval : forall iw condition yes no,
  max_word_valid yes -> max_word_valid no ->
  eval_floating iw (FloatSelect Binary32)
    [max_flag_binding condition;max_word_binding yes;max_word_binding no]=
    Returned (max_word_binding (max_select condition yes no)).
Proof.
  intros iw condition yes no Hy Hn;apply eval_floating_checked_payload.
  - reflexivity.
  - cbn [floating_operation_operands runtime_arguments_check].
    rewrite max_flag_checked,(max_word_checked _ _ Hy),(max_word_checked _ _ Hn);reflexivity.
  - destruct condition as [[|]|];reflexivity.
  - apply max_word_checked,max_select_valid;assumption.
Qed.
Lemma max_choose_eval : forall iw unordered greater,
  eval_scalar iw max_choose_operation
    [max_flag_value unordered;max_flag_value unordered;max_flag_value greater]=
    Returned (max_flag_value (max_choose unordered greater)).
Proof. intros iw [[|]|] [[|]|];reflexivity. Qed.

Definition max_source_result acc x :=
  max_select (max_compare FloatOrderedLessEqual x x)
    (max_select (max_compare FloatOrderedLessEqual acc acc)
      (max_select (max_compare FloatOrderedLessEqual x acc) acc x) acc) x.
Definition max_compact_result acc x :=
  max_select (max_choose (max_compare FloatUnordered x x) (max_compare FloatOrderedGreater x acc)) x acc.
Theorem max_runtime_identical : forall acc x,max_source_result acc x=max_compact_result acc x.
Proof.
  intros [acc|] [x|];unfold max_source_result,max_compact_result;
    cbn [max_compare max_select max_choose];try reflexivity.
  - pose proof (ordered_max_raw_identical Binary32 acc x) as Law.
    unfold ordered_max_source_value,ordered_max_compact_value in Law.
    destruct (floating_compare_result FloatOrderedLessEqual
      (SpecFloat.SFcompare (floating_compute_decode Binary32 acc) (floating_compute_decode Binary32 acc)));
    destruct (floating_compare_result FloatOrderedLessEqual
      (SpecFloat.SFcompare (floating_compute_decode Binary32 x) (floating_compute_decode Binary32 acc)));
    destruct (floating_compare_result FloatOrderedLessEqual
      (SpecFloat.SFcompare (floating_compute_decode Binary32 x) (floating_compute_decode Binary32 x)));
    destruct (floating_compare_result FloatOrderedGreater
      (SpecFloat.SFcompare (floating_compute_decode Binary32 x) (floating_compute_decode Binary32 acc)));
    destruct (floating_compare_result FloatUnordered
      (SpecFloat.SFcompare (floating_compute_decode Binary32 x) (floating_compute_decode Binary32 x)));
      cbn in *;congruence.
  - rewrite ordered_max_self_comparison.
    destruct (floating_compute_decode Binary32 x);reflexivity.
Qed.
