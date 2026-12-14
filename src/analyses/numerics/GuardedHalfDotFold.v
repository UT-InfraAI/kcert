(** Shared actual-execution consumer for a two-carry guarded half reduction.
    A canonical candidate-body constructor must establish the body-to-step
    witness. The witness is a compiler proof obligation, never caller data. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics StructuredIR
  RuntimeBinding RuntimeTypes RuntimeStructured ExecutionOutcome FloatingOps
  FloatingCompute FloatingConversions AccumulationBudget FloatingNumericalBudget.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Spec.problem Require Import NumericalProfiles.
From Kcert.Spec.numerics Require Import FloatingUnits HalfDotScalar HalfDotGuards.
From Kcert.Analyses Require Import halfdot.HalfDotNumericalTrace halfdot.HalfDotFmaExecution halfdot.GuardedHalfDotBounds.
From Kcert.Spec.numerics Require Import HalfDotRuntimeGuards.
Import ListNotations.
Open Scope Z_scope.

Definition guarded_dot_flag_value (flag:bool) : scalar_value := Bits (Integer W1) (if flag then 1 else 0).
Definition guarded_dot_flag_binding flag := ScalarBinding (guarded_dot_flag_value flag).
Definition guarded_dot_half_zero := FloatingBinding (FloatBits Binary16 0).
Definition guarded_dot_and_operation :=
  {| scalar_instruction:=Binary And;scalar_operands:=[Integer W1;Integer W1];
     scalar_result:=Integer W1;scalar_properties:=[] |}.

Lemma guarded_dot_and_evaluates : forall iw first second,
  eval_scalar iw guarded_dot_and_operation [guarded_dot_flag_value first;guarded_dot_flag_value second]=
    Returned (guarded_dot_flag_value (first&&second)).
Proof. intros [];intros [] [];vm_compute;reflexivity. Qed.
Lemma guarded_dot_and_invert : forall iw first second result,
  eval_scalar iw guarded_dot_and_operation [guarded_dot_flag_value first;guarded_dot_flag_value second]=
    Returned (guarded_dot_flag_value result) ->result=first&&second.
Proof.
  intros iw first second result Execute;rewrite guarded_dot_and_evaluates in Execute.
  destruct first,second,result;cbn [guarded_dot_flag_value] in Execute;try discriminate;reflexivity.
Qed.

Definition guarded_half_dot_step_trace iw initial valid lhs rhs next next_valid :=
  exists extended_left extended_right product multiply_args lower upper joined half_args,
    eval_floating iw FloatExtend [lhs]=Returned extended_left /\
    eval_floating iw FloatExtend [rhs]=Returned extended_right /\
    half_dot_value_pair multiply_args extended_left extended_right /\
    eval_floating iw (FloatBinary Binary32 NearestEven ComputeMultiply) multiply_args=Returned product /\
    eval_floating iw (FloatCompare Binary32 FloatOrderedLessEqual)
      [FloatingBinding (FloatBits Binary32 half_product_guard_negative_bits);product]=
        Returned (guarded_dot_flag_binding lower) /\
    eval_floating iw (FloatCompare Binary32 FloatOrderedLessEqual)
      [product;FloatingBinding (FloatBits Binary32 half_product_guard_positive_bits)]=
        Returned (guarded_dot_flag_binding upper) /\
    eval_scalar iw guarded_dot_and_operation [guarded_dot_flag_value lower;guarded_dot_flag_value upper]=
      Returned (guarded_dot_flag_value joined) /\
    eval_scalar iw guarded_dot_and_operation [guarded_dot_flag_value valid;guarded_dot_flag_value joined]=
      Returned (guarded_dot_flag_value next_valid) /\
    half_dot_value_pair half_args lhs rhs /\
    eval_floating iw (FloatFMA Binary16 NearestEven) (half_args++[initial])=Returned next.

Lemma guarded_half_dot_step_final_true : forall iw initial valid lhs rhs next next_valid,
  guarded_half_dot_step_trace iw initial valid lhs rhs next next_valid ->next_valid=true ->
  valid=true /\ exists extended_left extended_right product multiply_args,
    eval_floating iw FloatExtend [lhs]=Returned extended_left /\
    eval_floating iw FloatExtend [rhs]=Returned extended_right /\
    half_dot_value_pair multiply_args extended_left extended_right /\
    eval_floating iw (FloatBinary Binary32 NearestEven ComputeMultiply) multiply_args=Returned product /\
    eval_floating iw (FloatCompare Binary32 FloatOrderedLessEqual)
      [FloatingBinding (FloatBits Binary32 half_product_guard_negative_bits);product]=
        Returned (ScalarBinding (Bits (Integer W1) 1)) /\
    eval_floating iw (FloatCompare Binary32 FloatOrderedLessEqual)
      [product;FloatingBinding (FloatBits Binary32 half_product_guard_positive_bits)]=
        Returned (ScalarBinding (Bits (Integer W1) 1)).
Proof.
  intros iw initial valid lhs rhs next next_valid
    (el&er&product&args&lower&upper&joined&half_args&L&R&Pair&P&Low&High&Join&Finish&HalfPair&Fma) Final.
  apply guarded_dot_and_invert in Join,Finish.
  rewrite Final in Finish;symmetry in Finish;apply Bool.andb_true_iff in Finish as [Valid Joined].
  rewrite Joined in Join;symmetry in Join;apply Bool.andb_true_iff in Join as [Lower Upper].
  subst valid lower upper;split;[reflexivity|exists el,er,product,args;repeat split;assumption].
Qed.
Lemma guarded_half_dot_step_product : forall iw initial valid lhs rhs next next_valid,
  guarded_half_dot_step_trace iw initial valid lhs rhs next next_valid ->next_valid=true ->
  valid=true /\ exists a b,half_binding_units lhs=Some a /\half_binding_units rhs=Some b /\
    Z.abs(a*b)<=small_half_product_limit.
Proof.
  intros iw initial valid lhs rhs next next_valid Trace Final.
  destruct (guarded_half_dot_step_final_true _ _ _ _ _ _ _ Trace Final) as [Valid
    [el [er [product [args [L [R [Pair [P [Low High]]]]]]]]]].
  destruct Pair as [-> | ->].
  - destruct (eval_half_product_guard_runtime _ _ _ _ _ _ L R P Low High) as [a [b [A [B [_ Bound]]]]].
    split;[exact Valid|exists a,b;repeat split;assumption].
  - destruct (eval_half_product_guard_runtime _ _ _ _ _ _ R L P Low High) as [b [a [B [A [_ Bound]]]]].
    split;[exact Valid|exists a,b;repeat split;try assumption].
    rewrite Z.mul_comm;exact Bound.
Qed.
Lemma guarded_half_dot_step_fma : forall iw initial valid lhs rhs next next_valid,
  guarded_half_dot_step_trace iw initial valid lhs rhs next next_valid ->
  exists half_args,half_dot_value_pair half_args lhs rhs /\
    eval_floating iw (FloatFMA Binary16 NearestEven) (half_args++[initial])=Returned next.
Proof.
  intros iw initial valid lhs rhs next next_valid
    (el&er&product&args&lower&upper&joined&half_args&L&R&Pair&P&Low&High&Join&Finish&HalfPair&Fma).
  exists half_args;split;assumption.
Qed.
Lemma guarded_half_dot_step_result_typed : forall iw initial valid lhs rhs next next_valid,
  guarded_half_dot_step_trace iw initial valid lhs rhs next next_valid ->
  runtime_binding_check iw (FloatingType Binary16) next=true.
Proof.
  intros iw initial valid lhs rhs next next_valid Trace.
  destruct (guarded_half_dot_step_fma _ _ _ _ _ _ _ Trace) as [args [_ Fma]].
  exact (eval_floating_return_typed iw (FloatFMA Binary16 NearestEven) (args++[initial]) next Fma).
Qed.
Lemma guarded_half_dot_step_numerical : forall iw initial valid lhs rhs next next_valid a b c,
  guarded_half_dot_step_trace iw initial valid lhs rhs next next_valid ->
  half_binding_units lhs=Some a ->half_binding_units rhs=Some b ->half_binding_units initial=Some c ->
  product_grid_guardb Binary16 (a*b+16777216*c)=true ->
  exists units,half_binding_units next=Some units /\
    2048*Z.abs(16777216*units-(a*b+16777216*c))<=Z.abs(a*b+16777216*c)+2048*8388608.
Proof.
  intros iw initial valid lhs rhs next next_valid a b c Trace A B C Guard.
  destruct (guarded_half_dot_step_fma _ _ _ _ _ _ _ Trace) as [args [Pair Fma]].
  destruct Pair as [-> | ->];cbn [app] in Fma.
  - exact (eval_guarded_half_fma_product_error _ _ _ _ _ _ _ _ A B C Guard Fma).
  - rewrite Z.mul_comm in Guard.
    destruct (eval_guarded_half_fma_product_error _ _ _ _ _ _ _ _ B A C Guard Fma) as [units [Units Bound]].
    exists units;split;[exact Units|].
    replace (a*b+16777216*c) with (b*a+16777216*c) by ring;exact Bound.
Qed.

Inductive guarded_half_dot_fold_trace iw : runtime_binding ->bool ->
    list (Z*(runtime_binding*runtime_binding)) ->runtime_binding ->bool ->Prop :=
  | GuardedHalfDotEnd : forall initial valid,
      guarded_half_dot_fold_trace iw initial valid [] initial valid
  | GuardedHalfDotStep : forall initial valid index lhs rhs next next_valid following result result_valid,
      guarded_half_dot_step_trace iw initial valid lhs rhs next next_valid ->
      guarded_half_dot_fold_trace iw next next_valid following result result_valid ->
      guarded_half_dot_fold_trace iw initial valid ((index,(lhs,rhs))::following) result result_valid.

Lemma checked_guarded_result_original : forall iw outcome values memory,
  check_runtime_region_result iw [FloatingType Binary16;ScalarType (Integer W1)] outcome=Returned (values,memory) ->
  outcome=Returned (values,memory).
Proof.
  intros iw outcome values memory Checked.
  destruct outcome as [[bindings state]|reason| |reason|reason];
    unfold check_runtime_region_result,check_typed_region_result in Checked;cbn [bind_execution] in Checked;try discriminate.
  destruct (runtime_arguments_check iw [FloatingType Binary16;ScalarType (Integer W1)] bindings);[|discriminate].
  inversion Checked;reflexivity.
Qed.

(** The body witness comes from the checked canonical candidate-tail constructor
    and the actual readonly operand prefix, independently of numerical validity. *)
Theorem run_runtime_for_guarded_half_dot_trace : forall fuel iw body iv upper step initial valid memory values final,
  (forall index seed flag state values next,
    body index [seed;guarded_dot_flag_binding flag] state=Returned (values,next) ->
    next=state /\exists lhs rhs result next_flag,
      values=[result;guarded_dot_flag_binding next_flag] /\
      guarded_half_dot_step_trace iw seed flag lhs rhs result next_flag) ->
  run_runtime_for fuel iw [FloatingType Binary16;ScalarType (Integer W1)] body iv upper step
    [initial;guarded_dot_flag_binding valid] memory=Returned (values,final) ->
  exists samples result result_flag,values=[result;guarded_dot_flag_binding result_flag] /\
    final=memory /\guarded_half_dot_fold_trace iw initial valid samples result result_flag.
Proof.
  induction fuel as [|fuel IH];intros iw body iv upper step initial valid memory values final Body Execute;
    unfold run_runtime_for in Execute;cbn [run_typed_for] in Execute;destruct (iv<?upper) eqn:Active.
  - discriminate.
  - inversion Execute;exists [],initial,valid;repeat split;try reflexivity;constructor.
  - destruct (signed_index_rangeb iw (iv+step));[|discriminate].
    destruct (check_typed_region_result (runtime_arguments_check iw [FloatingType Binary16;ScalarType (Integer W1)])
      (body iv [initial;guarded_dot_flag_binding valid] memory))
      as [[carried state]|reason| |reason|reason] eqn:Iteration;cbn [bind_execution] in Execute;try discriminate.
    pose proof (checked_guarded_result_original _ _ _ _ Iteration) as ReturnedBody.
    destruct (Body _ _ _ _ _ _ ReturnedBody) as [State [lhs [rhs [next [next_valid [Carried Trace]]]]]];subst state carried.
    destruct (IH _ _ _ _ _ _ _ _ _ _ Body Execute) as [samples [result [result_flag [Values [Memory Following]]]]].
    exists ((iv,(lhs,rhs))::samples),result,result_flag;repeat split;try assumption.
    econstructor;eassumption.
  - inversion Execute;exists [],initial,valid;repeat split;try reflexivity;constructor.
Qed.

Theorem guarded_half_dot_fold_true_terms : forall iw initial valid samples result result_valid,
  guarded_half_dot_fold_trace iw initial valid samples result result_valid ->result_valid=true ->
  valid=true /\exists terms,half_dot_terms half_binding_units samples=Some terms /\
    Forall (fun term=>Z.abs term<=small_half_product_limit) terms.
Proof.
  intros iw initial valid samples result result_valid Trace;induction Trace;intros Final.
  - split;[exact Final|exists [];split;[reflexivity|constructor]].
  - destruct (IHTrace Final) as [NextValid [rest [Rest Bounded]]].
    destruct (guarded_half_dot_step_product _ _ _ _ _ _ _ H NextValid) as [Valid [a [b [A [B Bound]]]]].
    split;[exact Valid|exists ((a*b)::rest);split].
    + cbn [half_dot_terms];rewrite A,B,Rest;reflexivity.
    + constructor;assumption.
Qed.

(** Forward induction derives the actual numerical trace. The true final flag
    supplies finite source terms; headroom is an integer cap theorem. *)
Theorem guarded_half_dot_fold_numerical_prefix : forall iw initial valid samples result result_valid,
  guarded_half_dot_fold_trace iw initial valid samples result result_valid ->result_valid=true ->
  forall terms total norm count ideal carry,
    half_dot_terms half_binding_units samples=Some terms ->
    (count+length terms<=total)%nat ->Z.abs ideal+half_dot_term_norm terms<=norm ->
    dot_trace_guardb Binary16 DotFP16 total norm=true ->
    half_binding_units initial=Some carry ->
    rounded_accumulation 2048 8388608 norm count ideal (16777216*carry) ->
    exists final,half_binding_units result=Some final /\
      rounded_accumulation 2048 8388608 norm (count+length terms)
        (ideal+half_dot_term_sum terms) (16777216*final).
Proof.
  intros iw initial valid samples result result_valid Trace;induction Trace;
    intros Final terms total norm count ideal carry Terms Count Norm Headroom Initial Prefix.
  - cbn [half_dot_terms] in Terms;inversion Terms;subst terms.
    exists carry;split;[exact Initial|cbn [length half_dot_term_sum];rewrite Nat.add_0_r,Z.add_0_r;exact Prefix].
  - destruct (guarded_half_dot_fold_true_terms _ _ _ _ _ _ Trace Final) as [NextValid _].
    destruct (half_dot_terms_cons _ _ _ _ _ _ Terms) as [left [right [rest [Left [Right [Rest Exact]]]]]];subst terms.
    assert (Nonnegative:0<=norm).
    { pose proof (Z.abs_nonneg ideal);pose proof (half_dot_term_norm_nonnegative ((left*right)::rest));lia. }
    assert (Ideal:Z.abs(ideal+left*right)<=norm).
    { cbn [half_dot_term_norm] in Norm;pose proof (Z.abs_triangle ideal (left*right));
      pose proof (half_dot_term_norm_nonnegative rest);lia. }
    assert (Error:Z.abs(16777216*carry-ideal)<=dot_accumulation_budget DotFP16 count norm).
    { apply (rounded_accumulation_error 2048 8388608 norm count ideal (16777216*carry));try lia;exact Prefix. }
    assert (Guard:product_grid_guardb Binary16 (left*right+16777216*carry)=true).
    { replace (left*right+16777216*carry) with (16777216*carry+left*right) by ring.
      eapply dot_trace_guard_step;[exact Headroom| |exact Ideal|exact Error].
      cbn [length] in Count;lia. }
    destruct (guarded_half_dot_step_numerical iw initial valid lhs rhs next next_valid left right carry H Left Right Initial Guard) as [next_units [Next Local]].
    assert (NextPrefix:rounded_accumulation 2048 8388608 norm (S count)
      (ideal+left*right) (16777216*next_units)).
    { apply RoundedAccumulationStep with (actual:=16777216*carry) (term:=left*right);
        [exact Prefix|exact Ideal|].
      replace (16777216*carry+left*right) with (left*right+16777216*carry) by ring;exact Local. }
    destruct (IHTrace Final rest total norm (S count) (ideal+left*right) next_units Rest
      ltac:(cbn [length] in Count;lia)
      ltac:(cbn [half_dot_term_norm] in Norm;pose proof (Z.abs_triangle ideal (left*right));lia)
      Headroom Next NextPrefix) as [final [Result Rounded]].
    exists final;split;[exact Result|].
    cbn [length half_dot_term_sum].
    replace (count+S (length rest))%nat with (S count+length rest)%nat by lia.
    replace (ideal+(left*right+half_dot_term_sum rest)) with ((ideal+left*right)+half_dot_term_sum rest) by ring;exact Rounded.
Qed.

Theorem guarded_half_dot_fold_numerical_trace : forall iw samples result,
  guarded_half_dot_fold_trace iw guarded_dot_half_zero true samples result true ->
  (length samples<=small_half_dot_count_limit)%nat ->
  exists terms final,half_dot_terms half_binding_units samples=Some terms /\
    length terms=length samples /\half_binding_units result=Some final /\
    Forall (fun term=>Z.abs term<=small_half_product_limit) terms /\
    rounded_accumulation 2048 8388608 (half_dot_term_norm terms) (length samples)
      (half_dot_term_sum terms) (16777216*final) /\
    Z.abs(16777216*final-half_dot_term_sum terms)<=dot_accumulation_budget DotFP16 (length samples) (half_dot_term_norm terms).
Proof.
  intros iw samples result Trace Count.
  destruct (guarded_half_dot_fold_true_terms _ _ _ _ _ _ Trace eq_refl) as [_ [terms [Terms Bounded]]].
  pose proof (half_dot_terms_length _ _ _ Terms) as Length.
  destruct (small_half_dot_terms_headroom terms ltac:(lia) Bounded) as [Headroom _].
  assert (Initial:half_binding_units guarded_dot_half_zero=Some 0) by (vm_compute;reflexivity).
  destruct (guarded_half_dot_fold_numerical_prefix _ _ _ _ _ _ Trace eq_refl terms
    (length terms) (half_dot_term_norm terms) 0 0 0 Terms ltac:(lia) ltac:(cbn;lia) Headroom Initial
    (RoundedAccumulationZero 2048 8388608 (half_dot_term_norm terms))) as [final [Final Rounded]].
  cbn in Rounded;rewrite Length in Rounded.
  exists terms,final;repeat split;try assumption.
  apply (rounded_accumulation_error 2048 8388608 (half_dot_term_norm terms)
    (length samples) (half_dot_term_sum terms) (16777216*final));
    [lia|lia|apply half_dot_term_norm_nonnegative|exact Rounded].
Qed.

Lemma guarded_half_dot_step_false_persistent : forall iw initial lhs rhs next next_valid,
  guarded_half_dot_step_trace iw initial false lhs rhs next next_valid ->next_valid=false.
Proof.
  intros iw initial lhs rhs next next_valid
    (el&er&product&args&lower&upper&joined&half_args&L&R&Pair&P&Low&High&Join&Finish&HalfPair&Fma).
  apply guarded_dot_and_invert in Finish;cbn in Finish;exact Finish.
Qed.
Theorem guarded_half_dot_fold_false_persistent : forall iw initial valid samples result result_valid,
  guarded_half_dot_fold_trace iw initial valid samples result result_valid ->valid=false ->result_valid=false.
Proof.
  intros iw initial valid samples result result_valid Trace;induction Trace;intros False.
  - exact False.
  - apply IHTrace;subst valid;eapply guarded_half_dot_step_false_persistent;exact H.
Qed.
Theorem guarded_half_dot_fold_result_typed : forall iw initial valid samples result result_valid,
  guarded_half_dot_fold_trace iw initial valid samples result result_valid ->
  runtime_binding_check iw (FloatingType Binary16) initial=true ->
  runtime_binding_check iw (FloatingType Binary16) result=true.
Proof.
  intros iw initial valid samples result result_valid Trace;induction Trace;intros Typed.
  - exact Typed.
  - apply IHTrace;eapply guarded_half_dot_step_result_typed;exact H.
Qed.
Theorem guarded_half_dot_failed_fold_typed : forall iw samples result,
  guarded_half_dot_fold_trace iw guarded_dot_half_zero true samples result false ->
  runtime_binding_check iw (FloatingType Binary16) result=true.
Proof.
  intros iw samples result Trace;apply (guarded_half_dot_fold_result_typed _ _ _ _ _ _ Trace).
  destruct iw;vm_compute;reflexivity.
Qed.
