(** * Executable observations of original ordered half-dot source execution.
    The observer executes the original readonly prefix and scalar tail once.
    It records source-computed operands in source iteration order. Count and norm
    are computed from this execution; no caller supplies a norm callback. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR
  ExecutionOutcome FloatingOps FloatingCompute FloatingNumericalBudget.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PrefixExecution halfdot.HalfDotForm halfdot.HalfDotExecution halfdot.HalfDotFoldExecution halfdot.HalfDotLoopCoverage halfdot.HalfDotNumericalTrace halfdot.HalfDotPrefixTransport.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition half_dot_source_observation :=
  ((runtime_binding*runtime_binding)*(list runtime_binding*byte_memory))%type.
Definition observe_half_dot_source_region form fuel iw cfg context environment memory
    : execution_outcome half_dot_source_observation :=
  bind_execution (eval_instruction_prefix fuel iw cfg context (half_dot_prefix form) environment memory)
    (fun '(remaining,(operands,state))=>
      match operands(half_dot_left(half_dot_suffix form)),operands(half_dot_right(half_dot_suffix form)) with
      | Some lhs,Some rhs=>bind_execution
          (eval_region_in_context remaining iw cfg context YieldExit [FloatingType Binary32]
            (half_dot_tail_region(half_dot_suffix form)) operands state)
          (fun output=>Returned((lhs,rhs),output))
      | _,_=>Unsupported "missing original half-dot source operands"
      end).
Definition observe_half_dot_source_loop_body form fuel iw cfg context parent induction carry :=
  fun iv carried memory=>bind_execution
    (bind_runtime_values parent [induction;carry] (ScalarBinding(make_bits iw Index iv)::carried))
    (fun environment=>observe_half_dot_source_region form fuel iw cfg context environment memory).

Theorem observe_half_dot_source_region_complete : forall body carry form fuel iw cfg context environment memory values final,
  describe_half_dot_body carry body=Some form ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32] body environment memory=
    Returned(values,final) ->
  exists lhs rhs,observe_half_dot_source_region form fuel iw cfg context environment memory=
    Returned((lhs,rhs),(values,final)).
Proof.
  intros body carry form fuel iw cfg context environment memory values final Described Run.
  destruct(described_half_dot_scalar_coupling _ _ _ _ _ _ _ _ _ _ _ Described Run)
    as [remaining [operands [lhs [rhs [initial [result [Prefix [Left [Right [Seed [Trace [Values Memory]]]]]]]]]]]].
  destruct(describe_half_dot_body_checked _ _ _ Described) as [Body _].
  rewrite Body in Run;unfold half_dot_form_region in Run.
  rewrite region_prefix_execution,Prefix in Run;cbn[bind_execution] in Run.
  exists lhs,rhs;unfold observe_half_dot_source_region;rewrite Prefix;cbn[bind_execution].
  rewrite Left,Right,Run;reflexivity.
Qed.

Theorem observe_half_dot_source_region_sound : forall body carry form fuel iw cfg context environment memory lhs rhs values final,
  describe_half_dot_body carry body=Some form ->
  observe_half_dot_source_region form fuel iw cfg context environment memory=Returned((lhs,rhs),(values,final)) ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32] body environment memory=Returned(values,final) /\
  exists remaining operands,
    eval_instruction_prefix fuel iw cfg context (half_dot_prefix form) environment memory=Returned(remaining,(operands,memory)) /\
    operands(half_dot_left(half_dot_suffix form))=Some lhs /\
    operands(half_dot_right(half_dot_suffix form))=Some rhs.
Proof.
  intros body carry form fuel iw cfg context environment memory lhs rhs values final Described Observed.
  unfold observe_half_dot_source_region in Observed.
  destruct(eval_instruction_prefix fuel iw cfg context (half_dot_prefix form) environment memory)
    as [[remaining [operands state]]|reason| |reason|reason] eqn:Prefix;
    cbn[bind_execution] in Observed;try discriminate.
  destruct(operands(half_dot_left(half_dot_suffix form))) as [left|] eqn:Left;[|discriminate].
  destruct(operands(half_dot_right(half_dot_suffix form))) as [right|] eqn:Right;[|discriminate].
  destruct(eval_region_in_context remaining iw cfg context YieldExit [FloatingType Binary32]
    (half_dot_tail_region(half_dot_suffix form)) operands state)
    as [[output written]|reason| |reason|reason] eqn:Tail;
    cbn[bind_execution] in Observed;try discriminate.
  inversion Observed;subst left right output written.
  pose proof(readonly_prefix_memory _ _ _ _ _ _ _ _ _ _
    (described_half_dot_prefix_readonly _ _ _ Described) Prefix) as ->.
  destruct(describe_half_dot_body_checked _ _ _ Described) as [Body _].
  split.
  - rewrite Body;unfold half_dot_form_region;rewrite region_prefix_execution,Prefix;exact Tail.
  - exists remaining,operands;auto.
Qed.

Theorem observe_half_dot_source_loop_body_complete : forall body carry form fuel iw cfg context parent induction iv carried memory values final,
  describe_half_dot_body carry body=Some form ->
  half_dot_source_loop_body fuel iw cfg context parent induction carry body iv carried memory=Returned(values,final) ->
  exists operand_pair,observe_half_dot_source_loop_body form fuel iw cfg context parent induction carry iv carried memory=
    Returned(operand_pair,(values,final)).
Proof.
  intros body carry form fuel iw cfg context parent induction iv carried memory values final Described Run.
  unfold half_dot_source_loop_body in Run;unfold observe_half_dot_source_loop_body.
  destruct(bind_runtime_values parent [induction;carry] (ScalarBinding(make_bits iw Index iv)::carried))
    as [environment|reason| |reason|reason] eqn:Bound;cbn[bind_execution] in Run|-*;try discriminate.
  destruct(observe_half_dot_source_region_complete _ _ _ _ _ _ _ _ _ _ _ Described Run) as [lhs [rhs Observed]].
  exists(lhs,rhs);exact Observed.
Qed.

Theorem observe_half_dot_source_loop_body_sound : forall body carry form fuel iw cfg context parent induction iv initial memory lhs rhs values final,
  describe_half_dot_body carry body=Some form ->
  observe_half_dot_source_loop_body form fuel iw cfg context parent induction carry iv [initial] memory=
    Returned((lhs,rhs),(values,final)) ->
  exists result,values=[result] /\ final=memory /\
    half_dot_source_loop_body fuel iw cfg context parent induction carry body iv [initial] memory=Returned([result],memory) /\
    half_dot_scalar_trace iw (half_dot_suffix form) lhs rhs initial result.
Proof.
  intros body carry form fuel iw cfg context parent induction iv initial memory lhs rhs values final Described Observed.
  unfold observe_half_dot_source_loop_body in Observed.
  cbn[bind_runtime_values] in Observed.
  destruct(bind_fresh parent induction (ScalarBinding(make_bits iw Index iv)))
    as [first|reason| |reason|reason] eqn:Induction;cbn[bind_execution] in Observed;try discriminate.
  destruct(bind_fresh first carry initial) as [environment|reason| |reason|reason] eqn:Carry;
    cbn[bind_execution bind_runtime_values] in Observed;try discriminate.
  destruct(observe_half_dot_source_region_sound _ _ _ _ _ _ _ _ _ _ _ _ _ Described Observed)
    as [Run [remaining [operands [Prefix [Left Right]]]]].
  destruct(described_half_dot_iteration _ _ _ _ _ _ _ _ _ _ _ _ Described (bind_fresh_lookup _ _ _ _ Carry) Run)
    as [other_remaining [other_operands [other_left [other_right [result [OtherPrefix [OtherLeft [OtherRight [Trace [Values Memory]]]]]]]]]].
  rewrite Prefix in OtherPrefix;inversion OtherPrefix;subst other_remaining other_operands.
  rewrite Left in OtherLeft;inversion OtherLeft;subst other_left.
  rewrite Right in OtherRight;inversion OtherRight;subst other_right.
  exists result;split;[exact Values|]. split;[exact Memory|]. split;[|exact Trace].
  unfold half_dot_source_loop_body;cbn[bind_runtime_values];rewrite Induction;cbn[bind_execution];rewrite Carry;
    cbn[bind_execution bind_runtime_values];rewrite <-Values;rewrite Memory in Run;exact Run.
Qed.

(** The collector retains the original FP32 recurrence. It adds observations to
    the host-side interpreter result; it does not rewrite or launch a kernel. *)
Fixpoint collect_ordered_half_dot_source fuel iw
    (body:Z->list runtime_binding->byte_memory->execution_outcome half_dot_source_observation)
    lower upper initial memory : execution_outcome (list(Z*(runtime_binding*runtime_binding))*(runtime_binding*byte_memory)) :=
  if lower<?upper then match fuel with
  | O=>Exhausted
  | S rest=>if signed_index_rangeb iw (lower+1) then
      bind_execution(body lower [initial] memory)(fun '(operand_pair,(values,state))=>
        match values with
        | [next]=>if runtime_arguments_check iw [FloatingType Binary32] values then
            bind_execution(collect_ordered_half_dot_source rest iw body (lower+1) upper next state)
              (fun '(following,output)=>Returned((lower,operand_pair)::following,output))
          else Unsupported "region result types or values"
        | _=>Unsupported "half-dot source result arity"
        end)
    else Undefined "loop induction update overflow"
  end else Returned([],(initial,memory)).

Theorem collect_ordered_half_dot_source_complete : forall fuel iw body observed lower upper initial memory values final,
  (forall iv carried state out next,body iv carried state=Returned(out,next) ->
    exists operand_pair,observed iv carried state=Returned(operand_pair,(out,next))) ->
  run_runtime_for fuel iw [FloatingType Binary32] body lower upper 1 [initial] memory=Returned(values,final) ->
  exists samples result,values=[result] /\
    collect_ordered_half_dot_source fuel iw observed lower upper initial memory=Returned(samples,(result,final)).
Proof.
  induction fuel as [|fuel IH];intros iw body observed lower upper initial memory values final Complete Run;
    unfold run_runtime_for in Run;cbn[run_typed_for collect_ordered_half_dot_source] in Run|-*;
    destruct(lower<?upper) eqn:Active.
  - discriminate.
  - inversion Run;exists [],initial;auto.
  - destruct(signed_index_rangeb iw (lower+1));[|discriminate].
    destruct(check_typed_region_result(runtime_arguments_check iw [FloatingType Binary32])(body lower [initial] memory))
      as [[carried state]|reason| |reason|reason] eqn:Checked;cbn[bind_execution] in Run;try discriminate.
    destruct(checked_fp32_single_result _ _ _ _ Checked) as [next [Carried Body]];subst carried.
    pose proof(check_runtime_region_result_typed _ _ _ _ _ Checked) as Typed.
    destruct(Complete _ _ _ _ _ Body) as [operand_pair Observation].
    rewrite Observation;cbn[bind_execution];rewrite Typed.
    destruct(IH _ _ _ _ _ _ _ _ _ Complete Run) as [samples [result [Values Collected]]].
    rewrite Collected;exists((lower,operand_pair)::samples),result;auto.
  - inversion Run;exists [],initial;auto.
Qed.

Theorem collect_ordered_half_dot_source_sound : forall fuel iw tail body observed lower upper initial memory samples result final,
  (forall iv seed state lhs rhs out next,
    observed iv [seed] state=Returned((lhs,rhs),(out,next)) ->
    exists value,out=[value] /\next=state /\body iv [seed] state=Returned([value],state) /\
      half_dot_scalar_trace iw tail lhs rhs seed value) ->
  collect_ordered_half_dot_source fuel iw observed lower upper initial memory=Returned(samples,(result,final)) ->
  final=memory /\
    run_runtime_for fuel iw [FloatingType Binary32] body lower upper 1 [initial] memory=Returned([result],memory) /\
    half_dot_fold_trace iw tail initial samples result /\
    map fst samples=half_dot_iteration_indices lower (Z.to_nat(upper-lower)).
Proof.
  induction fuel as [|fuel IH];intros iw tail body observed lower upper initial memory samples result final Sound Collected;
    cbn[collect_ordered_half_dot_source] in Collected;
    unfold run_runtime_for;cbn[run_typed_for];destruct(lower<?upper) eqn:Active.
  - discriminate.
  - inversion Collected;subst;split;[reflexivity|]. split;[reflexivity|]. split;[constructor|].
    rewrite(half_dot_inactive_count lower upper ltac:(apply Z.ltb_ge;exact Active));reflexivity.
  - destruct(signed_index_rangeb iw (lower+1));[|discriminate].
    destruct(observed lower [initial] memory) as [[[lhs rhs] [values state]]|reason| |reason|reason] eqn:Observation;
      cbn[bind_execution] in Collected;try discriminate.
    destruct(Sound _ _ _ _ _ _ _ Observation) as [next [Values [Memory [Body Trace]]]];subst values state.
    destruct(runtime_arguments_check iw [FloatingType Binary32] [next]) eqn:Typed;[|discriminate].
    destruct(collect_ordered_half_dot_source fuel iw observed (lower+1) upper next memory)
      as [[following [output written]]|reason| |reason|reason] eqn:Following;
      cbn[bind_execution] in Collected;try discriminate.
    inversion Collected;subst samples result final.
    destruct(IH _ _ _ _ _ _ _ _ _ _ _ Sound Following) as [Final [Run [Fold Indices]]].
    subst written;split;[reflexivity|]. split.
    + unfold check_typed_region_result;rewrite Body;cbn[bind_execution];rewrite Typed;exact Run.
    + split;[econstructor;eassumption|]. apply Z.ltb_lt in Active.
      rewrite(half_dot_active_count lower upper Active);cbn[map half_dot_iteration_indices];rewrite Indices;reflexivity.
  - inversion Collected;subst;split;[reflexivity|]. split;[reflexivity|]. split;[constructor|].
    rewrite(half_dot_inactive_count lower upper ltac:(apply Z.ltb_ge;exact Active));reflexivity.
Qed.

Definition collect_original_half_dot form loop_fuel body_fuel iw cfg context parent induction carry lower upper initial memory :=
  collect_ordered_half_dot_source loop_fuel iw
    (observe_half_dot_source_loop_body form body_fuel iw cfg context parent induction carry) lower upper initial memory.
Theorem collect_original_half_dot_complete : forall body carry form loop_fuel body_fuel iw cfg context parent induction lower upper initial memory values final,
  describe_half_dot_body carry body=Some form ->
  run_runtime_for loop_fuel iw [FloatingType Binary32]
    (half_dot_source_loop_body body_fuel iw cfg context parent induction carry body)
    lower upper 1 [initial] memory=Returned(values,final) ->
  exists samples result,values=[result] /\
    collect_original_half_dot form loop_fuel body_fuel iw cfg context parent induction carry lower upper initial memory=
      Returned(samples,(result,final)).
Proof.
  intros;unfold collect_original_half_dot;eapply collect_ordered_half_dot_source_complete;[|exact H0].
  intros;eapply observe_half_dot_source_loop_body_complete;eassumption.
Qed.
Theorem collect_original_half_dot_sound : forall body carry form loop_fuel body_fuel iw cfg context parent induction lower upper initial memory samples result final,
  describe_half_dot_body carry body=Some form ->
  collect_original_half_dot form loop_fuel body_fuel iw cfg context parent induction carry lower upper initial memory=
    Returned(samples,(result,final)) ->
  final=memory /\
    run_runtime_for loop_fuel iw [FloatingType Binary32]
      (half_dot_source_loop_body body_fuel iw cfg context parent induction carry body)
      lower upper 1 [initial] memory=Returned([result],memory) /\
    half_dot_fold_trace iw (half_dot_suffix form) initial samples result /\
    map fst samples=half_dot_iteration_indices lower (Z.to_nat(upper-lower)) /\
    List.length samples=Z.to_nat(upper-lower).
Proof.
  intros body carry form loop_fuel body_fuel iw cfg context parent induction lower upper initial memory samples result final Described Collected.
  destruct(collect_ordered_half_dot_source_sound loop_fuel iw (half_dot_suffix form)
    (half_dot_source_loop_body body_fuel iw cfg context parent induction carry body)
    (observe_half_dot_source_loop_body form body_fuel iw cfg context parent induction carry)
    lower upper initial memory samples result final
    ltac:(intros;eapply observe_half_dot_source_loop_body_sound;eassumption) Collected)
    as [Memory [Run [Trace Indices]]].
  repeat split;try assumption;eapply half_dot_coverage_count;exact Indices.
Qed.

Definition source_half_operand_units binding := match binding with
  | FloatingBinding(FloatBits Binary16 raw)=>floating_finite_units Binary16 raw
  | _=>None end.
Definition source_half_dot_terms samples := half_dot_terms source_half_operand_units samples.
Definition source_half_dot_finiteb samples := match source_half_dot_terms samples with Some _=>true|None=>false end.
Definition source_half_dot_norm samples := option_map half_dot_term_norm (source_half_dot_terms samples).
Definition source_half_dot_count (samples:list(Z*(runtime_binding*runtime_binding))) := List.length samples.
Theorem source_half_dot_finite_norm : forall samples,
  source_half_dot_finiteb samples=true ->
  exists terms norm,source_half_dot_terms samples=Some terms /\
    source_half_dot_norm samples=Some norm /\List.length terms=source_half_dot_count samples /\
    norm=half_dot_term_norm terms /\0<=norm /\Z.abs(half_dot_term_sum terms)<=norm.
Proof.
  intros samples Finite;unfold source_half_dot_finiteb in Finite.
  destruct(source_half_dot_terms samples) as [terms|] eqn:Terms;[|discriminate].
  exists terms,(half_dot_term_norm terms);split;[reflexivity|]. split.
  - unfold source_half_dot_norm;rewrite Terms;reflexivity.
  - split;[eapply half_dot_terms_length;exact Terms|]. split;[reflexivity|]. split.
    + apply half_dot_term_norm_nonnegative.
    + apply half_dot_term_sum_bounded.
Qed.
Theorem source_half_dot_exceptional_guard : forall samples,
  source_half_dot_terms samples=None ->source_half_dot_finiteb samples=false /\source_half_dot_norm samples=None.
Proof. intros;unfold source_half_dot_finiteb,source_half_dot_norm;rewrite H;auto. Qed.

(** The production context calculation needs only source operand prefixes.
    A fixed carry is safe because the checked original prefix excludes it. *)
Definition observe_half_dot_operand_region form fuel iw cfg context environment memory :=
  bind_execution(eval_instruction_prefix fuel iw cfg context (half_dot_prefix form) environment memory)
    (fun '(_,(operands,_))=>match operands(half_dot_left(half_dot_suffix form)),
      operands(half_dot_right(half_dot_suffix form)) with
    | Some lhs,Some rhs=>Returned(lhs,rhs)
    | _,_=>Unsupported "missing original half-dot source operands" end).
Definition source_half_dot_zero := FloatingBinding(FloatBits Binary32 0).
Definition observe_original_half_dot_operands form fuel iw cfg context parent induction carry iv memory :=
  bind_execution(bind_runtime_values parent [induction;carry]
    [ScalarBinding(make_bits iw Index iv);source_half_dot_zero])
    (fun environment=>observe_half_dot_operand_region form fuel iw cfg context environment memory).

Theorem source_half_dot_bindings_replace_carry : forall iw parent induction carry iv seed environment,
  bind_runtime_values parent [induction;carry] [ScalarBinding(make_bits iw Index iv);seed]=Returned environment ->
  exists fixed,
    bind_runtime_values parent [induction;carry] [ScalarBinding(make_bits iw Index iv);source_half_dot_zero]=Returned fixed /\
    environments_agree_except carry environment fixed.
Proof.
  intros iw parent induction carry iv seed environment Bound.
  cbn[bind_runtime_values] in Bound|-*.
  destruct(bind_fresh parent induction (ScalarBinding(make_bits iw Index iv)))
    as [first|reason| |reason|reason] eqn:Index;cbn[bind_execution] in Bound|-*;try discriminate.
  unfold bind_fresh in Bound|-*;destruct(first carry)eqn:Fresh;[discriminate|].
  cbn[bind_execution bind_runtime_values] in Bound|-*;inversion Bound;subst environment.
  eexists;split;[reflexivity|].
  intros id Different;rewrite(proj2(Nat.eqb_neq _ _) Different);reflexivity.
Qed.

Theorem observed_source_pair_from_fixed_prefix : forall body carry form fuel iw cfg context parent induction iv seed memory lhs rhs values final,
  describe_half_dot_body carry body=Some form ->
  half_dot_left(half_dot_suffix form)<>carry ->half_dot_right(half_dot_suffix form)<>carry ->
  observe_half_dot_source_loop_body form fuel iw cfg context parent induction carry iv [seed] memory=
    Returned((lhs,rhs),(values,final)) ->
  observe_original_half_dot_operands form fuel iw cfg context parent induction carry iv memory=Returned(lhs,rhs).
Proof.
  intros body carry form fuel iw cfg context parent induction iv seed memory lhs rhs values final
    Described LeftId RightId Observed.
  unfold observe_half_dot_source_loop_body in Observed.
  destruct(bind_runtime_values parent [induction;carry] [ScalarBinding(make_bits iw Index iv);seed])
    as [environment|reason| |reason|reason] eqn:Bound;cbn[bind_execution] in Observed;try discriminate.
  destruct(observe_half_dot_source_region_sound _ _ _ _ _ _ _ _ _ _ _ _ _ Described Observed)
    as [Run [remaining [operands [Prefix [Left Right]]]]].
  destruct(source_half_dot_bindings_replace_carry _ _ _ _ _ _ _ Bound) as [fixed [Fixed Agree]].
  destruct(described_half_dot_operand_transport _ _ _ _ _ _ _ _ _ _ _ _ _ _
    Described LeftId RightId Agree Prefix Left Right) as [after [Execute [AfterLeft [AfterRight _]]]].
  unfold observe_original_half_dot_operands;rewrite Fixed;cbn[bind_execution].
  unfold observe_half_dot_operand_region;rewrite Execute;cbn[bind_execution];rewrite AfterLeft,AfterRight;reflexivity.
Qed.

Fixpoint collect_original_half_dot_operand_prefixes count form body_fuel iw cfg context parent induction carry lower memory :=
  match count with
  | O=>Returned []
  | S following=>bind_execution
      (observe_original_half_dot_operands form body_fuel iw cfg context parent induction carry lower memory)
      (fun operand_pair=>bind_execution
        (collect_original_half_dot_operand_prefixes following form body_fuel iw cfg context parent induction carry (lower+1) memory)
        (fun samples=>Returned((lower,operand_pair)::samples)))
  end.
Theorem original_half_dot_prefixes_match_trace : forall loop_fuel body carry form body_fuel iw cfg context parent induction lower upper initial memory samples result final,
  describe_half_dot_body carry body=Some form ->
  half_dot_left(half_dot_suffix form)<>carry ->half_dot_right(half_dot_suffix form)<>carry ->
  collect_original_half_dot form loop_fuel body_fuel iw cfg context parent induction carry lower upper initial memory=
    Returned(samples,(result,final)) ->
  collect_original_half_dot_operand_prefixes (Z.to_nat(upper-lower)) form body_fuel iw cfg context parent induction carry lower memory=
    Returned samples.
Proof.
  induction loop_fuel as [|loop_fuel IH];intros body carry form body_fuel iw cfg context parent induction lower upper initial memory samples result final
    Described LeftId RightId Collected;
    unfold collect_original_half_dot in Collected;cbn[collect_ordered_half_dot_source] in Collected;
    destruct(lower<?upper) eqn:Active.
  - discriminate.
  - inversion Collected;subst;rewrite(half_dot_inactive_count lower upper ltac:(apply Z.ltb_ge;exact Active));reflexivity.
  - destruct(signed_index_rangeb iw (lower+1));[|discriminate].
    destruct(observe_half_dot_source_loop_body form body_fuel iw cfg context parent induction carry lower [initial] memory)
      as [[[lhs rhs] [values state]]|reason| |reason|reason] eqn:Step;
      cbn[bind_execution] in Collected;try discriminate.
    pose proof(observed_source_pair_from_fixed_prefix _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Described LeftId RightId Step) as Pair.
    destruct(observe_half_dot_source_loop_body_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Described Step)
      as [next [Values [Memory _]]];subst values state.
    destruct(runtime_arguments_check iw [FloatingType Binary32] [next]);[|discriminate].
    destruct(collect_ordered_half_dot_source loop_fuel iw
      (observe_half_dot_source_loop_body form body_fuel iw cfg context parent induction carry)
      (lower+1) upper next memory) as [[following [output written]]|reason| |reason|reason] eqn:Following;
      cbn[bind_execution] in Collected;try discriminate.
    inversion Collected;subst samples result final;apply Z.ltb_lt in Active.
    rewrite(half_dot_active_count lower upper Active);cbn[collect_original_half_dot_operand_prefixes];rewrite Pair;cbn[bind_execution].
    rewrite(IH body carry form body_fuel iw cfg context parent induction (lower+1) upper next memory following output written
      Described LeftId RightId Following);reflexivity.
  - inversion Collected;subst;rewrite(half_dot_inactive_count lower upper ltac:(apply Z.ltb_ge;exact Active));reflexivity.
Qed.

Definition produce_original_half_dot_operand_context form body_fuel iw cfg context parent induction carry lower upper memory :=
  bind_execution(collect_original_half_dot_operand_prefixes (Z.to_nat(upper-lower)) form body_fuel iw cfg context parent induction carry lower memory)
    (fun samples=>Returned(source_half_dot_count samples,source_half_dot_norm samples,source_half_dot_finiteb samples)).
Theorem original_half_dot_operand_context_from_execution : forall body carry form loop_fuel body_fuel iw cfg context parent induction lower upper initial memory values final,
  describe_half_dot_body carry body=Some form ->
  half_dot_left(half_dot_suffix form)<>carry ->half_dot_right(half_dot_suffix form)<>carry ->
  run_runtime_for loop_fuel iw [FloatingType Binary32]
    (half_dot_source_loop_body body_fuel iw cfg context parent induction carry body)
    lower upper 1 [initial] memory=Returned(values,final) ->
  exists samples result,
    values=[result] /\final=memory /\half_dot_fold_trace iw (half_dot_suffix form) initial samples result /\
    map fst samples=half_dot_iteration_indices lower (Z.to_nat(upper-lower)) /\
    source_half_dot_count samples=Z.to_nat(upper-lower) /\
    produce_original_half_dot_operand_context form body_fuel iw cfg context parent induction carry lower upper memory=
      Returned(Z.to_nat(upper-lower),source_half_dot_norm samples,source_half_dot_finiteb samples).
Proof.
  intros body carry form loop_fuel body_fuel iw cfg context parent induction lower upper initial memory values final
    Described LeftId RightId Run.
  destruct(collect_original_half_dot_complete body carry form loop_fuel body_fuel iw cfg context parent induction lower upper initial memory values final Described Run)
    as [samples [result [Values Collected]]].
  destruct(collect_original_half_dot_sound body carry form loop_fuel body_fuel iw cfg context parent induction lower upper initial memory samples result final Described Collected)
    as [Memory [Erased [Trace [Indices Count]]]].
  exists samples,result;split;[exact Values|]. split;[exact Memory|]. split;[exact Trace|]. split;[exact Indices|]. split;[exact Count|].
  unfold produce_original_half_dot_operand_context.
  rewrite(original_half_dot_prefixes_match_trace loop_fuel body carry form body_fuel iw cfg context parent induction lower upper initial memory samples result final
    Described LeftId RightId Collected);cbn[bind_execution];unfold source_half_dot_count;rewrite Count;reflexivity.
Qed.

(** A literal source constant supplies the seed. This fact is derived from the
    executed source prefix rather than an input field asserted to be zero. *)
Theorem source_half_dot_zero_constant : forall iw,
  eval_floating iw (FloatConstant Binary32 0) []=Returned source_half_dot_zero.
Proof. intros;vm_compute;reflexivity. Qed.
Theorem source_half_dot_zero_prefix_provenance : forall prefix id fuel iw cfg context env memory remaining local final,
  In (FloatingInstruction id (FloatConstant Binary32 0) []) prefix ->
  eval_instruction_prefix fuel iw cfg context prefix env memory=Returned(remaining,(local,final)) ->
  local id=Some source_half_dot_zero.
Proof.
  induction prefix as [|instruction following IH];intros id fuel iw cfg context env memory remaining local final Present Prefix;
    [contradiction|].
  cbn[eval_instruction_prefix] in Prefix.
  destruct(check_execution_context iw context) as [[]|reason| |reason|reason] eqn:Context;
    cbn[bind_execution] in Prefix;try discriminate.
  destruct fuel as [|fuel];[discriminate|].
  destruct(eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env memory)
    as [[next state]|reason| |reason|reason] eqn:Step;cbn[bind_execution] in Prefix;try discriminate.
  destruct Present as [Equal|Present].
  - subst instruction;unfold eval_instruction_in_context in Step;rewrite Context in Step;cbn[bind_execution lookup_bindings] in Step.
    floating_in_reduce_in Step;rewrite source_half_dot_zero_constant in Step;cbn[bind_execution] in Step.
    destruct(bind_fresh env id source_half_dot_zero) as [bound|reason| |reason|reason] eqn:Bound;
      cbn[bind_execution] in Step;try discriminate.
    inversion Step;subst bound state.
    eapply instruction_prefix_preserves_existing;[exact Prefix|]. eapply bind_fresh_lookup;exact Bound.
  - eapply IH;[exact Present|exact Prefix].
Qed.
