(** Connect the checked channel expressions to the successful decoded
    execution that produced their SSA bindings. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes StructuredIR ExecutionOutcome
  FloatingCompute FloatingConversions FloatingOps FloatingHardware.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.numerics Require Import PolicyOperations PolicySelection.
From Kcert.Analyses.base Require Import EmptyOverflowProperties.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.tf32conv Require Import CompactChannelSource.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
Import ListNotations.

Lemma vcr_floating_fragment : forall op operands code result rest,
  vcr_floating op operands code=Some (result,rest) ->
  code=FloatingInstruction result op operands::rest.
Proof.
  intros op operands code result rest Check. unfold vcr_floating in Check.
  apply vcr_instruction_checked in Check as [head [-> [_ Step]]].
  destruct head;cbn [vcr_normalize_step] in Step;try discriminate.
  - destruct (strip_empty_overflow_operation operation);discriminate.
  - now inversion Step.
Qed.

Lemma vcr_float_expr_value : forall op operands code result rest earlier fuel iw cfg context initial memory remaining final state,
  vcr_floating op operands code=Some (result,rest) ->
  eval_instruction_prefix fuel iw cfg context (earlier++code) initial memory=Returned (remaining,(final,state)) ->
  exists arguments value,
    lookup_bindings final operands=Returned arguments /\
    eval_floating_in (config_hardware cfg) iw op arguments=Returned value /\ final result=Some value.
Proof.
  intros op operands code result rest earlier fuel iw cfg context initial memory remaining final state Check Run.
  apply vcr_floating_fragment in Check. rewrite Check in Run.
  assert (Member:In (FloatingInstruction result op operands)
    (earlier++FloatingInstruction result op operands::rest)).
  { apply in_or_app. right. cbn [In]. now left. }
  eapply vcr_float_prefix_value; eassumption.
Qed.

Lemma vcr_fp_op_value : forall code op left right result rest earlier fuel cfg context initial memory remaining final state x y,
  vcr_fp_op op left right code=Some (result,rest) ->
  eval_instruction_prefix fuel Index64 cfg context (earlier++code) initial memory=Returned (remaining,(final,state)) ->
  final left=Some (FloatingBinding (FloatBits Binary32 x)) ->
  final right=Some (FloatingBinding (FloatBits Binary32 y)) ->
  floating_raw_validb Binary32 x=true -> floating_raw_validb Binary32 y=true ->
  exists word, floating_compute_binary Binary32 NearestEven op x y=Some word /\
    final result=Some (FloatingBinding (FloatBits Binary32 word)).
Proof.
  intros code op left right result rest earlier fuel cfg context initial memory remaining final state x y
    Check Run Left Right XV YV.
  unfold vcr_fp_op in Check.
  destruct (vcr_float_expr_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check Run) as (arguments & value & Lookup & Eval & Result).
  cbn [lookup_bindings] in Lookup. rewrite Left,Right in Lookup. cbn [bind_execution] in Lookup.
  injection Lookup as <-. cbn [eval_floating_in] in Eval.
  destruct (floating_compute_binary_total Binary32 NearestEven op x y
    (proj1 (floating_raw_validb_spec _ _) XV) (proj1 (floating_raw_validb_spec _ _) YV)) as [word Word].
  pose proof (proj2 (floating_raw_validb_spec _ _) (floating_compute_binary_valid _ _ _ _ _ _ Word)) as Valid.
  assert (Expected:eval_floating Index64 (FloatBinary Binary32 NearestEven op)
    [FloatingBinding (FloatBits Binary32 x);FloatingBinding (FloatBits Binary32 y)]=
    Returned (FloatingBinding (FloatBits Binary32 word))).
  { apply eval_floating_checked_payload;[reflexivity| | |].
    - cbn [floating_operation_operands runtime_arguments_check runtime_binding_check
        floating_value_format floating_value_validb floating_format_eqb]. now rewrite XV,YV.
    - cbn [eval_floating_payload]. now rewrite Word.
    - cbn [floating_operation_result runtime_binding_check floating_value_format floating_value_validb
        floating_format_eqb]. now rewrite Valid. }
  rewrite Expected in Eval. injection Eval as <-. now exists word.
Qed.

Lemma vcr_traverse_preserves_relation : forall (A B C:Type)
    (check:A->vcr_check B) (interpret:A->C->Prop) (relate:B->C->Prop) program input values code ids rest,
  (forall source ios value tail expected,
    (exists prefix,program=prefix++ios) ->
    check source ios=Some (value,tail) ->
    interpret source expected ->
    (exists consumed,ios=consumed++tail) /\ relate value expected) ->
  (exists before,program=before++code) ->
  Forall2 interpret input values ->
  vcr_traverse check input code=Some (ids,rest) ->
  (exists consumed,code=consumed++rest) /\ Forall2 relate ids values.
Proof.
  intros A B C check interpret relate program input values code ids rest Terminal Before Related.
  revert code ids rest Before. induction Related as [|input expected inputs values At Tail IH];
    intros code ids rest Before Check.
  - cbn [vcr_traverse vcr_return] in Check. injection Check as <- <-.
    split;[exists [];reflexivity|constructor].
  - cbn [vcr_traverse] in Check. unfold vcr_bind in Check.
    destruct (check input code) as [[id remaining]|] eqn:Head;[|discriminate].
    destruct (vcr_traverse check inputs remaining) as [[others following]|] eqn:Next;[|discriminate].
    injection Check as <- <-.
    destruct (Terminal input code id remaining expected Before Head At) as [[prefix Consumed] Result].
    destruct Before as [before Whole].
    destruct (IH remaining others following ltac:(exists (before++prefix);now rewrite <-app_assoc,<-Consumed) Next)
      as [[middle Rebuild] Results].
    split;[exists (prefix++middle);now rewrite <-app_assoc,<-Rebuild|now constructor].
Qed.

Lemma vcr_forall2_halves : forall (A B:Type) (relation:A->B->Prop) left right width,
  Forall2 relation left right ->
  Forall2 relation (firstn width left) (firstn width right) /\
  Forall2 relation (skipn width left) (skipn width right).
Proof.
  intros A B relation left right width Prior.
  revert width. induction Prior as [|a b left right Match Tail IH];intros [|width];
    cbn;try (split;constructor;assumption || constructor).
  destruct (IH width) as [Head End]. split;[now constructor|exact End].
Qed.

Lemma vcr_forall2_combine : forall (A B:Type) (relation:A->B->Prop) lhs rhs left right,
  Forall2 relation lhs left -> Forall2 relation rhs right ->
  Forall2 (fun '(a,b) '(x,y)=>relation a x /\ relation b y) (combine lhs rhs) (combine left right).
Proof.
  intros A B relation lhs rhs left right L. revert rhs right.
  induction L as [|a x lhs left At Tail IH];intros rhs right R; [constructor|].
  inversion R;subst; [constructor|]. cbn. constructor;[now split|now apply IH].
Qed.

Definition vcr_word_halves (operation:Z->Z->Z) (words:list Z) :=
  let width:=(List.length words/2)%nat in
  map (fun '(a,b)=>operation a b) (combine (firstn width words) (skipn width words)).

Theorem vcr_reduce_checked_words : forall (combine_op:nat->nat->vcr_check nat)
    (operation:Z->Z->Z) (read:nat->Z->Prop) program levels input words code id rest,
  (forall left right part result after x y,
    (exists prefix,program=prefix++part) ->
    combine_op left right part=Some (result,after) -> read left x -> read right y ->
    (exists used,part=used++after) /\ read result (operation x y)) ->
  (exists prefix,program=prefix++code) ->
  Forall2 read input words ->
  vcr_reduce levels combine_op input code=Some (id,rest) ->
  exists used value,code=used++rest /\ read id value /\
    Nat.iter levels (vcr_word_halves operation) words=[value].
Proof.
  intros combine_op operation read program levels.
  induction levels as [|levels IH];intros input words code id rest Binary Before Inputs Check.
  - destruct input as [|first [|second more]];cbn [vcr_reduce vcr_return] in Check;try discriminate.
    injection Check as <- <-. inversion Inputs as [|i value is vs Word More];subst.
    inversion More;subst. now exists [],value.
  - cbn [vcr_reduce] in Check. unfold vcr_bind in Check.
    set (width:=(List.length input/2)%nat) in *.
    set (pairs:=combine (firstn width input) (skipn width input)) in *.
    destruct (vcr_traverse (fun '(a,b)=>combine_op a b) pairs code) as [[nodes next]|] eqn:Pairs;[|discriminate].
    destruct (vcr_forall2_halves _ _ _ _ _ width Inputs) as [Head Tail].
    set (raw_pairs:=combine (firstn width words) (skipn width words)) in *.
    assert (Operands:Forall2 (fun '(a,b) '(x,y)=>read a x /\ read b y) pairs raw_pairs)
      by (unfold pairs,raw_pairs;now apply vcr_forall2_combine).
    destruct (vcr_traverse_preserves_relation (nat*nat) nat (Z*Z)
      (fun '(a,b)=>combine_op a b) (fun '(a,b) '(x,y)=>read a x /\ read b y)
      (fun value '(x,y)=>read value (operation x y)) program pairs raw_pairs code nodes next
      ltac:(intros [a b] part result after [x y] Prefix Pair [X Y];eapply Binary;eassumption)
      Before Operands Pairs) as [[prefix Consumed] Result].
    assert (Reduced:Forall2 read nodes (vcr_word_halves operation words)).
    { unfold vcr_word_halves. rewrite <-(Forall2_length Inputs). fold width raw_pairs.
      clear -Result. induction Result as [|node [x y] nodes pairs Value Other Step];cbn;now constructor. }
    destruct Before as [previous Frame].
    destruct (IH _ _ _ _ _ Binary ltac:(exists (previous++prefix);now rewrite <-app_assoc,<-Consumed)
      Reduced Check) as [used [value [Suffix [Value Output]]]].
    exists (prefix++used),value. split;[now rewrite <-app_assoc,<-Suffix|].
    split;[exact Value|]. now rewrite Nat.iter_succ_r.
Qed.

Section CheckedOperands.
Variable cfg:byte_memory_config.
Variable program:list structured_instruction.
Variable final:runtime_environment.
Hypothesis executed:exists fuel context initial memory remaining state,
  eval_instruction_prefix fuel Index64 cfg context program initial memory=Returned (remaining,(final,state)).

Definition vcr_read_word id word :=
  final id=Some (FloatingBinding (FloatBits Binary32 word)) /\ floating_raw_valid Binary32 word.

Definition vcr_read_finite id word :=
  final id=Some (FloatingBinding (FloatBits Binary32 word)) /\ policy_finite word.

Lemma vcr_exact_binary_trace : forall op left right code result rest x y,
  (exists prefix,program=prefix++code) ->
  vcr_fp_op op left right code=Some (result,rest) ->
  vcr_read_word left x -> vcr_read_word right y ->
  (exists prefix, code=prefix++rest) /\
  vcr_read_word result (policy_binary op x y).
Proof.
  intros op left right code result rest x y [prefix Program] Check [X XValid] [Y YValid].
  destruct executed as (fuel & context & initial & memory & remaining & state & Run).
  rewrite Program in Run.
  destruct (vcr_fp_op_value code op left right result rest prefix fuel cfg context initial memory remaining final state x y Check Run X Y
    (proj2 (floating_raw_validb_spec _ _) XValid) (proj2 (floating_raw_validb_spec _ _) YValid))
    as [word [Value Bound]].
  split.
  - unfold vcr_fp_op in Check. apply vcr_floating_fragment in Check. exists [FloatingInstruction result
      (FloatBinary Binary32 NearestEven op) [left;right]]. exact Check.
  - unfold vcr_read_word,policy_binary. rewrite Value.
    split;[exact Bound|eapply floating_compute_binary_valid;exact Value].
Qed.

Lemma vcr_exact_select_trace : forall test yes no code result rest (choose:bool) x y,
  (exists prefix,program=prefix++code) ->
  vcr_select test yes no code=Some (result,rest) ->
  final test=Some (ScalarBinding (make_bits Index64 (Integer W1) (if choose then 1 else 0)%Z)) ->
  vcr_read_word yes x -> vcr_read_word no y ->
  (exists used,code=used++rest) /\
  vcr_read_word result (if choose then x else y).
Proof.
  intros test yes no code result rest choose x y [prefix Program] Check Condition [X XV] [Y YV].
  destruct executed as (fuel & context & initial & memory & remaining & state & Run).
  rewrite Program in Run. unfold vcr_select in Check.
  destruct (vcr_float_expr_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check Run)
    as (arguments & value & Lookup & Eval & Result).
  cbn [lookup_bindings] in Lookup. rewrite Condition,X,Y in Lookup. cbn [bind_execution] in Lookup.
  injection Lookup as <-. cbn [eval_floating_in] in Eval.
  apply floating_raw_validb_spec in XV,YV.
  assert (Selected:eval_floating Index64 (FloatSelect Binary32)
    [ScalarBinding (make_bits Index64 (Integer W1) (if choose then 1 else 0)%Z);
     FloatingBinding (FloatBits Binary32 x);FloatingBinding (FloatBits Binary32 y)]=
    Returned (FloatingBinding (FloatBits Binary32 (if choose then x else y)))).
  { destruct choose;apply floating_select_exact;
      cbn [floating_operation_operands runtime_arguments_check runtime_binding_check
        floating_value_format floating_value_validb floating_format_eqb];
      now rewrite ?XV,?YV. }
  rewrite Selected in Eval. injection Eval as <-.
  split.
  { apply vcr_floating_fragment in Check.
    exists [FloatingInstruction result (FloatSelect Binary32) [test;yes;no]]. exact Check. }
  split;[exact Result|apply floating_raw_validb_spec;now destruct choose].
Qed.

Fixpoint vcr_pair_words (choose:bool) (words:list Z) :=
  match words with
  | first::second::rest=>(if choose then second else first)::vcr_pair_words choose rest
  | _=>[] end.

Lemma vcr_exact_pair_choices : forall input words test (choose:bool) code identities rest,
  (exists prefix,program=prefix++code) ->
  final test=Some (ScalarBinding (make_bits Index64 (Integer W1) (if choose then 1 else 0)%Z)) ->
  Forall2 vcr_read_word input words ->
  vcr_choose_pairs test input code=Some (identities,rest) ->
  (exists used,code=used++rest) /\
  Forall2 vcr_read_word identities (vcr_pair_words choose words).
Proof.
  fix IH 1. intros [|first [|second input]] words test choose code identities rest Prefix Test Inputs Checked.
  - cbn [vcr_choose_pairs vcr_return] in Checked. injection Checked as <- <-.
    inversion Inputs;subst. split;[now exists []|constructor].
  - discriminate.
  - inversion Inputs as [|first_id a first_tail values First Others];subst.
    inversion Others as [|second_id b second_tail later Second Later];subst.
    cbn [vcr_choose_pairs] in Checked. unfold vcr_bind in Checked.
    destruct (vcr_select test second first code) as [[id after]|] eqn:Select;[|discriminate].
    destruct (vcr_choose_pairs test input after) as [[remaining tail]|] eqn:Pairs;[|discriminate].
    injection Checked as <- <-.
    destruct (vcr_exact_select_trace _ _ _ _ _ _ _ _ _ Prefix Select Test Second First) as [[used Consume] Word].
    destruct Prefix as [before Whole].
    destruct (IH input later test choose after remaining tail
      ltac:(exists (before++used);now rewrite <-app_assoc,<-Consume) Test Later Pairs) as [[next Remaining] Words].
    split;[exists (used++next);now rewrite <-app_assoc,<-Remaining|].
    cbn [vcr_pair_words]. now constructor.
Qed.

Lemma vcr_exact_max_trace : forall left right code result rest x y,
  (exists prefix,program=prefix++code) ->
  vcr_max left right code=Some (result,rest) ->
  vcr_read_finite left x -> vcr_read_finite right y ->
  (exists prefix, code=prefix++rest) /\
  vcr_read_finite result (policy_max_step x y).
Proof.
  intros left right code result rest x y [prefix Program] Check [X XF] [Y YF].
  pose proof (proj2 (floating_raw_validb_spec _ _) (proj1 XF)) as XV.
  pose proof (proj2 (floating_raw_validb_spec _ _) (proj1 YF)) as YV.
  pose proof executed as Running.
  destruct Running as (fuel & context & initial & memory & remaining & state & Run).
  rewrite Program in Run.
  unfold vcr_max,vcr_bind in Check.
  destruct (vcr_floating (FloatCompare Binary32 FloatOrderedGreater) [right;left] code)
    as [[test next]|] eqn:Test;[|discriminate].
  destruct (vcr_float_expr_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Test Run)
    as (arguments & condition & Lookup & Compare & Condition).
  cbn [lookup_bindings] in Lookup. rewrite Y,X in Lookup. cbn [bind_execution] in Lookup.
  injection Lookup as <-.
  destruct (floating_compute_compare_total Binary32 FloatOrderedGreater y x (proj1 YF) (proj1 XF)) as [greater Compared].
  assert (Expected:eval_floating Index64 (FloatCompare Binary32 FloatOrderedGreater)
    [FloatingBinding (FloatBits Binary32 y);FloatingBinding (FloatBits Binary32 x)]=
    Returned (ScalarBinding (make_bits Index64 (Integer W1) (if greater then 1 else 0)%Z))).
  { apply eval_floating_checked_payload;[reflexivity| | |].
    - cbn [floating_operation_operands runtime_arguments_check runtime_binding_check
        floating_value_format floating_value_validb floating_format_eqb]. now rewrite YV,XV.
    - cbn [eval_floating_payload]. now rewrite Compared.
    - destruct greater; reflexivity. }
  cbn [eval_floating_in] in Compare. rewrite Expected in Compare. injection Compare as <-.
  assert (Operation:policy_max_step x y=(if greater then y else x)).
  { unfold policy_max_step. rewrite policy_unordered_finite by exact YF.
    unfold policy_compare. now rewrite Compared. }
  apply vcr_floating_fragment in Test.
  set (comparison:=FloatingInstruction test (FloatCompare Binary32 FloatOrderedGreater) [right;left]) in *.
  destruct (vcr_exact_select_trace test right left next result rest greater y x
    ltac:(exists (prefix++[comparison]);rewrite <-app_assoc;cbn [app];now rewrite <-Test)
    Check Condition (conj Y (proj1 YF)) (conj X (proj1 XF))) as [[used Suffix] [Output _]].
  split;[exists (comparison::used);now rewrite Test,Suffix|].
  unfold vcr_read_finite. rewrite Operation. split;[exact Output|now destruct greater].
Qed.

Theorem vcr_checked_add_fold : forall levels input words code id rest,
  (exists prefix,program=prefix++code) ->
  Forall2 vcr_read_word input words ->
  vcr_reduce levels (vcr_fp_op ComputeAdd) input code=Some (id,rest) ->
  exists used value,code=used++rest /\ vcr_read_word id value /\
    Nat.iter levels (vcr_word_halves policy_add) words=[value].
Proof.
  intros levels input words code id rest Before Inputs Checked.
  eapply (vcr_reduce_checked_words (vcr_fp_op ComputeAdd) policy_add vcr_read_word
    program levels input words code id rest);try eassumption.
  apply vcr_exact_binary_trace.
Qed.

Theorem vcr_checked_max_fold : forall levels input words code id rest,
  (exists prefix,program=prefix++code) ->
  Forall2 vcr_read_finite input words ->
  vcr_reduce levels vcr_max input code=Some (id,rest) ->
  exists used value,code=used++rest /\ vcr_read_finite id value /\
    Nat.iter levels (vcr_word_halves policy_max_step) words=[value].
Proof.
  intros levels input words code id rest Before Inputs Checked.
  eapply (vcr_reduce_checked_words vcr_max policy_max_step vcr_read_finite program
    levels input words code id rest);try eassumption.
  apply vcr_exact_max_trace.
Qed.
End CheckedOperands.

Lemma vcr_fp32_hardware_result : forall hw op arguments word,
  runtime_arguments_check Index64 (floating_operation_operands op) arguments=true ->
  floating_operation_check op=true ->
  eval_floating_hardware_payload hw op arguments=Returned (FloatingBinding (FloatBits Binary32 word)) ->
  floating_operation_result op=FloatingType Binary32 ->
  floating_raw_valid Binary32 word ->
  eval_floating_hardware hw Index64 op arguments=Returned (FloatingBinding (FloatBits Binary32 word)).
Proof.
  intros hw op arguments word Args Check Compute ResultType Valid.
  unfold eval_floating_hardware. rewrite Args,Check,Compute,ResultType. cbn [andb bind_execution
    runtime_binding_check floating_value_format floating_value_validb floating_format_eqb].
  now rewrite (proj2 (floating_raw_validb_spec _ _) Valid).
Qed.

Section HardwareStages.
Variable cfg:byte_memory_config.
Variable program:list structured_instruction.
Variable final:runtime_environment.
Hypothesis executed:exists fuel context initial memory remaining state,
  eval_instruction_prefix fuel Index64 cfg context program initial memory=Returned (remaining,(final,state)).

Theorem vcr_exact_exp_trace : forall input code result rest x,
  (exists prefix,program=prefix++code) ->
  vcr_exp input code=Some (result,rest) ->
  vcr_read_word final input x ->
  exists used word,code=used++rest /\
    floating_hardware_compute (config_hardware cfg) HardwareFP32ExpV1 x=Some word /\
    vcr_read_word final result word.
Proof.
  intros input code result rest x [prefix Program] Check [X Valid].
  destruct executed as (fuel & context & initial & memory & remaining & state & Run).
  rewrite Program in Run. unfold vcr_exp in Check.
  destruct (vcr_float_expr_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check Run)
    as (arguments & value & Lookup & Eval & Written).
  cbn [lookup_bindings] in Lookup. rewrite X in Lookup. cbn [bind_execution] in Lookup.
  injection Lookup as <-. cbn [eval_floating_in] in Eval.
  destruct (floating_hardware_defined (config_hardware cfg) HardwareFP32ExpV1 x Valid) as [word [Function Word]].
  assert (Expected:eval_floating_hardware (config_hardware cfg) Index64
    (FloatHardwareUnary HardwareFP32ExpV1) [FloatingBinding (FloatBits Binary32 x)]=
    Returned (FloatingBinding (FloatBits Binary32 word))).
  { apply vcr_fp32_hardware_result;[|reflexivity| |reflexivity|exact Word].
    - cbn [floating_operation_operands runtime_arguments_check runtime_binding_check
        floating_value_format floating_value_validb floating_format_eqb].
      now rewrite (proj2 (floating_raw_validb_spec _ _) Valid).
    - cbn [eval_floating_hardware_payload]. now rewrite Function. }
  rewrite Expected in Eval. injection Eval as <-.
  apply vcr_floating_fragment in Check.
  exists [FloatingInstruction result (FloatHardwareUnary HardwareFP32ExpV1) [input]],word.
  split;[exact Check|]. split;[exact Function|now split].
Qed.

Theorem vcr_exact_div_trace : forall numerator denominator code result rest x y,
  (exists prefix,program=prefix++code) ->
  vcr_div numerator denominator code=Some (result,rest) ->
  vcr_read_word final numerator x -> vcr_read_word final denominator y ->
  exists used word,code=used++rest /\
    floating_hardware_binary_compute (config_hardware cfg) HardwareFP32DivV1 x y=Some word /\
    vcr_read_word final result word.
Proof.
  intros numerator denominator code result rest x y [prefix Program] Check [X XV] [Y YV].
  destruct executed as (fuel & context & initial & memory & remaining & state & Run).
  rewrite Program in Run. unfold vcr_div in Check.
  destruct (vcr_float_expr_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check Run)
    as (arguments & value & Lookup & Eval & Written).
  cbn [lookup_bindings] in Lookup. rewrite X,Y in Lookup. cbn [bind_execution] in Lookup.
  injection Lookup as <-. cbn [eval_floating_in] in Eval.
  destruct (floating_hardware_binary_defined (config_hardware cfg) HardwareFP32DivV1 _ _ XV YV) as [word [Function Word]].
  assert (Expected:eval_floating_hardware (config_hardware cfg) Index64
    (FloatHardwareBinary HardwareFP32DivV1) [FloatingBinding (FloatBits Binary32 x);FloatingBinding (FloatBits Binary32 y)]=
    Returned (FloatingBinding (FloatBits Binary32 word))).
  { apply vcr_fp32_hardware_result;[|reflexivity| |reflexivity|exact Word].
    - cbn [floating_operation_operands runtime_arguments_check runtime_binding_check
        floating_value_format floating_value_validb floating_format_eqb].
      now rewrite (proj2 (floating_raw_validb_spec _ _) XV),(proj2 (floating_raw_validb_spec _ _) YV).
    - cbn [eval_floating_hardware_payload]. now rewrite Function. }
  rewrite Expected in Eval. injection Eval as <-.
  apply vcr_floating_fragment in Check.
  exists [FloatingInstruction result (FloatHardwareBinary HardwareFP32DivV1) [numerator;denominator]],word.
  split;[exact Check|]. split;[exact Function|now split].
Qed.

Definition vcr_shifted_word largest word :=
  match floating_hardware_compute (config_hardware cfg) HardwareFP32ExpV1 (policy_subtract word largest) with
  | Some exp=>exp | None=>0%Z end.

Theorem vcr_exact_shifted_trace : forall input maximum code result rest word largest,
  (exists prefix,program=prefix++code) ->
  vcr_shift_term maximum input code=Some (result,rest) ->
  vcr_read_word final input word -> vcr_read_word final maximum largest ->
  (exists used,code=used++rest) /\
  vcr_read_word final result (vcr_shifted_word largest word).
Proof.
  intros input maximum code result rest word largest [prefix Whole] Check Input Maximum.
  unfold vcr_shift_term,vcr_bind in Check.
  destruct (vcr_fp_op ComputeSubtract input maximum code) as [[shifted next]|] eqn:Subtract;[|discriminate].
  destruct (vcr_exact_binary_trace cfg program final executed _ _ _ _ _ _ _ _
    ltac:(exists prefix;exact Whole) Subtract Input Maximum) as [[used Consumed] Shifted].
  destruct (vcr_exact_exp_trace _ _ _ _ _ ltac:(exists (prefix++used);now rewrite <-app_assoc,<-Consumed)
    Check Shifted) as (later & raw & Steps & Exp & Word).
  split;[exists (used++later);now rewrite <-app_assoc,<-Steps|].
  unfold vcr_shifted_word,policy_subtract. now rewrite Exp.
Qed.

Theorem vcr_checked_shift_terms : forall maximum largest input words code ids rest,
  (exists prefix,program=prefix++code) ->
  vcr_read_word final maximum largest ->
  Forall2 (vcr_read_word final) input words ->
  vcr_traverse (vcr_shift_term maximum) input code=Some (ids,rest) ->
  (exists used,code=used++rest) /\
  Forall2 (vcr_read_word final) ids (map (vcr_shifted_word largest) words).
Proof.
  intros maximum largest input words code ids rest Prefix Max Words Check.
  destruct (vcr_traverse_preserves_relation nat nat Z (vcr_shift_term maximum)
    (vcr_read_word final) (fun id x=>vcr_read_word final id (vcr_shifted_word largest x))
    program input words code ids rest ltac:(intros;eapply vcr_exact_shifted_trace;eassumption)
    Prefix Words Check) as [Used Checked].
  split;[exact Used|]. clear -Checked. induction Checked;cbn;now constructor.
Qed.
End HardwareStages.

Lemma vcr_fp_const_checked : forall root word code identity rest,
  vcr_fp_const root word code=Some (identity,rest) ->
  rest=code /\ In (FloatingInstruction identity (FloatConstant Binary32 word) []) root.
Proof.
  intros root word code identity rest Check. unfold vcr_fp_const,vcr_const in Check.
  destruct (find (vcr_is_float word) root) as [op|] eqn:Found;[|discriminate].
  apply find_some in Found as [Member Float].
  destruct op as [ | | | | | | | | | |id operation arguments|];try discriminate.
  destruct operation;try discriminate.
  destruct format,arguments;try discriminate.
  cbn [tc_result vcr_is_float] in Check,Float. apply Z.eqb_eq in Float. subst raw.
  injection Check as <- <-. split;[reflexivity|exact Member].
Qed.

Definition vcr_activation_word hw term total :=
  match floating_hardware_binary_compute hw HardwareFP32DivV1 term total with
  | Some q=>
    match floating_hardware_compute hw HardwareFP32ExpV1 (policy_subtract 0%Z q) with
    | Some power=>floating_hardware_binary_compute hw HardwareFP32DivV1
        policy_one (policy_add policy_one power)
    | None=>None end
  | None=>None end.

Lemma vcr_program_suffix : forall program code next:list structured_instruction,
  (exists prefix,program=prefix++code) ->
  (exists used,code=used++next) ->
  exists prefix,program=prefix++next.
Proof.
  intros program code next [before Whole] [used Part].
  exists (before++used). now rewrite <-app_assoc,<-Part.
Qed.

Theorem vcr_checked_channel_activation : forall cfg program final root term denominator code result rest term_word total_word,
  (exists fuel context initial memory remaining state,
    eval_instruction_prefix fuel Index64 cfg context program initial memory=Returned (remaining,(final,state))) ->
  (forall identity word,In (FloatingInstruction identity (FloatConstant Binary32 word) []) root ->
    vcr_read_word final identity word) ->
  (exists prefix,program=prefix++code) ->
  vcr_channel_activation root denominator term code=Some (result,rest) ->
  vcr_read_word final term term_word -> vcr_read_word final denominator total_word ->
  exists used word,code=used++rest /\
    vcr_activation_word (config_hardware cfg) term_word total_word=Some word /\
    vcr_read_word final result word.
Proof.
  intros cfg program final root term denominator code result rest term_word total_word
    Executed Constants Prefix Checked Term Total.
  unfold vcr_channel_activation,vcr_bind in Checked.
  destruct (vcr_fp_const root 0%Z code) as [[zero after]|] eqn:Zero;[|discriminate].
  apply vcr_fp_const_checked in Zero as [-> Zero].
  destruct (vcr_fp_const root 1065353216%Z code) as [[one after]|] eqn:One;[|discriminate].
  apply vcr_fp_const_checked in One as [-> One].
  destruct (vcr_div term denominator code) as [[q c1]|] eqn:Prob;[|discriminate].
  destruct (vcr_exact_div_trace cfg program final Executed _ _ _ _ _ _ _ Prefix Prob Term Total)
    as (u1 & probability & First & Division & Q).
  assert (P1:exists p,program=p++c1) by (eapply vcr_program_suffix;[exact Prefix|now exists u1]).
  destruct (vcr_fp_op ComputeSubtract zero q c1) as [[negative c2]|] eqn:Neg;[|discriminate].
  destruct (vcr_exact_binary_trace cfg program final Executed _ _ _ _ _ _ _ _ P1 Neg
    (Constants _ _ Zero) Q) as [[u2 Second] Negative].
  assert (P2:exists p,program=p++c2) by (eapply vcr_program_suffix;[exact P1|now exists u2]).
  destruct (vcr_exp negative c2) as [[signal c3]|] eqn:Power;[|discriminate].
  destruct (vcr_exact_exp_trace cfg program final Executed _ _ _ _ _ P2 Power Negative)
    as (u3 & sigmoid_exp & Third & Exponential & Exp).
  assert (P3:exists p,program=p++c3) by (eapply vcr_program_suffix;[exact P2|now exists u3]).
  destruct (vcr_fp_op ComputeAdd one signal c3) as [[divisor c4]|] eqn:Denominator;[|discriminate].
  destruct (vcr_exact_binary_trace cfg program final Executed _ _ _ _ _ _ _ _ P3 Denominator
    (Constants _ _ One) Exp) as [[u4 Fourth] Den].
  assert (P4:exists p,program=p++c4) by (eapply vcr_program_suffix;[exact P3|now exists u4]).
  destruct (vcr_exact_div_trace cfg program final Executed _ _ _ _ _ _ _ P4 Checked (Constants _ _ One) Den)
    as (u5 & word & Fifth & Reciprocal & Word).
  exists (u1++u2++u3++u4++u5),word.
  split;[rewrite First,Second,Third,Fourth,Fifth;now repeat rewrite <-app_assoc|].
  split;[|exact Word].
  unfold vcr_activation_word,policy_subtract,policy_add,policy_one.
  now rewrite Division,Exponential,Reciprocal.
Qed.
