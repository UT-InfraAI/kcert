(** Recognize the final ordered FP32 carry update in a decoded consumer
    body. The materialized load and the inlined window can supply different
    SSA identities, while their strict carry operation remains identical. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import ExecutionOutcome FloatingBits FloatingCompute FloatingConversions FloatingOps
  FloatingSoftware FloatingValue RuntimeBinding RuntimeMemory RuntimeTypes Scalar StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.execution Require Import RegionComparison StructuredEquality.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.samefusion Require Import SameIndexFold SameIndexForm SameIndexTransport OrderedPoolConsumerTransport.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.winograd Require Import WinogradBlock WinogradTemplate WinogradKernel.
Import ListNotations.
Open Scope nat_scope.

Definition opc_add32 := FloatBinary Binary32 NearestEven ComputeAdd.

Definition opc_update_tail carry loaded result :=
  RegionDo (FloatingInstruction result opc_add32 [carry;loaded]) (RegionEnd YieldExit [result]).

Definition opc_update_tail_check carry loaded region : option nat :=
  match region with
  | RegionDo (FloatingInstruction result op [a;b]) (RegionEnd YieldExit [yielded]) =>
      if floating_operation_eqb op opc_add32 && Nat.eqb carry a &&
         Nat.eqb loaded b && Nat.eqb result yielded
      then Some result else None
  | _ => None
  end.

Theorem opc_update_tail_check_sound carry loaded region result :
  opc_update_tail_check carry loaded region = Some result ->
  region = opc_update_tail carry loaded result.
Proof.
  intros Check; unfold opc_update_tail_check in Check.
  destruct region as [|i r]; [discriminate|].
  destruct i; try discriminate.
  destruct operands as [|a [|b [|c rest]]]; try discriminate.
  destruct r as [exit values|]; try discriminate.
  destruct exit; try discriminate.
  destruct values as [|y [|z rest]]; try discriminate.
  destruct (floating_operation_eqb operation opc_add32 && Nat.eqb carry a &&
    Nat.eqb loaded b && Nat.eqb result0 y) eqn:Accepted; [|discriminate].
  repeat rewrite andb_true_iff in Accepted.
  destruct Accepted as [[[Op A] B] Store].
  apply floating_operation_eqb_spec in Op; apply Nat.eqb_eq in A,B,Store.
  injection Check as <-; now subst.
Qed.

Record opc_source_fold := {
  opc_syntax : warp_fold_syntax;
  opc_prefix : list structured_instruction;
  opc_carry : nat;
  opc_loaded : nat;
  opc_next : nat
}.

Definition opc_describe_fold kernel : option opc_source_fold :=
  match wf_describe kernel with
  | Some syntax =>
      match wf_arguments syntax, rev (wf_body syntax), wf_types syntax with
      | [carry], (FloatingInstruction result operation [a;loaded])::prefix, [FloatingType Binary32] =>
          let tail := RegionDo (FloatingInstruction result operation [a;loaded])
            (RegionEnd YieldExit (wf_yields syntax)) in
          match opc_update_tail_check carry loaded tail with
          | Some next => Some {|opc_syntax := syntax; opc_prefix := rev prefix;
                               opc_carry := carry; opc_loaded := loaded; opc_next := next|}
          | None => None end
      | _,_,_ => None end
  | None => None end.

Theorem opc_describe_fold_sound kernel plan :
  opc_describe_fold kernel = Some plan ->
  kernel = wf_kernel (opc_syntax plan) /\
  wf_arguments (opc_syntax plan) = [opc_carry plan] /\
  wf_types (opc_syntax plan) = [FloatingType Binary32] /\
  wf_fold_region (opc_syntax plan) =
    fold_right RegionDo (opc_update_tail (opc_carry plan) (opc_loaded plan) (opc_next plan)) (opc_prefix plan).
Proof.
  intros Check; unfold opc_describe_fold in Check.
  destruct (wf_describe kernel) as [syntax|] eqn:Syntax; [|discriminate].
  destruct (wf_arguments syntax) as [|carry [|c rest]] eqn:Carry; try discriminate.
  destruct (rev (wf_body syntax)) as [|last prefix] eqn:Body; [discriminate|].
  destruct last; try discriminate.
  destruct operands as [|a [|loaded [|other operands]]]; try discriminate.
  destruct (wf_types syntax) as [|ty [|t rest]] eqn:Types; try discriminate.
  destruct ty; try discriminate; destruct format; try discriminate.
  destruct (opc_update_tail_check carry loaded
    (RegionDo (FloatingInstruction result operation [a;loaded]) (RegionEnd YieldExit (wf_yields syntax))))
    as [next|] eqn:Tail; [|discriminate].
  injection Check as <-; cbn; split.
  - unfold wf_describe in Syntax; destruct (wf_parse kernel) as [parsed|]; [|discriminate].
    destruct (structured_region_equalb kernel (wf_kernel parsed)) eqn:Equal; [|discriminate].
    injection Syntax as <-; now apply structured_region_equalb_spec.
  - split; [exact Carry|split; [exact Types|]].
    apply opc_update_tail_check_sound in Tail.
    unfold wf_fold_region.
    apply (f_equal (@rev structured_instruction)) in Body.
    rewrite rev_involutive in Body; cbn [rev] in Body.
    rewrite Body, fold_right_app; cbn [fold_right].
    now rewrite Tail.
  - destruct ty; try destruct format; discriminate.
Qed.

Definition opc_add_combine cfg iw carry loaded :=
  bind_execution (eval_floating_in (config_hardware cfg) iw opc_add32 (carry ++ [loaded]))
    (fun word => Returned [word]).

Theorem opc_checked_update_result iw cfg context carry loaded result region env memory final
    fuel current word values :
  check_execution_context iw context = Returned tt ->
  opc_update_tail_check carry loaded region = Some result ->
  env carry = Some current -> env loaded = Some word ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32] region env memory =
    Returned (values,final) ->
  opc_add_combine cfg iw [current] word = Returned values /\ final = memory.
Proof.
  intros Context Check Carry Word Run.
  apply opc_update_tail_check_sound in Check; subst region.
  destruct fuel as [|fuel]; cbn [opc_update_tail eval_region_in_context] in Run;
    rewrite Context in Run; cbn [bind_execution] in Run; try discriminate.
  unfold eval_instruction_in_context in Run; rewrite Context in Run; cbn [bind_execution lookup_bindings] in Run.
  rewrite Carry,Word in Run; cbn [bind_execution] in Run.
  destruct (eval_floating_in (config_hardware cfg) iw opc_add32 [current;word])
    as [updated|r| |r|r] eqn:Update; cbn [bind_execution] in Run; try discriminate.
  destruct (bind_fresh env result updated) as [local|r| |r|r] eqn:Bind;
    cbn [bind_execution] in Run; try discriminate.
  assert (End : final = memory /\ lookup_bindings local [result] = Returned values)
    by (eapply yield_end_returned; eassumption).
  destruct End as [<- Read].
  destruct (bind_fresh_shape _ _ _ _ Bind) as [_ [Bound _]].
  cbn [lookup_bindings] in Read; rewrite Bound in Read; cbn [bind_execution] in Read.
  injection Read as <-.
  unfold opc_add_combine; cbn [app]; now rewrite Update.
Qed.

Theorem opc_checked_tails_agree iw cfg context pool_view pool_binding address window index
    staged input old_carry old_word old_result old_region old_env old_fuel old_final old_values
    new_carry new_word new_result new_region new_env new_fuel new_final new_values
    carry loaded inlined :
  check_execution_context iw context = Returned tt ->
  opc_pool_publication iw cfg (execution_access_context context) staged pool_view pool_binding address window ->
  eval_runtime_memref_load iw cfg (execution_access_context context) staged pool_binding (address index) =
    Returned loaded ->
  window index = Returned inlined ->
  opc_update_tail_check old_carry old_word old_region = Some old_result ->
  opc_update_tail_check new_carry new_word new_region = Some new_result ->
  old_env old_carry = Some carry -> old_env old_word = Some loaded ->
  new_env new_carry = Some carry -> new_env new_word = Some inlined ->
  eval_region_in_context old_fuel iw cfg context YieldExit [FloatingType Binary32] old_region old_env staged =
    Returned (old_values,old_final) ->
  eval_region_in_context new_fuel iw cfg context YieldExit [FloatingType Binary32] new_region new_env input =
    Returned (new_values,new_final) ->
  old_values = new_values /\ old_final = staged /\ new_final = input.
Proof.
  intros Context Publication Load Inline OldTail NewTail OC OW NC NW Old New.
  pose proof (opc_publication_load_word _ _ _ _ _ _ _ _ _ _ _ Publication Inline Load) as Equal;
    subst loaded.
  destruct (opc_checked_update_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context OldTail OC OW Old)
    as [Left OldFrame].
  destruct (opc_checked_update_result _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context NewTail NC NW New)
    as [Right NewFrame].
  rewrite Left in Right; injection Right as <-; auto.
Qed.

(** Positional program shared by the materialized and inlined pool windows.
    The inputs are the ordered sum, divisor, zero, one and minus one. *)
Definition opc_average_sigmoid_program : list wb_instr :=
  [WbFloat (FloatBinary Binary32 NearestEven ComputeDivide) [WbIn 0;WbIn 1];
   WbFloat (FloatCompare Binary32 FloatOrderedGreater) [WbIn 2;WbRes 0];
   WbFloat (FloatBinary Binary32 NearestEven ComputeMultiply) [WbRes 0;WbIn 4];
   WbFloat (FloatSelect Binary32) [WbRes 1;WbRes 0;WbRes 2];
   WbFloat (FloatSoftwareUnary SoftwareFP32ExpApproxV1) [WbRes 3];
   WbFloat opc_add32 [WbIn 3;WbRes 4];
   WbFloat (FloatSelect Binary32) [WbRes 1;WbRes 4;WbIn 3];
   WbFloat (FloatBinary Binary32 NearestEven ComputeDivide) [WbRes 6;WbRes 5]].

Definition opc_finish_check inputs results body :=
  Nat.eqb (length inputs) 5 && Nat.eqb (length results) 8 &&
  instructions_eqb (map tc_erase body) (wb_instructions inputs results opc_average_sigmoid_program).

Definition opc_pool_constants : list Z := [1098907648;0;1065353216;3212836864]%Z.

Definition opc_finish_constants_check root inputs :=
  Nat.eqb (length inputs) 5 &&
  forallb (fun entry => wg_root_float root (fst entry) (snd entry))
    (combine (skipn 1 inputs) opc_pool_constants).

Lemma opc_finish_constants_sound root inputs id raw :
  opc_finish_constants_check root inputs = true ->
  In (id,raw) (combine (skipn 1 inputs) opc_pool_constants) ->
  exists instruction, In instruction root /\
    tc_root_binding instruction = Some (id,FloatingBinding (FloatBits Binary32 raw)).
Proof.
  unfold opc_finish_constants_check; rewrite andb_true_iff,forallb_forall.
  intros [_ Constants] At.
  apply wg_root_float_member, (Constants (id,raw)), At.
Qed.

Lemma opc_average_sigmoid_frame cfg context first second ins :
  wb_eval cfg context first ins opc_average_sigmoid_program =
  wb_eval cfg context second ins opc_average_sigmoid_program.
Proof.
  unfold wb_eval; cbn [opc_average_sigmoid_program wb_eval_from wb_total]; reflexivity.
Qed.

Theorem opc_finish_semantics cfg context inputs ins results body fuel env memory reference_memory scratch remaining final :
  check_execution_context Index64 context = Returned tt ->
  length ins = length inputs ->
  opc_finish_check inputs results body = true ->
  (forall k, k < length inputs -> env (nth k inputs 0) = Some (nth k ins wb_default)) ->
  eval_instruction_prefix fuel Index64 cfg context body env memory = Returned (remaining,(scratch,final)) ->
  final = memory /\
  scratch (nth 7 results 0) =
    Some (nth 7 (wb_eval cfg context reference_memory ins opc_average_sigmoid_program) wb_default).
Proof.
  intros Context InputLength Check Bound Run.
  unfold opc_finish_check in Check; repeat rewrite andb_true_iff in Check.
  destruct Check as [[I R] Code]; apply Nat.eqb_eq in I,R.
  apply instructions_eqb_sound in Code.
  assert (Well : wb_wellformed (length inputs) opc_average_sigmoid_program = true) by (rewrite I; reflexivity).
  assert (ResultLength : length opc_average_sigmoid_program = length results) by (rewrite R; reflexivity).
  destruct (wb_execution cfg context Context inputs ins results InputLength opc_average_sigmoid_program
    body fuel env memory remaining scratch final
    Well ResultLength Code Bound Run) as [Frame [_ [Results _]]].
  split; [exact Frame|].
  rewrite <- (opc_average_sigmoid_frame cfg context memory reference_memory ins).
  apply Results; lia.
Qed.
