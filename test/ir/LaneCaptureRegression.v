(** Every source lane literal and dynamic capture value is checked. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses.prefix Require Import PurePrefix PrefixExecution.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.base Require Import FiniteLaneCaptures.
From Kcert.Domains.halfdot Require Import LaneCapturePrograms.
From Kcert.Test.ir Require Import ScopedStructuredRenamingRegression.
Import ListNotations.
Open Scope nat_scope.
Definition group_formula:lane_capture_formula:={|capture_scale:=1;capture_divisor:=4;capture_offset:=0|}.
Definition lane_literal id value:=ScalarInstruction id
 {|scalar_instruction:=Constant value;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|} [].
Definition lane_ids:=map(fun lane=>100+lane)(seq 0 32).
Definition lane_root:=map(fun lane=>lane_literal(100+lane)(Z.of_nat(lane/4)))(seq 0 32).
Definition group_code:=[lane_literal 11 4;ScalarInstruction 14
 {|scalar_instruction:=Binary DivU;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|}[10;11]].
Example all_source_group_literals_are_bound:
 match certify_lane_literal_family Index64 lane_root Index lane_ids group_formula 32 with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition wrong_last_literal:=firstn 31 lane_root++[lane_literal 131 99].
Example corrupting_only_lane_31_is_refused:
 match certify_lane_literal_family Index64 wrong_last_literal Index lane_ids group_formula 32 with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example missing_source_literal_is_refused:
 match certify_lane_literal_family Index64(firstn 31 lane_root)Index lane_ids group_formula 32 with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Example actual_group_program_is_checked:
 match certify_lane_program Index64 10 14 Index group_formula 32 group_code with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Definition wrong_group_code:=[lane_literal 11 8;ScalarInstruction 14
 {|scalar_instruction:=Binary DivU;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|}[10;11]].
Example wrong_dynamic_group_program_is_refused:
 match certify_lane_program Index64 10 14 Index group_formula 32 wrong_group_code with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Definition hidden_input_code:=[lane_literal 11 4;ScalarInstruction 14
 {|scalar_instruction:=Binary DivU;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|}[99;11]].
Example dynamic_program_cannot_read_an_unchecked_capture:
 match certify_lane_program Index64 10 14 Index group_formula 32 hidden_input_code with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Definition shift_formula:lane_capture_formula:={|capture_scale:=4;capture_divisor:=4;capture_offset:=0|}.
Definition shift_code:=group_code++[
 lane_literal 15 4;
 ScalarInstruction 16 {|scalar_instruction:=Binary Mul;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|}[14;15];
 ScalarInstruction 17 {|scalar_instruction:=Cast IndexCastU;scalar_operands:=[Index];scalar_result:=Integer W32;scalar_properties:=[]|}[16]].
Example the_dynamic_i32_zero_shift_is_checked_for_every_lane:
 match certify_lane_program Index64 10 17(Integer W32)shift_formula 32 shift_code with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example a_wrong_capture_result_type_is_refused:
 match certify_lane_program Index64 10 17 Index shift_formula 32 shift_code with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.
Definition program:checked_lane_program Index64 10 14 Index group_formula 32 group_code.
Proof.
 destruct(certify_lane_program Index64 10 14 Index group_formula 32 group_code)as[checked|]eqn:Check;[exact checked|].
 pose proof actual_group_program_is_checked as Accepted;rewrite Check in Accepted;discriminate.
Defined.
Definition actual_environment id:=if Nat.eqb id 10 then Some(ScalarBinding(Bits Index 31))else
 if Nat.eqb id 99 then Some(ScalarBinding(Bits Index 777))else None.
Example checked_program_reaches_the_actual_lane_value:
 forall remaining after final,
 eval_instruction_prefix 12 Index64 cfg context group_code actual_environment(fun _=>None)=Returned(remaining,(after,final))->
 after 14=Some(ScalarBinding(Bits Index 7))/\final=(fun _=>None).
Proof.
 intros remaining after final Run.
 eapply(checked_lane_program_actual_value Index64 10 14 Index group_formula 32 group_code program 31 cfg context
 actual_environment(fun _=>None)12 remaining after final);[lia|reflexivity|reflexivity| |exact Run].
 intros id Member;cbn[readonly_prefix_results readonly_prefix_result_ids flat_map]in Member;
 destruct Member as[<-|[<-|Empty]];try contradiction;reflexivity.
Qed.
Print Assumptions checked_lane_literal_actual_source.
Print Assumptions checked_lane_program_actual_value.

From Kcert.Domains.halfdot Require Import LaneCaptureInference.
Example quotient_capture_is_inferred_and_its_program_checked:
 match prepare_inferred_lane_capture Index64 lane_root Index lane_ids 32 10 200 210 with
 |Some checked=>capture_divisor(inferred_capture_formula _ _ _ _ _ _ _ _ checked)=4%Z
 |None=>False end.
Proof. vm_compute;reflexivity. Qed.
Definition shift_root:=map(fun lane=>ScalarInstruction(100+lane)
 {|scalar_instruction:=Constant(Z.of_nat(4*(lane/4)));scalar_operands:=[];scalar_result:=Integer W32;scalar_properties:=[]|}[])(seq 0 32).
Example i32_capture_is_inferred_and_its_cast_program_checked:
 match prepare_inferred_lane_capture Index64 shift_root(Integer W32)lane_ids 32 10 200 210 with Some _=>true|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example generated_program_refuses_a_freshness_collision:
 match prepare_inferred_lane_capture Index64 lane_root Index lane_ids 32 10 200 10 with Some _=>true|None=>false end=false.
Proof. vm_compute;reflexivity. Qed.

Definition inferred_group:checked_inferred_lane_capture Index64 lane_root Index lane_ids 32 10 200 210.
Proof.
 destruct(prepare_inferred_lane_capture Index64 lane_root Index lane_ids 32 10 200 210)as[checked|]eqn:Check;[exact checked|].
 pose proof quotient_capture_is_inferred_and_its_program_checked as Accepted;rewrite Check in Accepted;contradiction.
Defined.
Example actual_inferred_capture_matches_the_executed_source_literal:
 forall source_after memory remaining worker_after final,
 eval_pure_prefix Index64 context lane_root(fun _=>None)=Returned source_after->
 eval_instruction_prefix 20 Index64 cfg context
   (generated_lane_program 10 200 Index(inferred_capture_formula _ _ _ _ _ _ _ _ inferred_group)210)
   actual_environment memory=Returned(remaining,(worker_after,final))->
 source_after 131%nat=worker_after 200%nat /\ final=memory.
Proof.
 intros source_after memory remaining worker_after final Source Worker.
 eapply(checked_inferred_capture_execution_agrees Index64 lane_root Index lane_ids 32 10 200 210
   inferred_group 31 131 context(fun _=>None)source_after cfg context actual_environment
   memory 20 remaining worker_after final);[lia|reflexivity|exact Source|reflexivity|reflexivity| |exact Worker].
 vm_compute;intros id Member;repeat destruct Member as[<-|Member];try contradiction;reflexivity.
Qed.
Print Assumptions checked_inferred_capture_execution_agrees.
