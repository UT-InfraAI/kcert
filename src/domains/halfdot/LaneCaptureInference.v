(** Infer simple lane families, then check every source literal and every
    generated scalar program. Inference heuristics are outside the proof. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PurePrefix PrefixExecution.
From Kcert.Analyses.readonly Require Import ReadonlyPrefixReadSetTransport.
From Kcert.Analyses.base Require Import FiniteLaneCaptures.
From Kcert.Domains.halfdot Require Import LaneCapturePrograms.
Import ListNotations.
Open Scope Z_scope.
Definition lookup_lane_literal root ty id:=
 match find(fun binding=>Nat.eqb id(fst(fst binding))&&scalar_type_eqb ty(snd(fst binding)))(scalar_prefix_literals root)with
 |Some(_,_,value)=>Some value|None=>None end.
Definition proposed_lane_formula root ty ids offset divisor:=
 let scale:=match nth_error ids divisor with
 |Some id=>match lookup_lane_literal root ty id with Some value=>value-offset|None=>0 end|None=>0 end in
 {|capture_scale:=scale;capture_divisor:=Z.of_nat divisor;capture_offset:=offset|}.
Fixpoint select_checked_lane_formula iw root ty ids count(candidates:list lane_capture_formula):
 option{formula:lane_capture_formula&checked_lane_literal_family iw root ty ids formula count}.
Proof.
 destruct candidates as[|formula following];[exact None|].
 destruct(certify_lane_literal_family iw root ty ids formula count)as[checked|];
 [exact(Some(existT _ formula checked))|exact(select_checked_lane_formula iw root ty ids count following)].
Defined.
Definition infer_lane_capture iw root ty ids count:
 option{formula:lane_capture_formula&checked_lane_literal_family iw root ty ids formula count}:=
 match ids with
 |[]=>None
 |first::_=>match lookup_lane_literal root ty first with
   |None=>None
   |Some offset=>select_checked_lane_formula iw root ty ids count
     ({|capture_scale:=0;capture_divisor:=1;capture_offset:=offset|}::
       map(proposed_lane_formula root ty ids offset)(seq 1 count))end end.
Definition capture_index_constant id value:=ScalarInstruction id
 {|scalar_instruction:=Constant value;scalar_operands:=[];scalar_result:=Index;scalar_properties:=[]|}[].
Definition capture_index_binary id opcode first second:=ScalarInstruction id
 {|scalar_instruction:=Binary opcode;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|}[first;second].
Definition generated_lane_program tid target ty formula fresh:=
 let divisor:=fresh in let quotient:=S fresh in let scale:=(fresh+2)%nat in let product:=(fresh+3)%nat in
 let offset:=(fresh+4)%nat in let sum:=match ty with Index=>target|_ =>(fresh+5)%nat end in
 [capture_index_constant divisor(capture_divisor formula);
  capture_index_binary quotient DivU tid divisor;
  capture_index_constant scale(capture_scale formula);
  capture_index_binary product Mul quotient scale;
  capture_index_constant offset(capture_offset formula);
  capture_index_binary sum Add product offset]++
 match ty with
 |Index=>[]
 |Integer width=>[ScalarInstruction target{|scalar_instruction:=Cast IndexCastU;scalar_operands:=[Index];
   scalar_result:=Integer width;scalar_properties:=[]|}[sum]]end.
Record checked_inferred_lane_capture iw root ty ids count tid target fresh:={
 inferred_capture_formula:lane_capture_formula;
 inferred_capture_source:checked_lane_literal_family iw root ty ids inferred_capture_formula count;
 inferred_capture_program:checked_lane_program iw tid target ty inferred_capture_formula count
   (generated_lane_program tid target ty inferred_capture_formula fresh)
}.
Definition prepare_inferred_lane_capture iw root ty ids count tid target fresh:
 option(checked_inferred_lane_capture iw root ty ids count tid target fresh).
Proof.
 destruct(infer_lane_capture iw root ty ids count)as[[formula family]|];[|exact None].
 destruct(certify_lane_program iw tid target ty formula count(generated_lane_program tid target ty formula fresh))as[program|];[|exact None].
 exact(Some{|inferred_capture_formula:=formula;inferred_capture_source:=family;inferred_capture_program:=program|}).
Defined.

Theorem checked_inferred_capture_execution_agrees:forall iw root ty ids count tid target fresh
 (checked:checked_inferred_lane_capture iw root ty ids count tid target fresh)
 lane id source_context source_initial source_after cfg worker_context worker_initial
 memory fuel remaining worker_after final,
 (lane<count)%nat->nth_error ids lane=Some id->
 eval_pure_prefix iw source_context root source_initial=Returned source_after->
 check_execution_context iw worker_context=Returned tt->
 worker_initial tid=Some(ScalarBinding(Bits Index(Z.of_nat lane)))->
 prefix_results_fresh (generated_lane_program tid target ty
   (inferred_capture_formula _ _ _ _ _ _ _ _ checked)fresh)worker_initial->
 eval_instruction_prefix fuel iw cfg worker_context
   (generated_lane_program tid target ty(inferred_capture_formula _ _ _ _ _ _ _ _ checked)fresh)
   worker_initial memory=Returned(remaining,(worker_after,final))->
 source_after id=worker_after target /\ final=memory.
Proof.
 intros iw root ty ids count tid target fresh checked lane id source_context source_initial source_after
 cfg worker_context worker_initial memory fuel remaining worker_after final
 Lane Identity Source Context Tid Fresh Worker.
 pose proof(checked_lane_literal_actual_source iw root ty ids
   (inferred_capture_formula _ _ _ _ _ _ _ _ checked)count
   (inferred_capture_source _ _ _ _ _ _ _ _ checked)
   source_context source_initial source_after lane id Lane Identity Source)as Literal.
 destruct(checked_lane_program_actual_value iw tid target ty
   (inferred_capture_formula _ _ _ _ _ _ _ _ checked)count
   (generated_lane_program tid target ty(inferred_capture_formula _ _ _ _ _ _ _ _ checked)fresh)
   (inferred_capture_program _ _ _ _ _ _ _ _ checked)lane cfg worker_context worker_initial
   memory fuel remaining worker_after final Lane Context Tid Fresh Worker)as[Dynamic Memory].
 split;[rewrite Literal,Dynamic;reflexivity|exact Memory].
Qed.
