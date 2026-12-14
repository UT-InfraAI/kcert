(** Move a completed source continuation into a local SCF scope. *)
From Stdlib Require Import Lists.List.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import execution.BoundedStructured execution.StructuredBodyCorrespondence.
Fixpoint region_with_exit kind body:=match body with
 |RegionEnd _ values=>RegionEnd kind values
 |RegionDo instruction next=>RegionDo instruction(region_with_exit kind next)end.
Theorem region_exit_transport_complete:forall fuel iw cfg context first_exit second_exit types body env memory values final,
 eval_region_in_context fuel iw cfg context first_exit types body env memory=Returned(values,final)->
 eval_region_in_context fuel iw cfg context second_exit types(region_with_exit second_exit body)env memory=Returned(values,final).
Proof.
 induction fuel as[|fuel IH];intros iw cfg context first_exit second_exit types body env memory values final Run;
 cbn[eval_region_in_context]in Run;
 destruct(check_execution_context iw context)as[[]|reason| |reason|reason]eqn:Context;
 cbn[bind_execution]in Run;try discriminate.
 destruct body as[kind operands|instruction next].
 - cbn[region_with_exit eval_region_in_context];rewrite Context;cbn[bind_execution].
   destruct(exit_eqb kind first_exit);[|discriminate].
   destruct second_exit;exact Run.
 - change(bind_execution(check_execution_context iw context)(fun _=>
   bind_execution(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
   (fun '(local,state)=>eval_region_in_context fuel iw cfg context second_exit types(region_with_exit second_exit next)local state))=Returned(values,final)).
   rewrite Context;cbn[bind_execution].
   destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
   as[[local state]|reason| |reason|reason]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   eapply IH;exact Run.
Qed.
Theorem region_exit_transport_identities:forall body kind,
 structured_region_identities(region_with_exit kind body)=structured_region_identities body.
Proof. induction body;intros;cbn[region_with_exit structured_region_identities];[reflexivity|rewrite IHbody;reflexivity]. Qed.
Theorem region_exit_transport_bounded:forall body kind bound,
 bounded_structured_regionb bound(region_with_exit kind body)=bounded_structured_regionb bound body.
Proof. induction body;intros;cbn[region_with_exit bounded_structured_regionb];[reflexivity|rewrite IHbody;reflexivity]. Qed.
