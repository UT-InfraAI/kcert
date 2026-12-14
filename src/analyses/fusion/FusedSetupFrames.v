(** Finite result checks protect fresh and original bindings during setup. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import prefix.PurePrefix execution.StructuredInstructionChain execution.RuntimeResultReadFrames execution.StructuredBindingFrame base.BoundedEnvironment execution.IterationFootprints readonly.ReadonlyGuardTotality.
Import ListNotations.
Definition fusion_environment_bounded bound(environment:runtime_environment):=forall id,(bound<=id)%nat->environment id=None.
Theorem fusion_chain_existing:forall fuel iw cfg context instructions parent memory after final,
 completed_instruction_chain fuel iw cfg context instructions parent memory after final->existing_bindings_preserved parent after.
Proof. intros;induction H;[intros id value Known;exact Known|].
 intros id value Known;apply IHcompleted_instruction_chain;eapply structured_instruction_preserves_existing;[exact H|exact Known]. Qed.
Theorem fusion_chain_outside:forall fuel iw cfg context instructions parent memory after final,
 check_execution_context iw context=Returned tt->
 completed_instruction_chain fuel iw cfg context instructions parent memory after final->
 forall id,~In id(runtime_prefix_result_ids instructions)->after id=parent id.
Proof. intros;eapply actual_prefix_outside_results;[eapply completed_instruction_chain_prefix;eassumption|exact H1]. Qed.
Theorem fusion_chain_fresh:forall fuel iw cfg context instructions parent memory after final bound reserved,
 check_execution_context iw context=Returned tt->
 completed_instruction_chain fuel iw cfg context instructions parent memory after final->
 fusion_environment_bounded bound parent->Forall(fun id=>(bound<=id)%nat)reserved->
 result_ids_disjointb reserved(runtime_prefix_result_ids instructions)=true->
 forall id,In id reserved->after id=None.
Proof. intros fuel iw cfg context instructions parent memory after final bound reserved Context Chain Bounded Above Separate id Member.
 rewrite(fusion_chain_outside _ _ _ _ _ _ _ _ _ Context Chain _ (result_ids_disjointb_sound _ _ Separate _ Member)).
 apply Bounded;apply Forall_forall with(x:=id)in Above;assumption. Qed.
Theorem fusion_chain_below:forall fuel iw cfg context instructions parent memory after final bound,
 check_execution_context iw context=Returned tt->
 completed_instruction_chain fuel iw cfg context instructions parent memory after final->
 Forall(fun id=>(bound<=id)%nat)(runtime_prefix_result_ids instructions)->environments_agree_below bound parent after.
Proof. intros fuel iw cfg context instructions parent memory after final bound Context Chain Above id Below;symmetry.
 apply(fusion_chain_outside _ _ _ _ _ _ _ _ _ Context Chain);intro Member.
 apply Forall_forall with(x:=id)in Above;[lia|exact Member]. Qed.
Theorem fusion_chain_bounded:forall fuel iw cfg context instructions parent memory after final source_bound limit,
 check_execution_context iw context=Returned tt->
 completed_instruction_chain fuel iw cfg context instructions parent memory after final->
 fusion_environment_bounded source_bound parent->(source_bound<=limit)%nat->
 identities_below limit(runtime_prefix_result_ids instructions)->fusion_environment_bounded limit after.
Proof. intros fuel iw cfg context instructions parent memory after final source_bound limit Context Chain Bounded Limit Below id Above.
 rewrite(fusion_chain_outside _ _ _ _ _ _ _ _ _ Context Chain).
 - apply Bounded;lia.
 - intro Member;apply Forall_forall with(x:=id)in Below;[lia|exact Member]. Qed.
Theorem fusion_pure_completed_chain:forall instructions iw cfg context parent after memory fuel,
 forallb pure_prefix_instruction instructions=true->eval_pure_prefix iw context instructions parent=Returned after->
 completed_instruction_chain fuel iw cfg context instructions parent memory after memory.
Proof. induction instructions as[|head tail IH];intros iw cfg context parent after memory fuel Pure Execute.
 - cbn[eval_pure_prefix]in Execute;injection Execute as <-;constructor.
 - cbn[forallb]in Pure;apply Bool.andb_true_iff in Pure as[Head Tail].
   cbn[eval_pure_prefix]in Execute;destruct(eval_pure_instruction iw context head parent)as[local|reason| |reason|reason]eqn:One;
   cbn[bind_execution]in Execute;try discriminate.
   econstructor;[rewrite(pure_instruction_memory_independent _ _ _ _ _ _ _ _ Head),One;reflexivity|eapply IH;eassumption]. Qed.
Theorem fusion_truth_completed:forall iw cfg context truth parent memory,
 check_execution_context iw context=Returned tt->parent truth=None->
 exists after,eval_instruction_in_context iw cfg context 0(eval_region_in_context 0 iw cfg context)
 (ScalarInstruction truth {|scalar_instruction:=Constant 1;scalar_operands:=[];scalar_result:=Integer W1;scalar_properties:=[]|}[])parent memory=Returned(after,memory)/\
 lookup_scalar after truth=Returned(Bits(Integer W1)1%Z).
Proof. intros iw cfg context truth parent memory Context Fresh.
 exists(fun id=>if Nat.eqb id truth then Some(ScalarBinding(Bits(Integer W1)1%Z))else parent id).
 split.
 - rewrite(pure_instruction_memory_independent iw cfg context 0(eval_region_in_context 0 iw cfg context)
   (ScalarInstruction truth {|scalar_instruction:=Constant 1;scalar_operands:=[];scalar_result:=Integer W1;scalar_properties:=[]|}[])parent memory eq_refl).
   assert(Eval:eval_pure_instruction iw context(ScalarInstruction truth
   {|scalar_instruction:=Constant 1;scalar_operands:=[];scalar_result:=Integer W1;scalar_properties:=[]|}[])parent=
   Returned(guard_put_scalar parent truth(Bits(Integer W1)1%Z))).
   { eapply guard_bind_scalar_exact;[exact Context|reflexivity|destruct iw;reflexivity|exact Fresh]. }
   rewrite Eval;reflexivity.
 - unfold lookup_scalar;rewrite Nat.eqb_refl;reflexivity. Qed.

Theorem fusion_pure_chain_memory_transport:forall fuel iw cfg context instructions parent memory after final,
 forallb pure_prefix_instruction instructions=true->completed_instruction_chain fuel iw cfg context instructions parent memory after final->
 forall other,completed_instruction_chain fuel iw cfg context instructions parent other after other.
Proof. intros fuel iw cfg context instructions parent memory after final Pure Chain;induction Chain;intros other;[constructor|].
 cbn[forallb]in Pure;apply Bool.andb_true_iff in Pure as[Head Tail].
 rewrite(pure_instruction_memory_independent _ _ _ _ _ _ _ _ Head)in H;
 destruct(eval_pure_instruction iw context head env)as[next|reason| |reason|reason]eqn:Eval;cbn[bind_execution]in H;try discriminate.
 injection H as <- <-;econstructor;[rewrite(pure_instruction_memory_independent _ _ _ _ _ _ _ _ Head),Eval;reflexivity|apply IHChain;exact Tail]. Qed.
