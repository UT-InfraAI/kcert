(** * Swap independent SSA-producing reads and pure computation.
    Dependencies are checked from decoded operands. Read-only views can
    alias. Successful source execution supplies access and binding success. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Strings.String.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep.
From Kcert.Analyses Require Import base.EnvironmentAgreement.
Import ListNotations.
Open Scope string_scope.
Definition readonly_signature instruction := match instruction with
  | ScalarInstruction result _ operands | FloatingInstruction result _ operands | GpuIdentityInstruction result _ operands=>Some (result,operands)
  | LoadInstruction result view indices=>Some (result,view::indices)
  | _=>None end.
Definition eval_readonly_value iw cfg context instruction env memory : execution_outcome runtime_binding :=
  bind_execution (check_execution_context iw context) (fun _=>match instruction with
  | ScalarInstruction _ operation operands=>bind_execution (lookup_scalars env operands)
      (fun args=>bind_execution (eval_scalar iw operation args) (fun value=>Returned (ScalarBinding value)))
  | FloatingInstruction _ operation operands=>bind_execution (lookup_bindings env operands) (eval_floating_in (config_hardware cfg) iw operation)
  | LoadInstruction _ view indices=>bind_execution (lookup_runtime_view env view)
      (fun descriptor=>bind_execution (lookup_scalars env indices)
        (eval_runtime_memref_load iw cfg (execution_access_context context) memory descriptor))
  | GpuIdentityInstruction _ operation operands=>match context with
      | PhysicalContext limits physical=>bind_execution (lookup_scalars env operands)
          (fun args=>bind_execution (eval_gpu_identity iw limits physical operation args) (fun value=>Returned (ScalarBinding value)))
      | _=>Unsupported "GPU identity needs physical context" end
  | _=>Unsupported "unsupported read-only instruction" end).
Lemma readonly_instruction_equation : forall instruction result operands iw cfg context fuel run env memory,
  readonly_signature instruction=Some (result,operands) ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=
    bind_binding_result env result (eval_readonly_value iw cfg context instruction env memory) memory.
Proof.
  intros instruction result operands iw cfg context fuel run env memory H;destruct instruction;cbn [readonly_signature] in H;try discriminate;
    injection H as <- <-;unfold eval_instruction_in_context,bind_binding_result,eval_readonly_value;
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution];try reflexivity.
  all:try (destruct context;[reflexivity|]).
  all:repeat match goal with
    | |- context [bind_execution ?outcome _]=>let payload:=fresh "payload" in let reason:=fresh "reason" in
      destruct outcome as [payload|reason| |reason|reason];cbn [bind_execution];try reflexivity end.
Qed.
Definition environments_agree_on ids (first second:runtime_environment) := forall id,In id ids -> first id=second id.
Lemma agree_on_scalars : forall ids first second,environments_agree_on ids first second -> lookup_scalars first ids=lookup_scalars second ids.
Proof.
  induction ids;intros first second H;cbn [lookup_scalars];[reflexivity|].
  rewrite (H a ltac:(left;reflexivity)),(IHids first second ltac:(intros id Hi;apply H;right;exact Hi));reflexivity.
Qed.
Lemma agree_on_bindings : forall ids first second,environments_agree_on ids first second -> lookup_bindings first ids=lookup_bindings second ids.
Proof.
  induction ids;intros first second H;cbn [lookup_bindings];[reflexivity|].
  rewrite (H a ltac:(left;reflexivity)),(IHids first second ltac:(intros id Hi;apply H;right;exact Hi));reflexivity.
Qed.
Lemma readonly_value_agreement : forall instruction result operands iw cfg context first second memory,
  readonly_signature instruction=Some (result,operands) -> environments_agree_on operands first second ->
  eval_readonly_value iw cfg context instruction first memory=eval_readonly_value iw cfg context instruction second memory.
Proof.
  intros instruction result operands iw cfg context first second memory H Hagree;destruct instruction;cbn [readonly_signature] in H;try discriminate;
    injection H as <- <-;unfold eval_readonly_value.
  - rewrite (agree_on_scalars _ _ _ Hagree);reflexivity.
  - assert (Ev:lookup_runtime_view first view=lookup_runtime_view second view)
      by (unfold lookup_runtime_view;rewrite (Hagree view ltac:(left;reflexivity));reflexivity).
    rewrite Ev,(agree_on_scalars indices first second ltac:(intros id Hi;apply Hagree;right;exact Hi));reflexivity.
  - destruct context;[reflexivity|rewrite (agree_on_scalars _ _ _ Hagree);reflexivity].
  - rewrite (agree_on_bindings _ _ _ Hagree);reflexivity.
Qed.
Lemma binding_preserves_other_operands : forall env result value after ids,
  bind_fresh env result value=Returned after -> ~In result ids -> environments_agree_on ids env after.
Proof.
  intros env result value after ids E H id Hi;symmetry;eapply bind_fresh_frame;[exact E|].
  intros ->;apply H;exact Hi.
Qed.
Theorem fresh_bindings_commute : forall env first_id second_id first_value second_value middle local,
  first_id<>second_id -> bind_fresh env first_id first_value=Returned middle ->
  bind_fresh middle second_id second_value=Returned local ->
  exists other after,bind_fresh env second_id second_value=Returned other /\
    bind_fresh other first_id first_value=Returned after /\ environments_agree local after.
Proof.
  intros env first_id second_id first_value second_value middle local Hd Ef Es.
  unfold bind_fresh in Ef;destruct (env first_id) eqn:Efirst;[discriminate|];inversion Ef;subst middle.
  unfold bind_fresh in Es.
  assert (Hneq:Nat.eqb second_id first_id=false) by (apply Nat.eqb_neq;congruence).
  rewrite Hneq in Es;destruct (env second_id) eqn:Esecond;[discriminate|];inversion Es;subst local.
  exists (fun id=>if Nat.eqb id second_id then Some second_value else env id),
    (fun id=>if Nat.eqb id first_id then Some first_value else if Nat.eqb id second_id then Some second_value else env id).
  split;[unfold bind_fresh;rewrite Esecond;reflexivity|];split.
  - unfold bind_fresh;rewrite (proj2 (Nat.eqb_neq _ _) Hd),Efirst;reflexivity.
  - intros id;destruct (Nat.eqb id first_id) eqn:Eidfirst, (Nat.eqb id second_id) eqn:Eidsecond;try reflexivity.
    apply Nat.eqb_eq in Eidfirst,Eidsecond;congruence.
Qed.
Definition readonly_independence_check first second := match readonly_signature first,readonly_signature second with
  | Some (lhs,inputs),Some (rhs,other_inputs)=>
      negb (Nat.eqb lhs rhs) && negb (existsb (Nat.eqb lhs) other_inputs) && negb (existsb (Nat.eqb rhs) inputs)
  | _,_=>false end.
Lemma checked_absent_operand : forall id ids,negb (existsb (Nat.eqb id) ids)=true -> ~In id ids.
Proof.
  intros id ids H Hin;apply Bool.negb_true_iff in H.
  assert (existsb (Nat.eqb id) ids=true) by (apply existsb_exists;exists id;split;[exact Hin|apply Nat.eqb_refl]);congruence.
Qed.
Theorem readonly_instructions_commute : forall first second iw cfg context fuel run env memory middle state local final,
  readonly_independence_check first second=true ->
  eval_instruction_in_context iw cfg context fuel run first env memory=Returned (middle,state) ->
  eval_instruction_in_context iw cfg context fuel run second middle state=Returned (local,final) ->
  final=memory /\ exists other after,
    eval_instruction_in_context iw cfg context fuel run second env memory=Returned (other,memory) /\
    eval_instruction_in_context iw cfg context fuel run first other memory=Returned (after,memory) /\ environments_agree local after.
Proof.
  intros first second iw cfg context fuel run env memory middle state local final H Ef Es.
  unfold readonly_independence_check in H.
  destruct (readonly_signature first) as [[lhs inputs]|] eqn:Hfirst;[|discriminate].
  destruct (readonly_signature second) as [[rhs other_inputs]|] eqn:Hsecond;[|discriminate].
  repeat rewrite Bool.andb_true_iff in H;destruct H as [[Hd Hleft] Hright].
  apply Bool.negb_true_iff in Hd;apply Nat.eqb_neq in Hd;apply checked_absent_operand in Hleft,Hright.
  rewrite (readonly_instruction_equation _ _ _ _ _ _ _ _ _ _ Hfirst) in Ef.
  unfold bind_binding_result in Ef;destruct (eval_readonly_value iw cfg context first env memory)
    as [left_value|reason| |reason|reason] eqn:Eleft;cbn [bind_execution] in Ef;try discriminate.
  destruct (bind_fresh env lhs left_value) as [bound|reason| |reason|reason] eqn:Ebindleft;
    cbn [bind_execution] in Ef;try discriminate;inversion Ef;subst bound state.
  rewrite (readonly_instruction_equation _ _ _ _ _ _ _ _ _ _ Hsecond) in Es.
  unfold bind_binding_result in Es;destruct (eval_readonly_value iw cfg context second middle memory)
    as [right_value|reason| |reason|reason] eqn:Eright;cbn [bind_execution] in Es;try discriminate.
  destruct (bind_fresh middle rhs right_value) as [bound|reason| |reason|reason] eqn:Ebindright;
    cbn [bind_execution] in Es;try discriminate;inversion Es;subst bound final.
  destruct (fresh_bindings_commute _ _ _ _ _ _ _ Hd Ebindleft Ebindright) as [other [after [Eother [Eafter Hagree]]]].
  split;[reflexivity|];exists other,after;split.
  - rewrite (readonly_instruction_equation _ _ _ _ _ _ _ _ _ _ Hsecond);unfold bind_binding_result.
    rewrite (readonly_value_agreement second rhs other_inputs iw cfg context env middle memory Hsecond
      ltac:(eapply binding_preserves_other_operands;eassumption)),Eright;cbn [bind_execution];rewrite Eother;reflexivity.
  - split;[|exact Hagree].
    rewrite (readonly_instruction_equation _ _ _ _ _ _ _ _ _ _ Hfirst);unfold bind_binding_result.
    rewrite <-(readonly_value_agreement first lhs inputs iw cfg context env other memory Hfirst
      ltac:(eapply binding_preserves_other_operands;eassumption)),Eleft;cbn [bind_execution];rewrite Eafter;reflexivity.
Qed.
