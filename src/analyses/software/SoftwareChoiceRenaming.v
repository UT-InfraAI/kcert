(** * Inverse alpha-renaming of every permitted straight SSA trace.
    This transports actual branch executions back to the checked canonical
    graph without restricting arithmetic NaN choices. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Analyses.base Require Import BoundedEnvironment.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.execution Require Import BoundedStraightRegion.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.software Require Import SoftwareRegionSteps SoftwareChoiceExecution SoftwareChoiceRealization.
Import ListNotations.
Fixpoint rename_software_instructions rename instructions : option (list structured_instruction) :=
 match instructions with
 | []=>Some [] | instruction::following=>match vector_rename_instruction rename instruction,
   rename_software_instructions rename following with
   | Some head,Some tail=>Some(head::tail) | _,_=>None end end.
Lemma software_actual_bind_fresh_none : forall env id value local,
 bind_fresh env id value=Returned local -> env id=None.
Proof. intros;unfold bind_fresh in H;destruct (env id);[discriminate|reflexivity]. Qed.
Theorem software_permitted_sequence_inverse_rename : forall instructions bound rename iw renamed first second final,
 vector_renaming_injective bound rename -> vector_renamed_environment bound rename first second ->
 Forall software_instruction_realizable instructions -> Forall (bounded_elementwise_instruction bound) instructions ->
 rename_software_instructions rename instructions=Some renamed ->
 software_permitted_sequence iw renamed second final ->
 exists before,software_permitted_sequence iw instructions first before /\
 vector_renamed_environment bound rename before final.
Proof.
 induction instructions as [|instruction following IH];intros bound rename iw renamed first second final
 Injective Agreement Eligible Bounded Rename Trace.
 - cbn in Rename;injection Rename as <-;inversion Trace;subst;exists first;split;[constructor|assumption].
 - inversion Eligible as [|? ? HeadEligible TailEligible];subst.
   inversion Bounded as [|? ? HeadBound TailBound];subst.
   destruct instruction;cbn [software_instruction_realizable] in HeadEligible;try contradiction.
   + cbn [rename_software_instructions vector_rename_instruction] in Rename.
     destruct (rename_software_instructions rename following) as [tail|] eqn:TailRename;[|discriminate].
     injection Rename as <-.
     inversion Trace as [|actual_result actual_operation actual_operands actual_next actual_env args value local actual_final
       Lookup Computed Bind TailTrace|];subst.
     destruct HeadBound as [ids [Ids Bounds]];cbn [elementwise_instruction_ids] in Ids;injection Ids as <-.
     inversion Bounds as [|? ? ResultBound OperandBounds];subst.
     rewrite vector_lookup_scalars_renamed,<-(bounded_lookup_scalars _ _ _ _ Agreement OperandBounds) in Lookup.
     assert (Fresh:first result=None).
     { rewrite (Agreement result ResultBound);eapply software_actual_bind_fresh_none;exact Bind. }
     assert (FirstBind:bind_fresh first result (ScalarBinding value)=Returned (software_bind first result (ScalarBinding value))).
     { unfold bind_fresh;rewrite Fresh;reflexivity. }
     destruct (vector_renamed_bind_fresh bound rename first second result (ScalarBinding value)
       (software_bind first result (ScalarBinding value)) Injective Agreement ResultBound FirstBind)
      as [after [ActualBind LocalAgreement]].
     rewrite Bind in ActualBind;injection ActualBind as <-.
     destruct (IH bound rename iw tail _ _ final Injective LocalAgreement TailEligible TailBound TailRename TailTrace)
      as [before [Rest FinalAgreement]].
     exists before;split;[eapply SoftwarePermittedScalar;eassumption|assumption].
   + cbn [rename_software_instructions vector_rename_instruction] in Rename.
     destruct (rename_software_instructions rename following) as [tail|] eqn:TailRename;[|discriminate].
     injection Rename as <-.
     inversion Trace as [| |actual_result actual_operation actual_operands actual_next actual_env args value local actual_final
       Lookup Computed Bind TailTrace];subst.
     destruct HeadBound as [ids [Ids Bounds]];cbn [elementwise_instruction_ids] in Ids;injection Ids as <-.
     inversion Bounds as [|? ? ResultBound OperandBounds];subst.
     rewrite vector_lookup_bindings_renamed,<-(bounded_lookup_bindings _ _ _ _ Agreement OperandBounds) in Lookup.
     assert (Fresh:first result=None).
     { rewrite (Agreement result ResultBound);eapply software_actual_bind_fresh_none;exact Bind. }
     assert (FirstBind:bind_fresh first result value=Returned (software_bind first result value)).
     { unfold bind_fresh;rewrite Fresh;reflexivity. }
     destruct (vector_renamed_bind_fresh bound rename first second result value (software_bind first result value)
       Injective Agreement ResultBound FirstBind) as [after [ActualBind LocalAgreement]].
     rewrite Bind in ActualBind;injection ActualBind as <-.
     destruct (IH bound rename iw tail _ _ final Injective LocalAgreement TailEligible TailBound TailRename TailTrace)
      as [before [Rest FinalAgreement]].
     exists before;split;[eapply SoftwarePermittedFloating;eassumption|assumption].
Qed.
