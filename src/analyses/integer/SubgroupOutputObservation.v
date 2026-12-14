(** Whole-launch terms and epilogues are computed from the same source
    captures used by each output's actual execution. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR RuntimeStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext I32Subgroup.
From Kcert.Analyses Require Import integer.SubgroupSourceExecution integer.SubgroupCapturedAddress
 integer.SubgroupNativeRecipe integer.SubgroupObservedTerm integer.SubgroupObservedOutput
 integer.SubgroupSourceOutput integer.I32SubgroupEpilogue integer.I32SubgroupLaunch.
Import ListNotations.
Open Scope Z_scope.
Definition subgroup_output_parent syntax context root cols output:=
 subgroup_parent_capture syntax context root(Z.of_nat output/cols)(Z.of_nat output mod cols).
Definition subgroup_output_term syntax word cfg context root snapshot cols output index:=
 match subgroup_output_parent syntax context root cols output with
 |Returned parent=>subgroup_observed_term syntax word cfg context parent snapshot index|_=>0 end.
Definition subgroup_output_epilogue syntax cfg context root snapshot cols output value:=
 match subgroup_output_parent syntax context root cols output with
 |Returned parent=>match subgroup_source_payload_observer syntax cfg context parent snapshot value with
  |Some bytes=>bytes|None=>[0;0;0;0]end
 |_=>[0;0;0;0]end.
Theorem subgroup_output_epilogue_length:forall syntax cfg context root snapshot cols output value,
 List.length(subgroup_output_epilogue syntax cfg context root snapshot cols output value)=4%nat.
Proof.
 intros;unfold subgroup_output_epilogue.
 destruct(subgroup_output_parent _ _ _ _ _)as[parent| | | |];try reflexivity.
 destruct(subgroup_source_payload_observer _ _ _ _ _ _)as[bytes|]eqn:Observed;[|reflexivity].
 unfold subgroup_source_payload_observer in Observed;destruct(bind_runtime_values _ _ _)as[after| | | |];try discriminate.
 exact(proj1(subgroup_epilogue_payload_length _ _ _ _ _ _ _ Observed)).
Qed.
Theorem subgroup_event_parent_observation:forall syntax context root group column parent cols,
 0<=group ->0<=column<cols ->subgroup_parent_capture syntax context root group column=Returned parent ->
 subgroup_output_parent syntax context root cols(Z.to_nat(group*cols+column))=Returned parent.
Proof.
 intros syntax context root group column parent cols Group Column Capture.
 destruct(subgroup_source_output_coordinates _ _ _ Group Column)as[Row Col].
 unfold subgroup_output_parent;rewrite Row,Col;exact Capture.
Qed.
Theorem subgroup_event_payload_observation:forall syntax word cfg context root snapshot cols group column parent count initial,
 0<=group ->0<=column<cols ->subgroup_parent_capture syntax context root group column=Returned parent ->
 subgroup_source_payload(fun _=>count)(subgroup_output_term syntax word cfg context root snapshot cols)
  (fun _=>initial)(subgroup_output_epilogue syntax cfg context root snapshot cols)(Z.to_nat(group*cols+column))=
 subgroup_observed_payload syntax word cfg context parent snapshot count initial.
Proof.
 intros syntax word cfg context root snapshot cols group column parent count initial Group Column Capture.
 pose proof(subgroup_event_parent_observation _ _ _ _ _ _ _ Group Column Capture)as Parent.
 unfold subgroup_source_payload,subgroup_output_epilogue,subgroup_output_term.
 rewrite Parent;reflexivity.
Qed.
