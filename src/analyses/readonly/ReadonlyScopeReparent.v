(** Replay a private captured scope in an enclosing environment with the same reads. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.StructuredBodyCorrespondence readonly.ReadonlyPrefixReadSetTransport execution.ScopedRegionApplication fusion.FusedSourceCompletion readonly.ReadonlyScopeSource.
Import ListNotations.
Theorem completed_captured_chain_reparent:
 forall fuel bound iw cfg context condition arguments input_types operands instructions outputs output_types
 source_parent candidate_parent memory values final,
 check_execution_context iw context=Returned tt->
 lookup_scalar source_parent condition=Returned(Bits(Integer W1)1%Z)->
 lookup_scalar candidate_parent condition=Returned(Bits(Integer W1)1%Z)->
 environments_agree_below bound source_parent candidate_parent->
 environments_agree_on operands source_parent candidate_parent->identities_below bound arguments->
 bounded_structured_regionb bound(fold_right RegionDo(RegionEnd YieldExit outputs)instructions)=true->
 eval_region_in_context fuel iw cfg context YieldExit output_types
 (captured_readonly_chain condition arguments input_types operands instructions outputs)source_parent memory=Returned(values,final)->
 exists candidate_fuel,eval_region_in_context candidate_fuel iw cfg context YieldExit output_types
 (captured_readonly_chain condition arguments input_types operands instructions outputs)candidate_parent memory=Returned(values,final).
Proof.
 intros fuel bound iw cfg context condition arguments input_types operands instructions outputs output_types
 source_parent candidate_parent memory values final Context SourceTruth CandidateTruth Agree Reads Args Bound Execute.
 unfold captured_readonly_chain in Execute|-*.
 destruct(completed_instruction_source_tail _ _ _ _ _ _ _ _ _ _ _ _ Context Execute)
 as[body_fuel[local[state[Alias Body]]]].
 destruct(completed_value_alias_captures _ _ _ _ _ _ _ _ _ _ _ _ Context SourceTruth Alias)
 as[static[Same[Lookup[Types Bind]]]];subst state.
 assert(CandidateLookup:lookup_bindings candidate_parent operands=Returned static).
 { rewrite<-(readset_lookup_bindings _ _ _ Reads);exact Lookup. }
 exists(S body_fuel).
 eapply scoped_original_region_application;eassumption.
Qed.
