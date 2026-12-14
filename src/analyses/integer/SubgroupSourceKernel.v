(** Complete source-kernel executions expose every actual output event.
    Root constants are derived from decoded instructions and caller bindings. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar ScalarOps NormalizedPrimitive RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext MemoryEquivalence I32Subgroup I32SubgroupLaunch.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PurePrefixCorrespondence
 vector.Fp16LoadRunExecution integer.SubgroupSourceCaptures integer.SubgroupSourceExecution
 integer.SubgroupSourceCoverage integer.SubgroupSourceWrites integer.I32SubgroupMemory integer.I32SubgroupLaunch.
Import ListNotations.
Open Scope Z_scope.
Definition subgroup_source_constant id ty value:=ScalarInstruction id(scalar_declaration(Constant value)[]ty[]) [].
Theorem subgroup_source_kernel_events:forall syntax cfg context env fuel memory values final groups cols,
 check_execution_context Index64 context=Returned tt ->
 forallb pure_prefix_instruction(source_root_prefix syntax)=true ->
 Forall readonly_instruction(source_root_prefix syntax) ->
 forallb pure_prefix_instruction(source_row_prefix syntax)=true ->
 In(subgroup_source_constant(source_zero syntax)Index 0)(source_root_prefix syntax) ->
 In(subgroup_source_constant(source_one syntax)Index 1)(source_root_prefix syntax) ->
 In(subgroup_source_constant(source_columns syntax)Index cols)(source_root_prefix syntax) ->
 env(source_groups syntax)=Some(ScalarBinding(Bits Index groups)) ->
 0<=groups<scalar_half Index64 Index ->0<=cols<scalar_half Index64 Index ->
 eval_region_in_context fuel Index64 cfg context ReturnExit[](subgroup_source_kernel syntax)env memory=Returned(values,final) ->
 values=[] /\exists root events,
 eval_pure_prefix Index64 context(source_root_prefix syntax)env=Returned root /\
 subgroup_source_chain syntax cfg context memory events final /\
 Forall(subgroup_source_event_capture syntax context root)events /\
 map(subgroup_source_output cols)events=seq 0(Z.to_nat groups*Z.to_nat cols).
Proof.
 intros syntax cfg context env fuel memory values final groups cols Context RootPure RootReadonly RowPure
 Zero One Columns Groups GroupBound ColumnBound Run.
 unfold subgroup_source_kernel in Run.
 destruct(successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ Context RootPure Run)as[remaining[root[Root Tail]]].
 assert(ZeroValue:root(source_zero syntax)=Some(ScalarBinding(Bits Index 0))).
 { exact(subgroup_source_literal_capture(source_root_prefix syntax)cfg context env root memory
   (source_zero syntax)Index 0 Context RootPure RootReadonly Root Zero). }
 assert(OneValue:root(source_one syntax)=Some(ScalarBinding(Bits Index 1))).
 { exact(subgroup_source_literal_capture(source_root_prefix syntax)cfg context env root memory
   (source_one syntax)Index 1 Context RootPure RootReadonly Root One). }
 assert(ColumnValue:root(source_columns syntax)=Some(ScalarBinding(Bits Index cols))).
 { pose proof(subgroup_source_literal_capture(source_root_prefix syntax)cfg context env root memory
   (source_columns syntax)Index cols Context RootPure RootReadonly Root Columns)as Value.
   unfold make_bits in Value;rewrite normalize_bits_small in Value by(change(0<=cols<18446744073709551616);change(0<=cols<9223372036854775808)in ColumnBound;lia).
   exact Value. }
 assert(GroupValue:root(source_groups syntax)=Some(ScalarBinding(Bits Index groups))).
 { apply(pure_prefix_preserves_existing _ _ _ _ _ Root);exact Groups. }
 destruct(subgroup_source_kernel_tail_events syntax cfg context root remaining memory values final groups cols Context RowPure ZeroValue OneValue GroupValue
  GroupBound ColumnValue ColumnBound Tail)as[Values[events[Chain[Captures Coverage]]]].
 split;[exact Values|exists root,events;split;[exact Root|split;[exact Chain|split;[exact Captures|]]]].
 eapply subgroup_source_coordinates_complete;[lia|lia|exact Coverage].
Qed.
