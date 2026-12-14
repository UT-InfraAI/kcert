(** Actual source output executions and complete allocation observations.
    The write premise is discharged by reduction/epilogue execution; this
    layer composes the resulting stores in their actual source order. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia Sorting.Permutation.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence I32Subgroup I32SubgroupLaunch.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupLaunch I32SubgroupRefinement.
Import ListNotations.
Open Scope Z_scope.
Definition subgroup_source_output columns event:=Z.to_nat(source_event_group event*columns+source_event_column event).
Definition subgroup_source_event_write output columns payload event:=exists allocation,
 source_event_before event output=Some allocation /\
 source_event_after event=subgroup_output_memory(source_event_before event)output allocation
  (write_bytes(allocation_cells allocation)(4*Z.of_nat(subgroup_source_output columns event))
   (payload(subgroup_source_output columns event))).
Lemma subgroup_reference_cells_append:forall payload first second cells,
 subgroup_reference_cells payload(first++second)cells=
 subgroup_reference_cells payload first(subgroup_reference_cells payload second cells).
Proof. intros payload first;induction first;intros;cbn;[reflexivity|rewrite IHfirst;reflexivity]. Qed.
Theorem subgroup_source_chain_memory:forall syntax cfg context before events final output columns payload allocation,
 subgroup_source_chain syntax cfg context before events final ->
 Forall(subgroup_source_event_write output columns payload)events ->before output=Some allocation ->
 exists last,final output=Some last /\allocation_header last=allocation_header allocation /\
 (forall address,allocation_cells last address=
  subgroup_reference_cells payload(rev(map(subgroup_source_output columns)events))(allocation_cells allocation)address) /\
 forall other,other<>output ->final other=before other.
Proof.
 intros syntax cfg context before events final output columns payload allocation Chain;revert allocation.
 induction Chain as[memory|event following final Execute Chain IH];intros allocation Writes Present.
 - exists allocation;repeat split;try exact Present;reflexivity.
 - inversion Writes as[|? ? Write Following];subst.
   destruct Write as[original[Original Write]];rewrite Present in Original;injection Original as <-.
   assert(Middle:source_event_after event output=Some(with_cells allocation
    (write_bytes(allocation_cells allocation)(4*Z.of_nat(subgroup_source_output columns event))
     (payload(subgroup_source_output columns event))))).
   { rewrite Write;apply replace_allocation_same. }
   destruct(IH _ Following Middle)as[last[Last[Header[Cells Frame]]]].
   exists last;split;[exact Last|split;[exact Header|split]].
   + intros address;rewrite Cells;cbn[map rev];rewrite subgroup_reference_cells_append;reflexivity.
   + intros other Different;rewrite(Frame other Different),Write;apply replace_allocation_other;exact Different.
Qed.
Theorem subgroup_source_complete_bytes:forall syntax cfg context before events final output columns payload allocation active,
 subgroup_source_chain syntax cfg context before events final ->
 Forall(subgroup_source_event_write output columns payload)events ->before output=Some allocation ->
 Permutation(map(subgroup_source_output columns)events)(seq 0 active) ->
 (forall index,List.length(payload index)=4%nat) ->
 byte_memory_equiv final(subgroup_output_memory before output allocation
  (subgroup_reference_cells payload(seq 0 active)(allocation_cells allocation))).
Proof.
 intros syntax cfg context before events final output columns payload allocation active Chain Writes Present Coverage Length.
 destruct(subgroup_source_chain_memory _ _ _ _ _ _ _ _ _ _ Chain Writes Present)as[last[Last[Header[Cells Frame]]]].
 assert(Order:Permutation(rev(map(subgroup_source_output columns)events))(seq 0 active)).
 { eapply Permutation_trans;[apply Permutation_sym,Permutation_rev|exact Coverage]. }
 intros id;unfold subgroup_output_memory.
 destruct(Nat.eq_dec id output)as[->|Different].
 - rewrite Last,replace_allocation_same;split;[exact Header|].
   intros address;cbn[allocation_cells with_cells];rewrite Cells.
   apply subgroup_reference_cells_permutation;assumption.
 - rewrite(Frame id Different),replace_allocation_other by exact Different.
   destruct(before id);[apply allocation_equiv_refl|exact I].
Qed.
Theorem subgroup_executing_launch_matches_source_bytes:forall syntax cfg context before events final output columns allocation
 active counts terms state initial epilogue,
 subgroup_source_chain syntax cfg context before events final ->
 Forall(subgroup_source_event_write output columns(subgroup_source_payload counts terms initial epilogue))events ->
 before output=Some allocation ->Permutation(map(subgroup_source_output columns)events)(seq 0 active) ->
 (forall index,List.length(subgroup_source_payload counts terms initial epilogue index)=4%nat) ->
 subgroup_launch_reachable active terms(subgroup_launch_initial(fun index=>subgroup_source_indices(counts index)))state ->
 subgroup_launch_finished active state ->
 byte_memory_equiv final(subgroup_output_memory before output allocation
  (subgroup_log_cells initial epilogue(subgroup_write_log state)(allocation_cells allocation))).
Proof.
 intros syntax cfg context before events final output columns allocation active counts terms state initial epilogue
  Chain Writes Present Coverage Length Reach Finished.
 eapply byte_memory_equiv_trans.
 - eapply subgroup_source_complete_bytes;eassumption.
 - apply subgroup_output_memory_complete;intros address;symmetry;eapply subgroup_complete_launch_bytes;eassumption.
Qed.
