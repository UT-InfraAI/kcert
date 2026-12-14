(** Composition of the actual source output stores in source order. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia Sorting.Permutation.
From Kcert.Spec.machine Require Import ByteMemory MemoryEquivalence OrderedWarpFold.
From Kcert.Analyses.integer Require Import I32SubgroupMemory SubgroupSourceCoverage.
From Kcert.Analyses.halfdot Require Import HalfDotLoopCoverage.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldLaunch WarpFoldSourceEvents.
Import ListNotations.
Open Scope Z_scope.

Definition wf_event_output columns event:=Z.to_nat(wf_event_row event*columns+wf_event_column event).
Definition wf_event_write output columns(payload:nat->list Z)event:=exists allocation,
 wf_event_before event output=Some allocation /\
 wf_event_after event=subgroup_output_memory(wf_event_before event)output allocation
  (write_bytes(allocation_cells allocation)(4*Z.of_nat(wf_event_output columns event))(payload(wf_event_output columns event))).
Lemma wf_reference_cells_append:forall payload first second cells,
 warp_fold_reference_cells payload(first++second)cells=
 warp_fold_reference_cells payload first(warp_fold_reference_cells payload second cells).
Proof. intros payload first;induction first;intros;cbn;[reflexivity|rewrite IHfirst;reflexivity]. Qed.
Theorem wf_chain_memory:forall syntax cfg context before events final output columns payload allocation,
 wf_chain syntax cfg context before events final->
 Forall(wf_event_write output columns payload)events->before output=Some allocation->
 exists last,final output=Some last /\allocation_header last=allocation_header allocation /\
 (forall address,allocation_cells last address=
  warp_fold_reference_cells payload(rev(map(wf_event_output columns)events))(allocation_cells allocation)address) /\
 forall other,other<>output->final other=before other.
Proof.
 intros syntax cfg context before events final output columns payload allocation Chain;revert allocation.
 induction Chain as[memory|event following final Execute Chain IH];intros allocation Writes Present.
 - exists allocation;repeat split;try exact Present;reflexivity.
 - inversion Writes as[|? ? Write Following];subst.
   destruct Write as[original[Original Write]];rewrite Present in Original;injection Original as <-.
   assert(Middle:wf_event_after event output=Some(with_cells allocation
    (write_bytes(allocation_cells allocation)(4*Z.of_nat(wf_event_output columns event))
     (payload(wf_event_output columns event))))).
   { rewrite Write;apply replace_allocation_same. }
   destruct(IH _ Following Middle)as[last[Last[Header[Cells Frame]]]].
   exists last;split;[exact Last|split;[exact Header|split]].
   + intros address;rewrite Cells;cbn[map rev];rewrite wf_reference_cells_append;reflexivity.
   + intros other Different;rewrite(Frame other Different),Write;apply replace_allocation_other;exact Different.
Qed.
Theorem wf_source_complete_bytes:forall syntax cfg context before events final output columns payload allocation active,
 wf_chain syntax cfg context before events final->
 Forall(wf_event_write output columns payload)events->before output=Some allocation->
 Permutation(map(wf_event_output columns)events)(seq 0 active)->
 (forall index,List.length(payload index)=4%nat)->
 byte_memory_equiv final(subgroup_output_memory before output allocation
  (warp_fold_reference_cells payload(seq 0 active)(allocation_cells allocation))).
Proof.
 intros syntax cfg context before events final output columns payload allocation active Chain Writes Present Coverage Length.
 destruct(wf_chain_memory _ _ _ _ _ _ _ _ _ _ Chain Writes Present)as[last[Last[Header[Cells Frame]]]].
 assert(Order:Permutation(rev(map(wf_event_output columns)events))(seq 0 active)).
 { eapply Permutation_trans;[apply Permutation_sym,Permutation_rev|exact Coverage]. }
 intros id;unfold subgroup_output_memory.
 destruct(Nat.eq_dec id output)as[->|Different].
 - rewrite Last,replace_allocation_same;split;[exact Header|].
   intros address;cbn[allocation_cells with_cells];rewrite Cells.
   apply warp_fold_reference_cells_permutation;assumption.
 - rewrite(Frame id Different),replace_allocation_other by exact Different.
   destruct(before id);[apply allocation_equiv_refl|exact I].
Qed.
Theorem wf_coordinates_complete:forall events rows cols,
 0<=rows->0<=cols->
 map(fun event=>(wf_event_row event,wf_event_column event))events=
 flat_map(fun row=>map(fun column=>(row,column))(half_dot_iteration_indices 0(Z.to_nat cols)))
  (half_dot_iteration_indices 0(Z.to_nat rows))->
 map(wf_event_output cols)events=seq 0(Z.to_nat rows*Z.to_nat cols).
Proof.
 intros events rows cols Rows Cols Coordinates.
 assert(AsPairs:map(wf_event_output cols)events=
  map(fun coordinate=>Z.to_nat(fst coordinate*cols+snd coordinate))
   (map(fun event=>(wf_event_row event,wf_event_column event))events)).
 { rewrite map_map;reflexivity. }
 rewrite AsPairs,Coordinates.
 replace 0 with(Z.of_nat 0)by reflexivity;rewrite !subgroup_source_z_indices.
 rewrite subgroup_map_flat_map,subgroup_flat_map_map.
 transitivity(flat_map(fun row=>map(fun column=>(row*Z.to_nat cols+column)%nat)(seq 0(Z.to_nat cols)))(seq 0(Z.to_nat rows))).
 - apply flat_map_ext;intros row;rewrite !map_map;apply map_ext;intros column;cbn[fst snd].
   rewrite <-(Z2Nat.id cols Cols)at 1;apply subgroup_source_nat_coordinate.
 - apply subgroup_flat_rectangle_seq.
Qed.
