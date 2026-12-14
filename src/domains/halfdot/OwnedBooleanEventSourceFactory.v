(** Finite original-output, caller separation, launch and writer-role checks.
    The accepted fields determine the initial source event context. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import Scalar StaticTypes RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref LaunchContext LaunchCoverage ThreadStep KernelArguments StaticAttributions Interleaving.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.StructuredFootprints base.ContractArguments execution.IterationIndependence readonly.ReadonlyPrefixReadSetTransport memory.DirectParameterReadFraming.
From Kcert.Analyses Require Import boolean.CheckedBooleanBlockProtocol.
From Kcert.Domains.halfdot Require Import OwnedCanonicalPostEventRoles.
From Kcert.Analyses Require Import correspondence.CanonicalPostSyntax.
Import ListNotations.
From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Definition boolean_output_parameterb parameters position output extent:=match nth_error parameters position with
 |Some(id,ty)=>Nat.eqb id output&&runtime_type_eqb ty(FloatingMemrefType owned_output_format(rank_one_constraints owned_output_storage extent))|None=>false end.
Theorem boolean_output_parameterb_sound:forall parameters position output extent,
 boolean_output_parameterb parameters position output extent=true->nth_error parameters position=Some(output,FloatingMemrefType owned_output_format(rank_one_constraints owned_output_storage extent)).
Proof.
 intros parameters position output extent Checked;unfold boolean_output_parameterb in Checked.
 destruct(nth_error _ _)as[[id ty]|]eqn:At;[|discriminate];apply andb_true_iff in Checked as[Identity TypeChecked].
 apply Nat.eqb_eq in Identity;apply runtime_type_eqb_spec in TypeChecked;subst;reflexivity.
Qed.
Record checked_boolean_event_source settings parameters schema syntax roles operand_prefix writer_root index pitch extent output_position output_extent:={
 event_source_partial_identity:canonical_partial_id roles=protocol_partial_view_id syntax;
 event_source_flag_identity:canonical_flag_id roles=protocol_flag_view_id syntax;
 event_source_tid_identity:canonical_tid_id roles=protocol_tid_id syntax;
 event_source_extent:extent=canonical_extent roles;
 event_source_output_parameter:boolean_output_parameterb parameters output_position(canonical_output_view roles)output_extent=true;
 event_source_separated:direct_parameter_reads_separatedb parameters schema output_position operand_prefix=true;
 event_source_pitch:dim_x(launch_grid(settings_shape settings))=pitch;
 event_source_flat:dim_z(launch_grid(settings_shape settings))=1;
 event_source_grid_safe:dimensions_volume(launch_grid(settings_shape settings))<=scalar_modulus(launch_index_width(settings_limits settings))Index;
 event_source_indices:forallb(output_store_indexb(canonical_output_view roles)index)(structured_instructions writer_root)=true
}.
Definition certify_boolean_event_source settings parameters schema syntax roles operand_prefix writer_root index pitch extent output_position output_extent:
 option(checked_boolean_event_source settings parameters schema syntax roles operand_prefix writer_root index pitch extent output_position output_extent).
Proof.
 destruct(Nat.eq_dec(canonical_partial_id roles)(protocol_partial_view_id syntax))as[Partial|Different];[|exact None].
 destruct(Nat.eq_dec(canonical_flag_id roles)(protocol_flag_view_id syntax))as[Flag|Different];[|exact None].
 destruct(Nat.eq_dec(canonical_tid_id roles)(protocol_tid_id syntax))as[Tid|Different];[|exact None].
 destruct(Z.eq_dec extent(canonical_extent roles))as[Extent|Different];[|exact None].
 destruct(boolean_output_parameterb parameters output_position(canonical_output_view roles)output_extent)eqn:ParameterChecked;[|exact None].
 destruct(direct_parameter_reads_separatedb parameters schema output_position operand_prefix)eqn:Separate;[|exact None].
 destruct(Z.eq_dec(dim_x(launch_grid(settings_shape settings)))pitch)as[Pitch|Different];[|exact None].
 destruct(Z.eq_dec(dim_z(launch_grid(settings_shape settings)))1)as[Flat|Different];[|exact None].
 destruct(dimensions_volume(launch_grid(settings_shape settings))<=?scalar_modulus(launch_index_width(settings_limits settings))Index)eqn:Safe;[|exact None].
 destruct(forallb(output_store_indexb(canonical_output_view roles)index)(structured_instructions writer_root))eqn:Indices;[|exact None].
 exact(Some{|event_source_partial_identity:=Partial;event_source_flag_identity:=Flag;event_source_tid_identity:=Tid;event_source_extent:=Extent;
 event_source_output_parameter:=ParameterChecked;event_source_separated:=Separate;event_source_pitch:=Pitch;event_source_flat:=Flat;
 event_source_grid_safe:=proj1(Z.leb_le _ _)Safe;event_source_indices:=Indices|}).
Defined.
Theorem actual_bound_context_block_range:forall limits shape physical,
 check_bound_launch_context limits shape physical=Returned tt->
 dimensions_volume(launch_grid shape)<=scalar_modulus(launch_index_width limits)Index->
 0<=Z.of_N(context_block(physical_access_context physical))<scalar_modulus(launch_index_width limits)Index.
Proof.
 intros limits shape physical Bound Safe.
 destruct(check_bound_launch_context_sound _ _ _ Bound)as[Shape[Limits[Launch[Block Thread]]]].
 destruct(linearize_coordinates_bounds _ _ (proj1 Launch)Block)as[Nonnegative Upper].
 unfold physical_access_context;cbn[context_block];rewrite Z2N.id by exact Nonnegative.
 rewrite Shape;rewrite Shape in Nonnegative,Upper;lia.
Qed.

End OutputProfile.
