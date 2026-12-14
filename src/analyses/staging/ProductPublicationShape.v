(** Actual generated publication bodies are the checked nested guards, with
    their source Store retained and their scoped parent restored. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep ThreadCorrespondence.
From Kcert.Analyses Require Import execution.StructuredBindingFrame execution.IterationFootprints execution.IterationControl memory.RankOneAccess memory.IndexProvenance
 prefix.PurePrefix mapping.NestedOwnership mapping.NestedIndexOwnership mapping.SerialRectangularForm
 staging.DenseOutputSource staging.RegisterProductRegion staging.DenseMemberCallback
 staging.CandidatePublication scheduling.ThreadFragmentContext.
From Kcert.Analyses.staging Require Import FinitePublicationControl NestedPublicationBody.
Import ListNotations.
Open Scope Z_scope.
Definition product_publication_slot base geometry description member:finite_publication_slot:={|
 publication_arguments:=[dense_inner_result(dense_output_inner description)];
 publication_types:=[FloatingType Binary32];
 publication_operands:=[product_final_result base geometry member];
 publication_body:=product_member_store_body base geometry description member|}.
Definition product_publication_ids base geometry description member:nested_loop_ids:=
 let grid:=dense_output_grid description in let row:=rectangular_row grid in
 let controls:=product_member_controls base geometry member in
 {|nested_row_lower:=member_row_start controls;nested_row_upper:=rectangular_rows grid;
 nested_row_step:=member_row_step controls;nested_row_induction:=rectangular_row_induction grid;
 nested_column_lower:=member_column_start controls;nested_column_upper:=rectangular_columns row;
 nested_column_step:=member_column_step controls;nested_column_induction:=rectangular_column_induction row|}.
Definition product_publication_prefix base geometry description:=
 rectangular_prefix(dense_output_grid description)++product_generated_prefix base geometry description.
Definition product_publication_setup description:=rectangular_setup(rectangular_row(dense_output_grid description)).
Definition product_publication_leaf description:=
 described_dense_output_store(dense_inner_result(dense_output_inner description))(dense_inner_store(dense_output_inner description)).

Lemma actual_product_publication_instruction : forall base geometry description member,
 finite_publication_instruction(base+2)%nat(product_publication_slot base geometry description member)=
 product_member_store base geometry description member.
Proof. reflexivity. Qed.
Lemma actual_product_publication_tail : forall base geometry description members,
 finite_publication_tail(base+2)%nat(map(product_publication_slot base geometry description)members)=
 fold_right RegionDo(RegionEnd ReturnExit[])(map(product_member_store base geometry description)members).
Proof. intros;unfold finite_publication_tail;rewrite map_map;reflexivity. Qed.
Lemma actual_product_publication_header : forall base geometry description member common remaining captured,
 finite_publication_body_control(base+2)%nat common(product_publication_slot base geometry description member)remaining captured=
 fragment_control(finite_nested_frame(base+2)%nat common remaining)
  (initial_thread_control(nested_top_region(product_publication_ids base geometry description member)[]
   (product_publication_setup description)(product_publication_leaf description))captured).
Proof. reflexivity. Qed.

Lemma actual_prefix_affine_in_extension : forall prefix iw (cfg:byte_memory_config) context initial environment extended,
 forallb pure_prefix_instruction prefix=true->eval_pure_prefix iw context prefix initial=Returned environment->
 existing_bindings_preserved environment extended->nested_prefix_affine_models iw prefix extended.
Proof.
 intros prefix iw cfg context initial environment extended Pure Execute Frame row column.
 eapply affine_environment_preserved;[|exact Frame].
 eapply(affine_pure_prefix_facts_sound prefix iw cfg context row column [] initial environment).
 - apply Forall_forall;apply forallb_forall;exact Pure.
 - exact Execute.
 - intros id expression Member;contradiction.
Qed.

Theorem actual_common_capture_constructs_publication_header : forall base geometry description member iw (cfg:byte_memory_config) context
 parameters values initial environment outputs common captured value ro co high,
 forallb pure_prefix_instruction(product_publication_prefix base geometry description)=true->
 eval_pure_prefix iw context(product_publication_prefix base geometry description)initial=Returned environment->
 parameter_environment parameters values initial->
 nested_mapping_environment(product_publication_ids base geometry description member)ro(product_maximum_rows geometry+1)
  co(product_maximum_columns geometry+1)environment->
 environment(rectangular_rows(dense_output_grid description))=Some(ScalarBinding(Bits Index high))->
 bind_runtime_values environment(map(product_final_result base geometry)(seq 0(product_member_count geometry)))outputs=Returned common->
 bind_runtime_values common[dense_inner_result(dense_output_inner description)][value]=Returned captured->
 nested_publication_header_facts iw parameters values(product_publication_ids base geometry description member)
  (product_publication_prefix base geometry description)ro(product_maximum_rows geometry+1)co(product_maximum_columns geometry+1)high captured.
Proof.
 intros base geometry description member iw cfg context parameters values initial environment outputs common captured value ro co high
 Pure Prefix Parameters Mapping Upper Common Capture.
 assert(Frame:existing_bindings_preserved environment captured).
 { intros id held Lookup;eapply bind_runtime_values_preserves_existing;[exact Capture|].
   eapply bind_runtime_values_preserves_existing;[exact Common|exact Lookup]. }
 unfold nested_publication_header_facts;split.
 - eapply parameter_environment_preserved;[|exact Parameters].
   intros id held Lookup;apply Frame;eapply pure_prefix_preserves_existing;[exact Prefix|exact Lookup].
 - split;[eapply nested_mapping_preserved;eassumption|].
   split;[eapply actual_prefix_affine_in_extension;eassumption|].
   apply Frame;exact Upper.
Qed.

Theorem actual_prefix_extension_constructs_publication_header : forall base geometry description member iw (cfg:byte_memory_config) context
 parameters values initial environment captured ro co high,
 forallb pure_prefix_instruction(product_publication_prefix base geometry description)=true->
 eval_pure_prefix iw context(product_publication_prefix base geometry description)initial=Returned environment->
 parameter_environment parameters values initial->
 nested_mapping_environment(product_publication_ids base geometry description member)ro(product_maximum_rows geometry+1)
  co(product_maximum_columns geometry+1)environment->
 environment(rectangular_rows(dense_output_grid description))=Some(ScalarBinding(Bits Index high))->
 existing_bindings_preserved environment captured->
 nested_publication_header_facts iw parameters values(product_publication_ids base geometry description member)
  (product_publication_prefix base geometry description)ro(product_maximum_rows geometry+1)co(product_maximum_columns geometry+1)high captured.
Proof.
 intros base geometry description member iw cfg context parameters values initial environment captured ro co high
 Pure Prefix Parameters Mapping Upper Frame;unfold nested_publication_header_facts;split.
 - eapply parameter_environment_preserved;[|exact Parameters].
   intros id held Lookup;apply Frame;eapply pure_prefix_preserves_existing;[exact Prefix|exact Lookup].
 - split;[eapply nested_mapping_preserved;eassumption|].
   split;[eapply actual_prefix_affine_in_extension;eassumption|].
   apply Frame;exact Upper.
Qed.
