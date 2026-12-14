(** A successful source-derived coordinate proposal fixes the complete copied
    setup and launch shape of the admitted worker. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import StructuredIR NormalizedStructured.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses.correspondence Require Import CanonicalParallelParentAgreement.
From Kcert.Framework Require Import SourceApi.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceSite IndependentCarryCandidateCoordinates IndependentCarryReduction IndependentCarryCandidate.
From Kcert.Domains.halfdot Require Import ReadonlyOutputPhase OwnedParallelWriterSetup.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol.
From Kcert.Domains.halfdot Require Import OriginalParallelSyntax.
Import ListNotations.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Theorem independent_candidate_coordinate_origin:forall target session bound rows columns
 (site:checked_independent_carry_source target session bound rows columns)syntax reduction coordinates,
 propose_independent_candidate_coordinates target session bound rows columns site syntax reduction=Some coordinates->
 readonly_output_root coordinates=independent_candidate_root target session bound rows columns site/\
 readonly_output_row coordinates=independent_candidate_row target session bound rows columns site/\
 readonly_output_row_setup coordinates=independent_candidate_row_setup target session bound rows columns site/\
 readonly_output_column coordinates=independent_candidate_column target session bound rows columns site/\
 readonly_output_prefix coordinates=independent_candidate_prefix target session bound rows columns site/\
 readonly_output_extra coordinates=skipn(List.length(independent_candidate_parent target session bound rows columns site))(protocol_setup syntax)/\
 readonly_output_shape coordinates=independent_candidate_shape(carry_site_lanes _ _ _ _ _ site)rows columns.
Proof.
 intros target session bound rows columns site syntax reduction coordinates Origin.
 unfold propose_independent_candidate_coordinates in Origin.
 destruct(independent_reduction_indices reduction)as[|index indices];[discriminate|].
 destruct indices;[|discriminate].
 destruct(parallel_writer_operands index(independent_reduction_prefix reduction))as[[left right]|];[|discriminate].
 destruct(independent_output_parameter _ _ _ _)as[position|];[|discriminate].
 injection Origin as <-;repeat split;reflexivity.
Qed.

Theorem independent_candidate_setup_origin:forall target session bound rows columns site source
 (front:checked_independent_candidate_front target session bound rows columns site source),
 protocol_setup(independent_front_syntax _ _ _ _ _ _ _ front)=
 independent_candidate_parent target session bound rows columns site++
 skipn(List.length(independent_candidate_parent target session bound rows columns site))
   (protocol_setup(independent_front_syntax _ _ _ _ _ _ _ front)).
Proof.
 intros target session bound rows columns site source front.
 destruct(independent_candidate_coordinate_origin target session bound rows columns site _ _ _
   (independent_front_coordinate_origin _ _ _ _ _ _ _ front))as[Root[Row[Setup[Column[Prefix[Extra Shape]]]]]].
 pose proof(owned_writer_setup_syntax _ _ _ _ _ _ _ _ _ _ _ _ _ _
   (readonly_phase_writer _ _ _ _(independent_front_phase _ _ _ _ _ _ _ front)))as Syntax.
 rewrite Root,Row,Setup,Column,Prefix,Extra in Syntax;exact Syntax.
Qed.

Theorem independent_candidate_extent_origin:forall target session bound rows columns
 (site:checked_independent_carry_source target session bound rows columns)syntax reduction coordinates,
 propose_independent_candidate_coordinates target session bound rows columns site syntax reduction=Some coordinates->
 readonly_output_extent coordinates=Z.of_nat(carry_site_lanes _ _ _ _ _ site).
Proof.
 intros target session bound rows columns site syntax reduction coordinates Origin.
 unfold propose_independent_candidate_coordinates in Origin.
 destruct(independent_reduction_indices reduction)as[|index indices];[discriminate|].
 destruct indices;[|discriminate].
 destruct(parallel_writer_operands index(independent_reduction_prefix reduction))as[[left right]|];[|discriminate].
 destruct(independent_output_parameter _ _ _ _)as[position|];[|discriminate].
 injection Origin as <-;reflexivity.
Qed.

End OutputProfile.
