(** * Candidate checks supply shared structural and scope facts.
    These facts describe the current original AST and exact candidate AST.
    Runtime admission consumes the same original caller contract. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import StructuredIR StaticStructured NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import VectorTransport.
From Kcert.Spec.machine Require Import AddressBinding.
From Kcert.Analyses Require Import rewrite.BodyCorrespondence prefix.PurePrefixCorrespondence.
From Kcert.Forms.loop_vectorize Require Import VectorTemplateCheck.
From Kcert.Analyses Require Import vector.VectorOperationPlan vector.VectorExpandedLanePlan.
From Kcert.Forms.loop_vectorize Require Import VectorSourceScope VectorGroupHeader VectorGroupInitialization.
From Kcert.Analyses Require Import vector.VectorScalarRenaming.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourcePass.
From Kcert.Forms.loop_vectorize Require Import Rewrite Description Decoded Preparation.
Import ListNotations.

Theorem prepared_vector_scope_facts : forall target source selector schema checked parameters
    (prepared:vector_preparation target source selector schema checked parameters),
  let description:=vector_mapped_data _ (vector_original_form _ _ _ _ _ _ prepared) in
  forallb (bounded_scalar_prefix_instructionb (vector_mapping_base description)) (vector_common_prefix description)=true /\
  (vector_original_upper description<vector_mapping_base description)%nat /\
  (vector_original_induction description<vector_mapping_base description)%nat /\
  bounded_elementwise_region (vector_mapping_base description) (vector_original_body description) /\
  (vector_mapping_base description+6<vector_fresh _ _ _ _ _ _ prepared)%nat /\
  Forall (fun parameter=>(fst parameter<vector_mapping_base description)%nat) (checked_parameters _ _ _ _ checked) /\
  NoDup (map fst (checked_parameters _ _ _ _ checked)++flat_map instruction_result_ids (vector_common_prefix description)++
    vector_decoded_local_ids description).
Proof.
  intros target source selector schema checked parameters prepared description.
  pose proof (vector_mapped_checked _ (vector_original_form _ _ _ _ _ _ prepared)) as Eform.
  fold description in Eform.
  unfold vector_mapped_description_check in Eform;repeat rewrite Bool.andb_true_iff in Eform.
  destruct Eform as [[[Hprefix Hupper] Hinduction] Hbody].
  apply Nat.ltb_lt in Hupper,Hinduction;apply bounded_elementwise_regionb_sound in Hbody.
  pose proof (vector_scope_checked _ _ _ _ _ _ prepared) as Escope;fold description in Escope.
  unfold vector_static_scope_check in Escope;repeat rewrite Bool.andb_true_iff in Escope.
  destruct Escope as [[Hfresh Hparameters] Hunique];apply Nat.ltb_lt in Hfresh;apply mapping_ids_distinctb_spec in Hunique.
  repeat split;try assumption.
  apply Forall_forall;intros parameter Hin;apply forallb_forall with (x:=parameter) in Hparameters;[apply Nat.ltb_lt;exact Hparameters|exact Hin].
Qed.

Theorem prepared_vector_actual_template : forall target source selector schema checked parameters
    (prepared:vector_preparation target source selector schema checked parameters),
  let description:=vector_mapped_data _ (vector_original_form _ _ _ _ _ _ prepared) in
  let fresh:=vector_fresh _ _ _ _ _ _ prepared in
  let width:=vector_prepared_width _ _ _ _ _ _ prepared in
  let result:=vector_template _ _ _ _ _ _ prepared in
  vector_build_template (vector_decoded_divisors description) fresh (fresh+width+6)%nat (vector_decoded_local_ids description)
    (vector_decoded_canonical width fresh description) (fresh+width+5)%nat [] []
    (vector_normalized_source_transports (vector_next_source _ _ _ _ _ _ prepared)) (vector_original_body description)=Some result /\
  vector_template_unused result=[] /\
  decoded_body (decoded_function_region (contract_decoded_kernel _ _ _ _ (vector_next_contract _ _ _ _ _ _ prepared)))=
    vector_decoded_grouped_region width fresh description (vector_template_expanded result).
Proof.
  intros target source selector schema checked parameters prepared description fresh width result.
  apply vector_decoded_candidate_exact;exact (vector_decoded_checked _ _ _ _ _ _ prepared).
Qed.

Theorem prepared_vector_width_cases : forall target source selector schema checked parameters
    (prepared:vector_preparation target source selector schema checked parameters),
  (vector_prepared_width _ _ _ _ _ _ prepared=4 \/ vector_prepared_width _ _ _ _ _ _ prepared=8)%nat.
Proof.
  intros;destruct (vector_parameter_schema_exact _ _ _ (vector_schema_checked _ _ _ _ _ _ prepared)) as [_ [_ [_ H]]];exact H.
Qed.

Lemma vector_map_injective_nodup : forall (f:nat->nat) values,
  (forall a b,f a=f b -> a=b) -> NoDup values -> NoDup (map f values).
Proof.
  intros f values Hinjective Hunique;induction Hunique as [|value rest Hmissing Hrest IH];cbn;constructor;[|exact IH].
  intros Hin;apply in_map_iff in Hin as [other [Eother Hother]];apply Hinjective in Eother;subst other;contradiction.
Qed.

Theorem prepared_vector_header_scope : forall width fresh description,
  (vector_original_induction description<fresh)%nat ->
  NoDup (flat_map instruction_result_ids (vector_group_header_prefix (fresh+width+4)%nat (fresh+width+5)%nat (fresh+width)%nat
    (vector_decoded_constants width fresh) (vector_decoded_canonical width fresh description))) /\
  Forall (fun id=>(fresh+width+5<=id<fresh+width+6+width*fresh)%nat)
    (flat_map instruction_result_ids (vector_group_header_prefix (fresh+width+4)%nat (fresh+width+5)%nat (fresh+width)%nat
      (vector_decoded_constants width fresh) (vector_decoded_canonical width fresh description))).
Proof.
  intros width fresh description Hinduction.
  rewrite vector_group_header_result_ids by (unfold vector_decoded_canonical,vector_decoded_constants;
    rewrite vector_canonical_induction_length,length_map,length_seq;lia).
  assert (Ecanonical:vector_decoded_canonical width fresh description=
    map (fun lane=>(fresh+width+6+lane*fresh+vector_original_induction description)%nat) (seq 0 width)).
  { unfold vector_decoded_canonical,vector_canonical_induction;apply map_ext;intros lane.
    apply vector_lane_rename_local;unfold vector_decoded_local_ids;left;reflexivity. }
  rewrite Ecanonical;split.
  - constructor.
    + intros Hin;apply in_map_iff in Hin as [lane [E _]];lia.
    + apply vector_map_injective_nodup;[|apply seq_NoDup].
      intros a b E;destruct (Nat.lt_total a b) as [H|[H|H]];[nia|exact H|nia].
  - constructor;[lia|].
    apply Forall_forall;intros id Hin;apply in_map_iff in Hin as [lane [<- Hlane]];apply in_seq in Hlane;nia.
Qed.

Theorem prepared_vector_result_locals : forall description id,
  In id (vector_element_result_ids (vector_original_body description)) -> In id (vector_decoded_local_ids description).
Proof. intros description id Hin;right;exact Hin. Qed.
