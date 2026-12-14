(** * Check the grouped structure against the actual decoded candidate.
    Both loop bodies retain their original static source instructions.
    The quotient prefix and scalar tail use executable index operations. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import StructuredIR NormalizedTypes NormalizedStructured NormalizedDeclarations NormalizedVector.
From Kcert.Spec.machine Require Import VectorTransport.
From Kcert.Analyses Require Import admission.LaunchAdmission admission.IndexQuotientAdmission prefix.PurePrefix prefix.ConstantPrefixBindings execution.StructuredEquality vector.VectorGroupIndices.
From Kcert.Forms.loop_vectorize Require Import VectorGroupHeader VectorGroupInitialization.
From Kcert.Analyses Require Import vector.VectorExpandedLanePlan.
From Kcert.Forms.loop_vectorize Require Import VectorGroupProgress.
From Kcert.Analyses Require Import vector.VectorOperationPlan.
From Kcert.Forms.loop_vectorize Require Import VectorTemplateCheck.
From Kcert.Forms.loop_parallelize Require Import Decoded.
From Kcert.Forms.loop_vectorize Require Import Description.
Import ListNotations.
Open Scope Z_scope.

Fixpoint vector_normalized_region_transports (region:normalized_region) {struct region} :=
  match region with NormalizedRegion _ body=>vector_normalized_body_transports body end
with vector_normalized_body_transports (body:normalized_body) {struct body} : list normalized_vector_transport := match body with
  | NormalizedEnd _=>[]
  | NormalizedVectorDo transport following=>transport::vector_normalized_body_transports following
  | NormalizedPacketDo _ following=>vector_normalized_body_transports following
  | NormalizedMacroDo _ following=>vector_normalized_body_transports following
  | NormalizedDo instruction following=>vector_normalized_instruction_transports instruction++vector_normalized_body_transports following end
with vector_normalized_instruction_transports (instruction:normalized_instruction) {struct instruction} : list normalized_vector_transport := match instruction with
  | NormalizedForInstruction _ region=>vector_normalized_region_transports region
  | NormalizedIfInstruction _ yes no=>vector_normalized_region_transports yes++vector_normalized_region_transports no
  | _=>[] end.
Definition vector_normalized_source_transports source:=flat_map (fun item=>match item with
  | ReferenceModuleItem function=>vector_normalized_region_transports (function_body function)
  | GpuModuleItem gpu=>flat_map (fun function=>vector_normalized_region_transports (function_body function)) (gpu_module_functions gpu)
  | _=>[] end) (module_items source).

(** Width [w] places its constants [0..w] at [fresh..fresh+w], then the
    quotient, tail base, tail start, group induction and element index.
    Width four gives the original identifiers. *)
Definition vector_decoded_constants width fresh : list nat:=map (fun lane=>(fresh+lane)%nat) (seq 0 width).
Definition vector_decoded_outer_prefix width fresh upper owner :=
  map (fun lane=>ScalarInstruction (fresh+lane)%nat (vector_index_constant_operation (Z.of_nat lane)) [])
    (seq 0 (S width))++
  [ScalarInstruction (fresh+width+1)%nat index_quotient_operation [upper;(fresh+width)%nat];
   ScalarInstruction (fresh+width+2)%nat (index_arithmetic_operation IndexProduct) [(fresh+width+1)%nat;(fresh+width)%nat];
   ScalarInstruction (fresh+width+3)%nat (index_arithmetic_operation IndexSum) [(fresh+width+2)%nat;owner]].
Definition vector_decoded_full_prefix width fresh description:=vector_common_prefix description++
  parallel_decoded_generated (vector_mapping_base description)++
  vector_decoded_outer_prefix width fresh (vector_original_upper description) (vector_mapping_base description+5)%nat.
Definition vector_decoded_local_ids description:=vector_original_induction description::vector_element_result_ids (vector_original_body description).
Definition vector_decoded_canonical width fresh description:=vector_canonical_induction width fresh (fresh+width+6)%nat
  (vector_decoded_local_ids description) (vector_original_induction description).
Definition vector_decoded_group_body width fresh description expanded:=vector_prefix_region
  (vector_group_header_prefix (fresh+width+4)%nat (fresh+width+5)%nat (fresh+width)%nat
    (vector_decoded_constants width fresh) (vector_decoded_canonical width fresh description)) expanded.
Definition vector_decoded_tail width fresh description:=RegionDo
  (ForInstruction (fresh+width+3)%nat (vector_original_upper description) (vector_mapping_base description+6)%nat
    (vector_original_induction description) [] [] [] [] (vector_original_body description)) (RegionEnd ReturnExit []).
Definition vector_decoded_grouped_region width fresh description expanded:=parallel_prepend (vector_decoded_full_prefix width fresh description)
  (RegionDo (ForInstruction (vector_mapping_base description+5)%nat (fresh+width+1)%nat (vector_mapping_base description+6)%nat
    (fresh+width+4)%nat [] [] [] [] (vector_decoded_group_body width fresh description expanded)) (vector_decoded_tail width fresh description)).
(** Index constants of the original common prefix that can divide a lane
    remainder of a modular-consecutive packet: positive, below [2^31] and a
    multiple of four. *)
Definition vector_decoded_divisors description:=
  filter (fun entry=>vector_divisor_okb (snd entry)) (index_prefix_constants (vector_common_prefix description)).
Definition vector_decoded_candidate_check width fresh description transports candidate:=
  match vector_build_template (vector_decoded_divisors description) fresh (fresh+width+6)%nat (vector_decoded_local_ids description)
    (vector_decoded_canonical width fresh description) (fresh+width+5)%nat [] [] transports (vector_original_body description) with
  | Some result=>match vector_template_unused result with
    | []=>if structured_region_equalb candidate (vector_decoded_grouped_region width fresh description (vector_template_expanded result))
        then Some result else None
    | _=>None end
  | None=>None end.
Theorem vector_decoded_candidate_exact : forall width fresh description transports candidate result,
  vector_decoded_candidate_check width fresh description transports candidate=Some result ->
  vector_build_template (vector_decoded_divisors description) fresh (fresh+width+6)%nat (vector_decoded_local_ids description)
    (vector_decoded_canonical width fresh description) (fresh+width+5)%nat [] [] transports (vector_original_body description)=Some result /\
  vector_template_unused result=[] /\ candidate=vector_decoded_grouped_region width fresh description (vector_template_expanded result).
Proof.
  intros width fresh description transports candidate result E;unfold vector_decoded_candidate_check in E.
  destruct (vector_build_template _ _ _ _ _ _ _ _ _ _) as [checked|] eqn:Etemplate;[|discriminate].
  destruct (vector_template_unused checked) as [|extra rest] eqn:Eunused;[|discriminate].
  destruct (structured_region_equalb _ _) eqn:Eactual;[|discriminate].
  inversion E;subst result;split;[reflexivity|];split;[exact Eunused|apply structured_region_equalb_spec;exact Eactual].
Qed.
Theorem vector_decoded_outer_prefix_pure : forall width fresh upper owner,
  forallb pure_prefix_instruction (vector_decoded_outer_prefix width fresh upper owner)=true.
Proof.
  intros width fresh upper owner;unfold vector_decoded_outer_prefix;rewrite forallb_app;apply Bool.andb_true_iff;split;[|reflexivity].
  apply forallb_forall;intros instruction Hin;apply in_map_iff in Hin as [lane [<- _]];reflexivity.
Qed.
