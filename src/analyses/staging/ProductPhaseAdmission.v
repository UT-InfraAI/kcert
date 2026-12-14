(** A source/caller-checked whole candidate admission, separate from its
    physical access independence and exact original-source correspondence. *)
From Stdlib Require Import Lists.List Lists.ListDec Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory FixedViews Memref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Launch.
From Kcert.Analyses Require Import contextual.ContextualValueSourceAdmission base.ContractInitialization
 staging.RegisterProductRegion staging.DenseOutputSource.
From Kcert.Analyses.staging Require Import ProductAccessAdmission.
Import ListNotations.
Record checked_product_phase_source iw cfg shape schema parameters base geometry description:={
 phase_access_source:checked_product_access_source iw cfg shape schema parameters base geometry description;
 phase_candidate_admission:checked_contextual_mapped_value_tree iw cfg schema parameters
  (register_product_source_region base geometry description)shape;
 phase_fixed_views:fixed_views_region(register_product_source_region base geometry description)=true;
 phase_identity_parameters:forallb(fun parameter=>identity_argument_type(snd parameter))parameters=true;
 phase_parameter_ids:NoDup(map fst parameters)
}.
Definition certify_product_phase_source iw cfg shape schema parameters base geometry description:
 option(checked_product_phase_source iw cfg shape schema parameters base geometry description).
Proof.
 destruct(certify_product_access_source iw cfg shape schema parameters base geometry description)as[access|];[|exact None].
 destruct(certify_contextual_mapped_value_execution iw cfg schema parameters(register_product_source_region base geometry description)shape)
  as[admitted|];[|exact None].
 destruct(fixed_views_region(register_product_source_region base geometry description))eqn:Fixed;[|exact None].
 destruct(forallb(fun parameter=>identity_argument_type(snd parameter))parameters)eqn:Identity;[|exact None].
 destruct(list_eq_dec Nat.eq_dec(map fst parameters)(nodup Nat.eq_dec(map fst parameters)))as[Unique|Repeated];[|exact None].
 assert(UniqueIds:NoDup(map fst parameters))by(rewrite Unique;apply NoDup_nodup).
 exact(Some{|phase_access_source:=access;phase_candidate_admission:=admitted;phase_fixed_views:=Fixed;
 phase_identity_parameters:=Identity;phase_parameter_ids:=UniqueIds|}).
Defined.
