(** Worker loop roles and literal controls follow from the finite source-bound
    control check and the actual complete setup execution. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding StructuredIR ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Analyses.base Require Import FiniteLaneCaptures.
From Kcert.Domains.halfdot Require Import LaneCapturePrograms.
From Kcert.Analyses.memory Require Import RankOneAccess.
From Kcert.Framework Require Import SourceApi SourceInputContract.
From Kcert.Forms.distribute_carries Require Import CarryOutputSource CarryOutputDecode IndependentCarrySourceSite IndependentCarryCandidate IndependentCarryCandidateCoordinates IndependentCarryComponents IndependentCarryCaptures.
From Kcert.Analyses.boolean Require Import CheckedBooleanBlockProtocol.
Import ListNotations.
Open Scope Z_scope.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Theorem actual_complete_independent_worker_controls:forall target session bound rows columns site source
 (candidate:checked_independent_carry_candidate target session bound rows columns site source)context origin setup,
 let front:=independent_candidate_front _ _ _ _ _ _ _ candidate in
 let syntax:=independent_front_syntax _ _ _ _ _ _ _ front in
 let roles:=independent_front_roles _ _ _ _ _ _ _ front in
 let column:=carry_decoded_program _ (carry_site_column _ _ _ _ _ site)in
 let groups:=carry_decoded_groups _ (carry_site_column _ _ _ _ _ site)(carry_site_full_tiles _ _ _ _ _ site)in
 eval_pure_prefix(source_contract_index target)context(protocol_setup syntax)origin=Returned setup->
 protocol_induction_id syntax=independent_worker_induction roles/\
 protocol_partial_argument syntax=independent_worker_carry roles/\
 protocol_validity_argument syntax=independent_worker_bookkeeping roles/\
 protocol_partial_initial syntax=carry_column_seed column/\
 setup(protocol_upper_id syntax)=Some(ScalarBinding(Bits Index groups))/\
 setup(protocol_validity_initial syntax)=Some(ScalarBinding(Bits(Integer W1)1)).
Proof.
 intros target session bound rows columns site source candidate context origin setup front syntax roles column groups Actual.
 pose proof(independent_candidate_control _ _ _ _ _ _ _ candidate)as Control.
 unfold independent_front_controlb in Control.
 repeat rewrite Bool.andb_true_iff in Control.
 destruct Control as[[[[[Induction Carry]Bookkeeping]Seed]Upper]Valid].
 apply Nat.eqb_eq in Induction,Carry,Bookkeeping,Seed.
 assert(Split:eval_pure_prefix(source_contract_index target)context
   (independent_capture_before _ _ _ _ _ _ _ front++independent_capture_program _ _ _ _ _ _ _ front)origin=Returned setup).
 { unfold independent_capture_before,independent_capture_program;rewrite firstn_skipn;exact Actual. }
 rewrite pure_prefix_append in Split.
 destruct(eval_pure_prefix(source_contract_index target)context(independent_capture_before _ _ _ _ _ _ _ front)origin)
   as[before|reason| |reason|reason];cbn[bind_execution]in Split;try discriminate.
 pose proof(scalar_prefix_literal_runtime _ _ _ _ _ _ _ _ (source_lane_literalb_sound _ _ _ _ Upper)Split)as UpperValue.
 pose proof(scalar_prefix_literal_runtime _ _ _ _ _ _ _ _ (source_lane_literalb_sound _ _ _ _ Valid)Split)as ValidValue.
 assert(UpperBits:make_bits(source_contract_index target)Index groups=Bits Index groups).
 { unfold make_bits;rewrite normalize_bits_small;[reflexivity|].
   pose proof(carry_site_groups_representable _ _ _ _ _ site)as Range.
   pose proof(index_half_modulus(source_contract_index target));unfold groups;lia. }
 assert(ValidBits:make_bits(source_contract_index target)(Integer W1)1=Bits(Integer W1)1)by(destruct(source_contract_index target);reflexivity).
 change(setup(protocol_upper_id syntax)=Some(ScalarBinding(make_bits(source_contract_index target)Index groups)))in UpperValue.
 change(setup(protocol_validity_initial syntax)=Some(ScalarBinding(make_bits(source_contract_index target)(Integer W1)1)))in ValidValue.
 rewrite UpperBits in UpperValue;rewrite ValidBits in ValidValue;repeat split;assumption.
Qed.

End OutputProfile.
