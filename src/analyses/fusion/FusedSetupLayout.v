(** Check all finite identity premises of the generated setup theorem. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import StructuredIR.
From Kcert.Analyses Require Import base.BoundedEnvironment execution.BoundedStructured fusion.FusedSourceDecode fusion.FusedPhaseProgram execution.RuntimeResultReadFrames.
From Kcert.Analyses Require Import fusion.FusedGeneratedSetup.
Import ListNotations.
Definition fusion_setup_layout_checkb bound phase:=let ids:=fusion_phase_ids bound phase in
structured_identity_bound_check bound(fold_right RegionDo(RegionEnd YieldExit(fusion_member_capture_ids(fusion_phase_first phase)))(fusion_member_setup(fusion_phase_first phase)))&&
structured_identity_bound_check bound(fold_right RegionDo(RegionEnd YieldExit(fusion_member_capture_ids(fusion_phase_second phase)))(fusion_member_setup(fusion_phase_second phase)))&&
Nat.ltb(fusion_phase_truth phase)bound&&
forallb(Nat.leb bound)(fusion_ids_first_exports ids)&&
forallb(Nat.leb bound)(fusion_ids_second_exports ids)&&
result_ids_disjointb(fusion_ids_first_exports ids)[fusion_ids_truth ids]&&
result_ids_disjointb(fusion_ids_second_exports ids)(fusion_ids_truth ids::fusion_ids_first_exports ids)&&
forallb(fun id=>Nat.ltb id(fusion_ids_guard_base ids))(runtime_prefix_result_ids(fusion_setup_head bound phase))&&
Nat.leb bound(fusion_ids_guard_base ids)&&
Nat.ltb(fusion_ids_truth ids)(fusion_ids_guard_base ids)&&
forallb(fun pair=>Nat.ltb(fst pair)(fusion_ids_guard_base ids)&&Nat.ltb(snd pair)(fusion_ids_guard_base ids))(fusion_phase_control_pairs bound phase)&&
forallb(fun id=>Nat.ltb id bound)(fusion_member_controls(fusion_phase_first phase))&&
forallb(fun id=>Nat.ltb id bound)(fusion_member_controls(fusion_phase_second phase))&&
forallb(Nat.leb bound)(runtime_prefix_result_ids(fusion_phase_setup bound phase))&&
forallb(Nat.leb bound)(fusion_reserved_ids bound phase)&&
result_ids_disjointb(fusion_reserved_ids bound phase)(runtime_prefix_result_ids(fusion_phase_setup bound phase)).
Record fusion_setup_layout_facts bound phase:Prop:={
 fsl_first_bound:structured_identity_bound_check bound(fold_right RegionDo(RegionEnd YieldExit(fusion_member_capture_ids(fusion_phase_first phase)))(fusion_member_setup(fusion_phase_first phase)))=true;
 fsl_second_bound:structured_identity_bound_check bound(fold_right RegionDo(RegionEnd YieldExit(fusion_member_capture_ids(fusion_phase_second phase)))(fusion_member_setup(fusion_phase_second phase)))=true;
 fsl_old_truth:(fusion_phase_truth phase<bound)%nat;
 fsl_first_above:Forall(fun id=>(bound<=id)%nat)(fusion_ids_first_exports (fusion_phase_ids bound phase));
 fsl_second_above:Forall(fun id=>(bound<=id)%nat)(fusion_ids_second_exports (fusion_phase_ids bound phase));
 fsl_first_separate:result_ids_disjointb(fusion_ids_first_exports (fusion_phase_ids bound phase))[fusion_ids_truth (fusion_phase_ids bound phase)]=true;
 fsl_second_separate:result_ids_disjointb(fusion_ids_second_exports (fusion_phase_ids bound phase))(fusion_ids_truth (fusion_phase_ids bound phase)::fusion_ids_first_exports (fusion_phase_ids bound phase))=true;
 fsl_head_below:identities_below(fusion_ids_guard_base (fusion_phase_ids bound phase))(runtime_prefix_result_ids(fusion_setup_head bound phase));
 fsl_bound_guard:(bound<=fusion_ids_guard_base (fusion_phase_ids bound phase))%nat;
 fsl_seed_guard:(fusion_ids_truth (fusion_phase_ids bound phase)<fusion_ids_guard_base (fusion_phase_ids bound phase))%nat;
 fsl_pair_bounds:Forall(fun pair=>(fst pair<fusion_ids_guard_base (fusion_phase_ids bound phase)/\snd pair<fusion_ids_guard_base (fusion_phase_ids bound phase))%nat)(fusion_phase_control_pairs bound phase);
 fsl_first_controls:identities_below bound(fusion_member_controls(fusion_phase_first phase));
 fsl_second_controls:identities_below bound(fusion_member_controls(fusion_phase_second phase));
 fsl_setup_above:Forall(fun id=>(bound<=id)%nat)(runtime_prefix_result_ids(fusion_phase_setup bound phase));
 fsl_reserved_above:Forall(fun id=>(bound<=id)%nat)(fusion_reserved_ids bound phase);
 fsl_reserved_separate:result_ids_disjointb(fusion_reserved_ids bound phase)(runtime_prefix_result_ids(fusion_phase_setup bound phase))=true
}.
Theorem fusion_setup_layout_sound:forall bound phase,fusion_setup_layout_checkb bound phase=true->fusion_setup_layout_facts bound phase.
Proof.
 intros bound phase Checked;unfold fusion_setup_layout_checkb in Checked;repeat rewrite Bool.andb_true_iff in Checked.
 constructor.
 - tauto.
 - tauto.
 - apply Nat.ltb_lt;tauto.
 - apply Forall_forall;intros id Member;assert(Check:forallb(Nat.leb bound)(fusion_ids_first_exports (fusion_phase_ids bound phase))=true)by tauto.
   apply forallb_forall with(x:=id)in Check;[apply Nat.leb_le;exact Check|exact Member].
 - apply Forall_forall;intros id Member;assert(Check:forallb(Nat.leb bound)(fusion_ids_second_exports (fusion_phase_ids bound phase))=true)by tauto.
   apply forallb_forall with(x:=id)in Check;[apply Nat.leb_le;exact Check|exact Member].
 - tauto.
 - tauto.
 - apply Forall_forall;intros id Member;assert(Check:forallb(fun id=>Nat.ltb id(fusion_ids_guard_base (fusion_phase_ids bound phase)))(runtime_prefix_result_ids(fusion_setup_head bound phase))=true)by tauto.
   apply forallb_forall with(x:=id)in Check;[apply Nat.ltb_lt;exact Check|exact Member].
 - apply Nat.leb_le;tauto.
 - apply Nat.ltb_lt;tauto.
 - apply Forall_forall;intros pair Member;assert(Check:forallb(fun pair=>Nat.ltb(fst pair)(fusion_ids_guard_base (fusion_phase_ids bound phase))&&Nat.ltb(snd pair)(fusion_ids_guard_base (fusion_phase_ids bound phase)))(fusion_phase_control_pairs bound phase)=true)by tauto.
   apply forallb_forall with(x:=pair)in Check;[rewrite Bool.andb_true_iff in Check;destruct Check as[First Second];split;apply Nat.ltb_lt;assumption|exact Member].
 - apply Forall_forall;intros id Member;assert(Check:forallb(fun id=>Nat.ltb id bound)(fusion_member_controls(fusion_phase_first phase))=true)by tauto.
   apply forallb_forall with(x:=id)in Check;[apply Nat.ltb_lt;exact Check|exact Member].
 - apply Forall_forall;intros id Member;assert(Check:forallb(fun id=>Nat.ltb id bound)(fusion_member_controls(fusion_phase_second phase))=true)by tauto.
   apply forallb_forall with(x:=id)in Check;[apply Nat.ltb_lt;exact Check|exact Member].
 - apply Forall_forall;intros id Member;assert(Check:forallb(Nat.leb bound)(runtime_prefix_result_ids(fusion_phase_setup bound phase))=true)by tauto.
   apply forallb_forall with(x:=id)in Check;[apply Nat.leb_le;exact Check|exact Member].
 - apply Forall_forall;intros id Member;assert(Check:forallb(Nat.leb bound)(fusion_reserved_ids bound phase)=true)by tauto.
   apply forallb_forall with(x:=id)in Check;[apply Nat.leb_le;exact Check|exact Member].
 - tauto.
Qed.
