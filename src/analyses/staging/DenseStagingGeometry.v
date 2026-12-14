(** * Finite geometry premises for the first dense shared/register fragment.
    This certificate only checks geometry. Decoded copy/read correspondence,
    initialized publication, progress and source refinement are separate duties. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia.
Open Scope Z_scope.
Record dense_staging_geometry := {
 staging_rows:Z;staging_columns:Z;staging_k:Z;
 staging_lane_rows:Z;staging_lane_columns:Z;
 staging_member_rows:Z;staging_member_columns:Z
}.
Definition staging_threads g:=staging_lane_rows g*staging_lane_columns g.
Definition staging_scratch_words g:=staging_rows g*(staging_k g+1)+staging_k g*staging_columns g.
Definition dense_staging_geometry_valid maximum_threads maximum_shared g : Prop:=
 0<staging_rows g /\0<staging_columns g /\0<staging_k g /\
 0<staging_lane_rows g /\0<staging_lane_columns g /\0<staging_member_rows g /\0<staging_member_columns g /\
 staging_rows g=staging_lane_rows g*staging_member_rows g /\
 staging_columns g=staging_lane_columns g*staging_member_columns g /\
 staging_threads g<=maximum_threads /\staging_rows g<=staging_threads g /\
 staging_member_rows g*staging_member_columns g<=64 /\
 4*staging_scratch_words g<=maximum_shared /\
 (staging_rows g*staging_k g)mod(staging_threads g)=0 /\
 (staging_k g*staging_columns g)mod(staging_threads g)=0.
Definition dense_staging_geometry_check maximum_threads maximum_shared g:=
 (0<?staging_rows g)&&(0<?staging_columns g)&&(0<?staging_k g)&&
 (0<?staging_lane_rows g)&&(0<?staging_lane_columns g)&&(0<?staging_member_rows g)&&(0<?staging_member_columns g)&&
 (staging_rows g=?staging_lane_rows g*staging_member_rows g)&&
 (staging_columns g=?staging_lane_columns g*staging_member_columns g)&&
 (staging_threads g<=?maximum_threads)&&(staging_rows g<=?staging_threads g)&&
 (staging_member_rows g*staging_member_columns g<=?64)&&
 (4*staging_scratch_words g<=?maximum_shared)&&
 ((staging_rows g*staging_k g)mod(staging_threads g)=?0)&&
 ((staging_k g*staging_columns g)mod(staging_threads g)=?0).
Theorem dense_staging_geometry_check_sound : forall maximum_threads maximum_shared g,
 dense_staging_geometry_check maximum_threads maximum_shared g=true->
 dense_staging_geometry_valid maximum_threads maximum_shared g.
Proof.
 intros maximum_threads maximum_shared g Checked.
 unfold dense_staging_geometry_check in Checked;unfold dense_staging_geometry_valid.
 repeat rewrite Bool.andb_true_iff in Checked.
 repeat rewrite Z.ltb_lt in Checked;repeat rewrite Z.leb_le in Checked;repeat rewrite Z.eqb_eq in Checked;tauto.
Qed.
Record checked_dense_staging_geometry maximum_threads maximum_shared g := {
 staging_geometry_checked:dense_staging_geometry_valid maximum_threads maximum_shared g
}.
Definition certify_dense_staging_geometry maximum_threads maximum_shared g:
 option(checked_dense_staging_geometry maximum_threads maximum_shared g).
Proof.
 destruct(dense_staging_geometry_check maximum_threads maximum_shared g)eqn:Checked;[|exact None].
 exact(Some{|staging_geometry_checked:=dense_staging_geometry_check_sound _ _ _ Checked|}).
Defined.
Theorem checked_staging_threads_positive : forall maximum_threads maximum_shared g,
 checked_dense_staging_geometry maximum_threads maximum_shared g->0<staging_threads g.
Proof.
 intros maximum_threads maximum_shared g Checked;destruct Checked as[Valid].
 unfold dense_staging_geometry_valid in Valid;unfold staging_threads;intuition nia.
Qed.
Theorem checked_staging_scratch_capacity : forall maximum_threads maximum_shared g,
 checked_dense_staging_geometry maximum_threads maximum_shared g->
 0<staging_scratch_words g /\4*staging_scratch_words g<=maximum_shared.
Proof.
 intros maximum_threads maximum_shared g Checked;destruct Checked as[Valid].
 unfold dense_staging_geometry_valid in Valid;unfold staging_scratch_words in *;intuition nia.
Qed.
