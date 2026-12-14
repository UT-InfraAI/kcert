(** The raw packed decoder is checked at every current physical source point. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome Scalar FloatingValue FloatingOps FloatingCompute RuntimeBinding StructuredIR NormalizedInt4RawPair.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.affine Require Import AffineGpuQueries.
From Kcert.Analyses.correspondence Require Import SourceScalarState SourcePointFacts SourceCaptureTransfer.
From Kcert.Analyses.int4 Require Import StaticRawInt4Layout.
Import ListNotations.
Definition raw_int4_site_referenceb packet source := match source with
 | RegionDo (FloatingInstruction low (FloatFromInteger true W32 Binary32 NearestEven) [first])
   (RegionDo (FloatingInstruction high (FloatFromInteger true W32 Binary32 NearestEven) [second]) _) =>
 Nat.eqb low (raw_int4_low_result packet) && Nat.eqb high (raw_int4_high_result packet) &&
 Nat.eqb first (raw_int4_low_source packet) && Nat.eqb second (raw_int4_high_source packet)
 | _ => false end.
Record checked_raw_int4_site_case iw shape thread path body packet := {
 ris_point:checked_source_point iw (source_case_scope shape thread)
  (source_scalar_point_domain iw shape thread) empty_source_scalar_state path body;
 ris_found:certify_source_scalar_point iw shape thread path body=Some ris_point;
 ris_reference:raw_int4_site_referenceb packet (point_subject _ _ _ _ _ _ ris_point)=true;
 ris_layout:checked_raw_int4_layout (source_case_box shape) (point_output _ _ _ _ _ _ ris_point) packet
}.
Definition certify_raw_int4_site_case iw shape thread path body packet : option (checked_raw_int4_site_case iw shape thread path body packet).
Proof.
 destruct (certify_source_scalar_point iw shape thread path body) as [point|] eqn:Point;[|exact None].
 destruct (raw_int4_site_referenceb packet (point_subject _ _ _ _ _ _ point)) eqn:Reference;[|exact None].
 destruct (certify_raw_int4_layout (source_case_box shape) (point_output _ _ _ _ _ _ point) packet) as [layout|];[|exact None].
 exact (Some {|ris_point:=point;ris_found:=Point;ris_reference:=Reference;ris_layout:=layout|}).
Defined.
Definition raw_int4_site_caseb iw shape path body packet thread :=
 match certify_raw_int4_site_case iw shape thread path body packet with Some _=>true | None=>false end.
Definition raw_int4_site_checkedb iw shape path body packet :=
 check_source_thread_cases shape (raw_int4_site_caseb iw shape path body packet).
Theorem checked_raw_int4_site_inputs : forall iw shape thread path body packet
 (compiled:checked_raw_int4_site_case iw shape thread path body packet) cfg context env memory selected local final,
 source_case_scope shape thread context ->
 source_region_point iw cfg context path body env memory selected local final ->
 raw_int4_site_referenceb packet selected=true /\ raw_int4_input_models iw packet local.
Proof.
 intros iw shape thread path body packet compiled cfg context env memory selected local final Scope Reach.
 destruct (source_scalar_point_from_actual_prefix iw shape thread path body (ris_point _ _ _ _ _ _ compiled)
  cfg context env memory selected local final (ris_found _ _ _ _ _ _ compiled) Scope Reach) as [Subject Models].
 split;[rewrite Subject;exact (ris_reference _ _ _ _ _ _ compiled)|].
 eapply checked_raw_int4_layout_inputs;[exact (ris_layout _ _ _ _ _ _ compiled)|
 eapply source_case_scope_bounds;exact Scope|exact Models].
Qed.
Theorem raw_int4_site_checked_from_actual_prefix : forall iw shape path body packet cfg limits physical env memory selected local final,
 raw_int4_site_checkedb iw shape path body packet=true -> check_bound_launch_context limits shape physical=Returned tt ->
 source_region_point iw cfg (PhysicalContext limits physical) path body env memory selected local final ->
 raw_int4_site_referenceb packet selected=true /\ raw_int4_input_models iw packet local.
Proof.
 intros iw shape path body packet cfg limits physical env memory selected local final Checked Context Reach.
 destruct (check_source_thread_cases_sound _ _ _ _ Checked Context) as [Case Scope].
 unfold raw_int4_site_caseb in Case.
 destruct (certify_raw_int4_site_case iw shape (dim_x (context_thread_coordinates physical)) path body packet) as [compiled|];[|discriminate].
 eapply checked_raw_int4_site_inputs;[exact compiled|exact Scope|exact Reach].
Qed.

(** Batched sites share one source walk per thread case. *)
Definition source_scalar_point_summary iw shape thread paths body : list (list nat*structured_region*source_scalar_state) :=
 map (fun entry=>(projT1 entry,point_subject _ _ _ _ _ _ (projT2 entry),point_output _ _ _ _ _ _ (projT2 entry)))
  (source_scalar_point_table iw shape thread paths body).
Definition raw_int4_summary_siteb shape (summary:list (list nat*structured_region*source_scalar_state)) (site:list nat*normalized_int4_raw_pair) :=
 existsb (fun point=>let '(path,subject,output):=point in
  if list_eq_dec Nat.eq_dec path (fst site) then raw_int4_site_referenceb (snd site) subject &&
   match certify_raw_int4_layout (source_case_box shape) output (snd site) with Some _=>true | None=>false end
  else false) summary.
Definition raw_int4_sites_caseb iw shape sites body thread :=
 forallb (raw_int4_summary_siteb shape (source_scalar_point_summary iw shape thread (map fst sites) body)) sites.
Definition raw_int4_sites_checkedb iw shape sites body :=
 check_source_thread_cases shape (raw_int4_sites_caseb iw shape sites body).
Theorem raw_int4_sites_checked_from_actual_prefix : forall iw shape sites body path packet cfg limits physical env memory selected local final,
 raw_int4_sites_checkedb iw shape sites body=true -> In (path,packet) sites -> check_bound_launch_context limits shape physical=Returned tt ->
 source_region_point iw cfg (PhysicalContext limits physical) path body env memory selected local final ->
 raw_int4_site_referenceb packet selected=true /\ raw_int4_input_models iw packet local.
Proof.
 intros iw shape sites body path packet cfg limits physical env memory selected local final Checked Member Context Reach.
 destruct (check_source_thread_cases_sound _ _ _ _ Checked Context) as [Case Scope].
 unfold raw_int4_sites_caseb in Case.
 apply forallb_forall with (x:=(path,packet)) in Case;[|exact Member].
 apply existsb_exists in Case as [[[found subject] output] [Found Hit]].
 apply in_map_iff in Found as [[located point] [Projected _]];cbn in Projected;injection Projected as <- <- <-.
 cbn [fst snd] in Hit;destruct (list_eq_dec Nat.eq_dec located path) as [Same|];[subst located|discriminate].
 apply andb_true_iff in Hit as [Reference Layout].
 destruct (certify_raw_int4_layout (source_case_box shape) (point_output _ _ _ _ _ _ point) packet) as [layout|];[|discriminate].
 destruct (point_at_source _ _ _ _ _ _ point cfg _ env memory selected local final Scope
  (source_scalar_empty_models _ _ _ _ _ _ _) Reach) as [Subject Models].
 split;[rewrite Subject;exact Reference|].
 eapply checked_raw_int4_layout_inputs;[exact layout|eapply source_case_scope_bounds;exact Scope|exact Models].
Qed.

(** Planning keeps every thread summary and checks proposed packets against all of them. *)
Definition raw_int4_thread_summaries iw shape paths body :=
 map (fun thread=>source_scalar_point_summary iw shape (Z.of_nat thread) paths body)
  (seq 0 (Z.to_nat (dim_x (launch_block shape)))).
Fixpoint lookup_source_point_summary path (summary:list (list nat*structured_region*source_scalar_state)) :=
 match summary with []=>None | (found,subject,output)::rest=>
  if list_eq_dec Nat.eq_dec found path then Some (subject,output) else lookup_source_point_summary path rest end.
Definition raw_int4_summaries_siteb shape summaries site :=
 scalar_one_dimensionalb shape && (0<?dim_x (launch_block shape))%Z &&
 forallb (fun summary=>raw_int4_summary_siteb shape summary site) summaries.
