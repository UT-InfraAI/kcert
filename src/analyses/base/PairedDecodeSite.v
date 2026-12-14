(** Every accepted packed decode site is checked against the current source. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import ExecutionOutcome Scalar FloatingValue FloatingOps FloatingCompute RuntimeBinding StructuredIR NormalizedInt4Pair.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import affine.AffineGpuQueries correspondence.SourceScalarState correspondence.SourcePointFacts correspondence.SourceCaptureTransfer int4.StaticInt4PairLayout int4.StaticInt4PairSoundness.
Import ListNotations.
Definition int4_site_referenceb packet source:=match source with
 |RegionDo(FloatingInstruction low(FloatFromInteger true W32 Binary16 NearestEven)[first_source])
 (RegionDo(FloatingInstruction high(FloatFromInteger true W32 Binary16 NearestEven)[second_source])_)=>
 Nat.eqb low(int4_pair_low_result packet)&&Nat.eqb high(int4_pair_high_result packet)&&
 Nat.eqb first_source(int4_pair_low_source packet)&&Nat.eqb second_source(int4_pair_high_source packet)
 |_=>false end.
Record checked_int4_site_case iw shape thread path body packet:={
 isc_point:checked_source_point iw(source_case_scope shape thread)(source_scalar_point_domain iw shape thread)empty_source_scalar_state path body;
 isc_found:certify_source_scalar_point iw shape thread path body=Some isc_point;
 isc_reference:int4_site_referenceb packet(point_subject _ _ _ _ _ _ isc_point)=true;
 isc_layout:checked_int4_pair_layout(source_case_box shape)(point_output _ _ _ _ _ _ isc_point)packet
}.
Definition certify_int4_site_case iw shape thread path body packet:option(checked_int4_site_case iw shape thread path body packet).
Proof.
 destruct(certify_source_scalar_point iw shape thread path body)as[point|]eqn:Point;[|exact None].
 destruct(int4_site_referenceb packet(point_subject _ _ _ _ _ _ point))eqn:Reference;[|exact None].
 destruct(certify_int4_pair_layout(source_case_box shape)(point_output _ _ _ _ _ _ point)packet)as[layout|];[|exact None].
 exact(Some{|isc_point:=point;isc_found:=Point;isc_reference:=Reference;isc_layout:=layout|}).
Defined.
Definition int4_site_caseb iw shape path body packet thread:=match certify_int4_site_case iw shape thread path body packet with Some _=>true|None=>false end.
Definition int4_site_checkedb iw shape path body packet:=check_source_thread_cases shape(int4_site_caseb iw shape path body packet).
Theorem checked_int4_site_case_inputs:forall iw shape thread path body packet(compiled:checked_int4_site_case iw shape thread path body packet)
 cfg context env memory selected local final,
 source_case_scope shape thread context->source_region_point iw cfg context path body env memory selected local final->
 int4_site_referenceb packet selected=true/\int4_pair_input_models iw packet local.
Proof.
 intros iw shape thread path body packet compiled cfg context env memory selected local final Scope Reach.
 destruct(source_scalar_point_from_actual_prefix iw shape thread path body(isc_point _ _ _ _ _ _ compiled)
 cfg context env memory selected local final(isc_found _ _ _ _ _ _ compiled)Scope Reach)as[Subject Models].
 split;[rewrite Subject;exact(isc_reference _ _ _ _ _ _ compiled)|].
 eapply checked_int4_pair_layout_inputs;[exact(isc_layout _ _ _ _ _ _ compiled)|eapply source_case_scope_bounds;exact Scope|exact Models].
Qed.
Theorem int4_site_checked_from_actual_prefix:forall iw shape path body packet cfg limits physical env memory selected local final,
 int4_site_checkedb iw shape path body packet=true->check_bound_launch_context limits shape physical=Returned tt->
 source_region_point iw cfg(PhysicalContext limits physical)path body env memory selected local final->
 int4_site_referenceb packet selected=true/\int4_pair_input_models iw packet local.
Proof.
 intros iw shape path body packet cfg limits physical env memory selected local final Checked Context Reach.
 destruct(check_source_thread_cases_sound _ _ _ _ Checked Context)as[Case Scope].
 unfold int4_site_caseb in Case.
 destruct(certify_int4_site_case iw shape(dim_x(context_thread_coordinates physical))path body packet)as[compiled|]eqn:Compiled;
 [|discriminate].
 eapply checked_int4_site_case_inputs;[exact compiled|exact Scope|exact Reach].
Qed.
