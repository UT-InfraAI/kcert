(** * Checked group and tail descriptions instantiate shared progress.
    Both loops retain the same actual saved parent and stride.
    Every partial body exposes the original scalar access origin. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import LaunchContext VectorTransport Interleaving.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.BodyCorrespondence prefix.PurePrefix prefix.PurePrefixCorrespondence execution.IterationControl execution.IterationFootprints execution.SequentialIterationControl collective.SequentialIterationProgress collective.SequentialIterationCollectiveProgress admission.MappedCollectiveAdmission vector.VectorScalarRenaming vector.VectorGroupIndices vector.VectorExpandedLanePlan.
From Kcert.Forms.loop_vectorize Require Import VectorExpandedForward VectorTemplateCheck VectorTemplateForward VectorSourceScope.
From Kcert.Forms.loop_vectorize Require Import VectorGroupHeader VectorGroupInitialization Description Decoded Control Prefix.
Import ListNotations.
Open Scope Z_scope.

Definition vector_checked_group_loop width fresh description expanded start groups:sequential_iteration_loop:=
  {|sequential_loop_lower:=(vector_mapping_base description+5)%nat;sequential_loop_upper:=(fresh+width+1)%nat;
    sequential_loop_step:=(vector_mapping_base description+6)%nat;sequential_loop_induction:=(fresh+width+4)%nat;
    sequential_loop_body:=vector_decoded_group_body width fresh description expanded;
    sequential_loop_start:=start;sequential_loop_limit:=groups|}.
Definition vector_checked_tail_loop width fresh description start groups count:sequential_iteration_loop:=
  {|sequential_loop_lower:=(fresh+width+3)%nat;sequential_loop_upper:=vector_original_upper description;
    sequential_loop_step:=(vector_mapping_base description+6)%nat;sequential_loop_induction:=vector_original_induction description;
    sequential_loop_body:=vector_original_body description;
    sequential_loop_start:=Z.of_nat width*groups+start;sequential_loop_limit:=count|}.
Definition vector_checked_loops width fresh description expanded (owner:launch_context->Z) groups count (context:launch_context):=
  [vector_checked_group_loop width fresh description expanded (owner context) groups;
   vector_checked_tail_loop width fresh description (owner context) groups count].

Theorem vector_checked_loops_region : forall width fresh description expanded owner groups count context,
  vector_decoded_grouped_region width fresh description expanded=
    sequential_prefix_region (vector_decoded_full_prefix width fresh description)
      (vector_checked_loops width fresh description expanded owner groups count context).
Proof. intros;reflexivity. Qed.

Lemma vector_primitive_prefix_region : forall prefix body,
  forallb pure_prefix_instruction prefix=true -> primitive_iteration_region body ->
  primitive_iteration_region (vector_prefix_region prefix body).
Proof.
  induction prefix as [|instruction following IH];intros body Hprefix Hbody;[exact Hbody|].
  cbn [forallb] in Hprefix;apply Bool.andb_true_iff in Hprefix as [Hhead Htail].
  cbn [vector_prefix_region fold_right primitive_iteration_region];split;[|apply IH;assumption].
  destruct instruction;cbn [pure_prefix_instruction] in Hhead;try discriminate;reflexivity.
Qed.

Theorem vector_ordered_expansion_primitive : forall bound canonical element divisors cutoff facts aliases expanded erased,
  vector_ordered_expansion bound canonical element divisors cutoff facts aliases expanded erased -> primitive_iteration_region expanded.
Proof.
  intros bound canonical element divisors cutoff facts aliases expanded erased H;induction H.
  - exact I.
  - cbn [primitive_iteration_region];split;[|exact IHvector_ordered_expansion].
    destruct H as [ids [Eids Hids]];destruct instruction;cbn [elementwise_instruction_ids] in Eids;try discriminate;reflexivity.
  - apply vector_primitive_prefix_region;[unfold vector_group_index_prefix;reflexivity|exact IHvector_ordered_expansion].
  - apply vector_primitive_prefix_region;[unfold vector_modular_index_prefix;reflexivity|exact IHvector_ordered_expansion].
Qed.

Lemma vector_small_width : forall iw width,(width=4 \/ width=8)%nat -> Z.of_nat width<scalar_half iw Index.
Proof. intros iw width [->| ->];destruct iw;vm_compute;reflexivity. Qed.

Theorem vector_candidate_progress_conditions : forall width settings fresh description expanded erased result transports
    parameters values footprints initial owner stride groups count,
  (width=4 \/ width=8)%nat ->
  forallb (bounded_scalar_prefix_instructionb (vector_mapping_base description)) (vector_common_prefix description)=true ->
  bounded_elementwise_region (vector_mapping_base description) (vector_original_body description) ->
  (vector_mapping_base description<=fresh)%nat -> (vector_original_induction description<fresh+width+4)%nat ->
  vector_build_template (vector_decoded_divisors description) fresh (fresh+width+6)%nat (vector_decoded_local_ids description)
    (vector_decoded_canonical width fresh description) (fresh+width+5)%nat [] [] transports (vector_original_body description)=Some result ->
  expanded=vector_template_expanded result -> erased=vector_template_erased result ->
  vector_macro_orderb (fresh+width+6+width*fresh)%nat transports=true ->
  region_iteration_footprints parameters (vector_original_induction description) (vector_original_body description)=Some footprints ->
  (forall id ty,In (id,ty) parameters -> ~In id (vector_decoded_local_ids description)) ->
  parameter_environment parameters values initial ->
  0<stride<scalar_half (launch_index_width (settings_limits settings)) Index ->
  0<=count<scalar_half (launch_index_width (settings_limits settings)) Index ->
  0<=groups -> Z.of_nat width*groups<=count -> count+stride<=scalar_half (launch_index_width (settings_limits settings)) Index ->
  (forall context,check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    0<=owner context<stride) ->
  (forall context parent,check_bound_launch_context (settings_limits settings) (settings_shape settings) context=Returned tt ->
    eval_pure_prefix (launch_index_width (settings_limits settings)) (PhysicalContext (settings_limits settings) context)
      (vector_decoded_full_prefix width fresh description) initial=Returned parent ->
    sequential_loop_headers (launch_index_width (settings_limits settings)) stride
      (vector_checked_loops width fresh description expanded owner groups count context) parent /\
    parent (fresh+width)%nat=Some (ScalarBinding (Bits Index (Z.of_nat width))) /\
    vector_constant_bindings (vector_decoded_constants width fresh) 0 parent /\
    vector_divisor_bindings (vector_decoded_divisors description) parent) ->
  sequential_collective_progress_conditions settings (vector_decoded_full_prefix width fresh description) initial
    (vector_checked_loops width fresh description expanded owner groups count) stride
    (fun context=>vector_two_loop_progress width parameters values (vector_original_induction description) (vector_original_body description)
      fresh (fresh+width+6)%nat (vector_decoded_local_ids description) (fresh+width+4)%nat (fresh+width+5)%nat
      (launch_index_width (settings_limits settings)) (PhysicalContext (settings_limits settings) context)).
Proof.
  intros width settings fresh description expanded erased result transports parameters values footprints initial owner stride groups count
    Hwidth Hprefix Hbody Hbound Hinduction Etemplate Eexpanded Eerased Horder Efoot Hfree Hinitial Hstride Hcount Hgroups Hfull Hlast Howner Hheaders.
  assert (Hlarge:bounded_elementwise_region fresh (vector_original_body description)) by
    (eapply vector_bounded_region_monotone;[exact Hbound|exact Hbody]).
  assert (Htemplate:vector_expanded_lane_template fresh (fresh+width+6)%nat (vector_decoded_local_ids description)
    (vector_decoded_canonical width fresh description) (fresh+width+5)%nat (vector_decoded_divisors description) [] []
    (repeat (vector_original_body description) width) expanded erased (repeat (RegionEnd YieldExit []) width)).
  { pose proof (vector_build_template_sound _ _ _ _ _ _ _ _ _ _ _ Hlarge
      (fun id Hin=>or_intror Hin:In id (vector_decoded_local_ids description)) Etemplate) as H.
    unfold vector_decoded_canonical in H;rewrite vector_canonical_induction_length in H.
    rewrite Eexpanded,Eerased;exact H. }
  constructor.
  - apply vector_full_prefix_pure;exact Hprefix.
  - intros context Hcontext;unfold vector_checked_loops.
    pose proof (Howner context Hcontext) as Howner_range.
    eapply vector_two_loop_progress_initializes with (groups:=groups) (expanded:=expanded) (erased:=erased)
      (four:=(fresh+width)%nat) (constants:=vector_decoded_constants width fresh) (divisors:=vector_decoded_divisors description)
      (final:=repeat (RegionEnd YieldExit []) width);
      try reflexivity;try exact Htemplate;try exact Hinitial;try exact Hfree;try (eapply bound_context_execution;exact Hcontext);
      cbn [vector_checked_group_loop vector_checked_tail_loop sequential_loop_induction sequential_loop_start];try lia;
      try (apply vector_small_width;exact Hwidth);try (destruct Hwidth as [E|E];rewrite E;reflexivity);try (unfold vector_decoded_constants;rewrite length_map,length_seq;lia).
    intros parent Eparent;destruct (Hheaders context parent Hcontext Eparent) as [_ Hconstants];exact Hconstants.
  - exact Hstride.
  - intros context Hcontext loop Hin;unfold vector_checked_loops in Hin;cbn in Hin;
      destruct Hin as [<-|[<-|Hfalse]];[| |contradiction];
      cbn [vector_checked_group_loop vector_checked_tail_loop sequential_loop_start sequential_loop_limit];
      pose proof (Howner context Hcontext);repeat split;nia.
  - intros context parent Hcontext Eparent;exact (proj1 (Hheaders context parent Hcontext Eparent)).
  - intros context Hcontext loop Hin;unfold vector_checked_loops in Hin;cbn in Hin;destruct Hin as [<-|[<-|Hfalse]];[| |contradiction].
    + cbn [vector_checked_group_loop sequential_loop_body];unfold vector_decoded_group_body;apply vector_primitive_prefix_region;
        [apply vector_group_header_pure|].
      rewrite Eexpanded;eapply vector_ordered_expansion_primitive.
      exact (vector_build_template_forward (vector_original_body description) (vector_decoded_divisors description) fresh (fresh+width+6)%nat
        (vector_decoded_local_ids description) (vector_decoded_canonical width fresh description) (fresh+width+5)%nat
        [] [] transports result (fresh+width+6+width*fresh)%nat Hlarge ltac:(lia)
        ltac:(unfold vector_decoded_canonical;rewrite vector_canonical_induction_length;lia) Horder Etemplate).
    + apply vector_bounded_region_primitive with (bound:=vector_mapping_base description);exact Hbody.
  - intros context Hcontext;unfold vector_checked_loops.
    eapply vector_two_loop_progress_preserved;try reflexivity;try exact Efoot;try lia;eapply bound_context_execution;exact Hcontext.
Qed.
