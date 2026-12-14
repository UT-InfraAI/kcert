(** * Checked launch and caller data establish runtime reference facts.
    The source reference uses an actual checked physical context.
    All generated bounds come from executable checked source prefixes. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR NormalizedDeclarations.
From Kcert.Spec.target Require Import Launch Baseline.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory KernelArguments LaunchContext ThreadStep Interleaving Barrier
  CompactParticipants SingleThread FixedViews NormalizedInvocation AddressBinding.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.AnalysisInterface rewrite.BodyCorrespondence prefix.PurePrefix prefix.PurePrefixCorrespondence prefix.ConstantPrefixBindings execution.IterationControl execution.IterationFootprints execution.IterationIndependence admission.MappedCollectiveAdmission admission.MappedSourceAdmission mapping.MappedIterationSetup admission.SourceAdmission correspondence.SerialLoopEvaluation base.LaunchInitialization affine.GridStride mapping.SerialElementwiseForm.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass.
From Kcert.Forms.loop_parallelize Require Import Rewrite Generated.
From Kcert.Forms.loop_vectorize Require Import Description Preparation Facts Invocation Reference.
Import ListNotations.
Open Scope Z_scope.

Theorem vector_one_dimensional_shape_exact : forall shape,
  vector_one_dimensional_shape shape=true ->
  shape=parallel_shape (dim_x (launch_grid shape)) (dim_x (launch_block shape)) /\
  0<dim_x (launch_grid shape) /\ 0<dim_x (launch_block shape).
Proof.
  intros [[gx gy gz] [bx block_y bz]] H;unfold vector_one_dimensional_shape in H;cbn in H|-*.
  repeat rewrite Bool.andb_true_iff in H;repeat rewrite Z.eqb_eq in H;repeat rewrite Z.ltb_lt in H.
  destruct H as [[[[[Egy Egz] Eby] Ebz] Hg] Hb];subst;repeat split;try reflexivity;assumption.
Qed.

Theorem prepared_vector_footprints : forall target source selector schema checked parameters
    (prepared:vector_preparation target source selector schema checked parameters),
  exists footprints,region_iteration_footprints (checked_parameters _ _ _ _ checked)
    (vector_original_induction (vector_mapped_data _ (vector_original_form _ _ _ _ _ _ prepared)))
    (vector_original_body (vector_mapped_data _ (vector_original_form _ _ _ _ _ _ prepared)))=Some footprints /\
    iteration_footprints_independent (checked_parameters _ _ _ _ checked) schema footprints.
Proof.
  intros target source selector schema checked parameters prepared.
  pose proof (vector_independence_checked _ _ _ _ _ _ prepared) as H.
  apply (analysis_check_sound _ iteration_independence_analysis) in H.
  destruct H as [footprints [Efoot Hsound]];exists footprints;split;[exact Efoot|exact Hsound].
Qed.
