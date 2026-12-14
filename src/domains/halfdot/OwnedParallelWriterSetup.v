(** Finite source-parent setup checks initialize output-index provenance. The
    proof uses the actual attributed entry and actual pure setup execution. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith NArith.NArith.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep KernelArguments StaticAttributions.
From Kcert.Analyses Require Import prefix.PurePrefix prefix.PrefixExecution readonly.ReadonlyPrefixReadSetTransport execution.StructuredEquality correspondence.SourcePrefixAffine memory.IndexProvenance execution.RuntimeResultReadFrames.
From Kcert.Analyses Require Import prefix.PurePrefixHistory.
From Kcert.Analyses Require Import execution.ParallelCoordinateExecution.
From Kcert.Analyses Require Import correspondence.CanonicalParallelParentAgreement.
From Kcert.Domains.halfdot Require Import CanonicalParallelOutputAddress.
From Kcert.Analyses Require Import correspondence.SourceIndexWriterControl.
From Kcert.Domains.halfdot Require Import CanonicalParallelStoreProvenance.
From Kcert.Domains.halfdot Require Import OutputWriterSetupBridge.
Import ListNotations.
Record checked_owned_parallel_writer_setup declarations (parameters:list(nat*runtime_type)) setup following source_root row row_setup column dot extra index left right pitch:={
 owned_writer_setup_syntax:setup=canonical_parallel_parent_prefix source_root row row_setup column dot++extra;
 owned_writer_source_root_pure:forallb pure_prefix_instruction source_root=true;
 owned_writer_source_row_setup_pure:forallb pure_prefix_instruction row_setup=true;
 owned_writer_setup_pure:forallb pure_prefix_instruction setup=true;
 owned_writer_parameter_fresh:~In index(map fst parameters);
 owned_writer_attribution_fresh:~In index(map attribution_identity declarations);
 owned_writer_setup_fresh:~In index(runtime_prefix_result_ids setup);
 owned_writer_certificate:checked_parallel_output_writer
  (canonical_parallel_parent_affine_facts source_root row row_setup column dot)
  (fold_right RegionDo following extra)index left right pitch
}.
Definition owned_writer_ids_absentb index ids:=negb(existsb(Nat.eqb index)ids).
Theorem owned_writer_ids_absentb_sound:forall index ids,owned_writer_ids_absentb index ids=true->~In index ids.
Proof.
 intros index ids Checked Member;unfold owned_writer_ids_absentb in Checked;apply negb_true_iff in Checked.
 assert(existsb(Nat.eqb index)ids=true)by(apply existsb_exists;exists index;split;[exact Member|apply Nat.eqb_refl]);congruence.
Qed.
Definition certify_owned_parallel_writer_setup declarations (parameters:list(nat*runtime_type)) setup following source_root row row_setup column dot extra index left right pitch:
 option(checked_owned_parallel_writer_setup declarations parameters setup following source_root row row_setup column dot extra index left right pitch).
Proof.
 destruct(list_eq_dec structured_instruction_eq_dec setup(canonical_parallel_parent_prefix source_root row row_setup column dot++extra))as[Syntax|Different];[|exact None].
 destruct(forallb pure_prefix_instruction source_root)eqn:RootPure;[|exact None].
 destruct(forallb pure_prefix_instruction row_setup)eqn:RowPure;[|exact None].
 destruct(forallb pure_prefix_instruction setup)eqn:Pure;[|exact None].
 destruct(owned_writer_ids_absentb index(map fst parameters))eqn:ParameterFresh;[|exact None].
 destruct(owned_writer_ids_absentb index(map attribution_identity declarations))eqn:Attribution;[|exact None].
 destruct(owned_writer_ids_absentb index(runtime_prefix_result_ids setup))eqn:Setup;[|exact None].
 destruct(certify_parallel_output_writer(canonical_parallel_parent_affine_facts source_root row row_setup column dot)
 (fold_right RegionDo following extra)index left right pitch)as[writer|];[|exact None].
 exact(Some{|owned_writer_setup_syntax:=Syntax;owned_writer_source_root_pure:=RootPure;owned_writer_source_row_setup_pure:=RowPure;
 owned_writer_setup_pure:=Pure;owned_writer_parameter_fresh:=owned_writer_ids_absentb_sound _ _ ParameterFresh;
 owned_writer_attribution_fresh:=owned_writer_ids_absentb_sound _ _ Attribution;owned_writer_setup_fresh:=owned_writer_ids_absentb_sound _ _ Setup;owned_writer_certificate:=writer|}).
Defined.
Theorem owned_writer_setup_actual_boundary:forall declarations parameters setup following source_root row row_setup column dot extra index left right pitch
 (checked:checked_owned_parallel_writer_setup declarations parameters setup following source_root row row_setup column dot extra index left right pitch)
 iw(cfg:byte_memory_config)limits physical values arguments instances origin env(memory:byte_memory),
 attach_arguments parameters values=Returned arguments->
 bind_attributions(argument_environment arguments)declarations instances(physical_access_context physical)=Returned origin->
 check_execution_context iw(PhysicalContext limits physical)=Returned tt->
 eval_pure_prefix iw(PhysicalContext limits physical)setup origin=Returned env->
 index_writer_control_frame iw index left right
 (pitch*gpu_identity_value physical GpuBlockId AxisY)(gpu_identity_value physical GpuBlockId AxisX)
 (fold_right RegionDo following extra)(initial_thread_control following env).
Proof.
 intros declarations parameters setup following source_root row row_setup column dot extra index left right pitch checked iw cfg limits physical values arguments instances origin env memory Attached Bound Context History.
 set(parent:=canonical_parallel_parent_prefix source_root row row_setup column dot).
 assert(PureParent:forallb pure_prefix_instruction parent=true).
 { pose proof(owned_writer_setup_pure _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked)as Pure.
   rewrite(owned_writer_setup_syntax _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked),forallb_app in Pure;exact(proj1(proj1(andb_true_iff _ _)Pure)). }
 assert(PureExtra:forallb pure_prefix_instruction extra=true).
 { pose proof(owned_writer_setup_pure _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked)as Pure.
   rewrite(owned_writer_setup_syntax _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked),forallb_app in Pure;exact(proj2(proj1(andb_true_iff _ _)Pure)). }
 rewrite(owned_writer_setup_syntax _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked),pure_prefix_append in History;fold parent in History.
 destruct(eval_pure_prefix iw(PhysicalContext limits physical)parent origin)as[at_parent|reason| |reason|reason]eqn:Parent;
 cbn[bind_execution]in History;try discriminate.
 assert(ParentRun:eval_instruction_prefix(length parent+0)iw cfg(PhysicalContext limits physical)parent origin memory=Returned(0%nat,(at_parent,memory))).
 { eapply pure_prefix_history_actual_prefix;[exact PureParent|exact Context|exact Parent]. }
 assert(ExtraRun:eval_instruction_prefix(length extra+0)iw cfg(PhysicalContext limits physical)extra at_parent memory=Returned(0%nat,(env,memory))).
 { eapply pure_prefix_history_actual_prefix;[exact PureExtra|exact Context|exact History]. }
 assert(FreshParent:~In index(runtime_prefix_result_ids parent)).
 { intro Member;apply(owned_writer_setup_fresh _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked).
   rewrite(owned_writer_setup_syntax _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked);unfold runtime_prefix_result_ids;rewrite flat_map_app;apply in_or_app;left;exact Member. }
 assert(FreshExtra:~In index(runtime_prefix_result_ids extra)).
 { intro Member;apply(owned_writer_setup_fresh _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked).
   rewrite(owned_writer_setup_syntax _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked);unfold runtime_prefix_result_ids;rewrite flat_map_app;apply in_or_app;right;exact Member. }
 assert(Absent:at_parent index=None).
 { eapply actual_attributed_prefix_index_absent with(context:=PhysicalContext limits physical)(instances:=instances)(first:=origin);[exact Attached|exact(owned_writer_parameter_fresh _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked)|
   exact(owned_writer_attribution_fresh _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked)|exact FreshParent|exact Bound|exact ParentRun]. }
 eapply(certified_source_parent_extra_setup_writer_control iw physical _ _ _ _ _ _ (owned_writer_certificate _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked));
 [|exact Absent|reflexivity|exact FreshExtra|exact ExtraRun].
 eapply actual_canonical_parallel_parent_affine;
 [exact(owned_writer_source_root_pure _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked)|
 exact(owned_writer_source_row_setup_pure _ _ _ _ _ _ _ _ _ _ _ _ _ _ checked)|exact Context|exact ParentRun].
Qed.
