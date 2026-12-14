(** * Registered [loop.reindex] (issue #1640).
    Integers [[mode; width; stride]]. Mode 0 ([split]) groups [width]
    consecutive iterations of an admitted serial loop with a source-derived
    constant stride: [i = lo + o*(width*stride) + j*stride], with a cleanup loop
    that runs no iteration when [width*stride] divides the trip count. Iterations
    run in their source order and the body is copied unchanged, so the step is
    exact ([bitwise/v1]) with no footprint premise. Mode 2 ([coalesce]) flattens
    a carry-free perfect nest, also in source order. Mode 1 ([interchange])
    swaps the loops of a carry-free perfect nest with a straight-line body.
    It reorders iterations, so its step is certified up to pointwise memory
    equivalence ([certify_reindex_equiv_step]) from the decidable footprint
    check of [InterchangeChecked.v] under the stage's input contract. Other
    modes refuse. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding StructuredIR StaticTypes NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory MemoryTotality FiniteMemory KernelArguments LaunchContext SerialInvocation.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import InputContract PassInterface.
From Kcert.Analyses Require Import admission.AdmissionCertificate admission.ArgumentAdmission admission.SourceAdmission
 admission.PreciseContextualAdmission contextual.ContextualAdmission
 rewrite.NormalizedSourceRewrite rewrite.AdmittedReplacement rewrite.AdmittedReplacementPath.
From Kcert.Framework Require Import SourcePass SourceLaunch SourceInputContract SourceAdmission SourceFamily SourceStepCheck
 SerialSourceReintake ForwardSerialStep.
From Kcert.Forms.loop_tile_serial Require Import Extension.
From Kcert.Forms.loop_reindex Require Import Rewrite Checked CoalesceRewrite CoalesceChecked InterchangeRewrite InterchangeChecked EquivStep.
Import ListNotations.
Open Scope string_scope.
Definition reindex_split_local_checker iw (fresh width:nat) (stride:Z) facts source candidate:
 option(admitted_instruction_rewrite iw(fun _=>True)facts source candidate).
Proof.
 destruct(certify_precise_contextual_instruction iw(fun _=>True)(serial_tile_primitive_checker iw)facts source)as[before|];[|exact None].
 destruct(certify_reindex_split_local iw(fun _=>True)facts fresh width stride(serial_tile_primitive_checker iw)source candidate)as[local|];[|exact None].
 exact(Some(admitted_local_replacement iw(fun _=>True)facts source candidate before
  (reindex_split_local_replacement _ _ _ _ _ _ _ _ local))).
Defined.
Definition reindex_coalesce_local_checker iw(fresh:nat)facts source candidate:
 option(admitted_instruction_rewrite iw(fun _=>True)facts source candidate).
Proof.
 destruct(certify_precise_contextual_instruction iw(fun _=>True)(serial_tile_primitive_checker iw)facts source)as[before|];[|exact None].
 destruct(certify_reindex_coalesce_local iw(fun _=>True)facts fresh(serial_tile_primitive_checker iw)source candidate)as[local|];[|exact None].
 exact(Some(admitted_local_replacement iw(fun _=>True)facts source candidate before
  (reindex_coalesce_local_replacement _ _ _ _ _ _ local))).
Defined.
(** A strict serial step from any exact local [loop.reindex] checker. *)
Definition certify_reindex_local_step target source selector schema
 (checked:checked_source_stage target source selector schema)(path:list nat)
 (local:forall facts source candidate,option(admitted_instruction_rewrite(source_contract_index target)(fun _=>True)facts source candidate))
 (next:normalized_module):
 option(source_step target source selector schema checked).
Proof.
 destruct checked as[serial|launched];[|exact None].
 refine(certify_forward_serial_step target source selector schema serial next(fun after=>_)).
 destruct(list_equalb parameter_pair_eqb(checked_parameters _ _ _ _(SerialSourceStage serial))
  (checked_parameters _ _ _ _(SerialSourceStage after)))eqn:Parameters;[|exact None].
 apply(list_equalb_spec _ _ parameter_pair_eqb_spec)in Parameters.
 pose(execution:=plan_execution _ _ _ _(serial_source_plan _ _ _ _ serial)).
 destruct(certify_admitted_replacement_path(source_contract_index target)(fun _=>True)
  (serial_tile_primitive_checker(source_contract_index target))
  local
  ReturnExit(source_initial_facts _ _ _ _ _ execution)[]path
  (checked_body _ _ _ _(SerialSourceStage serial))(checked_body _ _ _ _(SerialSourceStage after)))as[refinement|];[|exact None].
 apply Some;intros values entries arguments fuel final Contract Arguments Original.
 assert(Context:check_execution_context(source_contract_index target)
  (PhysicalContext(baseline_launch(selected_contract target))serial_launch_context)=Returned tt).
 { destruct fuel;cbn[eval_region_in_context]in Original;
   destruct(check_execution_context _ _)as[[]|r| |r|r]eqn:CheckedContext;cbn[bind_execution]in Original;try discriminate;reflexivity. }
 pose(candidate:=plan_execution _ _ _ _(serial_source_plan _ _ _ _ after)).
 assert(CandidateContract:input_contract_valid(source_contract_index target)(source_contract_memory target)
  (map snd(checked_parameters _ _ _ _(SerialSourceStage after)))schema values entries).
 { rewrite<-Parameters;exact Contract. }
 assert(CandidateArguments:attach_arguments(checked_parameters _ _ _ _(SerialSourceStage after))values=Returned arguments).
 { rewrite<-Parameters;exact Arguments. }
 destruct(source_execution_total _ _ _ _ _ candidate _ _ _ _ CandidateContract CandidateArguments Context)
 as[other[Candidate Initialized]].
 exists(source_execution_fuel _ _ _ _ _ candidate).
 destruct(rewrite_region_joint _ _ _ _ _ _ _ refinement(source_contract_memory target)
  (PhysicalContext(baseline_launch(selected_contract target))serial_launch_context)
  (listed_memory entries)(argument_environment arguments)(listed_memory entries)
  fuel(source_execution_fuel _ _ _ _ _ candidate)[]final[]other I Context
  ltac:(eapply generated_argument_environment;[exact Contract|exact Arguments|apply source_facts_generated])
  (memory_initialized_extension_refl _)Original Candidate)as[Same Memory].
 subst other;exact Candidate.
Defined.
Definition certify_reindex_split_step target source selector schema
 (checked:checked_source_stage target source selector schema)(path:list nat)(fresh width:nat)(stride:Z)(next:normalized_module):=
 certify_reindex_local_step target source selector schema checked path
  (reindex_split_local_checker(source_contract_index target)fresh width stride)next.
Definition certify_reindex_coalesce_step target source selector schema
 (checked:checked_source_stage target source selector schema)(path:list nat)(fresh:nat)(next:normalized_module):=
 certify_reindex_local_step target source selector schema checked path
  (reindex_coalesce_local_checker(source_contract_index target)fresh)next.
Definition certify_reindex_interchange_step target source selector schema
 (checked:checked_source_stage target source selector schema)(path:list nat)(fresh:nat)(next:normalized_module):=
 certify_reindex_equiv_step target source selector schema checked path
  (fun parameters=>reindex_interchange_local_checker(source_contract_index target)parameters schema fresh)next.
Definition checked_reindex_extension target source selector schema checked parameters:=
 match parameter_integers parameters,serial_tile_fresh_base source with
 |[0%Z;width;stride],Some fresh=>match reindex_split_source parameters source with
  |Some next=>certify_reindex_split_step target source selector schema checked(parameter_sites parameters)fresh(Z.to_nat width)stride next
  |None=>None end
 |[1%Z],Some fresh=>match reindex_interchange_source parameters source with
  |Some next=>certify_reindex_interchange_step target source selector schema checked(parameter_sites parameters)fresh next
  |None=>None end
 |[2%Z],Some fresh=>match reindex_coalesce_source parameters source with
  |Some next=>certify_reindex_coalesce_step target source selector schema checked(parameter_sites parameters)fresh next
  |None=>None end
 |_,_=>None end.
Definition reindex_extension target selector schema:source_extension target selector schema:=
 {|source_extension_name:="loop.reindex";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
 source_extension_apply:=fun source checked parameters=>checked_reindex_extension _ _ _ _ checked parameters|}.
