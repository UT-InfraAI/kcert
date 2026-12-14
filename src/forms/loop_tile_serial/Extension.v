(** * Registered exact K tiling for ordinary admitted serial sources.
    No arithmetic expression is recognized or reassociated. The existing
    ordered tile law copies the actual typed body in its original order. *)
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
From Kcert.Forms.loop_tile_ordered Require Import Rewrite Checked.
Import ListNotations.
Open Scope string_scope.
Definition serial_tile_primitive_checker iw facts instruction:
 option(contextual_instruction_admission iw(fun _=>True)facts instruction):=
 match certify_registered_instruction default_admission_rules iw facts instruction with
 |Some checked=>Some(lift_instruction_admission iw(fun _=>True)facts instruction checked)|None=>None end.
Definition serial_tile_local_checker iw (fresh width:nat) (stride:Z) facts source candidate:
 option(admitted_instruction_rewrite iw(fun _=>True)facts source candidate).
Proof.
 destruct(certify_precise_contextual_instruction iw(fun _=>True)(serial_tile_primitive_checker iw)facts source)as[before|];[|exact None].
 destruct(certify_ordered_tile_local iw(fun _=>True)facts fresh width stride(serial_tile_primitive_checker iw)source candidate)as[local|];[|exact None].
 exact(Some(admitted_local_replacement iw(fun _=>True)facts source candidate before
  (ordered_tile_local_replacement _ _ _ _ _ _ _ _ local))).
Defined.
Definition serial_tile_fresh_base source:option nat:=match module_items source with
 |[GpuModuleItem gpu]=>match gpu_module_functions gpu with
 |[function]=>Some(normalized_rewrite_fresh_base function)|_=>None end|_=>None end.
Definition certify_serial_tile_step target source selector schema
 (checked:checked_source_stage target source selector schema)(path:list nat)(fresh width:nat)(stride:Z)(next:normalized_module):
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
  (serial_tile_local_checker(source_contract_index target)fresh width stride)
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
Definition checked_serial_tile_extension target source selector schema checked parameters:=
 match parameter_integers parameters,ordered_tile_source parameters source,serial_tile_fresh_base source with
 |[width;stride],Some next,Some fresh=>certify_serial_tile_step target source selector schema checked
  (parameter_sites parameters)fresh(Z.to_nat width)stride next
 |_,_,_=>None end.
Definition serial_tile_extension target selector schema:source_extension target selector schema:=
 {|source_extension_name:="loop.tile_serial";source_extension_version:=1;source_extension_stage:=NormalizedGpuStage;
 source_extension_apply:=fun source checked parameters=>checked_serial_tile_extension _ _ _ _ checked parameters|}.
