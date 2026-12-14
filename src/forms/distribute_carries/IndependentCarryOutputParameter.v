(** A successful coordinate proposal identifies the original FP16 output
    parameter position. The source's actual fresh bindings keep every caller
    parameter at the reached carry parent. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR StaticTypes ExecutionOutcome NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding KernelArguments NormalizedInvocation LaunchContext Memref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Analyses.execution Require Import IterationControl IterationFootprints.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import StructuredBindingFrame.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Analyses.memory Require Import RankOneAccess.
From Kcert.Analyses.base Require Import ContractArguments.
From Kcert.Framework Require Import SourceApi SourceFamily SourceAdmission SourceInputContract.
From Kcert.Forms.distribute_carries Require Import IndependentCarrySourceSite IndependentCarrySourceFocus IndependentCarrySourceExecution IndependentCarrySourceParents IndependentCarryCandidateCoordinates IndependentCarryReduction IndependentCarryCandidate.
From Kcert.Domains.halfdot Require Import OriginalParallelSyntax ReadonlyOutputPhase SerialOutputFoldSourceFocus.
Import ListNotations.

From Kcert.Analyses.collective Require Import OwnedOutputProfile.
Section OutputProfile.
Context {output_profile:owned_output_profile}.
Lemma independent_output_parameter_offset:forall parameters output extent start position,
 independent_output_parameter parameters output extent start=Some position->exists offset,
 position=(start+offset)%nat/\nth_error parameters offset=Some(output,FloatingMemrefType owned_output_format(rank_one_constraints owned_output_storage extent)).
Proof.
 induction parameters as[|[id ty]following IH];intros output extent start position Found;[discriminate|].
 cbn[independent_output_parameter]in Found.
 destruct(Nat.eqb id output)eqn:Same.
 - apply Nat.eqb_eq in Same;subst id.
   destruct(runtime_type_eqb ty(FloatingMemrefType owned_output_format(rank_one_constraints owned_output_storage extent)))eqn:TypeCheck;[|discriminate].
   apply runtime_type_eqb_spec in TypeCheck;subst ty;injection Found as <-.
   exists 0%nat;split;[lia|reflexivity].
 - destruct(IH _ _ _ _ Found)as[offset[Position At]].
   exists(S offset);split;[lia|exact At].
Qed.

Theorem independent_output_parameter_at:forall parameters output extent position,
 independent_output_parameter parameters output extent 0=Some position->
 nth_error parameters position=Some(output,FloatingMemrefType owned_output_format(rank_one_constraints owned_output_storage extent)).
Proof.
 intros parameters output extent position Found.
 destruct(independent_output_parameter_offset _ _ _ _ _ Found)as[offset[Position At]].
 cbn in Position;subst position;exact At.
Qed.

Theorem independent_candidate_output_parameter:forall target session bound rows columns
 (site:checked_independent_carry_source target session bound rows columns)syntax reduction coordinates,
 propose_independent_candidate_coordinates target session bound rows columns site syntax reduction=Some coordinates->
 nth_error(decoded_function_parameters(carry_current_kernel target session))(readonly_output_position coordinates)=
 Some(independent_reduction_view reduction,FloatingMemrefType owned_output_format(rank_one_constraints owned_output_storage(rows*columns))).
Proof.
 intros target session bound rows columns site syntax reduction coordinates Origin.
 unfold propose_independent_candidate_coordinates in Origin.
 destruct(independent_reduction_indices reduction)as[|index indices];[discriminate|];destruct indices;[|discriminate].
 destruct(parallel_writer_operands index(independent_reduction_prefix reduction))as[[left right]|];[|discriminate].
 destruct(independent_output_parameter _ _ _ _)as[position|]eqn:Position;[|discriminate].
 injection Origin as <-;eapply independent_output_parameter_at;exact Position.
Qed.

Theorem independent_source_original_parameters:forall target session bound rows columns site input
 (focus:independent_source_focus target session bound rows columns site input),
 parameter_environment(decoded_function_parameters(carry_current_kernel target session))(input_values input)
   (argument_environment(independent_source_arguments _ _ _ _ _ _ _ focus)).
Proof.
 intros target session bound rows columns site input focus.
 destruct(serial_kernel_check_sound _ _(serial_source_checked _ _ _ _(session_admission _ session)))as[_[Unique Rest]].
 eapply attached_parameter_environment;[exact Unique|exact(independent_source_attached _ _ _ _ _ _ _ focus)].
Qed.

Theorem independent_source_carry_parent_parameters:forall target session bound rows columns site input
 (focus:independent_source_focus target session bound rows columns site input)row column_entry local fuel remaining parent final,
 In row(independent_source_foci _ _ _ _ _ _ _ focus)->In column_entry(focused_source_column_entries row)->
 bind_runtime_values(focused_source_setup_environment row)[independent_candidate_column target session bound rows columns site]
   [ScalarBinding(make_bits(source_contract_index target)Index(source_entry_index column_entry))]=Returned local->
 eval_instruction_prefix fuel(source_contract_index target)(source_contract_memory target)(carry_serial_context target)
   (independent_candidate_prefix target session bound rows columns site)local(source_entry_before column_entry)=Returned(remaining,(parent,final))->
 parameter_environment(decoded_function_parameters(carry_current_kernel target session))(input_values input)parent.
Proof.
 intros target session bound rows columns site input focus row column_entry local fuel remaining parent final Row Column Bound Prefix.
 eapply parameter_environment_preserved;[|eapply independent_source_original_parameters;exact focus].
 intros id value Known;eapply independent_source_root_binding_at_parent;[exact Row|exact Column|exact Bound|exact Prefix|].
 eapply instruction_prefix_preserves_existing;[exact(independent_source_prefix _ _ _ _ _ _ _ focus)|exact Known].
Qed.

Theorem independent_source_output_argument:forall target session bound rows columns site source
 (front:checked_independent_candidate_front target session bound rows columns site source)input
 (focus:independent_source_focus target session bound rows columns site input),
 serial_source_contract _ _ _ _(session_admission _ session)input->exists view,
 argument_view(input_values input)(readonly_output_position(independent_front_coordinates _ _ _ _ _ _ _ front))=Some view/\
 argument_environment(independent_source_arguments _ _ _ _ _ _ _ focus)
   (independent_reduction_view(independent_front_reduction _ _ _ _ _ _ _ front))=Some(FloatingMemrefBinding owned_output_format view)/\
 view_element view=owned_output_storage/\view_space view=GlobalSpace/\view_offset view=0%Z/\
 view_extents view=[(rows*columns)%Z]/\view_strides view=[1%Z].
Proof.
 intros target session bound rows columns site source front input focus Caller.
 pose proof(independent_candidate_output_parameter target session bound rows columns site _ _ _
   (independent_front_coordinate_origin _ _ _ _ _ _ _ front))as OutputParameter.
 pose proof(independent_source_original_parameters target session bound rows columns site input focus)as Parameters.
 destruct(Parameters _ _ _ OutputParameter)as[value[Value Binding]].
 destruct Caller as[values[entries[Input[Contract Globals]]]];subst input.
 change(input_contract_valid(source_contract_index target)(source_contract_memory target)
   (map snd(decoded_function_parameters(carry_current_kernel target session)))(session_schema _ session)values entries)in Contract.
 assert(OutputType:nth_error(map snd(decoded_function_parameters(carry_current_kernel target session)))
   (readonly_output_position(independent_front_coordinates _ _ _ _ _ _ _ front))=
   Some(FloatingMemrefType owned_output_format(rank_one_constraints owned_output_storage(rows*columns)))).
 { rewrite nth_error_map,OutputParameter;reflexivity. }
 destruct(input_contract_rank_one_floating_view _ _ _ _ _ _ _ _ _ _ _ Contract OutputType Value)
   as[view[allocation[Same[Argument[Present[Live[Global[Admit[Element[Space[Offset[Extents[Strides Typed]]]]]]]]]]]]].
 subst value;exists view;repeat split;assumption.
Qed.

Theorem independent_candidate_input_scope:forall target session bound rows columns
 (site:checked_independent_carry_source target session bound rows columns)syntax reduction coordinates,
 propose_independent_candidate_coordinates target session bound rows columns site syntax reduction=Some coordinates->
 readonly_output_input_scope coordinates=independent_candidate_inputs target session.
Proof.
 intros target session bound rows columns site syntax reduction coordinates Origin.
 unfold propose_independent_candidate_coordinates in Origin.
 destruct(independent_reduction_indices reduction)as[|index indices];[discriminate|];destruct indices;[|discriminate].
 destruct(parallel_writer_operands index(independent_reduction_prefix reduction))as[[left right]|];[|discriminate].
 destruct(independent_output_parameter _ _ _ _)as[position|];[|discriminate].
 injection Origin as <-;reflexivity.
Qed.


End OutputProfile.
