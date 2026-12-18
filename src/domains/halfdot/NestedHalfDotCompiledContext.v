(** Compiled numerical contexts derived from admitted original execution.
    The input contract remains unchanged. Numerical data is produced by the
    original operand observer; neither requests nor callers provide witnesses. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics RuntimeBinding RuntimeTypes RuntimeStructured StructuredIR ExecutionOutcome
 NormalizedStructured NormalizedDeclarations FloatingValue FloatingOps FloatingCompute.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory KernelArguments Memref LaunchContext NormalizedInvocation.
From Kcert.Spec.problem Require Import FloatingObservation NumericalProfiles InputContract.
From Kcert.Analyses Require Import halfdot.HalfDotLoopCoverage halfdot.HalfDotNumericalTrace halfdot.HalfDotSourceContextTrace mapping.SerialRectangularForm mapping.SerialOutputFoldForm halfdot.SerialOutputFoldSourceFocus prefix.PrefixExecution correspondence.SourcePrefixAffine mapping.OutputFoldAccess affine.AffineAccessFootprints memory.IndexProvenance correspondence.OriginalSourceControls.
From Kcert.Framework Require Import SourceInputContract SourceAdmission SourceFamily SourceLaunch SourceApi SourceNumericalPolicy NumericalBudgetRecipe SourceNumericalContext.
From Kcert.Domains.halfdot Require Import HalfDotSourceNumericalContext RectangularSourceSlots SerialOutputFoldSourceFocus NestedHalfDotSourceFocus NestedHalfDotSourceSlots NestedHalfDotSourceAdmission NestedHalfDotContextObserver NestedHalfDotContextStores.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition nested_source_context_descriptor {source iw selector bound}(site:checked_nested_original_half_dot_site source iw selector bound):=
 {|context_descriptor_name:="original-nested-half-dot";context_descriptor_version:=1;
   context_descriptor_dot_path:=nested_original_half_dot_path site;
   context_descriptor_finite_path:=List.app(nested_original_half_dot_path site)[0%nat]|}.
Definition nested_context_slot_eqb first second:=
 floating_format_eqb(output_format first)(output_format second)&&
 Nat.eqb(output_allocation first)(output_allocation second)&&Z.eqb(output_offset first)(output_offset second).
Theorem nested_context_slot_eqb_spec:forall first second,nested_context_slot_eqb first second=true<->first=second.
Proof.
 intros[format allocation offset][format' allocation' offset'];unfold nested_context_slot_eqb;cbn.
 rewrite !andb_true_iff,floating_format_eqb_spec,Nat.eqb_eq,Z.eqb_eq;split;[intros[[-> ->]->];reflexivity|intros Equal;inversion Equal;auto].
Qed.
Fixpoint find_nested_source_observation slot observations:=match observations with
 |[]=>None|first::following=>if nested_context_slot_eqb slot(nested_observation_slot first)then Some first
   else find_nested_source_observation slot following end.
Theorem find_nested_source_observation_complete:forall slot observations,
 In slot(map nested_observation_slot observations)->exists observation,
 find_nested_source_observation slot observations=Some observation /\In observation observations /\nested_observation_slot observation=slot.
Proof.
 intros slot observations;induction observations as[|first following IH];cbn;intros Member;[contradiction|].
 destruct(nested_context_slot_eqb slot(nested_observation_slot first))eqn:Equal.
 - apply nested_context_slot_eqb_spec in Equal;exists first;split;[reflexivity|];split;[left;reflexivity|symmetry;exact Equal].
 - destruct Member as[EqualSlot|Member].
   + assert(nested_context_slot_eqb slot(nested_observation_slot first)=true)by(apply nested_context_slot_eqb_spec;symmetry;exact EqualSlot);congruence.
   + destruct(IH Member)as[observation[Found[Included Slot]]];exists observation;split;[exact Found|];split;[right;exact Included|exact Slot].
Qed.

Definition nested_compiled_context_relations target source selector schema bound checked site controls:source_numerical_context_relations:=
 {|context_output_fact:=fun original input slot=>original=source /\
     nested_context_reached_store target source selector schema bound checked site controls input slot /\exists observation,
     nested_original_observation_fact target source selector schema bound checked site controls input observation /\nested_observation_slot observation=slot;
   context_dot_fact:=fun original input slot path count norm=>original=source /\path=nested_original_half_dot_path site /\
     exists observation terms,nested_original_observation_fact target source selector schema bound checked site controls input observation /\
       nested_observation_slot observation=slot /\source_half_dot_terms(nested_observation_samples observation)=Some terms /\
       count=List.length(nested_observation_samples observation) /\norm=half_dot_term_norm terms;
   context_guard_fact:=fun original input slot path flag=>original=source /\
     path=List.app(nested_original_half_dot_path site)[0%nat] /\
     exists observation,nested_original_observation_fact target source selector schema bound checked site controls input observation /\
       nested_observation_slot observation=slot /\flag=source_half_dot_finiteb(nested_observation_samples observation)|}.
Definition compiled_nested_context_slots target source selector schema bound checked site input:=
 match observe_admitted_nested_source target source selector schema bound checked site input with
 |Returned observations=>map nested_observation_slot observations|_=>[]end.
Definition compiled_nested_context_of target source selector schema bound checked site input slot:=
 match observe_admitted_nested_source target source selector schema bound checked site input with
 |Returned observations=>match find_nested_source_observation slot observations with
   |Some observation=>project_original_half_dot_recipe_context source(nested_source_context_descriptor site)(nested_observation_samples observation)
   |None=>project_original_half_dot_recipe_context source(nested_source_context_descriptor site)[]end
 |_=>project_original_half_dot_recipe_context source(nested_source_context_descriptor site)[]end.

Theorem project_nested_observation_meaning:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input observation slot,
 nested_original_observation_fact target source selector schema bound checked site controls input observation->
 nested_observation_slot observation=slot->
 source_indexed_recipe_context source(source_context_meaning(nested_compiled_context_relations target source selector schema bound checked site controls))
   input slot(project_original_half_dot_recipe_context source(nested_source_context_descriptor site)(nested_observation_samples observation)).
Proof.
 intros target source selector schema bound checked site controls stores input observation slot Actual Slot.
 split;[reflexivity|]. unfold source_context_meaning;split.
 - cbn[nested_compiled_context_relations];split;[reflexivity|]. split.
   + rewrite <-Slot;eapply nested_original_observation_store_meaning;[exact stores|exact Actual].
   + exists observation;auto.
 - split.
   + intros path count norm Lookup.
     cbn[project_original_half_dot_recipe_context recipe_context_dots]in Lookup;unfold source_half_dot_norm in Lookup.
     destruct(source_half_dot_terms(nested_observation_samples observation))as[terms|]eqn:Terms;
       cbn[option_map recipe_lookup]in Lookup;[|discriminate].
     destruct(recipe_path_eqb path(context_descriptor_dot_path(nested_source_context_descriptor site)))eqn:Path;[|discriminate].
     inversion Lookup;subst count norm;apply recipe_path_eqb_spec in Path.
     cbn[nested_compiled_context_relations];split;[reflexivity|]. split;[exact Path|].
     exists observation,terms;split;[exact Actual|];split;[exact Slot|];split;[exact Terms|];split;reflexivity.
   + intros path flag Lookup.
     cbn[project_original_half_dot_recipe_context recipe_context_guards recipe_lookup]in Lookup.
     destruct(recipe_path_eqb path(context_descriptor_finite_path(nested_source_context_descriptor site)))eqn:Path;[|discriminate].
     inversion Lookup;subst flag;apply recipe_path_eqb_spec in Path.
     cbn[nested_compiled_context_relations];split;[reflexivity|]. split;[exact Path|]. exists observation;split;[exact Actual|];split;[exact Slot|reflexivity].
Qed.
Theorem compiled_nested_context_indexed:forall target source selector schema bound checked site controls
 (stores:checked_nested_context_stores target source selector schema bound checked site controls)input slot,
 serial_source_contract target source selector schema checked input->
 In slot(compiled_nested_context_slots target source selector schema bound checked site input)->
 source_indexed_recipe_context source(source_context_meaning(nested_compiled_context_relations target source selector schema bound checked site controls))
   input slot(compiled_nested_context_of target source selector schema bound checked site input slot).
Proof.
 intros target source selector schema bound checked site controls stores input slot Caller Slot.
 destruct(observe_admitted_nested_source_complete _ _ _ _ _ checked site controls input Caller)as[observations[Observed[Facts Rest]]].
 unfold compiled_nested_context_slots in Slot;rewrite Observed in Slot.
 destruct(find_nested_source_observation_complete _ _ Slot)as[observation[Found[Included Address]]].
 unfold compiled_nested_context_of;rewrite Observed,Found.
 eapply project_nested_observation_meaning;[exact stores|rewrite Forall_forall in Facts;apply Facts;exact Included|exact Address].
Qed.
Theorem compiled_nested_context_ready:forall target source selector schema bound checked site input slot policy,
 source_context_policy_supportedb policy=true->
 source_context_policy_readyb policy(nested_source_context_descriptor site)(compiled_nested_context_of target source selector schema bound checked site input slot)=true.
Proof.
 intros target source selector schema bound checked site input slot[|profile| |]Supported;[reflexivity| |discriminate|discriminate].
 unfold compiled_nested_context_of.
 destruct(observe_admitted_nested_source target source selector schema bound checked site input)as[observations|reason| |reason|reason];
   try apply project_original_half_dot_policy_ready.
 destruct(find_nested_source_observation slot observations);apply project_original_half_dot_policy_ready.
Qed.
Theorem compiled_nested_context_slots_complete:forall target source selector schema bound checked site controls input,
 serial_source_contract target source selector schema checked input->
 exists focus:admitted_nested_source_focus target source selector schema bound checked site controls input,
 compiled_nested_context_slots target source selector schema bound checked site input=admitted_nested_active_slots focus /\
 NoDup(compiled_nested_context_slots target source selector schema bound checked site input).
Proof.
 intros target source selector schema bound checked site controls input Caller.
 destruct(observe_admitted_nested_source_complete _ _ _ _ _ checked site controls input Caller)as[observations[Observed[Facts[Unique[focus Slots]]]]].
 exists focus;unfold compiled_nested_context_slots;rewrite Observed;auto.
Qed.

Definition compiled_admitted_nested_numerical_context target(session:source_session target)bound
 (site:checked_nested_original_half_dot_site(session_original _ session)(source_contract_index target)(session_selector _ session)bound)
 (controls:checked_admitted_nested_controls target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
   (session_admission _ session)site)
 (stores:checked_nested_context_stores target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
   (session_admission _ session)site controls)
 (policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session))
 (Supported:source_context_policy_supportedb(bound_numerical_policy _ _ _ _ _ policy)=true):
 source_numerical_context target session policy(nested_compiled_context_relations target(session_original _ session)(session_selector _ session)
   (session_schema _ session)bound(session_admission _ session)site controls).
Proof.
 refine{|source_context_descriptor:=nested_source_context_descriptor site;
   source_context_order:=config_byte_order(source_contract_memory target);
   source_context_slots:=compiled_nested_context_slots target(session_original _ session)(session_selector _ session)(session_schema _ session)bound(session_admission _ session)site;
   source_context_of:=compiled_nested_context_of target(session_original _ session)(session_selector _ session)(session_schema _ session)bound(session_admission _ session)site;
   source_context_premise:=fun _=>True;
   source_context_policy_supported:=Supported|}.
 - intros input slot Caller Slot;eapply compiled_nested_context_indexed;[exact stores|exact Caller|exact Slot].
 - intros input slot Caller Slot;apply compiled_nested_context_ready;exact Supported.
Defined.
Definition certify_admitted_nested_numerical_context target(session:source_session target)bound site controls stores policy:=
 match Bool.bool_dec(source_context_policy_supportedb(bound_numerical_policy _ _ _ _ _ policy))true with
 |left Supported=>Some(compiled_admitted_nested_numerical_context target session bound site controls stores policy Supported)
 |right _=>None end.

Theorem nested_compiled_output_has_actual_store:forall target source selector schema bound checked site controls original input slot,
 context_output_fact(nested_compiled_context_relations target source selector schema bound checked site controls)original input slot->
 original=source /\nested_context_reached_store target source selector schema bound checked site controls input slot.
Proof. intros target source selector schema bound checked site controls original input slot[Original[Store Rest]];auto. Qed.
Theorem nested_compiled_dot_actual_count_and_norm:forall target source selector schema bound checked site controls original input slot path count norm,
 context_dot_fact(nested_compiled_context_relations target source selector schema bound checked site controls)original input slot path count norm->
 Z.of_nat count<scalar_half(source_contract_index target)Index /\0<=norm.
Proof.
 intros target source selector schema bound checked site controls original input slot path count norm
   [Original[Path[observation[terms[Actual[Slot[Terms[Count Norm]]]]]]]].
 destruct Actual as[focus[row[column[Row[Column At]]]]].
 destruct At as[local[Binding[frame[Upper[View[Samples[ActualCount Rest]]]]]]].
 split.
 - rewrite Count;change(Z.of_nat(source_half_dot_count(nested_observation_samples observation))<scalar_half(source_contract_index target)Index).
   rewrite ActualCount,Z2Nat.id by (pose proof(ordinary_source_count_eligible focus);lia).
   exact(proj2(ordinary_source_count_eligible focus)).
 - rewrite Norm;apply half_dot_term_norm_nonnegative.
Qed.
Theorem compiled_admitted_context_slot_coverage:forall target(session:source_session target)bound site controls stores policy Supported input,
 source_stage_callers _ _ _ _(SerialSourceStage(session_admission _ session))input->
 exists focus:admitted_nested_source_focus target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
   (session_admission _ session)site controls input,
 source_context_slots(compiled_admitted_nested_numerical_context target session bound site controls stores policy Supported)input=
   admitted_nested_active_slots focus /\
 NoDup(source_context_slots(compiled_admitted_nested_numerical_context target session bound site controls stores policy Supported)input).
Proof. intros;apply compiled_nested_context_slots_complete;exact H. Qed.
Theorem compiled_admitted_context_mma_refused:forall target(session:source_session target)bound site controls stores policy,
 bound_numerical_policy _ _ _ _ _ policy=SourceMmaDotPolicy->
 certify_admitted_nested_numerical_context target session bound site controls stores policy=None.
Proof.
 intros;unfold certify_admitted_nested_numerical_context.
 destruct(Bool.bool_dec _ true)as[Supported|Unsupported];[pose proof Supported as Evidence;rewrite H in Evidence;discriminate|reflexivity].
Qed.
Theorem compiled_admitted_context_existing_policy_total:forall target(session:source_session target)bound site controls stores policy,
 source_context_policy_supportedb(bound_numerical_policy _ _ _ _ _ policy)=true->
 exists context,certify_admitted_nested_numerical_context target session bound site controls stores policy=Some context.
Proof.
 intros;unfold certify_admitted_nested_numerical_context.
 destruct(Bool.bool_dec _ true)as[Supported|Unsupported];[eexists;reflexivity|contradiction].
Qed.
