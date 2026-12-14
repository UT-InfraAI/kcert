(** Statically certified ordinary numerical-session adapter.
    Immutable source-derived certificates bind the existing universal producer;
    exact handles may already use an owned GPU stage. No observer is supplied
    by a caller and no numerical pass is registered. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes FloatingOps StructuredIR SequenceAdmission NormalizedDeclarations.
From Kcert.Spec.machine Require Import Memref.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.problem Require Import FloatingObservation.
From Kcert.Analyses Require Import prefix.ConstantPrefixBindings correspondence.OriginalSourceControls mapping.SerialRectangularForm mapping.SerialOutputFoldForm.
From Kcert.Framework Require Import SourceInputContract SourceFamily SourceLaunch SourcePass SourceApi SourceNumericalPolicy NumericalBudgetRecipe SourceNumericalContext SourceNumericalHandle.
From Kcert.Domains.halfdot Require Import NestedHalfDotSourceFocus NestedHalfDotSourceAdmission NestedHalfDotContextStores NestedHalfDotCompiledContext.
From Kcert.Domains.halfdot Require Import NestedHalfDotSiteCertification.
Import ListNotations.
Open Scope Z_scope.

Definition derive_original_index_origin facts prefix id:option original_index_origin:=
 match find(fun pair=>Nat.eqb(fst pair)id)(index_prefix_constants prefix)with
 |Some(_,literal)=>Some(OriginalLiteralIndex literal)
 |None=>match admission_lookup facts id with
   |Some(AdmissionIndex lower upper)=>Some(OriginalAdmittedIndex lower upper)
   |_=>None end end.
Fixpoint find_original_parameter_position id parameters offset:option(nat*runtime_type):=
 match parameters with
 |[]=>None
 |(candidate,ty)::rest=>if Nat.eqb candidate id then Some(offset,ty)
   else find_original_parameter_position id rest(S offset)end.
Definition derive_original_output_parameter id parameters:option(nat*Z):=
 match find_original_parameter_position id parameters 0 with
 |Some(position,FloatingMemrefType Binary16 ty)=>match constraint_extents ty with
   |[Some extent]=>Some(position,extent)|_=>None end
 |_=>None end.

Record compiled_halfdot_initialization target(session:source_session target)bound:={
 initialized_nested_site:checked_nested_original_half_dot_site(session_original _ session)(source_contract_index target)(session_selector _ session)bound;
 initialized_nested_controls:checked_admitted_nested_controls target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
   (session_admission _ session)initialized_nested_site;
 initialized_nested_stores:checked_nested_context_stores target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
   (session_admission _ session)initialized_nested_site initialized_nested_controls;
 initialized_halfdot_policy:bound_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session);
 initialized_halfdot_supported:source_context_policy_supportedb(bound_numerical_policy _ _ _ _ _ initialized_halfdot_policy)=true
}.
Definition initialized_halfdot_relations target session bound(initialized:compiled_halfdot_initialization target session bound):=
 nested_compiled_context_relations target(session_original _ session)(session_selector _ session)(session_schema _ session)bound(session_admission _ session)
   (initialized_nested_site _ _ _ initialized)(initialized_nested_controls _ _ _ initialized).
Definition initialized_halfdot_context target session bound(initialized:compiled_halfdot_initialization target session bound):=
 compiled_admitted_nested_numerical_context target session bound(initialized_nested_site _ _ _ initialized)
   (initialized_nested_controls _ _ _ initialized)(initialized_nested_stores _ _ _ initialized)
   (initialized_halfdot_policy _ _ _ initialized)(initialized_halfdot_supported _ _ _ initialized).
Definition certify_halfdot_context_initialization target(session:source_session target)bound(name:string):
 option(compiled_halfdot_initialization target session bound).
Proof.
 destruct(certify_nested_original_half_dot_site(session_original _ session)(source_contract_index target)(session_selector _ session)bound)as[site|]eqn:Site;[|exact None].
 pose(description:=serial_output_fold_data _ _(nested_source_rectangular _ _ _ _ site)).
 pose(facts:=admitted_nested_initial_facts _ _ _ _(session_admission _ session)).
 destruct(derive_original_index_origin facts(rectangular_prefix description)(rectangular_rows description))as[rows|]eqn:Rows;[|exact None].
 destruct(derive_original_index_origin facts(rectangular_prefix description)(rectangular_columns(rectangular_row description)))as[columns|]eqn:Columns;[|exact None].
 destruct(derive_original_index_origin facts(rectangular_prefix description)(nested_dot_upper _ _ _ _ site))as[count|]eqn:Count;[|exact None].
 destruct(derive_original_output_parameter(nested_dot_output_view _ _ _ _ site)(decoded_function_parameters(nested_source_kernel _ _ _ _ site)))as[[position extent]|]eqn:Output;[|exact None].
 destruct(certify_admitted_nested_controls target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
   (session_admission _ session)site rows columns count position extent)as[controls|]eqn:Controls;[|exact None].
 destruct(certify_nested_context_stores target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
   (session_admission _ session)site controls)as[stores|]eqn:Stores;[|exact None].
 destruct(bind_source_numerical_policy target(session_original _ session)(session_selector _ session)(session_schema _ session)(session_admission _ session)name)as[policy|]eqn:Policy;[|exact None].
 destruct(source_context_policy_supportedb(bound_numerical_policy _ _ _ _ _ policy))eqn:Supported;[|exact None].
 exact(Some{|initialized_nested_site:=site;initialized_nested_controls:=controls;initialized_nested_stores:=stores;
 initialized_halfdot_policy:=policy;initialized_halfdot_supported:=Supported|}).
Defined.
Definition certify_halfdot_context_initialization_at target(session:source_session target)bound(path:list nat)(name:string):
 option(compiled_halfdot_initialization target session bound):=
 match certify_halfdot_context_initialization target session bound name with
 |Some initialized=>if list_eq_dec Nat.eq_dec path(nested_original_half_dot_path(initialized_nested_site _ _ _ initialized))
   then Some initialized else None
 |None=>None end.
Theorem certified_initialization_exact_path:forall target session bound path name initialized,
 certify_halfdot_context_initialization_at target session bound path name=Some initialized->
 path=nested_original_half_dot_path(initialized_nested_site _ _ _ initialized).
Proof.
 intros target session bound path name initialized Accepted;unfold certify_halfdot_context_initialization_at in Accepted.
 destruct(certify_halfdot_context_initialization target session bound name)as[compiled|];[|discriminate].
 destruct(list_eq_dec Nat.eq_dec path(nested_original_half_dot_path(initialized_nested_site _ _ _ compiled)));[|discriminate].
 inversion Accepted;subst compiled;assumption.
Qed.
Definition initialize_retained_exact_numerical_handle target session bound
 (initialized:compiled_halfdot_initialization target session bound)(current:source_handle target session):=
 embed_exact_source_handle(initialized_halfdot_context target session bound initialized)current.
Theorem initialized_context_retains_exact_source:forall target session bound initialized current,
 numerical_handle_source(initialized_halfdot_context target session bound initialized)
   (initialize_retained_exact_numerical_handle target session bound initialized current)=stage_source _ _ _ _ _ current.
Proof. intros;apply embed_exact_source_handle_source. Qed.
Theorem initialized_context_retains_exact_stage:forall target session bound initialized current,
 numerical_handle_checked(initialized_halfdot_context target session bound initialized)
   (initialize_retained_exact_numerical_handle target session bound initialized current)=stage_checked _ _ _ _ _ current.
Proof. intros;reflexivity. Qed.
Theorem initialized_context_retains_exact_generation:forall target session bound initialized current,
 numerical_handle_generation(initialized_halfdot_context target session bound initialized)
   (initialize_retained_exact_numerical_handle target session bound initialized current)=stage_generation _ _ _ _ _ current.
Proof. intros;apply embed_exact_source_handle_generation. Qed.
Theorem initialized_context_retains_zero_recipe:forall target session bound initialized current,
 numerical_handle_recipe(initialized_halfdot_context target session bound initialized)
   (initialize_retained_exact_numerical_handle target session bound initialized current)=RecipeZero.
Proof. intros;apply embed_exact_source_handle_recipe. Qed.
Theorem initialized_context_original_descriptor:forall target session bound initialized,
 context_descriptor_dot_path(source_context_descriptor(initialized_halfdot_context target session bound initialized))=
 nested_original_half_dot_path(initialized_nested_site _ _ _ initialized).
Proof. intros;reflexivity. Qed.
Theorem initialized_context_complete_slots:forall target session bound initialized input,
 source_stage_callers _ _ _ _(SerialSourceStage(session_admission _ session))input->
 exists focus:admitted_nested_source_focus target(session_original _ session)(session_selector _ session)(session_schema _ session)bound
   (session_admission _ session)(initialized_nested_site _ _ _ initialized)(initialized_nested_controls _ _ _ initialized)input,
 source_context_slots(initialized_halfdot_context target session bound initialized)input=admitted_nested_active_slots focus /\
 NoDup(source_context_slots(initialized_halfdot_context target session bound initialized)input).
Proof. intros;eapply compiled_admitted_context_slot_coverage;exact H. Qed.
Theorem initialized_context_mma_refused:forall(target:baseline_target)(session:source_session target)(bound:nat)(initialized:compiled_halfdot_initialization target session bound),
 bound_numerical_policy _ _ _ _ _(initialized_halfdot_policy _ _ _ initialized)<>SourceMmaDotPolicy.
Proof.
 intros target session bound initialized Equal.
 pose proof(initialized_halfdot_supported _ _ _ initialized)as Supported;rewrite Equal in Supported;discriminate.
Qed.
