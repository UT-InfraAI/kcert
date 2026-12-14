(** * Checked arithmetic output scope for readonly structured output folds.
    Provenance comes from the actual candidate AST. Each listed view has one
    row-major store in the output body; nested branches and carried loops are
    readonly. Admission supplies completion and the mapped owner proof supplies
    output framing. This module does not establish numerical coupling. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingOps StructuredIR RuntimeTypes.
From Kcert.Analyses Require Import execution.StructuredArithmeticProvenance base.ArithmeticObservation ordered.OrderedFoldObservation mapping.SerialRectangularForm mapping.SerialOutputFoldForm mapping.OutputFoldAccess prefix.ConstantPrefixBindings memory.IndexProvenance affine.AffineAccessFootprints mapping.RectangularAccessPlan readonly.ReadonlyRegion execution.FoldControlOwnership.
Import ListNotations.
Open Scope Z_scope.

Lemma arithmetic_single_instruction_provenance : forall facts instruction final,
  arithmetic_region_provenance [] facts (RegionDo instruction (RegionEnd YieldExit [])) final ->
  arithmetic_instruction_provenance facts instruction final.
Proof.
  intros facts instruction final H;inversion H;subst.
  match goal with Hy:arithmetic_region_provenance _ _ (RegionEnd _ _) _ |- _=>
    apply arithmetic_region_provenance_yield in Hy;destruct Hy as [E _];subst end;assumption.
Qed.

Definition certify_arithmetic_instruction (fuel:nat) (facts:arithmetic_safe_environment) (instruction:structured_instruction) : option { next:arithmetic_safe_environment &
  arithmetic_instruction_provenance facts instruction next }.
Proof.
  destruct (certify_arithmetic_region fuel [] facts (RegionDo instruction (RegionEnd YieldExit [])))
    as [[final H]|];[|exact None].
  exact (Some (existT _ final (arithmetic_single_instruction_provenance _ _ _ H))).
Defined.

Inductive structured_arithmetic_stores format pitch : arithmetic_safe_environment ->
  list (nat*affine_index) -> structured_region -> list nat -> Prop :=
  | StructuredArithmeticEnd : forall safe facts,
      structured_arithmetic_stores format pitch safe facts (RegionEnd YieldExit []) []
  | StructuredArithmeticStep : forall safe facts instruction next following views,
      arithmetic_instruction_provenance safe instruction next ->
      structured_arithmetic_stores format pitch next (affine_instruction_facts facts instruction) following views ->
      structured_arithmetic_stores format pitch safe facts (RegionDo instruction following) views
  | StructuredArithmeticStore : forall safe facts view value index following views,
      affine_lookup facts index=Some (row_major_affine pitch) -> arithmetic_safe_valueb safe value format=true ->
      structured_arithmetic_stores format pitch safe facts following views ->
      structured_arithmetic_stores format pitch safe facts
        (RegionDo (StoreInstruction view value [index]) following) (view::views).
Fixpoint certify_structured_arithmetic_stores (fuel:nat) format pitch safe facts body :
  option { views:list nat & structured_arithmetic_stores format pitch safe facts body views }.
Proof.
  destruct fuel as [|fuel];[exact None|].
  destruct body as [kind ids|instruction following].
  - destruct kind;[|exact None];destruct ids;[|exact None].
    exact (Some (existT _ [] (StructuredArithmeticEnd _ _ _ _))).
  - destruct instruction as [| |view value indices| | | | | | | | |].
    all:try (match goal with |- option {v : _ & structured_arithmetic_stores _ _ _ _ (RegionDo ?inst _) _}=>
      lazymatch inst with StoreInstruction _ _ _=>fail 1 | _=>idtac end;
      destruct (certify_arithmetic_instruction (S fuel) safe inst) as [[next Hnext]|];[|exact None];
      destruct (certify_structured_arithmetic_stores fuel format pitch next
        (affine_instruction_facts facts inst) following) as [[views Hfollowing]|];[|exact None];
      exact (Some (existT _ views (StructuredArithmeticStep _ _ _ _ _ _ _ _ Hnext Hfollowing))) end).
    destruct indices as [|index indices];[exact None|];destruct indices as [|extra rest];[|exact None].
    destruct (arithmetic_affine_indexb pitch facts index) eqn:Haddress;[|exact None].
    destruct (arithmetic_safe_valueb safe value format) eqn:Hvalue;[|exact None].
    destruct (certify_structured_arithmetic_stores fuel format pitch safe facts following) as [[views Hfollowing]|];[|exact None].
    exact (Some (existT _ (view::views) (StructuredArithmeticStore _ _ _ _ _ _ _ _ _
      (arithmetic_affine_indexb_sound _ _ _ Haddress) Hvalue Hfollowing))).
Defined.

Record structured_arithmetic_scope iw bound (fuel:nat) format parameters body := {
  structured_scope_form:checked_serial_output_fold_form bound body;
  structured_scope_plan:arithmetic_observation_plan;
  structured_scope_views:list nat;
  structured_scope_seeds:arithmetic_safe_environment;
  structured_scope_seed_certificate:
    arithmetic_region_provenance [] []
      (fold_right RegionDo (RegionEnd YieldExit [])
        (rectangular_prefix (serial_output_fold_data _ _ structured_scope_form)++
         rectangular_setup (rectangular_row (serial_output_fold_data _ _ structured_scope_form))))
      structured_scope_seeds;
  structured_scope_store_certificate:
    structured_arithmetic_stores format (arithmetic_elements_per_count structured_scope_plan)
      structured_scope_seeds
      ((rectangular_column_induction (rectangular_row (serial_output_fold_data _ _ structured_scope_form)),affine_column_index)::
       affine_prefix_facts
        ((rectangular_row_induction (serial_output_fold_data _ _ structured_scope_form),affine_row_index)::
          affine_prefix_facts [] (rectangular_prefix (serial_output_fold_data _ _ structured_scope_form)))
        (rectangular_setup (rectangular_row (serial_output_fold_data _ _ structured_scope_form))))
      (rectangular_body (rectangular_row (serial_output_fold_data _ _ structured_scope_form))) structured_scope_views;
  structured_scope_nonempty:structured_scope_views<>[];
  structured_scope_unique:NoDup structured_scope_views;
  structured_scope_format:arithmetic_format structured_scope_plan=format;
  structured_scope_pitch:0<arithmetic_elements_per_count structured_scope_plan<scalar_half iw Index;
  structured_scope_count_position:arithmetic_parameter_position
    (rectangular_rows (serial_output_fold_data _ _ structured_scope_form)) parameters=
    Some (arithmetic_count_argument structured_scope_plan);
  structured_scope_count_type:arithmetic_parameter_type
    (rectangular_rows (serial_output_fold_data _ _ structured_scope_form)) parameters=Some (ScalarType Index);
  structured_scope_pitch_source:rectangular_pitch iw
    (affine_prefix_facts
      ((rectangular_row_induction (serial_output_fold_data _ _ structured_scope_form),affine_row_index)::
        affine_prefix_facts [] (rectangular_prefix (serial_output_fold_data _ _ structured_scope_form)))
      (rectangular_setup (rectangular_row (serial_output_fold_data _ _ structured_scope_form))))
    (rectangular_columns (rectangular_row (serial_output_fold_data _ _ structured_scope_form)))=
    Some (arithmetic_elements_per_count structured_scope_plan);
  structured_scope_writes:list affine_access_footprint;
  structured_scope_write_certificate:check_output_fold_writes parameters
    ((rectangular_column_induction (rectangular_row (serial_output_fold_data _ _ structured_scope_form)),affine_column_index)::
     affine_prefix_facts
      ((rectangular_row_induction (serial_output_fold_data _ _ structured_scope_form),affine_row_index)::
        affine_prefix_facts [] (rectangular_prefix (serial_output_fold_data _ _ structured_scope_form)))
      (rectangular_setup (rectangular_row (serial_output_fold_data _ _ structured_scope_form))))
    (arithmetic_elements_per_count structured_scope_plan)
    (rectangular_body (rectangular_row (serial_output_fold_data _ _ structured_scope_form)))=
    Some structured_scope_writes;
  structured_scope_positions:arithmetic_output_positions_format format parameters structured_scope_views=
    Some (arithmetic_output_arguments structured_scope_plan);
}.

Definition certify_structured_arithmetic_scope iw bound fuel format parameters body :
  option (structured_arithmetic_scope iw bound fuel format parameters body).
Proof.
  destruct (certify_serial_output_fold_form bound body) as [form|];[|exact None].
  set (description:=serial_output_fold_data _ _ form).
  set (row:=rectangular_row description).
  set (prefix:=rectangular_prefix description).
  set (rowfacts:=affine_prefix_facts ((rectangular_row_induction description,affine_row_index)::
    affine_prefix_facts [] prefix) (rectangular_setup row)).
  destruct (arithmetic_parameter_position (rectangular_rows description) parameters) as [count|] eqn:Ecount;[|exact None].
  destruct (arithmetic_parameter_type (rectangular_rows description) parameters) as [ty|] eqn:Etype;[|exact None].
  destruct ty as [scalar| | |];[|exact None|exact None|exact None].
  destruct scalar as [width|];[exact None|].
  destruct (rectangular_pitch iw rowfacts (rectangular_columns row)) as [pitch|] eqn:Epitch;[|exact None].
  destruct (certify_arithmetic_region fuel [] []
    (fold_right RegionDo (RegionEnd YieldExit []) (prefix++rectangular_setup row))) as [[seeds Hseeds]|];[|exact None].
  destruct (certify_structured_arithmetic_stores fuel format pitch seeds
    ((rectangular_column_induction row,affine_column_index)::rowfacts) (rectangular_body row)) as [[views Hstores]|];[|exact None].
  destruct (check_output_fold_writes parameters ((rectangular_column_induction row,affine_column_index)::rowfacts)
    pitch (rectangular_body row)) as [writes|] eqn:Ewrites;[|exact None].
  destruct views as [|view rest];[exact None|].
  destruct (unique_output_viewsb (view::rest)) eqn:Hunique;[|exact None].
  destruct (arithmetic_output_positions_format format parameters (view::rest)) as [outputs|] eqn:Eoutputs;[|exact None].
  refine (Some {|structured_scope_form:=form;
    structured_scope_plan:={|arithmetic_format:=format;arithmetic_count_argument:=count;
      arithmetic_elements_per_count:=pitch;arithmetic_output_arguments:=outputs|};
    structured_scope_views:=view::rest;structured_scope_seeds:=seeds;
    structured_scope_seed_certificate:=Hseeds;structured_scope_store_certificate:=Hstores;
    structured_scope_nonempty:=_;structured_scope_unique:=unique_output_viewsb_sound _ Hunique;
    structured_scope_format:=eq_refl;structured_scope_pitch:=proj1 (rectangular_pitch_sound _ _ _ _ Epitch);
    structured_scope_count_position:=Ecount;structured_scope_count_type:=Etype;
    structured_scope_pitch_source:=Epitch;structured_scope_writes:=writes;
    structured_scope_write_certificate:=Ewrites;structured_scope_positions:=Eoutputs|}).
  discriminate.
Defined.
Definition derive_structured_arithmetic_scope iw bound fuel format parameters body :=
  option_map (structured_scope_plan _ _ _ _ _ _) (certify_structured_arithmetic_scope iw bound fuel format parameters body).
Definition derive_structured_fold_observation iw bound fuel parameters body :=
  if region_exposes_floating_bits body then None else
  match derive_structured_arithmetic_scope iw bound fuel Binary32 parameters body with
  | Some plan=>Some plan | None=>derive_structured_arithmetic_scope iw bound fuel Binary16 parameters body end.

Theorem structured_fold_observation_refuses_exposed_bits : forall iw bound fuel parameters body,
 region_exposes_floating_bits body=true -> derive_structured_fold_observation iw bound fuel parameters body=None.
Proof. intros;unfold derive_structured_fold_observation;rewrite H;reflexivity. Qed.
Fixpoint structured_outer_store_views body := match body with
  | RegionEnd _ _=>[]
  | RegionDo (StoreInstruction view _ _) following=>view::structured_outer_store_views following
  | RegionDo _ following=>structured_outer_store_views following end.
Theorem arithmetic_provenance_instruction_not_store : forall safe instruction next view value indices,
  arithmetic_instruction_provenance safe instruction next -> instruction<>StoreInstruction view value indices.
Proof. intros safe instruction next view value indices H;destruct H;intro E;subst;discriminate. Qed.
Theorem structured_arithmetic_stores_complete : forall format pitch safe facts body views,
  structured_arithmetic_stores format pitch safe facts body views -> structured_outer_store_views body=views.
Proof.
  intros format pitch safe facts body views H;induction H;[reflexivity| |cbn;f_equal;exact IHstructured_arithmetic_stores].
  assert (Hnot:forall view value indices,instruction<>StoreInstruction view value indices)
    by (intros;eapply arithmetic_provenance_instruction_not_store;exact H).
  destruct instruction;try exact IHstructured_arithmetic_stores.
  exfalso;eapply Hnot;reflexivity.
Qed.
Theorem structured_scope_complete_unique_views : forall iw bound fuel format parameters body
    (scope:structured_arithmetic_scope iw bound fuel format parameters body),
  let description:=serial_output_fold_data _ _ (structured_scope_form _ _ _ _ _ _ scope) in
  structured_outer_store_views (rectangular_body (rectangular_row description))=
    structured_scope_views _ _ _ _ _ _ scope /\
  NoDup (structured_outer_store_views (rectangular_body (rectangular_row description))).
Proof.
  intros;cbn [description];pose proof (structured_arithmetic_stores_complete _ _ _ _ _ _
    (structured_scope_store_certificate _ _ _ _ _ _ scope)) as E.
  split;[exact E|].
  unfold description;rewrite E;apply structured_scope_unique.
Qed.
Theorem structured_scope_outputs_typed : forall iw bound fuel format parameters body
    (scope:structured_arithmetic_scope iw bound fuel format parameters body) position,
  In position (arithmetic_output_arguments (structured_scope_plan _ _ _ _ _ _ scope)) ->
  exists id view,nth_error parameters position=Some (id,FloatingMemrefType format view).
Proof. intros;eapply arithmetic_output_positions_format_typed;[apply structured_scope_positions|exact H]. Qed.
Theorem structured_scope_source_owned : forall iw bound fuel format parameters body
    (scope:structured_arithmetic_scope iw bound fuel format parameters body),
  body=described_rectangular_region (serial_output_fold_data _ _ (structured_scope_form _ _ _ _ _ _ scope)) /\
  output_iteration_regionb (rectangular_body (rectangular_row
    (serial_output_fold_data _ _ (structured_scope_form _ _ _ _ _ _ scope))))=true.
Proof. intros;split;[apply serial_output_fold_shape|apply serial_output_fold_body_checked]. Qed.
