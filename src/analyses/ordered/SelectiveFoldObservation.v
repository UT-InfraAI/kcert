(** * Source-derived mixed FP32 output observation.
    Only closed arithmetic-safe values receive NaN slots. Exact written views
    require schema-proved allocation separation. Every store is recovered from
    the actual complete rectangular source, including unselected control. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue FloatingOps StructuredIR RuntimeTypes.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import base.ArithmeticObservation ordered.OrderedFoldObservation
  execution.SelectiveArithmeticProvenance readonly.ReadonlyRegion mapping.SerialRectangularForm
  prefix.ConstantPrefixBindings memory.IndexProvenance mapping.RectangularAccessPlan.
Import ListNotations.
Open Scope Z_scope.

Record selective_output_store := {
  selective_store_view:nat;
  selective_store_value:nat;
  selective_store_index:nat;
}.
Fixpoint selective_terminal_stores body : option (list selective_output_store) := match body with
  | RegionEnd YieldExit []=>Some []
  | RegionDo (StoreInstruction view value [index]) following=>
      option_map (cons {|selective_store_view:=view;selective_store_value:=value;selective_store_index:=index|})
        (selective_terminal_stores following)
  | _=>None end.
Fixpoint describe_selective_store_suffix body : option (list structured_instruction*list selective_output_store) := match body with
  | RegionEnd YieldExit []=>Some ([],[])
  | RegionDo instruction following=>match instruction with
    | StoreInstruction _ _ _=>option_map (fun stores=>([],stores)) (selective_terminal_stores body)
    | _=>if readonly_instructionb instruction then
        option_map (fun description=>(instruction::fst description,snd description))
          (describe_selective_store_suffix following) else None end
  | _=>None end.
Fixpoint selective_source_written_views body : list nat := match body with
  | RegionEnd _ _=>[]
  | RegionDo instruction following=>
      (match instruction with
       | StoreInstruction view _ _=>[view]
       | ForInstruction _ _ _ _ _ _ _ _ nested=>selective_source_written_views nested
       | IfInstruction _ _ _ yes no=>selective_source_written_views yes++selective_source_written_views no
       | _=>[] end)++selective_source_written_views following end.
Fixpoint selective_region_size body : nat := match body with
  | RegionEnd _ _=>1%nat
  | RegionDo instruction following=>S ((selective_region_size following+
      match instruction with
      | ForInstruction _ _ _ _ _ _ _ _ nested=>selective_region_size nested
      | IfInstruction _ _ _ yes no=>selective_region_size yes+selective_region_size no
      | _=>0 end)%nat) end.
Fixpoint selective_nat_list_eqb (left right:list nat) := match left,right with
  | [],[]=>true | x::xs,y::ys=>Nat.eqb x y && selective_nat_list_eqb xs ys | _,_=>false end.
Definition selective_store_arithmetic prefix store :=
  let source:=fold_right RegionDo (RegionEnd YieldExit [selective_store_value store]) prefix in
  match summarize_selective_region (S (selective_region_size source)) [FloatingType Binary32] [] source with
  | Some [flag]=>Some flag | _=>None end.
Fixpoint classify_selective_stores prefix stores : option (list (selective_output_store*bool)) := match stores with
  | []=>Some []
  | store::rest=>match selective_store_arithmetic prefix store,classify_selective_stores prefix rest with
    | Some flag,Some tail=>Some ((store,flag)::tail) | _,_=>None end end.
Definition selective_role_views (roles:list (selective_output_store*bool)) :=
  map (fun role=>selective_store_view (fst role)) roles.
Definition selective_arithmetic_views (roles:list (selective_output_store*bool)) :=
  selective_role_views (filter snd roles).

Definition selective_schema_separatedb schema left right :=
  negb (Nat.eqb left right) && existsb (fun pair=>
    (Nat.eqb left (fst pair) && Nat.eqb right (snd pair)) ||
    (Nat.eqb left (snd pair) && Nat.eqb right (fst pair))) (contract_separations schema).
Definition selective_schema_output_separationb schema arithmetic all :=
  forallb (fun output=>forallb (fun other=>selective_schema_separatedb schema output other)
    (filter (fun other=>negb (existsb (Nat.eqb other) arithmetic)) all)) arithmetic.

Definition selective_rectangular_geometryb description :=
  let prefix:=rectangular_prefix description in let row:=rectangular_row description in
  forallb arithmetic_constant_prefix prefix &&
  forallb readonly_instructionb (rectangular_setup row) &&
  prefix_has_index_constant prefix (rectangular_lower description) 0 &&
  prefix_has_index_constant prefix (rectangular_step description) 1 &&
  Nat.eqb (rectangular_inner_lower row) (rectangular_lower description) &&
  Nat.eqb (rectangular_inner_step row) (rectangular_step description).

Definition derive_selective_fold_observation iw schema parameters body : option arithmetic_observation_plan :=
  if region_exposes_floating_bits body then None else
  match describe_serial_rectangular body with
  | None=>None
  | Some description=>let prefix:=rectangular_prefix description in let row:=rectangular_row description in
    if selective_rectangular_geometryb description then
      let rowfacts:=affine_prefix_facts
        ((rectangular_row_induction description,affine_row_index)::affine_prefix_facts [] prefix)
        (rectangular_setup row) in
      match arithmetic_parameter_position (rectangular_rows description) parameters with
      | None=>None | Some count=>
      match arithmetic_parameter_type (rectangular_rows description) parameters with
      | Some (ScalarType Index)=>
      match rectangular_pitch iw rowfacts (rectangular_columns row) with
      | None=>None | Some pitch=>
      match describe_selective_store_suffix (rectangular_body row) with
      | None=>None | Some (local,stores)=>
        let facts:=affine_prefix_facts ((rectangular_column_induction row,affine_column_index)::rowfacts) local in
        match classify_selective_stores (prefix++rectangular_setup row++local) stores with
        | Some roles=>let allviews:=selective_role_views roles in
          let arithmetic:=selective_arithmetic_views roles in
          if unique_output_viewsb allviews &&
             selective_nat_list_eqb (selective_source_written_views body) allviews &&
             forallb (fun store=>arithmetic_affine_indexb pitch facts (selective_store_index store)) stores then
            match arithmetic_output_positions_format Binary32 parameters arithmetic,
              arithmetic_output_positions_format Binary32 parameters allviews with
            | Some (first::rest),Some positions=>if selective_schema_output_separationb schema (first::rest) positions then
                Some {|arithmetic_format:=Binary32;arithmetic_count_argument:=count;
                  arithmetic_elements_per_count:=pitch;arithmetic_output_arguments:=first::rest|} else None
            | _,_=>None end else None
        | None=>None end
      end end
      | _=>None end end else None
  end.

Lemma selective_nat_list_eqb_sound : forall left right,
  selective_nat_list_eqb left right=true -> left=right.
Proof.
  induction left as [|x xs IH];intros right H;destruct right as [|y ys];try discriminate;[reflexivity|].
  apply Bool.andb_true_iff in H as [Head Tail];apply Nat.eqb_eq in Head;subst y.
  f_equal;apply IH;exact Tail.
Qed.

Definition selective_fold_source_certificate iw schema parameters body plan :=
  exists description local stores roles positions,
  describe_serial_rectangular body=Some description /\
  selective_rectangular_geometryb description=true /\
  arithmetic_parameter_position (rectangular_rows description) parameters=Some (arithmetic_count_argument plan) /\
  arithmetic_parameter_type (rectangular_rows description) parameters=Some (ScalarType Index) /\
  rectangular_pitch iw
    (affine_prefix_facts ((rectangular_row_induction description,affine_row_index)::
      affine_prefix_facts [] (rectangular_prefix description)) (rectangular_setup (rectangular_row description)))
    (rectangular_columns (rectangular_row description))=Some (arithmetic_elements_per_count plan) /\
  describe_selective_store_suffix (rectangular_body (rectangular_row description))=Some (local,stores) /\
  classify_selective_stores
    (rectangular_prefix description++rectangular_setup (rectangular_row description)++local) stores=Some roles /\
  NoDup (selective_role_views roles) /\
  selective_source_written_views body=selective_role_views roles /\
  forallb (fun store=>arithmetic_affine_indexb (arithmetic_elements_per_count plan)
    (affine_prefix_facts ((rectangular_column_induction (rectangular_row description),affine_column_index)::
      affine_prefix_facts ((rectangular_row_induction description,affine_row_index)::
        affine_prefix_facts [] (rectangular_prefix description)) (rectangular_setup (rectangular_row description))) local)
    (selective_store_index store)) stores=true /\
  arithmetic_output_positions_format Binary32 parameters (selective_arithmetic_views roles)=
    Some (arithmetic_output_arguments plan) /\
  arithmetic_output_positions_format Binary32 parameters (selective_role_views roles)=Some positions /\
  selective_schema_output_separationb schema (arithmetic_output_arguments plan) positions=true.

Theorem derive_selective_fold_observation_source_certificate : forall iw schema parameters body plan,
  derive_selective_fold_observation iw schema parameters body=Some plan ->
  selective_fold_source_certificate iw schema parameters body plan.
Proof.
  intros iw schema parameters body plan E;unfold derive_selective_fold_observation in E.
  destruct (region_exposes_floating_bits body) eqn:Bits;[discriminate|].
  destruct (describe_serial_rectangular body) as [description|] eqn:Description;[|discriminate].
  destruct (selective_rectangular_geometryb description) eqn:Geometry;[|discriminate].
  destruct (arithmetic_parameter_position (rectangular_rows description) parameters) as [count|] eqn:Count;[|discriminate].
  destruct (arithmetic_parameter_type (rectangular_rows description) parameters) as [ty|] eqn:ParameterType;[|discriminate].
  destruct ty as [scalar|view|format|format view];try discriminate;destruct scalar;try discriminate.
  match type of E with context [rectangular_pitch ?width ?facts ?columns]=>
    destruct (rectangular_pitch width facts columns) as [pitch|] eqn:Pitch end;[|discriminate].
  destruct (describe_selective_store_suffix (rectangular_body (rectangular_row description)))
    as [[local stores]|] eqn:Stores;[|discriminate].
  match type of E with context [classify_selective_stores ?prefix ?stores]=>
    destruct (classify_selective_stores prefix stores) as [roles|] eqn:Roles end;[|discriminate].
  match type of E with context [if ?coverage then _ else _]=>destruct coverage eqn:Coverage end;[|discriminate].
  destruct (arithmetic_output_positions_format Binary32 parameters (selective_arithmetic_views roles))
    as [[|first rest]|] eqn:Outputs;try discriminate.
  destruct (arithmetic_output_positions_format Binary32 parameters (selective_role_views roles)) as [positions|] eqn:All;[|discriminate].
  destruct (selective_schema_output_separationb schema (first::rest) positions) eqn:Separation;[|discriminate].
  inversion E;subst plan.
  repeat rewrite Bool.andb_true_iff in Coverage;destruct Coverage as [[Unique Written] Indexed].
  apply unique_output_viewsb_sound in Unique;apply selective_nat_list_eqb_sound in Written.
  exists description,local,stores,roles,positions;cbn;
    repeat split;assumption.
Qed.

Definition selective_store_region stores := fold_right (fun store following=>
  RegionDo (StoreInstruction (selective_store_view store) (selective_store_value store)
    [selective_store_index store]) following) (RegionEnd YieldExit []) stores.
Theorem selective_terminal_stores_source : forall body stores,
  selective_terminal_stores body=Some stores -> body=selective_store_region stores /\
  selective_source_written_views body=map selective_store_view stores.
Proof.
  induction body as [kind ids|instruction following IH];intros stores E.
  - destruct kind,ids;try discriminate;inversion E;subst;split;reflexivity.
  - destruct instruction as [| |view value indices| | | | | | | | |];try discriminate.
    destruct indices as [|index [|extra rest]];try discriminate.
    cbn [selective_terminal_stores] in E.
    destruct (selective_terminal_stores following) as [tail|] eqn:T;[|discriminate].
    inversion E;subst stores;destruct (IH _ eq_refl) as [Structure Written].
    split.
    + cbn [selective_store_region fold_right selective_store_view selective_store_value selective_store_index].
      rewrite Structure;reflexivity.
    + cbn [selective_source_written_views map selective_store_view];rewrite Written;reflexivity.
Qed.

Lemma describe_selective_store_suffix_nonstore : forall instruction following,
  (forall view value indices,instruction<>StoreInstruction view value indices) ->
  describe_selective_store_suffix (RegionDo instruction following)=
    if readonly_instructionb instruction then
      option_map (fun description=>(instruction::fst description,snd description))
        (describe_selective_store_suffix following) else None.
Proof. intros;destruct instruction;try reflexivity;exfalso;eapply H;reflexivity. Qed.

Lemma describe_selective_store_suffix_cons : forall instruction following,
  describe_selective_store_suffix (RegionDo instruction following)=
    if readonly_instructionb instruction then
      option_map (fun description=>(instruction::fst description,snd description))
        (describe_selective_store_suffix following)
    else option_map (fun stores=>([],stores)) (selective_terminal_stores (RegionDo instruction following)).
Proof.
  intros;destruct instruction;cbn [describe_selective_store_suffix selective_terminal_stores
    readonly_instructionb ReadonlyRegion.readonly_primitiveb];reflexivity.
Qed.

Theorem describe_selective_store_suffix_source : forall body prefix stores,
  describe_selective_store_suffix body=Some (prefix,stores) ->
  forallb readonly_instructionb prefix=true /\
  body=fold_right RegionDo (selective_store_region stores) prefix.
Proof.
  induction body as [kind ids|instruction following IH];intros prefix stores E.
  - destruct kind,ids;try discriminate;inversion E;subst;split;reflexivity.
  - rewrite describe_selective_store_suffix_cons in E.
    destruct (readonly_instructionb instruction) eqn:Read.
    + destruct (describe_selective_store_suffix following) as [[local writes]|] eqn:Tail;[|discriminate].
      inversion E;subst prefix stores;destruct (IH _ _ eq_refl) as [Readonly Structure].
      split.
      * change (readonly_instructionb instruction && forallb readonly_instructionb local=true).
        rewrite Read,Readonly;reflexivity.
      * cbn [fold_right];rewrite Structure;reflexivity.
    + destruct (selective_terminal_stores (RegionDo instruction following)) as [writes|] eqn:Stores;[|discriminate].
      inversion E;subst prefix stores;split;[reflexivity|].
      exact (proj1 (selective_terminal_stores_source _ _ Stores)).
Qed.

Theorem classify_selective_stores_source : forall stores prefix roles,
  classify_selective_stores prefix stores=Some roles -> map fst roles=stores /\
  forall store flag,In (store,flag) roles ->
    exists source,source=fold_right RegionDo (RegionEnd YieldExit [selective_store_value store]) prefix /\
      selective_region_provenance [FloatingType Binary32] [] source [flag].
Proof.
  induction stores as [|store rest IH];intros prefix roles E.
  - cbn [classify_selective_stores] in E;inversion E;subst roles;split;[reflexivity|intros;contradiction].
  - cbn [classify_selective_stores] in E.
    destruct (selective_store_arithmetic prefix store) as [flag|] eqn:Safe;[|discriminate].
    destruct (classify_selective_stores prefix rest) as [tail|] eqn:Tail;[|discriminate].
    inversion E;subst roles;destruct (IH _ _ Tail) as [Source Certificates];split.
    + cbn [map fst];rewrite Source;reflexivity.
    + intros actual selected [Head|Member].
      * inversion Head;subst actual selected.
        unfold selective_store_arithmetic in Safe.
        destruct (summarize_selective_region _ _ _ _) as [flags|] eqn:Checked;[|discriminate].
        destruct flags as [|head [|extra restflags]];try discriminate;inversion Safe;subst head.
        eexists;split;[reflexivity|eapply summarize_selective_region_sound;exact Checked].
      * eapply Certificates;exact Member.
Qed.

Theorem selective_schema_separation_sound : forall schema values left right,
  selective_schema_separatedb schema left right=true ->
  Forall (argument_separation values) (contract_separations schema) -> argument_separation values (left,right).
Proof.
  intros schema values left right Checked Separations.
  apply Bool.andb_true_iff in Checked as [_ Checked].
  apply existsb_exists in Checked as [[a b] [Member Pair]].
  apply Forall_forall with (x:=(a,b)) in Separations;[|exact Member].
  apply Bool.orb_true_iff in Pair as [Direct|Reverse].
  - apply Bool.andb_true_iff in Direct as [L R];apply Nat.eqb_eq in L,R;cbn [fst snd] in L,R;subst;exact Separations.
  - apply Bool.andb_true_iff in Reverse as [L R];apply Nat.eqb_eq in L,R;cbn [fst snd] in L,R;subst.
    destruct Separations as [lv [rv [Left [Right Different]]]].
    exists rv,lv;cbn [fst snd] in *;split;[exact Right|split;[exact Left|congruence]].
Qed.

Theorem selective_output_separation_member : forall schema arithmetic all values left right,
  selective_schema_output_separationb schema arithmetic all=true ->
  Forall (argument_separation values) (contract_separations schema) ->
  In left arithmetic -> In right all -> ~In right arithmetic -> argument_separation values (left,right).
Proof.
  intros schema arithmetic all values left right Checked Contract Left Right Omitted.
  unfold selective_schema_output_separationb in Checked.
  apply forallb_forall with (x:=left) in Checked;[|exact Left].
  apply forallb_forall with (x:=right) in Checked.
  - eapply selective_schema_separation_sound;[exact Checked|exact Contract].
  - apply filter_In;split;[exact Right|].
    apply Bool.negb_true_iff.
    destruct (existsb (Nat.eqb right) arithmetic) eqn:Present;[|reflexivity].
    apply existsb_exists in Present as [position [Member Equal]];apply Nat.eqb_eq in Equal;subst;contradiction.
Qed.

Theorem derive_selective_fold_observation_outputs : forall iw schema parameters body plan,
  derive_selective_fold_observation iw schema parameters body=Some plan ->
  arithmetic_format plan=Binary32 /\
  0<arithmetic_elements_per_count plan<scalar_half iw Index /\
  forall position,In position (arithmetic_output_arguments plan) ->
    exists id view,nth_error parameters position=Some (id,FloatingMemrefType Binary32 view).
Proof.
  intros iw schema parameters body plan E;unfold derive_selective_fold_observation in E.
  destruct (region_exposes_floating_bits body) eqn:Bits;[discriminate|].
  destruct (describe_serial_rectangular body) as [description|] eqn:Description;[|discriminate].
  match type of E with context [if ?geometry then _ else _]=>destruct geometry eqn:Geometry end;[|discriminate].
  destruct (arithmetic_parameter_position (rectangular_rows description) parameters) as [count|] eqn:Count;[|discriminate].
  destruct (arithmetic_parameter_type (rectangular_rows description) parameters) as [ty|] eqn:ParameterType;[|discriminate].
  destruct ty as [scalar|view|format|format view];try discriminate;destruct scalar;try discriminate.
  match type of E with context [rectangular_pitch ?width ?facts ?columns]=>
    destruct (rectangular_pitch width facts columns) as [pitch|] eqn:Pitch end;[|discriminate].
  destruct (describe_selective_store_suffix (rectangular_body (rectangular_row description)))
    as [[local stores]|] eqn:Stores;[|discriminate].
  match type of E with context [classify_selective_stores ?prefix ?stores]=>
    destruct (classify_selective_stores prefix stores) as [roles|] eqn:Roles end;[|discriminate].
  match type of E with context [if ?coverage then _ else _]=>destruct coverage eqn:Coverage end;[|discriminate].
  destruct (arithmetic_output_positions_format Binary32 parameters (selective_arithmetic_views roles))
    as [[|first rest]|] eqn:Outputs;try discriminate.
  destruct (arithmetic_output_positions_format Binary32 parameters (selective_role_views roles)) as [positions|] eqn:All;[|discriminate].
  destruct (selective_schema_output_separationb schema (first::rest) positions) eqn:Separation;[|discriminate].
  inversion E;subst plan;cbn;split;[reflexivity|];split.
  - exact (proj1 (rectangular_pitch_sound _ _ _ _ Pitch)).
  - exact (arithmetic_output_positions_format_typed Binary32 (selective_arithmetic_views roles)
      parameters (first::rest) Outputs).
Qed.

Theorem derive_selective_fold_observation_refuses_bits : forall iw schema parameters body,
  region_exposes_floating_bits body=true -> derive_selective_fold_observation iw schema parameters body=None.
Proof. intros;unfold derive_selective_fold_observation;rewrite H;reflexivity. Qed.

Theorem derive_selective_fold_observation_caller_separation : forall iw schema parameters body plan values,
  derive_selective_fold_observation iw schema parameters body=Some plan ->
  Forall (argument_separation values) (contract_separations schema) ->
  exists positions,
    arithmetic_output_positions_format Binary32 parameters (selective_source_written_views body)=Some positions /\
    (forall position,In position positions ->
      exists id view,nth_error parameters position=Some (id,FloatingMemrefType Binary32 view)) /\
    (forall arithmetic exact,In arithmetic (arithmetic_output_arguments plan) -> In exact positions ->
      ~In exact (arithmetic_output_arguments plan) -> argument_separation values (arithmetic,exact)).
Proof.
  intros iw schema parameters body plan values Accepted Contract.
  destruct (derive_selective_fold_observation_source_certificate _ _ _ _ _ Accepted)
    as [description [local [stores [roles [positions Certificate]]]]].
  decompose [and] Certificate.
  exists positions;split.
  - match goal with H:selective_source_written_views body=_,A:arithmetic_output_positions_format _ _ _=Some positions |- _=>
      rewrite H;exact A end.
  - split.
    + eapply arithmetic_output_positions_format_typed;eassumption.
    + intros arithmetic exact Arithmetic Exact Omitted.
      eapply selective_output_separation_member;eassumption.
Qed.

Theorem derive_selective_fold_observation_source_stores : forall iw schema parameters body plan,
  derive_selective_fold_observation iw schema parameters body=Some plan ->
  exists description local stores roles,
    body=described_rectangular_region description /\
    rectangular_body (rectangular_row description)=fold_right RegionDo (selective_store_region stores) local /\
    forallb readonly_instructionb local=true /\
    selective_source_written_views body=map selective_store_view stores /\
    NoDup (map selective_store_view stores) /\
    (forall store flag,In (store,flag) roles ->
      selective_region_provenance [FloatingType Binary32] []
        (fold_right RegionDo (RegionEnd YieldExit [selective_store_value store])
          (rectangular_prefix description++rectangular_setup (rectangular_row description)++local)) [flag]) /\
    (forall store,In store stores ->
      affine_lookup
        (affine_prefix_facts ((rectangular_column_induction (rectangular_row description),affine_column_index)::
          affine_prefix_facts ((rectangular_row_induction description,affine_row_index)::
            affine_prefix_facts [] (rectangular_prefix description)) (rectangular_setup (rectangular_row description))) local)
        (selective_store_index store)=Some (row_major_affine (arithmetic_elements_per_count plan))).
Proof.
  intros iw schema parameters body plan Accepted.
  destruct (derive_selective_fold_observation_source_certificate _ _ _ _ _ Accepted)
    as [description [local [stores [roles [positions Certificate]]]]].
  decompose [and] Certificate.
  match goal with H:describe_selective_store_suffix _=Some _ |- _=>
    destruct (describe_selective_store_suffix_source _ _ _ H) as [Readonly Structure] end.
  match goal with H:classify_selective_stores _ _=Some _ |- _=>
    destruct (classify_selective_stores_source _ _ _ H) as [Members Origins] end.
  assert (Views:selective_role_views roles=map selective_store_view stores).
  { unfold selective_role_views;rewrite <-Members,map_map;reflexivity. }
  exists description,local,stores,roles;split.
  - eapply describe_serial_rectangular_sound;eassumption.
  - split;[exact Structure|];split;[exact Readonly|];split.
    + rewrite <-Views;eassumption.
    + split;[rewrite <-Views;eassumption|];split.
      * intros store flag Member;destruct (Origins _ _ Member) as [source [Source Checked]].
        subst source;exact Checked.
      * intros store Member;apply arithmetic_affine_indexb_sound.
        match goal with H:forallb _ stores=true |- _=>apply forallb_forall with (x:=store) in H;[exact H|exact Member] end.
Qed.

