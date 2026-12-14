(** * Selected normalized module and function declarations
    Function bodies are isolated. Attribute checks retain launch assertions. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding StructuredIR StaticTypes StaticStructured NormalizedTypes NormalizedPrimitive NormalizedStructured.
From Kcert.Spec.machine Require Import ByteEncoding Memref StaticAttributions.
From Kcert.Spec.target Require Import Launch.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Inductive function_role := ReferenceFunction | KernelFunction.
Definition role_name role := match role with ReferenceFunction=>"func.func" | KernelFunction=>"gpu.func" end.
Definition role_terminator role := match role with ReferenceFunction=>FunctionTerminator | KernelFunction=>KernelTerminator end.
Definition decode_role name := if String.eqb name "func.func" then Some ReferenceFunction else if String.eqb name "gpu.func" then Some KernelFunction else None.
Lemma decode_role_sound : forall name role,decode_role name=Some role -> name=role_name role.
Proof. intros name role H;unfold decode_role in H;destruct (String.eqb name "func.func") eqn:E.
- inversion H;subst;apply String.eqb_eq;exact E.
- destruct (String.eqb name "gpu.func") eqn:Eg;[inversion H;subst;apply String.eqb_eq;exact Eg|discriminate]. Qed.
Inductive declaration_attribute := UnitDeclaration | StringDeclaration (value:string) | I32DimensionsDeclaration (values:list Z) | UnsupportedDeclaration (name:string).
Fixpoint lookup_declaration (attrs:list (string*declaration_attribute)) (name:string) : option declaration_attribute := match attrs with []=>None | (key,value)::rest=>if String.eqb name key then Some value else lookup_declaration rest name end.
Fixpoint distinct_symbolsb names := match names with []=>true | name::rest=>negb (existsb (String.eqb name) rest) && distinct_symbolsb rest end.
Lemma distinct_symbolsb_spec : forall names,distinct_symbolsb names=true <-> NoDup names.
Proof.
  induction names as [|name rest IH];cbn;[split;constructor|]. rewrite Bool.andb_true_iff,Bool.negb_true_iff,IH.
  assert (E : existsb (String.eqb name) rest=false <-> ~In name rest).
  { split.
    - intros H Hin. assert (Ht : existsb (String.eqb name) rest=true).
      { apply existsb_exists;exists name;split;[exact Hin|apply String.eqb_refl]. } congruence.
    - intros H. destruct (existsb _ rest) eqn:Eb;[|reflexivity]. apply existsb_exists in Eb as [other [Hin Eq]]. apply String.eqb_eq in Eq;subst;contradiction. }
  rewrite E;split;[intros [Hnot Hdup];constructor;assumption|intros H;inversion H;auto].
Qed.
Definition visibility_valid value : Prop := value="public" \/ value="private" \/ value="nested".
Definition visibility_validb value := String.eqb value "public" || String.eqb value "private" || String.eqb value "nested".
Lemma visibility_validb_spec : forall value,visibility_validb value=true <-> visibility_valid value.
Proof. intros;unfold visibility_validb,visibility_valid;rewrite !Bool.orb_true_iff,!String.eqb_eq;tauto. Qed.
Definition known_dimensions_valid d : Prop := dimensions_positive d /\ dimensions_representable Index32 d.
Definition known_dimensions_validb d := dimensions_positiveb d && dimensions_representableb Index32 d.
Lemma known_dimensions_validb_spec : forall d,known_dimensions_validb d=true <-> known_dimensions_valid d.
Proof. intros;unfold known_dimensions_validb,known_dimensions_valid,dimensions_representableb,dimensions_representable;rewrite Bool.andb_true_iff,dimensions_positiveb_spec,!Bool.andb_true_iff,!Z.ltb_lt;tauto. Qed.
Definition dimension_values d := [dim_x d;dim_y d;dim_z d].
Definition decode_visibility value : option (option string) := match value with
| None=>Some None | Some (StringDeclaration visibility)=>if visibility_validb visibility then Some (Some visibility) else None | _=>None end.
Definition visibility_corresponds value decoded : Prop := match decoded with
| None=>value=None | Some visibility=>value=Some (StringDeclaration visibility) /\ visibility_valid visibility end.
Lemma decode_visibility_sound : forall value decoded,decode_visibility value=Some decoded -> visibility_corresponds value decoded.
Proof. intros [value|] decoded H;[destruct value;cbn in H;try discriminate|inversion H;reflexivity].
  destruct (visibility_validb value) eqn:E;[|discriminate];inversion H;subst;split;[reflexivity|apply visibility_validb_spec;exact E]. Qed.
Definition decode_known_dimensions value : option (option dimensions) := match value with
| None=>Some None | Some (I32DimensionsDeclaration [x;y;z])=>let d:={|dim_x:=x;dim_y:=y;dim_z:=z|} in
    if known_dimensions_validb d then Some (Some d) else None | _=>None end.
Definition known_dimensions_correspond value decoded : Prop := match decoded with
| None=>value=None | Some d=>value=Some (I32DimensionsDeclaration (dimension_values d)) /\ known_dimensions_valid d end.
Lemma decode_known_dimensions_sound : forall value decoded,decode_known_dimensions value=Some decoded -> known_dimensions_correspond value decoded.
Proof.
  intros [value|] decoded H;[destruct value;cbn -[known_dimensions_validb] in H;try discriminate|inversion H;reflexivity].
  destruct values as [|x [|y [|z [|extra rest]]]];try discriminate.
  destruct (known_dimensions_validb {|dim_x:=x;dim_y:=y;dim_z:=z|}) eqn:E;[|discriminate]. inversion H;subst;split;[reflexivity|apply known_dimensions_validb_spec;exact E].
Qed.
Definition known_block_key role := match role with ReferenceFunction=>"gpu.known_block_size" | KernelFunction=>"known_block_size" end.
Definition known_grid_key role := match role with ReferenceFunction=>"gpu.known_grid_size" | KernelFunction=>"known_grid_size" end.
Definition allowed_function_keys role := ["sym_visibility";known_block_key role;known_grid_key role]++match role with ReferenceFunction=>[] | KernelFunction=>["gpu.kernel"] end.
Definition allowed_function_keyb role key := existsb (String.eqb key) (allowed_function_keys role).
Lemma allowed_function_keyb_spec : forall role key,allowed_function_keyb role key=true <-> In key (allowed_function_keys role).
Proof. intros;unfold allowed_function_keyb;rewrite existsb_exists;split.
- intros [other [Hin E]];apply String.eqb_eq in E;subst;exact Hin.
- intros Hin;exists key;split;[exact Hin|apply String.eqb_refl]. Qed.
Definition kernel_markerb role attrs := match role with
| ReferenceFunction=>match lookup_declaration attrs "gpu.kernel" with None=>true | _=>false end
| KernelFunction=>match lookup_declaration attrs "gpu.kernel" with Some UnitDeclaration=>true | _=>false end end.
Definition kernel_marker role attrs : Prop := lookup_declaration attrs "gpu.kernel"=match role with ReferenceFunction=>None | KernelFunction=>Some UnitDeclaration end.
Lemma kernel_markerb_spec : forall role attrs,kernel_markerb role attrs=true <-> kernel_marker role attrs.
Proof.
  intros role attrs;destruct role;unfold kernel_markerb,kernel_marker.
  - destruct (lookup_declaration attrs "gpu.kernel") as [attribute|] eqn:E.
    + split;intros H;discriminate.
    + split;intros H;reflexivity.
  - destruct (lookup_declaration attrs "gpu.kernel") as [attribute|] eqn:E.
    + destruct attribute;cbn;split;intros H;try discriminate;reflexivity.
    + split;intros H;discriminate.
Qed.
Record function_properties := { property_visibility:option string;property_known_block:option dimensions;property_known_grid:option dimensions }.
Definition decode_function_properties role attrs : option function_properties :=
  if distinct_symbolsb (map fst attrs) && forallb (fun attr=>allowed_function_keyb role (fst attr)) attrs && kernel_markerb role attrs then
    match decode_visibility (lookup_declaration attrs "sym_visibility"),decode_known_dimensions (lookup_declaration attrs (known_block_key role)),decode_known_dimensions (lookup_declaration attrs (known_grid_key role)) with
    | Some visibility,Some block,Some grid=>Some {|property_visibility:=visibility;property_known_block:=block;property_known_grid:=grid|}
    | _,_,_=>None end else None.
Definition function_properties_correspond role attrs properties : Prop :=
  NoDup (map fst attrs) /\ Forall (fun attr=>In (fst attr) (allowed_function_keys role)) attrs /\ kernel_marker role attrs /\
  visibility_corresponds (lookup_declaration attrs "sym_visibility") (property_visibility properties) /\
  known_dimensions_correspond (lookup_declaration attrs (known_block_key role)) (property_known_block properties) /\
  known_dimensions_correspond (lookup_declaration attrs (known_grid_key role)) (property_known_grid properties).
Theorem decode_function_properties_sound : forall role attrs properties,
  decode_function_properties role attrs=Some properties -> function_properties_correspond role attrs properties.
Proof.
  intros role attrs properties H;unfold decode_function_properties in H.
  destruct (distinct_symbolsb (map fst attrs) && forallb (fun attr=>allowed_function_keyb role (fst attr)) attrs && kernel_markerb role attrs) eqn:E;[|discriminate].
  destruct (decode_visibility _) as [visibility|] eqn:Ev;[|discriminate].
  destruct (decode_known_dimensions (lookup_declaration attrs (known_block_key role))) as [block|] eqn:Eb;[|discriminate].
  destruct (decode_known_dimensions (lookup_declaration attrs (known_grid_key role))) as [grid|] eqn:Eg;[|discriminate].
  inversion H;subst;clear H;repeat rewrite Bool.andb_true_iff in E;destruct E as [[Ed Ea] Ek].
  split;[apply distinct_symbolsb_spec;exact Ed|]. split.
  - apply forallb_Forall_spec with (Pb:=fun attr=>allowed_function_keyb role (fst attr));[intros;apply allowed_function_keyb_spec|exact Ea].
  - split;[apply kernel_markerb_spec;exact Ek|]. split;[apply decode_visibility_sound;exact Ev|].
    split;apply decode_known_dimensions_sound;assumption.
Qed.
Fixpoint static_values values : option (list Z) := match values with []=>Some [] | Some value::rest=>match static_values rest with Some tail=>Some (value::tail) | None=>None end | None::_=>None end.
Lemma static_values_exact : forall values decoded,static_values values=Some decoded -> values=map (@Some Z) decoded.
Proof. induction values as [|[value|] rest IH];intros decoded H;cbn in H;try discriminate.
- inversion H;reflexivity.
- destruct (static_values rest) as [tail|] eqn:E;[|discriminate]. inversion H;subst;cbn;f_equal;apply IH;reflexivity. Qed.
Definition kind_space kind := match kind with WorkgroupAttribution=>WorkgroupSpace | PrivateAttribution=>PrivateSpace end.
Definition attribution_runtime_type format constraints := match format with
  | None=>MemrefType constraints | Some format=>FloatingMemrefType format constraints end.
Definition decode_static_view kind identity format constraints : option (static_attribution*runtime_type) :=
  match constraint_offset constraints,static_values (constraint_extents constraints),static_values (constraint_strides constraints) with
  | Some offset,Some extents,Some strides=>if space_eqb (constraint_space constraints) (kind_space kind) then
    Some ({|attribution_identity:=identity;attribution_kind_id:=kind;attribution_element:=constraint_element constraints;
      attribution_format:=format;attribution_offset:=offset;attribution_extents:=extents;attribution_strides:=strides|},
      attribution_runtime_type format constraints) else None
  | _,_,_=>None end.
Definition decode_static_attribution iw kind (source:nat*normalized_type) : option (static_attribution*runtime_type) :=
  match decode_normalized_type iw (snd source) with
  | Some (MemrefType constraints)=>decode_static_view kind (fst source) None constraints
  | Some (FloatingMemrefType format constraints)=>decode_static_view kind (fst source) (Some format) constraints
  | _=>None end.
Definition normalized_attribution_corresponds iw kind (source:nat*normalized_type) (decoded:static_attribution*runtime_type) : Prop :=
  exists format constraints,snd decoded=attribution_runtime_type format constraints /\
  normalized_type_corresponds iw (snd source) (attribution_runtime_type format constraints) /\
  attribution_format (fst decoded)=format /\ attribution_format_valid (fst decoded) /\
  attribution_identity (fst decoded)=fst source /\ attribution_kind_id (fst decoded)=kind /\
  attribution_element (fst decoded)=constraint_element constraints /\ constraint_space constraints=kind_space kind /\
  constraint_offset constraints=Some (attribution_offset (fst decoded)) /\
  constraint_extents constraints=map (@Some Z) (attribution_extents (fst decoded)) /\
  constraint_strides constraints=map (@Some Z) (attribution_strides (fst decoded)).
Lemma decode_static_view_sound : forall iw kind source format constraints decoded,
  normalized_type_corresponds iw (snd source) (attribution_runtime_type format constraints) ->
  decode_static_view kind (fst source) format constraints=Some decoded -> normalized_attribution_corresponds iw kind source decoded.
Proof.
  intros iw kind source format constraints decoded Hty H;unfold decode_static_view in H.
  destruct (constraint_offset constraints) as [offset|] eqn:Eo;[|discriminate].
  destruct (static_values (constraint_extents constraints)) as [extents|] eqn:Ex;[|discriminate].
  destruct (static_values (constraint_strides constraints)) as [strides|] eqn:Es;[|discriminate].
  destruct (space_eqb (constraint_space constraints) (kind_space kind)) eqn:Espace;[|discriminate].
  inversion H;subst;clear H;exists format,constraints.
  split;[reflexivity|]. split;[exact Hty|]. split;[reflexivity|]. split.
  - destruct format as [format|];[|exact I].
    pose proof (normalized_type_correspondence_valid _ _ _ Hty) as Hv.
    cbn [attribution_runtime_type runtime_type_valid attribution_format_valid] in Hv |- *;exact (proj2 Hv).
  - split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|]. split;[apply space_eqb_spec;exact Espace|].
    split;[exact Eo|]. split;apply static_values_exact;assumption.
Qed.
Theorem decode_static_attribution_sound : forall iw kind source decoded,
  decode_static_attribution iw kind source=Some decoded -> normalized_attribution_corresponds iw kind source decoded.
Proof.
  intros iw kind source decoded H;unfold decode_static_attribution in H.
  destruct (decode_normalized_type iw (snd source)) as [[scalar|constraints|floating|format constraints]|] eqn:Et;try discriminate.
  - eapply decode_static_view_sound with (format:=None) (constraints:=constraints);[apply decode_normalized_type_sound;exact Et|exact H].
  - eapply decode_static_view_sound with (format:=Some format) (constraints:=constraints);[apply decode_normalized_type_sound;exact Et|exact H].
Qed.
Fixpoint decode_attribution_list iw kind sources := match sources with []=>Some [] | source::rest=>
  match decode_static_attribution iw kind source,decode_attribution_list iw kind rest with Some head,Some tail=>Some (head::tail) | _,_=>None end end.
Theorem decode_attribution_list_sound : forall iw kind sources decoded,
  decode_attribution_list iw kind sources=Some decoded -> Forall2 (normalized_attribution_corresponds iw kind) sources decoded.
Proof.
  intros iw kind sources;induction sources as [|source rest IH];intros decoded H;cbn in H.
  - inversion H;constructor.
  - destruct (decode_static_attribution _ _ _) as [head|] eqn:E;[|discriminate]. destruct (decode_attribution_list _ _ _) as [tail|] eqn:Et;[|discriminate].
    inversion H;subst;constructor;[apply decode_static_attribution_sound;exact E|apply IH;reflexivity].
Qed.
Fixpoint decode_type_list iw sources := match sources with []=>Some [] | source::rest=>match decode_normalized_type iw source,decode_type_list iw rest with Some head,Some tail=>Some (head::tail) | _,_=>None end end.
Lemma decode_type_list_sound : forall iw sources decoded,decode_type_list iw sources=Some decoded -> Forall2 (normalized_type_corresponds iw) sources decoded.
Proof.
  intros iw sources;induction sources as [|source rest IH];intros decoded H;cbn in H.
  - inversion H;constructor.
  - destruct (decode_normalized_type _ _) as [head|] eqn:E;[|discriminate]. destruct (decode_type_list _ _) as [tail|] eqn:Et;[|discriminate]. inversion H;subst;constructor;[apply decode_normalized_type_sound;exact E|apply IH;reflexivity].
Qed.
Definition caller_parameterb ty := match ty with ScalarType _ | FloatingType _=>true | MemrefType constraints | FloatingMemrefType _ constraints=>space_eqb (constraint_space constraints) GlobalSpace end.
Definition caller_parameter ty : Prop := match ty with ScalarType _ | FloatingType _=>True | MemrefType constraints | FloatingMemrefType _ constraints=>constraint_space constraints=GlobalSpace end.
Lemma caller_parameterb_spec : forall ty,caller_parameterb ty=true <-> caller_parameter ty.
Proof. intros [ty|ty|ty|format ty];cbn;[tauto|apply space_eqb_spec|tauto|apply space_eqb_spec]. Qed.
Definition scalar_returnb ty := match ty with ScalarType _ | FloatingType _=>true | _=>false end.
Definition scalar_return ty : Prop := (exists scalar,ty=ScalarType scalar) \/ (exists format,ty=FloatingType format).
Lemma scalar_returnb_spec : forall ty,scalar_returnb ty=true <-> scalar_return ty.
Proof.
  intros [ty|ty|format|format ty];cbn [scalar_returnb];unfold scalar_return;split;intros H;
    try discriminate;try (destruct H as [[x E]|[x E]];discriminate);auto.
  - left;eexists;reflexivity.
  - right;eexists;reflexivity.
Qed.
Definition role_signatureb role (returns:list runtime_type) (workgroup private:list (static_attribution*runtime_type)) := match role with
| ReferenceFunction=>forallb scalar_returnb returns && Nat.eqb (List.length workgroup) 0 && Nat.eqb (List.length private) 0
| KernelFunction=>Nat.eqb (List.length returns) 0 end.
Definition role_signature role (returns:list runtime_type) (workgroup private:list (static_attribution*runtime_type)) : Prop := match role with
| ReferenceFunction=>Forall scalar_return returns /\ workgroup=[] /\ private=[] | KernelFunction=>returns=[] end.
Lemma role_signatureb_spec : forall role returns workgroup private,role_signatureb role returns workgroup private=true <-> role_signature role returns workgroup private.
Proof.
  intros;destruct role;cbn [role_signatureb role_signature].
  - rewrite !Bool.andb_true_iff,(forallb_Forall_spec _ _ _ scalar_returnb_spec),!Nat.eqb_eq,!length_zero_iff_nil;tauto.
  - rewrite Nat.eqb_eq,length_zero_iff_nil;tauto.
Qed.
Record normalized_function := {
  function_operation:string;function_symbol:string;function_parameters:list (nat*normalized_type);
  function_returns:list normalized_type;function_workgroup:list (nat*normalized_type);function_private:list (nat*normalized_type);
  function_attributes:list (string*declaration_attribute);function_region_count:nat;
  function_extra_fields:list string;function_operands:list nat;function_results:list nat;function_body:normalized_region;
}.
Record decoded_function := {
  decoded_function_symbol:string;decoded_function_role:function_role;decoded_function_parameters:list (nat*runtime_type);
  decoded_function_returns:list runtime_type;decoded_function_attributions:list static_attribution;
  decoded_function_properties:function_properties;decoded_function_region:decoded_region;
}.
Definition decode_normalized_function iw source : option decoded_function :=
  match decode_role (function_operation source) with Some role=>
  match decode_function_properties role (function_attributes source),decode_annotations iw (function_parameters source),decode_type_list iw (function_returns source),
        decode_attribution_list iw WorkgroupAttribution (function_workgroup source),decode_attribution_list iw PrivateAttribution (function_private source) with
  | Some properties,Some parameters,Some returns,Some workgroup,Some private=>
    if negb (String.eqb (function_symbol source) "") && Nat.eqb (function_region_count source) 1 &&
      Nat.eqb (List.length (function_extra_fields source)) 0 && Nat.eqb (List.length (function_operands source)) 0 && Nat.eqb (List.length (function_results source)) 0 && forallb caller_parameterb parameters && role_signatureb role returns workgroup private then
    match decode_normalized_region iw empty_type_environment (role_terminator role) returns (function_body source) with Some body=>
      if list_equalb Nat.eqb (decoded_argument_ids body) (map fst (function_parameters source)++map (fun pair=>attribution_identity (fst pair)) (workgroup++private)) &&
         list_equalb runtime_type_eqb (decoded_argument_types body) (parameters++map snd (workgroup++private)) then
        Some {|decoded_function_symbol:=function_symbol source;decoded_function_role:=role;
          decoded_function_parameters:=combine (map fst (function_parameters source)) parameters;decoded_function_returns:=returns;
          decoded_function_attributions:=map fst (workgroup++private);decoded_function_properties:=properties;decoded_function_region:=body|}
      else None | None=>None end else None
  | _,_,_,_,_=>None end | None=>None end.
Inductive normalized_function_corresponds (iw:index_width) : normalized_function -> decoded_function -> Prop :=
| NormalizedFunctionCorresponds : forall source role properties parameters returns workgroup private body,
    function_operation source=role_name role -> function_symbol source<>"" -> function_region_count source=1%nat -> function_extra_fields source=[] -> function_operands source=[] -> function_results source=[] ->
    function_properties_correspond role (function_attributes source) properties ->
    Forall2 (normalized_type_corresponds iw) (map snd (function_parameters source)) parameters -> Forall caller_parameter parameters ->
    Forall2 (normalized_type_corresponds iw) (function_returns source) returns ->
    Forall2 (normalized_attribution_corresponds iw WorkgroupAttribution) (function_workgroup source) workgroup ->
    Forall2 (normalized_attribution_corresponds iw PrivateAttribution) (function_private source) private -> role_signature role returns workgroup private ->
    normalized_region_corresponds iw empty_type_environment (role_terminator role) returns (function_body source) body ->
    decoded_argument_ids body=map fst (function_parameters source)++map (fun pair=>attribution_identity (fst pair)) (workgroup++private) ->
    decoded_argument_types body=parameters++map snd (workgroup++private) ->
    normalized_function_corresponds iw source
      {|decoded_function_symbol:=function_symbol source;decoded_function_role:=role;
        decoded_function_parameters:=combine (map fst (function_parameters source)) parameters;decoded_function_returns:=returns;
        decoded_function_attributions:=map fst (workgroup++private);decoded_function_properties:=properties;decoded_function_region:=body|}.
Theorem decode_normalized_function_sound : forall iw source decoded,
  decode_normalized_function iw source=Some decoded -> normalized_function_corresponds iw source decoded.
Proof.
  intros iw source decoded H;unfold decode_normalized_function in H.
  destruct (decode_role _) as [role|] eqn:Er;[|discriminate].
  destruct (decode_function_properties _ _) as [properties|] eqn:Ep;[|discriminate].
  destruct (decode_annotations _ _) as [parameters|] eqn:Eparams;[|discriminate].
  destruct (decode_type_list _ _) as [returns|] eqn:Ereturns;[|discriminate].
  destruct (decode_attribution_list iw WorkgroupAttribution _) as [workgroup|] eqn:Ewg;[|discriminate].
  destruct (decode_attribution_list iw PrivateAttribution _) as [private|] eqn:Epriv;[|discriminate].
  destruct (negb (String.eqb (function_symbol source) "") && Nat.eqb (function_region_count source) 1 && Nat.eqb (List.length (function_extra_fields source)) 0 && Nat.eqb (List.length (function_operands source)) 0 && Nat.eqb (List.length (function_results source)) 0 && forallb caller_parameterb parameters && role_signatureb role returns workgroup private) eqn:E;[|discriminate].
  destruct (decode_normalized_region iw empty_type_environment (role_terminator role) returns _) as [body|] eqn:Ebody;[|discriminate].
  destruct (list_equalb Nat.eqb _ _ && list_equalb runtime_type_eqb _ _) eqn:Eargs;[|discriminate].
  inversion H;subst;clear H. repeat rewrite Bool.andb_true_iff in E;destruct E as [[[[[[Esymbol Ecount] Eextra] Eoperands] Eresults] Ecaller] Esig].
  apply Bool.andb_true_iff in Eargs as [Eids Etypes].
  eapply NormalizedFunctionCorresponds.
  - apply decode_role_sound;exact Er.
  - apply Bool.negb_true_iff in Esymbol;intros Eq;rewrite Eq,String.eqb_refl in Esymbol;discriminate.
  - apply Nat.eqb_eq;exact Ecount.
  - apply length_zero_iff_nil;apply Nat.eqb_eq;exact Eextra.
  - apply length_zero_iff_nil;apply Nat.eqb_eq;exact Eoperands.
  - apply length_zero_iff_nil;apply Nat.eqb_eq;exact Eresults.
  - apply decode_function_properties_sound;exact Ep.
  - apply decode_annotations_sound;exact Eparams.
  - apply forallb_Forall_spec with (Pb:=caller_parameterb);[apply caller_parameterb_spec|exact Ecaller].
  - apply decode_type_list_sound;exact Ereturns.
  - apply decode_attribution_list_sound;exact Ewg.
  - apply decode_attribution_list_sound;exact Epriv.
  - apply role_signatureb_spec;exact Esig.
  - apply decode_normalized_region_sound;exact Ebody.
  - apply (list_equalb_spec _ _ Nat.eqb_eq);exact Eids.
  - apply (list_equalb_spec _ _ runtime_type_eqb_spec);exact Etypes.
Qed.
Theorem normalized_function_typed : forall iw source decoded,
  normalized_function_corresponds iw source decoded ->
  region_typed iw (decoded_local_environment (decoded_function_region decoded)) ReturnExit
    (decoded_function_returns decoded) (decoded_body (decoded_function_region decoded)).
Proof. intros iw source decoded H;destruct H;cbn;match goal with Hr:normalized_region_corresponds _ _ _ _ _ _ |- _ => pose proof (normalized_region_typed _ _ _ _ _ _ Hr) as Htyped;destruct role;exact Htyped end. Qed.
Theorem normalized_function_unique_arguments : forall iw source decoded,
  normalized_function_corresponds iw source decoded -> NoDup (decoded_argument_ids (decoded_function_region decoded)).
Proof. intros iw source decoded H;destruct H;cbn;eapply normalized_region_unique_arguments;eassumption. Qed.
Theorem normalized_kernel_returns_void : forall iw source decoded,
  normalized_function_corresponds iw source decoded -> decoded_function_role decoded=KernelFunction -> decoded_function_returns decoded=[].
Proof. intros iw source decoded H;destruct H;cbn;intros E;subst role;match goal with Hs:role_signature KernelFunction _ _ _ |- _=>exact Hs end. Qed.
Definition role_eqb a b := match a,b with ReferenceFunction,ReferenceFunction | KernelFunction,KernelFunction=>true | _,_=>false end.
Lemma role_eqb_spec : forall a b,role_eqb a b=true <-> a=b.
Proof. destruct a,b;cbn;split;intros H;try discriminate;reflexivity. Qed.
Fixpoint decode_function_list iw role sources : option (list decoded_function) := match sources with []=>Some [] | source::rest=>
  match decode_normalized_function iw source,decode_function_list iw role rest with Some function,Some tail=>
    if role_eqb (decoded_function_role function) role then Some (function::tail) else None | _,_=>None end end.
Definition scoped_function_corresponds iw role source decoded : Prop := normalized_function_corresponds iw source decoded /\ decoded_function_role decoded=role.
Lemma decode_function_list_sound : forall iw role sources decoded,
  decode_function_list iw role sources=Some decoded -> Forall2 (scoped_function_corresponds iw role) sources decoded.
Proof.
  intros iw role sources;induction sources as [|source rest IH];intros decoded H;cbn in H.
  - inversion H;constructor.
  - destruct (decode_normalized_function _ _) as [function|] eqn:Ef;[|discriminate]. destruct (decode_function_list _ _ _) as [tail|] eqn:Et;[|discriminate].
    destruct (role_eqb _ _) eqn:Er;[|discriminate]. inversion H;subst;constructor.
    + split;[apply decode_normalized_function_sound;exact Ef|apply role_eqb_spec;exact Er].
    + apply IH;reflexivity.
Qed.
Definition decode_optional_unit value : option bool := match value with None=>Some false | Some UnitDeclaration=>Some true | _=>None end.
Definition optional_unit_corresponds value (present:bool) : Prop := value=if present then Some UnitDeclaration else None.
Lemma decode_optional_unit_sound : forall value present,decode_optional_unit value=Some present -> optional_unit_corresponds value present.
Proof. intros [value|] present H.
- destruct value;cbn in H;try discriminate;inversion H;reflexivity.
- cbn in H;inversion H;reflexivity. Qed.
Definition envelope_keys (container:bool) := if container then ["sym_visibility";"gpu.container_module"] else ["sym_visibility"].
Definition optional_symbol_valid (symbol visibility:option string) : Prop := match symbol with Some name=>name<>"" | None=>visibility=None end.
Definition optional_symbol_validb (symbol visibility:option string) := match symbol with Some name=>negb (String.eqb name "") | None=>match visibility with None=>true | _=>false end end.
Lemma optional_symbol_validb_spec : forall symbol visibility,optional_symbol_validb symbol visibility=true <-> optional_symbol_valid symbol visibility.
Proof. intros [name|] [visibility|];cbn [optional_symbol_validb optional_symbol_valid];try (split;intros H;discriminate).
- rewrite Bool.negb_true_iff,String.eqb_neq;tauto.
- rewrite Bool.negb_true_iff,String.eqb_neq;tauto.
- tauto. Qed.
Record envelope_properties := { envelope_visibility:option string;envelope_container:bool }.
Definition decode_envelope_properties container symbol attrs : option envelope_properties :=
  if distinct_symbolsb (map fst attrs) && forallb (fun attr=>existsb (String.eqb (fst attr)) (envelope_keys container)) attrs then
    match decode_visibility (lookup_declaration attrs "sym_visibility"),decode_optional_unit (lookup_declaration attrs "gpu.container_module") with
    | Some visibility,Some marker=>if optional_symbol_validb symbol visibility then Some {|envelope_visibility:=visibility;envelope_container:=marker|} else None
    | _,_=>None end else None.
Definition envelope_properties_correspond container symbol attrs properties : Prop :=
  NoDup (map fst attrs) /\ Forall (fun attr=>In (fst attr) (envelope_keys container)) attrs /\
  visibility_corresponds (lookup_declaration attrs "sym_visibility") (envelope_visibility properties) /\
  optional_unit_corresponds (lookup_declaration attrs "gpu.container_module") (envelope_container properties) /\
  optional_symbol_valid symbol (envelope_visibility properties).
Lemma string_memberb_spec : forall name names,existsb (String.eqb name) names=true <-> In name names.
Proof. intros;rewrite existsb_exists;split.
- intros [other [Hin E]];apply String.eqb_eq in E;subst;exact Hin.
- intros Hin;exists name;split;[exact Hin|apply String.eqb_refl]. Qed.
Theorem decode_envelope_properties_sound : forall container symbol attrs properties,
  decode_envelope_properties container symbol attrs=Some properties -> envelope_properties_correspond container symbol attrs properties.
Proof.
  intros container symbol attrs properties H;unfold decode_envelope_properties in H.
  destruct (distinct_symbolsb _ && forallb _ _) eqn:E;[|discriminate].
  destruct (decode_visibility _) as [visibility|] eqn:Ev;[|discriminate]. destruct (decode_optional_unit _) as [marker|] eqn:Em;[|discriminate].
  destruct (optional_symbol_validb _ _) eqn:Es;[|discriminate]. inversion H;subst;clear H.
  apply Bool.andb_true_iff in E as [Ed Ea]. split;[apply distinct_symbolsb_spec;exact Ed|]. split.
  - apply forallb_Forall_spec with (Pb:=fun attr=>existsb (String.eqb (fst attr)) (envelope_keys container));[intros;apply string_memberb_spec|exact Ea].
  - split;[apply decode_visibility_sound;exact Ev|]. split;[apply decode_optional_unit_sound;exact Em|apply optional_symbol_validb_spec;exact Es].
Qed.
Record normalized_envelope_header := {
  envelope_operation:string;envelope_region_count:nat;envelope_block_count:nat;
  envelope_block_arguments:list (nat*normalized_type);envelope_operands:list nat;envelope_results:list nat;envelope_extra_fields:list string;
}.
Definition envelope_header_check name source := String.eqb (envelope_operation source) name && Nat.eqb (envelope_region_count source) 1 &&
  Nat.eqb (envelope_block_count source) 1 && Nat.eqb (List.length (envelope_block_arguments source)) 0 &&
  Nat.eqb (List.length (envelope_operands source)) 0 && Nat.eqb (List.length (envelope_results source)) 0 && Nat.eqb (List.length (envelope_extra_fields source)) 0.
Definition envelope_header_valid name source : Prop := envelope_operation source=name /\ envelope_region_count source=1%nat /\ envelope_block_count source=1%nat /\
  envelope_block_arguments source=[] /\ envelope_operands source=[] /\ envelope_results source=[] /\ envelope_extra_fields source=[].
Theorem envelope_header_check_spec : forall name source,envelope_header_check name source=true <-> envelope_header_valid name source.
Proof. intros;unfold envelope_header_check,envelope_header_valid;rewrite !Bool.andb_true_iff,String.eqb_eq,!Nat.eqb_eq,!length_zero_iff_nil;tauto. Qed.
Record normalized_gpu_module := { gpu_module_header:normalized_envelope_header;gpu_module_symbol:string;gpu_module_attributes:list (string*declaration_attribute);gpu_module_functions:list normalized_function }.
Record decoded_gpu_module := { decoded_gpu_symbol:string;decoded_gpu_properties:envelope_properties;decoded_gpu_functions:list decoded_function }.
Definition decode_normalized_gpu_module iw source : option decoded_gpu_module :=
  if envelope_header_check "gpu.module" (gpu_module_header source) then
    match decode_envelope_properties false (Some (gpu_module_symbol source)) (gpu_module_attributes source),decode_function_list iw KernelFunction (gpu_module_functions source) with
    | Some properties,Some functions=>if distinct_symbolsb (map decoded_function_symbol functions) then
      Some {|decoded_gpu_symbol:=gpu_module_symbol source;decoded_gpu_properties:=properties;decoded_gpu_functions:=functions|} else None
    | _,_=>None end else None.
Inductive normalized_gpu_module_corresponds (iw:index_width) : normalized_gpu_module -> decoded_gpu_module -> Prop :=
| NormalizedGpuModuleCorresponds : forall source properties functions,
  envelope_header_valid "gpu.module" (gpu_module_header source) ->
  envelope_properties_correspond false (Some (gpu_module_symbol source)) (gpu_module_attributes source) properties ->
  Forall2 (scoped_function_corresponds iw KernelFunction) (gpu_module_functions source) functions -> NoDup (map decoded_function_symbol functions) ->
  normalized_gpu_module_corresponds iw source {|decoded_gpu_symbol:=gpu_module_symbol source;decoded_gpu_properties:=properties;decoded_gpu_functions:=functions|}.
Theorem decode_normalized_gpu_module_sound : forall iw source decoded,
  decode_normalized_gpu_module iw source=Some decoded -> normalized_gpu_module_corresponds iw source decoded.
Proof.
  intros iw source decoded H;unfold decode_normalized_gpu_module in H.
  destruct (envelope_header_check _ _) eqn:Eh;[|discriminate]. destruct (decode_envelope_properties _ _ _) as [properties|] eqn:Ep;[|discriminate].
  destruct (decode_function_list _ _ _) as [functions|] eqn:Ef;[|discriminate]. destruct (distinct_symbolsb _) eqn:Ed;[|discriminate]. inversion H;subst.
  constructor;[apply envelope_header_check_spec;exact Eh|apply decode_envelope_properties_sound;exact Ep|apply decode_function_list_sound;exact Ef|apply distinct_symbolsb_spec;exact Ed].
Qed.
Inductive normalized_module_item := ReferenceModuleItem (function:normalized_function) | GpuModuleItem (module:normalized_gpu_module) | UnsupportedModuleItem (name:string).
Inductive decoded_module_item := DecodedReferenceItem (function:decoded_function) | DecodedGpuItem (module:decoded_gpu_module).
Definition decoded_item_symbol item := match item with DecodedReferenceItem function=>decoded_function_symbol function | DecodedGpuItem module=>decoded_gpu_symbol module end.
Definition decode_module_item iw source : option decoded_module_item := match source with
| ReferenceModuleItem function=>match decode_normalized_function iw function with Some decoded=>if role_eqb (decoded_function_role decoded) ReferenceFunction then Some (DecodedReferenceItem decoded) else None | None=>None end
| GpuModuleItem module=>match decode_normalized_gpu_module iw module with Some decoded=>Some (DecodedGpuItem decoded) | None=>None end
| UnsupportedModuleItem _=>None end.
Inductive normalized_module_item_corresponds (iw:index_width) : normalized_module_item -> decoded_module_item -> Prop :=
| ReferenceItemCorresponds : forall source decoded,scoped_function_corresponds iw ReferenceFunction source decoded -> normalized_module_item_corresponds iw (ReferenceModuleItem source) (DecodedReferenceItem decoded)
| GpuItemCorresponds : forall source decoded,normalized_gpu_module_corresponds iw source decoded -> normalized_module_item_corresponds iw (GpuModuleItem source) (DecodedGpuItem decoded).
Theorem decode_module_item_sound : forall iw source decoded,decode_module_item iw source=Some decoded -> normalized_module_item_corresponds iw source decoded.
Proof.
  intros iw [source|source|name] decoded H;cbn [decode_module_item] in H;try discriminate.
  - destruct (decode_normalized_function _ _) as [function|] eqn:E;[|discriminate]. destruct (role_eqb _ _) eqn:Er;[|discriminate]. inversion H;subst;constructor;split;[apply decode_normalized_function_sound;exact E|apply role_eqb_spec;exact Er].
  - destruct (decode_normalized_gpu_module _ _) as [module|] eqn:E;[|discriminate]. inversion H;subst;constructor;apply decode_normalized_gpu_module_sound;exact E.
Qed.
Fixpoint decode_module_items iw sources := match sources with []=>Some [] | source::rest=>match decode_module_item iw source,decode_module_items iw rest with Some head,Some tail=>Some (head::tail) | _,_=>None end end.
Lemma decode_module_items_sound : forall iw sources decoded,decode_module_items iw sources=Some decoded -> Forall2 (normalized_module_item_corresponds iw) sources decoded.
Proof.
  intros iw sources;induction sources as [|source rest IH];intros decoded H;cbn in H.
  - inversion H;constructor.
  - destruct (decode_module_item _ _) as [head|] eqn:E;[|discriminate]. destruct (decode_module_items _ _) as [tail|] eqn:Et;[|discriminate]. inversion H;subst;constructor;[apply decode_module_item_sound;exact E|apply IH;reflexivity].
Qed.
Record normalized_module := { module_header:normalized_envelope_header;module_symbol:option string;module_attributes:list (string*declaration_attribute);module_items:list normalized_module_item }.
Record decoded_module := { decoded_module_symbol:option string;decoded_module_properties:envelope_properties;decoded_module_items:list decoded_module_item }.
Definition decode_normalized_module iw source : option decoded_module :=
  if envelope_header_check "builtin.module" (module_header source) then
    match decode_envelope_properties true (module_symbol source) (module_attributes source),decode_module_items iw (module_items source) with
    | Some properties,Some items=>if distinct_symbolsb (map decoded_item_symbol items) then
      Some {|decoded_module_symbol:=module_symbol source;decoded_module_properties:=properties;decoded_module_items:=items|} else None
    | _,_=>None end else None.
Inductive normalized_module_corresponds (iw:index_width) : normalized_module -> decoded_module -> Prop :=
| NormalizedModuleCorresponds : forall source properties items,
  envelope_header_valid "builtin.module" (module_header source) -> envelope_properties_correspond true (module_symbol source) (module_attributes source) properties ->
  Forall2 (normalized_module_item_corresponds iw) (module_items source) items -> NoDup (map decoded_item_symbol items) ->
  normalized_module_corresponds iw source {|decoded_module_symbol:=module_symbol source;decoded_module_properties:=properties;decoded_module_items:=items|}.
Theorem decode_normalized_module_sound : forall iw source decoded,
  decode_normalized_module iw source=Some decoded -> normalized_module_corresponds iw source decoded.
Proof.
  intros iw source decoded H;unfold decode_normalized_module in H.
  destruct (envelope_header_check _ _) eqn:Eh;[|discriminate]. destruct (decode_envelope_properties _ _ _) as [properties|] eqn:Ep;[|discriminate].
  destruct (decode_module_items _ _) as [items|] eqn:Ei;[|discriminate]. destruct (distinct_symbolsb _) eqn:Ed;[|discriminate]. inversion H;subst.
  constructor;[apply envelope_header_check_spec;exact Eh|apply decode_envelope_properties_sound;exact Ep|apply decode_module_items_sound;exact Ei|apply distinct_symbolsb_spec;exact Ed].
Qed.
