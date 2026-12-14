(** * Source-bound arithmetic output descriptors for conservative flat and rectangular loops.
    Only stores of checked arithmetic results receive a NaN relation.
    This descriptor defines an observation; numerical execution coupling is
    separate from deterministic source admission and exact pass refinement. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingOps FloatingCompute StructuredIR RuntimeTypes.
From Kcert.Analyses Require Import mapping.SerialElementwiseForm prefix.ConstantPrefixBindings mapping.SerialRectangularForm memory.IndexProvenance mapping.RectangularAccessPlan.
Import ListNotations.
Open Scope Z_scope.

Record arithmetic_observation_plan := {
  arithmetic_format:floating_format;
  arithmetic_count_argument:nat;
  arithmetic_elements_per_count:Z;
  arithmetic_output_arguments:list nat;
}.
Fixpoint arithmetic_parameter_position id (parameters:list (nat*runtime_type)) : option nat := match parameters with
  | []=>None
  | (key,_)::rest=>if Nat.eqb id key then Some 0%nat
      else option_map S (arithmetic_parameter_position id rest) end.
Definition arithmetic_parameter_type id parameters :=
  match arithmetic_parameter_position id parameters with
  | Some position=>option_map snd (nth_error parameters position) | None=>None end.
Fixpoint arithmetic_store_views_format format induction results body : option (list nat) := match body with
  | RegionEnd YieldExit []=>Some []
  | RegionDo (LoadInstruction _ _ [index]) following=>
      if Nat.eqb index induction then arithmetic_store_views_format format induction results following else None
  (* Scalar results, such as combined comparison flags, are never stored
     floating values and leave the arithmetic origins unchanged. *)
  | RegionDo (ScalarInstruction _ _ _) following=>
      arithmetic_store_views_format format induction results following
  | RegionDo (FloatingInstruction result (FloatBinary actual NearestEven _) _) following
  | RegionDo (FloatingInstruction result (FloatUnary actual NearestEven _) _) following
  | RegionDo (FloatingInstruction result (FloatFMA actual NearestEven) _) following=>
      if floating_format_eqb actual format then
        arithmetic_store_views_format format induction (result::results) following else None
  | RegionDo (FloatingInstruction result FloatExtend _) following=>
      if floating_format_eqb Binary32 format then
        arithmetic_store_views_format format induction (result::results) following else None
  | RegionDo (FloatingInstruction result (FloatSoftwareUnary _) _) following=>
      if floating_format_eqb Binary32 format then
        arithmetic_store_views_format format induction (result::results) following else None
  | RegionDo (FloatingInstruction result (FloatSoftwareBinary _) _) following=>
      if floating_format_eqb Binary32 format then
        arithmetic_store_views_format format induction (result::results) following else None
  (* Declared hardware results are arithmetic origins; a source containing one
     receives the separate hardware-arithmetic native descriptor, never the
     NaN-class descriptor (see source_api_has_hardware_arithmetic). *)
  | RegionDo (FloatingInstruction result (FloatHardwareUnary _) _) following
  | RegionDo (FloatingInstruction result (FloatHardwareBinary _) _) following=>
      if floating_format_eqb Binary32 format then
        arithmetic_store_views_format format induction (result::results) following else None
  | RegionDo (FloatingInstruction result (FloatTruncate NearestEven) _) following=>
      if floating_format_eqb Binary16 format then
        arithmetic_store_views_format format induction (result::results) following else None
  | RegionDo (FloatingInstruction _ (FloatCompare actual _) _) following=>
      if floating_format_eqb actual format then
        arithmetic_store_views_format format induction results following else None
  (* A lazy software unary can return its loaded operand unchanged, so its
     result is not an arithmetic origin. Later arithmetic on it is. *)
  | RegionDo (FloatingInstruction _ (FloatGuardedSoftwareUnary _) _) following=>
      if floating_format_eqb Binary32 format then
        arithmetic_store_views_format format induction results following else None
  | RegionDo (FloatingInstruction result (FloatSelect actual) [_;yes;no]) following=>
      if floating_format_eqb actual format &&
        (existsb (Nat.eqb yes) results || existsb (Nat.eqb no) results) then
        arithmetic_store_views_format format induction (result::results) following else None
  | RegionDo (StoreInstruction view value [index]) following=>
      if Nat.eqb index induction && existsb (Nat.eqb value) results then
        option_map (fun views=>view::views) (arithmetic_store_views_format format induction results following)
      else None
  | _=>None end.
Definition arithmetic_store_views := arithmetic_store_views_format Binary32.
Definition arithmetic_constant_prefix instruction := match instruction with
  | ScalarInstruction _ operation []=>match scalar_instruction operation with Constant _=>true | _=>false end
  | FloatingInstruction _ (FloatConstant _ _) []=>true
  | _=>false end.
Fixpoint arithmetic_output_positions_format format parameters views : option (list nat) := match views with
  | []=>Some []
  | view::rest=>match arithmetic_parameter_position view parameters,arithmetic_parameter_type view parameters,
      arithmetic_output_positions_format format parameters rest with
    | Some position,Some (FloatingMemrefType actual _),Some tail=>
      if floating_format_eqb actual format then Some (position::tail) else None
    | _,_,_=>None end end.
Definition derive_flat_arithmetic_observation_format format parameters body : option arithmetic_observation_plan :=
  match describe_serial_elementwise body with
  | Some description=>
      if forallb arithmetic_constant_prefix (elementwise_prefix description) &&
        prefix_has_index_constant (elementwise_prefix description) (elementwise_lower description) 0 &&
        prefix_has_index_constant (elementwise_prefix description) (elementwise_step description) 1 then
        match arithmetic_parameter_position (elementwise_upper description) parameters,
          arithmetic_parameter_type (elementwise_upper description) parameters,
          arithmetic_store_views_format format (elementwise_induction description) [] (elementwise_body description) with
        | Some count,Some (ScalarType Index),Some views=>
            match arithmetic_output_positions_format format parameters views with
            | Some outputs=>Some {|arithmetic_format:=format;arithmetic_count_argument:=count;arithmetic_elements_per_count:=1;arithmetic_output_arguments:=outputs|}
            | None=>None end
        | _,_,_=>None end
      else None
  | None=>None end.
Definition arithmetic_output_positions := arithmetic_output_positions_format Binary32.
Definition derive_flat_arithmetic_observation parameters body :=
  match derive_flat_arithmetic_observation_format Binary32 parameters body with
  | Some plan=>Some plan
  | None=>derive_flat_arithmetic_observation_format Binary16 parameters body end.
(** Rectangular stores use affine facts from their actual instruction position.
    Setup reads are admitted by the source checker. Only arithmetic results
    produced in the element body receive the native NaN observation relation. *)
Definition arithmetic_affine_indexb pitch facts index := match affine_lookup facts index with
  | Some expression=>affine_index_eqb expression (row_major_affine pitch)
  | None=>false end.
Fixpoint arithmetic_affine_store_views pitch facts results body : option (list nat) := match body with
  | RegionEnd YieldExit []=>Some []
  | RegionDo (ScalarInstruction result operation operands) following=>
      arithmetic_affine_store_views pitch
        (affine_instruction_facts facts (ScalarInstruction result operation operands)) results following
  | RegionDo (LoadInstruction _ _ [index]) following=>
      if arithmetic_affine_indexb pitch facts index then
        arithmetic_affine_store_views pitch facts results following else None
  | RegionDo (FloatingInstruction result (FloatBinary Binary32 NearestEven _) _) following
  | RegionDo (FloatingInstruction result (FloatUnary Binary32 NearestEven _) _) following
  | RegionDo (FloatingInstruction result (FloatFMA Binary32 NearestEven) _) following=>
      arithmetic_affine_store_views pitch facts (result::results) following
  | RegionDo (FloatingInstruction result (FloatSoftwareUnary _) _) following=>
      arithmetic_affine_store_views pitch facts (result::results) following
  | RegionDo (FloatingInstruction result (FloatSoftwareBinary _) _) following=>
      arithmetic_affine_store_views pitch facts (result::results) following
  | RegionDo (StoreInstruction view value [index]) following=>
      if arithmetic_affine_indexb pitch facts index && existsb (Nat.eqb value) results then
        option_map (fun views=>view::views) (arithmetic_affine_store_views pitch facts results following)
      else None
  | _=>None end.
Definition derive_rectangular_arithmetic_observation iw parameters body : option arithmetic_observation_plan :=
  match describe_serial_rectangular body with
  | Some description=>let row:=rectangular_row description in
      let prefix:=rectangular_prefix description in
      if forallb arithmetic_constant_prefix prefix &&
        prefix_has_index_constant prefix (rectangular_lower description) 0 &&
        prefix_has_index_constant prefix (rectangular_step description) 1 &&
        Nat.eqb (rectangular_inner_lower row) (rectangular_lower description) &&
        Nat.eqb (rectangular_inner_step row) (rectangular_step description) then
        let row_facts:=affine_prefix_facts
          ((rectangular_row_induction description,affine_row_index)::affine_prefix_facts [] prefix)
          (rectangular_setup row) in
        match arithmetic_parameter_position (rectangular_rows description) parameters,
          arithmetic_parameter_type (rectangular_rows description) parameters,
          rectangular_pitch iw row_facts (rectangular_columns row) with
        | Some count,Some (ScalarType Index),Some pitch=>
            match arithmetic_affine_store_views pitch
              ((rectangular_column_induction row,affine_column_index)::row_facts) [] (rectangular_body row) with
            | Some views=>match arithmetic_output_positions parameters views with
                | Some outputs=>Some {|arithmetic_format:=Binary32;arithmetic_count_argument:=count;arithmetic_elements_per_count:=pitch;
                    arithmetic_output_arguments:=outputs|}
                | None=>None end
            | None=>None end
        | _,_,_=>None end
      else None
  | None=>None end.
Definition derive_arithmetic_observation iw parameters body :=
  match derive_flat_arithmetic_observation parameters body with
  | Some plan=>Some plan
  | None=>derive_rectangular_arithmetic_observation iw parameters body end.
Fixpoint region_has_binary_arithmetic body := match body with
  | RegionDo (FloatingInstruction _ (FloatBinary _ _ _) _) _
  | RegionDo (FloatingInstruction _ (FloatUnary _ _ _) _) _
  | RegionDo (FloatingInstruction _ (FloatFMA _ _) _) _=>true
  | RegionDo (FloatingInstruction _ (FloatSoftwareUnary _) _) _=>true
  | RegionDo (FloatingInstruction _ (FloatSoftwareBinary _) _) _=>true
  | RegionDo (FloatingInstruction _ (FloatGuardedSoftwareUnary _) _) _=>true
  | RegionDo (FloatingInstruction _ (FloatHardwareUnary _) _) _=>true
  | RegionDo (FloatingInstruction _ (FloatHardwareBinary _) _) _=>true
  | RegionDo (FloatingInstruction _ FloatExtend _) _=>true
  | RegionDo (FloatingInstruction _ (FloatTruncate _) _) _=>true
  | RegionDo (ForInstruction _ _ _ _ _ _ _ _ nested) following=>
      region_has_binary_arithmetic nested || region_has_binary_arithmetic following
  | RegionDo (IfInstruction _ _ _ yes no) following=>
      region_has_binary_arithmetic yes || region_has_binary_arithmetic no || region_has_binary_arithmetic following
  | RegionDo _ following=>region_has_binary_arithmetic following
  | _=>false end.
(** Whether a body contains a declared hardware operation (#370). Native
    outputs of such a source are not one deterministic function of the
    inputs, so its native descriptor is [hardware-arithmetic-outputs/v1]. *)
Fixpoint region_has_hardware_arithmetic body := match body with
 | RegionDo (FloatingInstruction _ (FloatHardwareUnary _) _) _
 | RegionDo (FloatingInstruction _ (FloatHardwareBinary _) _) _=>true
 | RegionDo (ForInstruction _ _ _ _ _ _ _ _ nested) following=>
     region_has_hardware_arithmetic nested || region_has_hardware_arithmetic following
 | RegionDo (IfInstruction _ _ _ yes no) following=>
     region_has_hardware_arithmetic yes || region_has_hardware_arithmetic no || region_has_hardware_arithmetic following
 | RegionDo _ following=>region_has_hardware_arithmetic following
 | _=>false end.
Fixpoint region_exposes_floating_bits body := match body with
 | RegionDo (FloatingInstruction _ (FloatBitcast _ _) _) _=>true
 | RegionDo (ForInstruction _ _ _ _ _ _ _ _ nested) following=>
     region_exposes_floating_bits nested || region_exposes_floating_bits following
 | RegionDo (IfInstruction _ _ _ yes no) following=>
     region_exposes_floating_bits yes || region_exposes_floating_bits no || region_exposes_floating_bits following
 | RegionDo _ following=>region_exposes_floating_bits following
 | _=>false end.

Theorem arithmetic_parameter_position_member : forall parameters id position,
  arithmetic_parameter_position id parameters=Some position ->
  exists ty,nth_error parameters position=Some (id,ty).
Proof.
  induction parameters as [|[key ty] rest IH];intros id position E;[discriminate|].
  cbn [arithmetic_parameter_position] in E;destruct (Nat.eqb id key) eqn:Ek.
  - apply Nat.eqb_eq in Ek;subst key;inversion E;subst position;exists ty;reflexivity.
  - destruct (arithmetic_parameter_position id rest) as [next|] eqn:En;[|discriminate].
    inversion E;subst position;destruct (IH id next En) as [actual Hactual].
    exists actual;exact Hactual.
Qed.
Theorem arithmetic_output_positions_format_typed : forall format views parameters positions,
  arithmetic_output_positions_format format parameters views=Some positions ->
  forall position,In position positions ->
  exists id view,nth_error parameters position=Some (id,FloatingMemrefType format view).
Proof.
  intros format views;induction views as [|view rest IH];intros parameters positions E position Hin.
  - inversion E;subst;contradiction.
  - cbn [arithmetic_output_positions_format] in E.
    destruct (arithmetic_parameter_position view parameters) as [head|] eqn:Ep;[|discriminate].
    destruct (arithmetic_parameter_type view parameters) as [ty|] eqn:Et;[|discriminate].
    destruct ty as [| | |actual constraints];try discriminate.
    destruct (arithmetic_output_positions_format format parameters rest) as [tail|] eqn:Erest;[|discriminate].
    destruct (floating_format_eqb actual format) eqn:Ef;[|discriminate].
    apply floating_format_eqb_spec in Ef;subst actual.
    inversion E;subst positions;destruct Hin as [<-|Hin].
    + unfold arithmetic_parameter_type in Et;rewrite Ep in Et.
      destruct (arithmetic_parameter_position_member parameters view head Ep) as [actual Ea].
      rewrite Ea in Et;inversion Et;subst actual;eexists;eexists;exact Ea.
    + eapply IH;[exact Erest|exact Hin].
Qed.
Theorem arithmetic_output_positions_typed : forall views parameters positions,
  arithmetic_output_positions parameters views=Some positions ->
  forall position,In position positions ->
  exists id view,nth_error parameters position=Some (id,FloatingMemrefType Binary32 view).
Proof. apply arithmetic_output_positions_format_typed. Qed.

Theorem flat_arithmetic_observation_format_outputs : forall format parameters body plan,
  derive_flat_arithmetic_observation_format format parameters body=Some plan ->
  arithmetic_format plan=format /\ arithmetic_elements_per_count plan=1 /\
  (forall position,In position (arithmetic_output_arguments plan) ->
    exists id view,nth_error parameters position=Some (id,FloatingMemrefType format view)).
Proof.
  intros format parameters body plan E;unfold derive_flat_arithmetic_observation_format in E.
  destruct (describe_serial_elementwise body) as [description|];[|discriminate].
  destruct (forallb _ _ && _ && _) eqn:Hshape;[|discriminate].
  destruct (arithmetic_parameter_position _ parameters) as [count|];[|discriminate].
  destruct (arithmetic_parameter_type _ parameters) as [ty|];[|discriminate].
  destruct ty;try discriminate;destruct ty;try discriminate.
  destruct (arithmetic_store_views_format _ _ _ _) as [views|];[|discriminate].
  destruct (arithmetic_output_positions_format _ _ _) as [outputs|] eqn:Ho;[|discriminate].
  inversion E;subst plan;cbn;repeat split;try reflexivity.
  eapply arithmetic_output_positions_format_typed;exact Ho.
Qed.

Theorem arithmetic_affine_indexb_sound : forall pitch facts index,
  arithmetic_affine_indexb pitch facts index=true ->
  affine_lookup facts index=Some (row_major_affine pitch).
Proof.
  intros pitch facts index H;unfold arithmetic_affine_indexb in H.
  destruct (affine_lookup facts index) as [expression|] eqn:E;[|discriminate].
  apply affine_index_eqb_sound in H;subst expression;reflexivity.
Qed.
Theorem rectangular_arithmetic_observation_outputs : forall iw parameters body plan,
  derive_rectangular_arithmetic_observation iw parameters body=Some plan ->
  0<arithmetic_elements_per_count plan<scalar_half iw Index /\
  (forall position,In position (arithmetic_output_arguments plan) ->
    exists id view,nth_error parameters position=Some (id,FloatingMemrefType Binary32 view)).
Proof.
  intros iw parameters body plan E;unfold derive_rectangular_arithmetic_observation in E.
  destruct (describe_serial_rectangular body) as [description|];[|discriminate].
  destruct (forallb _ _ && _ && _ && _ && _) eqn:Hshape;[|discriminate].
  destruct (arithmetic_parameter_position _ parameters) as [count|];[|discriminate].
  destruct (arithmetic_parameter_type _ parameters) as [ty|];[|discriminate].
  destruct ty;try discriminate;destruct ty;try discriminate.
  destruct (rectangular_pitch _ _ _) as [pitch|] eqn:Hp;[|discriminate].
  destruct (arithmetic_affine_store_views _ _ _ _) as [views|];[|discriminate].
  destruct (arithmetic_output_positions parameters views) as [outputs|] eqn:Ho;[|discriminate].
  inversion E;subst plan;cbn;split.
  - apply (proj1 (rectangular_pitch_sound _ _ _ _ Hp)).
  - eapply arithmetic_output_positions_typed;exact Ho.
Qed.

Theorem arithmetic_affine_store_head_checked : forall pitch facts results view value index following views,
  arithmetic_affine_store_views pitch facts results
    (RegionDo (StoreInstruction view value [index]) following)=Some views ->
  affine_lookup facts index=Some (row_major_affine pitch) /\ In value results /\ In view views.
Proof.
  intros pitch facts results view value index following views E;cbn [arithmetic_affine_store_views] in E.
  destruct (arithmetic_affine_indexb pitch facts index && existsb (Nat.eqb value) results) eqn:H;[|discriminate].
  apply Bool.andb_true_iff in H as [Hi Hv].
  destruct (arithmetic_affine_store_views pitch facts results following) as [tail|];[|discriminate].
  inversion E;subst views;split;[apply arithmetic_affine_indexb_sound;exact Hi|];split.
  - apply existsb_exists in Hv as [id [Hin Heq]];apply Nat.eqb_eq in Heq;subst id;exact Hin.
  - left;reflexivity.
Qed.
Theorem rectangular_arithmetic_active_offset : forall rows pitch row column,
  0<=rows -> 0<pitch -> 0<=row<rows -> 0<=column<pitch ->
  0<=row*pitch+column<rows*pitch.
Proof. intros;nia. Qed.

Theorem arithmetic_store_views_format_head_checked : forall format induction results view value index following views,
  arithmetic_store_views_format format induction results
    (RegionDo (StoreInstruction view value [index]) following)=Some views ->
  index=induction /\ In value results /\ In view views.
Proof.
  intros format induction results view value index following views E;cbn [arithmetic_store_views_format] in E.
  destruct (Nat.eqb index induction && existsb (Nat.eqb value) results) eqn:H;[|discriminate].
  apply Bool.andb_true_iff in H as [Hi Hv];apply Nat.eqb_eq in Hi.
  destruct (arithmetic_store_views_format format induction results following) as [tail|];[|discriminate].
  inversion E;subst views;split;[exact Hi|];split.
  - apply existsb_exists in Hv as [id [Hin Heq]];apply Nat.eqb_eq in Heq;subst id;exact Hin.
  - left;reflexivity.
Qed.
Theorem arithmetic_store_views_format_binary_checked : forall format induction results id actual operation operands following views,
  arithmetic_store_views_format format induction results
    (RegionDo (FloatingInstruction id (FloatBinary actual NearestEven operation) operands) following)=Some views ->
  actual=format.
Proof.
  intros format induction results id actual operation operands following views E.
  cbn [arithmetic_store_views_format] in E.
  destruct (floating_format_eqb actual format) eqn:Ef;[apply floating_format_eqb_spec;exact Ef|discriminate].
Qed.

(** An admitted select is marked arithmetic only when at least one selected
    branch has checked arithmetic provenance in the preceding source. This
    defines finite native NaN scope; exact modeled pass refinement is unchanged. *)
Theorem arithmetic_store_views_format_select_checked : forall format induction results id actual condition yes no following views,
  arithmetic_store_views_format format induction results
    (RegionDo (FloatingInstruction id (FloatSelect actual) [condition;yes;no]) following)=Some views ->
  actual=format /\ (In yes results \/ In no results).
Proof.
  intros format induction results id actual condition yes no following views E.
  cbn [arithmetic_store_views_format] in E.
  destruct (floating_format_eqb actual format &&
    (existsb (Nat.eqb yes) results || existsb (Nat.eqb no) results)) eqn:H;[|discriminate].
  apply Bool.andb_true_iff in H as [Hformat Hbranches].
  apply floating_format_eqb_spec in Hformat;split;[exact Hformat|].
  apply Bool.orb_true_iff in Hbranches as [Hyes|Hno].
  - left;apply existsb_exists in Hyes as [value [Hin Heq]];apply Nat.eqb_eq in Heq;subst;exact Hin.
  - right;apply existsb_exists in Hno as [value [Hin Heq]];apply Nat.eqb_eq in Heq;subst;exact Hin.
Qed.
