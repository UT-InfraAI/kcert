(** * Source-bound output coverage for ordered readonly floating folds.
    A zero-initialized FP32 carry has a checked arithmetic yield. The enclosing
    rectangular loop writes each output once, directly or through FP16
    truncation. Source admission supplies completion. Numerical coupling to
    the native target remains a separate premise. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingOps FloatingCompute StructuredIR RuntimeTypes.
From Kcert.Analyses Require Import base.ArithmeticObservation mapping.SerialRectangularForm prefix.ConstantPrefixBindings memory.IndexProvenance mapping.RectangularAccessPlan readonly.ReadonlyRegion.
Import ListNotations.
Open Scope Z_scope.

(** Declared hardware results (#370, #408) are arithmetic origins exactly as in
    [arithmetic_store_views_format]. This scan is syntactic and states no
    hardware property: a source containing one receives the separate
    [hardware-arithmetic-outputs/v1] descriptor (see
    [region_has_hardware_arithmetic]), whose active words are compared within
    the declared bound by a caller oracle, never the NaN-class descriptor. *)
Definition fold_arithmetic_primitiveb instruction := match instruction with
  | ScalarInstruction _ _ _ | LoadInstruction _ _ _=>true
  | FloatingInstruction _ (FloatBinary _ NearestEven _) _
  | FloatingInstruction _ (FloatUnary _ NearestEven _) _
  | FloatingInstruction _ (FloatFMA _ NearestEven) _
  | FloatingInstruction _ (FloatSoftwareUnary _) _
  | FloatingInstruction _ (FloatSoftwareBinary _) _
  | FloatingInstruction _ (FloatHardwareUnary _) _
  | FloatingInstruction _ (FloatHardwareBinary _) _
  | FloatingInstruction _ (FloatFromInteger _ _ _ NearestEven) _
  | FloatingInstruction _ (FloatConstant _ _) _
  | FloatingInstruction _ (FloatCompare _ _) _
  | FloatingInstruction _ (FloatSelect _) _
  | FloatingInstruction _ FloatExtend _
  | FloatingInstruction _ (FloatTruncate NearestEven) _=>true
  | _=>false end.
Fixpoint describe_arithmetic_fold prefix body : option (nat * list structured_instruction) := match body with
  | RegionEnd YieldExit [value]=>Some (value,prefix)
  | RegionDo instruction following=>if fold_arithmetic_primitiveb instruction then
      describe_arithmetic_fold (prefix++[instruction]) following else None
  | _=>None end.
Definition fold_accumulator_operationb operation := match operation with
  | FloatBinary Binary32 NearestEven _ | FloatUnary Binary32 NearestEven _ | FloatFMA Binary32 NearestEven=>true
  | FloatSoftwareUnary _ | FloatSoftwareBinary _=>true
  | FloatHardwareUnary _ | FloatHardwareBinary _=>true
  | _=>false end.
Definition fold_binary_resultb value prefix := existsb (fun instruction=>match instruction with
  | FloatingInstruction result operation _=>fold_accumulator_operationb operation && Nat.eqb value result
  | _=>false end) prefix.
Definition prefix_float_zerob value prefix := existsb (fun instruction=>match instruction with
  | FloatingInstruction result (FloatConstant Binary32 raw) []=>Nat.eqb value result && (raw=?0)
  | _=>false end) prefix.
Definition ordered_arithmetic_foldb prefix instruction := match instruction with
  | ForInstruction lower upper step induction [argument] [initial] [result] [FloatingType Binary32] body=>
      prefix_has_index_constant prefix lower 0 && prefix_has_index_constant prefix step 1 &&
      prefix_float_zerob initial prefix && match describe_arithmetic_fold [] body with
        | Some (value,fold_prefix)=>fold_binary_resultb value fold_prefix | None=>false end
  | _=>false end.
Definition arithmetic_value_formatb format value (results:list (nat*floating_format)) :=
  existsb (fun item=>Nat.eqb value (fst item) && floating_format_eqb format (snd item)) results.
(** Result classification is shared by the scanner and its provenance proof.
    Comparison/selection inside a fold never become output origins themselves. *)
Definition ordered_instruction_result prefix instruction : option (nat*floating_format) :=
  match instruction with
  | FloatingInstruction result (FloatBinary actual NearestEven _) _
  | FloatingInstruction result (FloatUnary actual NearestEven _) _
  | FloatingInstruction result (FloatFMA actual NearestEven) _=>Some (result,actual)
  | FloatingInstruction result FloatExtend _=>Some (result,Binary32)
  | FloatingInstruction result (FloatTruncate NearestEven) _=>Some (result,Binary16)
  | FloatingInstruction result (FloatSoftwareUnary _) _=>Some (result,Binary32)
  | FloatingInstruction result (FloatSoftwareBinary _) _=>Some (result,Binary32)
  | FloatingInstruction result (FloatHardwareUnary _) _=>Some (result,Binary32)
  | FloatingInstruction result (FloatHardwareBinary _) _=>Some (result,Binary32)
  | ForInstruction _ _ _ _ _ _ [result] _ _=>if ordered_arithmetic_foldb prefix instruction
      then Some (result,Binary32) else None
  | _=>None end.
Definition ordered_instruction_passthroughb instruction := match instruction with
  | ScalarInstruction _ _ _ | LoadInstruction _ _ _
  | FloatingInstruction _ (FloatConstant _ _) _
  | FloatingInstruction _ (FloatFromInteger _ _ _ NearestEven) _=>true
  | ForInstruction _ _ _ _ _ _ results _ body=>Nat.leb 2 (List.length results) && readonly_regionb body
  | _=>false end.
Theorem ordered_passthrough_is_readonly : forall instruction,
 ordered_instruction_passthroughb instruction=true -> readonly_instructionb instruction=true.
Proof.
 intros instruction Checked;destruct instruction;
 cbn [ordered_instruction_passthroughb readonly_instructionb ReadonlyRegion.readonly_primitiveb] in Checked|-*;
 try discriminate;try reflexivity.
 apply Bool.andb_true_iff in Checked;tauto.
Qed.
Theorem readonly_multicarry_is_not_an_arithmetic_origin : forall prefix lower upper step induction
 arguments initials results types body,
 List.length results<>1%nat ->
 ordered_instruction_result prefix
  (ForInstruction lower upper step induction arguments initials results types body)=None.
Proof. intros;destruct results as [|result [|extra rest]];try reflexivity;cbn in H;contradiction. Qed.
Fixpoint ordered_fold_store_views format pitch facts prefix results body : option (list nat) := match body with
  | RegionEnd YieldExit []=>Some []
  | RegionDo instruction following=>
      let next_prefix:=prefix++[instruction] in
      let next_facts:=affine_instruction_facts facts instruction in
      match instruction with
      | StoreInstruction view value [index]=>
          if arithmetic_affine_indexb pitch facts index && arithmetic_value_formatb format value results then
            option_map (fun views=>view::views)
              (ordered_fold_store_views format pitch next_facts next_prefix results following) else None
      | _=>match ordered_instruction_result prefix instruction with
        | Some result=>ordered_fold_store_views format pitch next_facts next_prefix (result::results) following
        | None=>if ordered_instruction_passthroughb instruction then
            ordered_fold_store_views format pitch next_facts next_prefix results following else None end
      end
  | _=>None end.
Fixpoint unique_output_viewsb views := match views with
  | []=>true | view::rest=>negb (existsb (Nat.eqb view) rest) && unique_output_viewsb rest end.
Definition derive_ordered_fold_observation_format iw format parameters body : option arithmetic_observation_plan :=
  match describe_serial_rectangular body with
  | Some description=>let row:=rectangular_row description in let prefix:=rectangular_prefix description in
      if forallb arithmetic_constant_prefix prefix &&
        prefix_has_index_constant prefix (rectangular_lower description) 0 &&
        prefix_has_index_constant prefix (rectangular_step description) 1 &&
        Nat.eqb (rectangular_inner_lower row) (rectangular_lower description) &&
        Nat.eqb (rectangular_inner_step row) (rectangular_step description) then
        let row_facts:=affine_prefix_facts
          ((rectangular_row_induction description,affine_row_index)::affine_prefix_facts [] prefix) (rectangular_setup row) in
        match arithmetic_parameter_position (rectangular_rows description) parameters,
          arithmetic_parameter_type (rectangular_rows description) parameters,
          rectangular_pitch iw row_facts (rectangular_columns row) with
        | Some count,Some (ScalarType Index),Some pitch=>
            match ordered_fold_store_views format pitch
              ((rectangular_column_induction row,affine_column_index)::row_facts)
              (prefix++rectangular_setup row) [] (rectangular_body row) with
            | Some (view::rest)=>if unique_output_viewsb (view::rest) then
                match arithmetic_output_positions_format format parameters (view::rest) with
                | Some outputs=>Some {|arithmetic_format:=format;arithmetic_count_argument:=count;
                    arithmetic_elements_per_count:=pitch;arithmetic_output_arguments:=outputs|}
                | None=>None end else None
            | _=>None end
        | _,_,_=>None end else None
  | None=>None end.
Definition derive_ordered_fold_observation iw parameters body :=
  match derive_ordered_fold_observation_format iw Binary32 parameters body with
  | Some plan=>Some plan | None=>derive_ordered_fold_observation_format iw Binary16 parameters body end.

Theorem fold_arithmetic_primitive_readonly : forall instruction,
  fold_arithmetic_primitiveb instruction=true -> readonly_instructionb instruction=true.
Proof.
  intros instruction H;destruct instruction;cbn [fold_arithmetic_primitiveb] in H;try discriminate;try reflexivity.
Qed.
Theorem describe_arithmetic_fold_structure : forall body prefix value instructions,
  describe_arithmetic_fold prefix body=Some (value,instructions) ->
  exists suffix,instructions=prefix++suffix /\
    body=fold_right RegionDo (RegionEnd YieldExit [value]) suffix /\
    forallb readonly_instructionb suffix=true.
Proof.
  induction body as [kind ids|instruction following IH];intros prefix value instructions E.
  - destruct kind,ids as [|id [|extra tail]];try discriminate.
    inversion E;subst;exists [];rewrite app_nil_r;auto.
  - cbn [describe_arithmetic_fold] in E;destruct (fold_arithmetic_primitiveb instruction) eqn:H;[|discriminate].
    destruct (IH _ _ _ E) as [suffix [Ei [Eb Hr]]].
    exists (instruction::suffix);split;[rewrite Ei,<-app_assoc;reflexivity|];split.
    + cbn;rewrite Eb;reflexivity.
    + cbn;rewrite (fold_arithmetic_primitive_readonly _ H),Hr;reflexivity.
Qed.
Theorem fold_binary_resultb_sound : forall value prefix,
  fold_binary_resultb value prefix=true ->
  exists operation operands,fold_accumulator_operationb operation=true /\
    In (FloatingInstruction value operation operands) prefix.
Proof.
  intros value prefix H;apply existsb_exists in H as [instruction [Hin H]].
  destruct instruction as [| | | | | |result operation operands| | | | |];try discriminate.
  apply Bool.andb_true_iff in H as [Hoperation Hid].
  apply Nat.eqb_eq in Hid;subst;exists operation,operands;auto.
Qed.
Theorem prefix_float_zerob_sound : forall value prefix,
  prefix_float_zerob value prefix=true ->In (FloatingInstruction value (FloatConstant Binary32 0) []) prefix.
Proof.
  intros value prefix H;apply existsb_exists in H as [instruction [Hin H]].
  destruct instruction as [| | | | | |result operation operands| | | | |];try discriminate;
    destruct operation as [actual raw| | | | | | | | | | | | | | | | ];try discriminate;destruct actual;try discriminate;
    destruct operands;try discriminate.
  apply Bool.andb_true_iff in H as [Hi Hz];apply Nat.eqb_eq in Hi;apply Z.eqb_eq in Hz;subst;exact Hin.
Qed.
Theorem unique_output_viewsb_sound : forall views,unique_output_viewsb views=true ->NoDup views.
Proof.
  induction views as [|view rest IH];intros H;[constructor|].
  apply Bool.andb_true_iff in H as [Hfresh Htail];constructor;[|auto].
  intro Hin;apply Bool.negb_true_iff in Hfresh.
  assert (E:existsb (Nat.eqb view) rest=true) by (apply existsb_exists;exists view;split;[exact Hin|apply Nat.eqb_refl]).
  rewrite E in Hfresh;discriminate.
Qed.
Theorem ordered_fold_store_head_checked : forall format pitch facts prefix results view value index following views,
  ordered_fold_store_views format pitch facts prefix results (RegionDo (StoreInstruction view value [index]) following)=Some views ->
  affine_lookup facts index=Some (row_major_affine pitch) /\
    In (value,format) results /\ In view views.
Proof.
  intros format pitch facts prefix results view value index following views E;cbn [ordered_fold_store_views] in E.
  destruct (arithmetic_affine_indexb pitch facts index && arithmetic_value_formatb format value results) eqn:H;[|discriminate].
  apply Bool.andb_true_iff in H as [Hi Hv].
  destruct (ordered_fold_store_views _ _ _ _ _ _) as [tail|];[|discriminate].
  inversion E;subst views;split;[apply arithmetic_affine_indexb_sound;exact Hi|];split;[|left;reflexivity].
  apply existsb_exists in Hv as [[id actual] [Hin H]];apply Bool.andb_true_iff in H as [Hid Hformat].
  apply Nat.eqb_eq in Hid;apply floating_format_eqb_spec in Hformat;subst;exact Hin.
Qed.
Theorem ordered_fold_observation_outputs : forall iw format parameters body plan,
  derive_ordered_fold_observation_format iw format parameters body=Some plan ->
  arithmetic_format plan=format /\ 0<arithmetic_elements_per_count plan<scalar_half iw Index /\
  (forall position,In position (arithmetic_output_arguments plan) ->
    exists id view,nth_error parameters position=Some (id,FloatingMemrefType format view)).
Proof.
  intros iw format parameters body plan E;unfold derive_ordered_fold_observation_format in E.
  destruct (describe_serial_rectangular body) as [description|];[|discriminate].
  destruct (forallb _ _ && _ && _ && _ && _);[|discriminate].
  destruct (arithmetic_parameter_position _ parameters) as [count|];[|discriminate].
  destruct (arithmetic_parameter_type _ parameters) as [ty|];[|discriminate].
  destruct ty;try discriminate;destruct ty;try discriminate.
  destruct (rectangular_pitch _ _ _) as [pitch|] eqn:Hp;[|discriminate].
  destruct (ordered_fold_store_views _ _ _ _ _ _) as [[|view rest]|];try discriminate.
  destruct (unique_output_viewsb _);[|discriminate].
  destruct (arithmetic_output_positions_format _ _ _) as [outputs|] eqn:Ho;[|discriminate].
  inversion E;subst plan;cbn;split;[reflexivity|];split.
  - apply (proj1 (rectangular_pitch_sound _ _ _ _ Hp)).
  - eapply arithmetic_output_positions_format_typed;exact Ho.
Qed.

Theorem readonly_prefix_region : forall prefix value,
  forallb readonly_instructionb prefix=true ->
  readonly_regionb (fold_right RegionDo (RegionEnd YieldExit [value]) prefix)=true.
Proof.
  induction prefix as [|instruction rest IH];intros value H;[reflexivity|].
  apply Bool.andb_true_iff in H as [Hhead Htail].
  change (readonly_instructionb instruction && readonly_regionb (fold_right RegionDo (RegionEnd YieldExit [value]) rest)=true).
  rewrite Hhead,(IH _ Htail);reflexivity.
Qed.
Theorem ordered_arithmetic_fold_checked : forall prefix lower upper step induction argument initial result format body,
  ordered_arithmetic_foldb prefix
    (ForInstruction lower upper step induction [argument] [initial] [result] [FloatingType format] body)=true ->
  format=Binary32 /\ In (FloatingInstruction initial (FloatConstant Binary32 0) []) prefix /\
  readonly_regionb body=true /\
  exists value instructions operation operands,
    body=fold_right RegionDo (RegionEnd YieldExit [value]) instructions /\
    fold_accumulator_operationb operation=true /\
    In (FloatingInstruction value operation operands) instructions.
Proof.
  intros prefix lower upper step induction argument initial result format body H.
  destruct format;try discriminate.
  cbn [ordered_arithmetic_foldb] in H.
  repeat rewrite Bool.andb_true_iff in H;destruct H as [[[Hlower Hstep] Hinitial] Hyield].
  destruct (describe_arithmetic_fold [] body) as [[value instructions]|] eqn:Ebody;[|discriminate].
  destruct (describe_arithmetic_fold_structure _ _ _ _ Ebody) as [suffix [Eprefix [Estructure Hread]]].
  cbn in Eprefix;subst instructions.
  destruct (fold_binary_resultb_sound _ _ Hyield) as [operation [operands [Hoperation Hin]]].
  split;[reflexivity|];split;[apply prefix_float_zerob_sound;exact Hinitial|];split.
  - rewrite Estructure;apply readonly_prefix_region;exact Hread.
  - exists value,suffix,operation,operands;auto.
Qed.
