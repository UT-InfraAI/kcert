(** * Complete arithmetic output groups from actual source prefixes.
    Every output lane has exactly one store of a supported arithmetic result.
    Admission supplies complete source execution. These descriptors supply
    finite native comparison scope under external target correspondence. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingOps FloatingCompute StructuredIR RuntimeTypes.
From Kcert.Analyses Require Import base.ArithmeticObservation ordered.OrderedFoldObservation memory.IndexProvenance mapping.SerialElementwiseForm prefix.ConstantPrefixBindings.
Import ListNotations.
Open Scope Z_scope.

Record arithmetic_group_store := {
  group_store_view:nat;
  group_store_value:nat;
  group_store_index:nat;
  group_store_expression:affine_index;
  group_store_prefix:list structured_instruction;
}.
Definition arithmetic_group_positionb expression :=
  (0<?affine_row expression) && (affine_row expression<=?1024) &&
  (affine_column expression=?0) && (0<=?affine_constant expression) &&
  (affine_constant expression<?affine_row expression).
Definition arithmetic_binary_resultb format value prefix := existsb (fun instruction=>match instruction with
  | FloatingInstruction result (FloatBinary actual NearestEven _) _=>
      Nat.eqb value result && floating_format_eqb actual format
  | _=>false end) prefix.
Definition arithmetic_group_nonstoreb format instruction := match instruction with
  | ScalarInstruction _ _ _ | LoadInstruction _ _ [_]=>true
  | FloatingInstruction _ (FloatConstant _ _) _=>true
  | FloatingInstruction _ (FloatFromInteger _ _ _ NearestEven) _=>true
  | FloatingInstruction _ (FloatBinary actual NearestEven _) _=>floating_format_eqb actual format
  | FloatingInstruction _ (FloatSoftwareUnary _) _=>floating_format_eqb Binary32 format
  | FloatingInstruction _ (FloatSoftwareBinary _) _=>floating_format_eqb Binary32 format
  | FloatingInstruction _ (FloatGuardedSoftwareUnary _) _=>floating_format_eqb Binary32 format
  | _=>false end.
Definition arithmetic_group_store_data instruction := match instruction with
  | StoreInstruction view value [index]=>Some (view,(value,index))
  | _=>None end.
Fixpoint collect_arithmetic_group_stores format seed prefix body : option (list arithmetic_group_store) := match body with
  | RegionEnd YieldExit []=>Some []
  | RegionDo instruction following=>
      if arithmetic_group_nonstoreb format instruction then
        collect_arithmetic_group_stores format seed (prefix++[instruction]) following
      else match arithmetic_group_store_data instruction with
      | Some (view,(value,index))=>
          if arithmetic_binary_resultb format value prefix then
            match affine_lookup (affine_prefix_facts seed prefix) index with
            | Some expression=>if arithmetic_group_positionb expression then
                option_map (fun stores=>{|group_store_view:=view;group_store_value:=value;group_store_index:=index;
                    group_store_expression:=expression;group_store_prefix:=prefix|}::stores)
                  (collect_arithmetic_group_stores format seed (prefix++[instruction]) following)
              else None
            | None=>None end
          else None
      | None=>None end
  | _=>None end.
Definition arithmetic_group_views stores := nodup Nat.eq_dec (map group_store_view stores).
Definition arithmetic_group_lane_count view lane stores := length (filter (fun store=>
  Nat.eqb (group_store_view store) view && (affine_constant (group_store_expression store)=?Z.of_nat lane)) stores).
Definition complete_arithmetic_groupb width stores :=
  forallb (fun store=>affine_row (group_store_expression store)=?width) stores &&
  forallb (fun view=>forallb (fun lane=>Nat.eqb (arithmetic_group_lane_count view lane stores) 1)
      (seq 0 (Z.to_nat width))) (arithmetic_group_views stores).
Definition derive_group_arithmetic_observation format parameters body : option arithmetic_observation_plan :=
  match describe_serial_elementwise body with
  | Some description=>let prefix:=elementwise_prefix description in
      if forallb arithmetic_constant_prefix prefix &&
        prefix_has_index_constant prefix (elementwise_lower description) 0 &&
        prefix_has_index_constant prefix (elementwise_step description) 1 then
        let seed:=(elementwise_induction description,affine_row_index)::affine_prefix_facts [] prefix in
        match arithmetic_parameter_position (elementwise_upper description) parameters,
          arithmetic_parameter_type (elementwise_upper description) parameters,
          collect_arithmetic_group_stores format seed [] (elementwise_body description) with
        | Some count,Some (ScalarType Index),Some (first::rest)=>
            let stores:=first::rest in let width:=affine_row (group_store_expression first) in
            if (0<?width) && (width<=?1024) && complete_arithmetic_groupb width stores then
              match arithmetic_output_positions_format format parameters (arithmetic_group_views stores) with
              | Some positions=>Some {|arithmetic_format:=format;arithmetic_count_argument:=count;
                  arithmetic_elements_per_count:=width;arithmetic_output_arguments:=positions|}
              | None=>None end
            else None
        | _,_,_=>None end
      else None
  | None=>None end.
Definition derive_complete_arithmetic_observation iw parameters body :=
  if region_exposes_floating_bits body then None else
  match derive_arithmetic_observation iw parameters body with
  | Some plan=>Some plan
  | None=>match derive_group_arithmetic_observation Binary32 parameters body with
      | Some plan=>Some plan | None=>match derive_group_arithmetic_observation Binary16 parameters body with
          | Some plan=>Some plan | None=>derive_ordered_fold_observation iw parameters body end end end.
Theorem complete_arithmetic_observation_refuses_exposed_bits : forall iw parameters body,
 region_exposes_floating_bits body=true -> derive_complete_arithmetic_observation iw parameters body=None.
Proof. intros;unfold derive_complete_arithmetic_observation;rewrite H;reflexivity. Qed.
Definition prepend_group_region prefix tail := fold_right RegionDo tail prefix.

Theorem arithmetic_group_positionb_sound : forall expression,
  arithmetic_group_positionb expression=true ->
  0<affine_row expression<=1024 /\ affine_column expression=0 /\
  0<=affine_constant expression<affine_row expression.
Proof.
  intros expression H;unfold arithmetic_group_positionb in H.
  repeat rewrite Bool.andb_true_iff in H;destruct H as [[[[Hr Hw] Hc] Hl] Hu].
  apply Z.ltb_lt in Hr;apply Z.leb_le in Hw;apply Z.eqb_eq in Hc;
    apply Z.leb_le in Hl;apply Z.ltb_lt in Hu;auto.
Qed.
Theorem arithmetic_group_store_data_sound : forall instruction view value index,
  arithmetic_group_store_data instruction=Some (view,(value,index)) -> instruction=StoreInstruction view value [index].
Proof.
  intros instruction view value index E.
  destruct instruction as [| |target stored indices| | | | | | | | |];
    cbn [arithmetic_group_store_data] in E;try discriminate.
  destruct indices as [|first [|extra rest]];try discriminate;inversion E;subst;reflexivity.
Qed.
Theorem arithmetic_binary_resultb_sound : forall format value prefix,
  arithmetic_binary_resultb format value prefix=true ->
  exists operation operands,In (FloatingInstruction value (FloatBinary format NearestEven operation) operands) prefix.
Proof.
  intros format value prefix H;apply existsb_exists in H as [instruction [Hin H]];
    destruct instruction as [| | | | | |result operation operands| | | | |];try discriminate.
  destruct operation as [|actual mode code| | | | | | | | | | | | | | | ];try discriminate.
  destruct mode;try discriminate.
  apply Bool.andb_true_iff in H as [Hv Hf];apply Nat.eqb_eq in Hv;apply floating_format_eqb_spec in Hf;subst.
  exists code,operands;exact Hin.
Qed.
Theorem collected_arithmetic_group_store_source : forall body format seed prefix stores store,
  collect_arithmetic_group_stores format seed prefix body=Some stores -> In store stores ->
  exists before following,
    body=prepend_group_region before
      (RegionDo (StoreInstruction (group_store_view store) (group_store_value store) [group_store_index store]) following) /\
    group_store_prefix store=prefix++before /\
    arithmetic_group_positionb (group_store_expression store)=true /\
    affine_lookup (affine_prefix_facts seed (group_store_prefix store)) (group_store_index store)=Some (group_store_expression store) /\
    arithmetic_binary_resultb format (group_store_value store) (group_store_prefix store)=true.
Proof.
  induction body as [kind ids|instruction following IH];intros format seed prefix stores store E Hin.
  - destruct kind;destruct ids;inversion E;subst;contradiction.
  - cbn [collect_arithmetic_group_stores] in E.
    destruct (arithmetic_group_nonstoreb format instruction) eqn:Ha.
    + destruct (IH _ _ _ _ _ E Hin) as [before [after [Hb [Hp Hrest]]]].
      exists (instruction::before),after;split.
      * cbn [prepend_group_region];rewrite Hb;reflexivity.
      * split;[rewrite Hp;rewrite <-app_assoc;reflexivity|exact Hrest].
    + destruct (arithmetic_group_store_data instruction) as [[view [value index]]|] eqn:Ed;[|discriminate].
      destruct (arithmetic_binary_resultb format value prefix) eqn:Hr;[|discriminate].
      destruct (affine_lookup (affine_prefix_facts seed prefix) index) as [expression|] eqn:Ex;[|discriminate].
      destruct (arithmetic_group_positionb expression) eqn:Hp;[|discriminate].
      destruct (collect_arithmetic_group_stores format seed (prefix++[instruction]) following) as [tail|] eqn:Et;[|discriminate].
      inversion E;subst stores;destruct Hin as [<-|Hin].
      * exists [],following;cbn;rewrite app_nil_r;repeat split;try assumption.
        unfold prepend_group_region;cbn;rewrite (arithmetic_group_store_data_sound _ _ _ _ Ed);reflexivity.
      * destruct (IH _ _ _ _ _ Et Hin) as [before [after [Hb [Hprefix Hrest]]]].
        exists (instruction::before),after;split.
        -- cbn [prepend_group_region];rewrite Hb;reflexivity.
        -- split;[rewrite Hprefix;rewrite <-app_assoc;reflexivity|exact Hrest].
Qed.
Theorem complete_arithmetic_group_lane_count : forall width stores store lane,
  complete_arithmetic_groupb width stores=true -> In store stores ->
  (lane<Z.to_nat width)%nat -> arithmetic_group_lane_count (group_store_view store) lane stores=1%nat.
Proof.
  intros width stores store lane H Hin Hlane;unfold complete_arithmetic_groupb in H.
  apply Bool.andb_true_iff in H as [_ H].
  apply forallb_forall with (x:=group_store_view store) in H.
  - apply forallb_forall with (x:=lane) in H.
    + apply Nat.eqb_eq;exact H.
    + apply in_seq;lia.
  - unfold arithmetic_group_views;apply nodup_In;apply in_map;exact Hin.
Qed.
Theorem complete_arithmetic_group_lane_once : forall width stores store lane,
  complete_arithmetic_groupb width stores=true -> In store stores -> (lane<Z.to_nat width)%nat ->
  exists only,filter (fun item=>Nat.eqb (group_store_view item) (group_store_view store) &&
      (affine_constant (group_store_expression item)=?Z.of_nat lane)) stores=[only].
Proof.
  intros width stores store lane H Hin Hlane.
  pose proof (complete_arithmetic_group_lane_count _ _ _ _ H Hin Hlane) as Hcount.
  unfold arithmetic_group_lane_count in Hcount.
  destruct (filter _ stores) as [|only [|extra tail]] eqn:Ef;cbn in Hcount;try discriminate.
  - exists only;reflexivity.
Qed.
Theorem arithmetic_group_actual_index : forall iw row rows facts env index expression,
  affine_environment_models iw row 0 facts env -> affine_lookup facts index=Some expression ->
  arithmetic_group_positionb expression=true -> 0<=row<rows ->
  rows*affine_row expression<=scalar_modulus iw Index ->
  env index=Some (ScalarBinding (Bits Index (row*affine_row expression+affine_constant expression))) /\
  0<=row*affine_row expression+affine_constant expression<rows*affine_row expression.
Proof.
  intros iw row rows facts env index expression Henv Hlookup Hposition Hrow Hcapacity.
  destruct (arithmetic_group_positionb_sound _ Hposition) as [Hwidth [Hcolumn Hlane]].
  assert (Hrange:0<=row*affine_row expression+affine_constant expression<rows*affine_row expression) by nia.
  assert (Evalue:affine_value expression row 0=row*affine_row expression+affine_constant expression).
  { unfold affine_value;ring. }
  split;[|exact Hrange];rewrite <-Evalue;eapply affine_fact_exact_index;[exact Henv|exact Hlookup|rewrite Evalue;lia].
Qed.
Theorem group_arithmetic_observation_outputs : forall format parameters body plan,
  derive_group_arithmetic_observation format parameters body=Some plan ->
  arithmetic_format plan=format /\ 0<arithmetic_elements_per_count plan<=1024 /\
  (forall position,In position (arithmetic_output_arguments plan) ->
    exists id view,nth_error parameters position=Some (id,FloatingMemrefType format view)).
Proof.
  intros format parameters body plan E;unfold derive_group_arithmetic_observation in E.
  destruct (describe_serial_elementwise body) as [description|];[|discriminate].
  destruct (forallb _ _ && _ && _);[|discriminate].
  destruct (arithmetic_parameter_position _ parameters) as [count|];[|discriminate].
  destruct (arithmetic_parameter_type _ parameters) as [ty|];[|discriminate].
  destruct ty;try discriminate;destruct ty;try discriminate.
  destruct (collect_arithmetic_group_stores _ _ _ _) as [[|first rest]|];try discriminate.
  destruct ((0<?_) && (_<=?1024) && complete_arithmetic_groupb _ _) eqn:H;[|discriminate].
  destruct (arithmetic_output_positions_format _ _ _) as [positions|] eqn:Ho;[|discriminate].
  repeat rewrite Bool.andb_true_iff in H;destruct H as [[Hl Hu] Hcomplete];apply Z.ltb_lt in Hl;apply Z.leb_le in Hu.
  inversion E;subst plan;cbn;split;[reflexivity|];split;[lia|].
  eapply arithmetic_output_positions_format_typed;exact Ho.
Qed.

Theorem complete_arithmetic_group_lane_member : forall width stores store lane,
  complete_arithmetic_groupb width stores=true -> In store stores -> (lane<Z.to_nat width)%nat ->
  exists only,In only stores /\ group_store_view only=group_store_view store /\
    affine_constant (group_store_expression only)=Z.of_nat lane /\
    (forall other,In other stores -> group_store_view other=group_store_view store ->
      affine_constant (group_store_expression other)=Z.of_nat lane -> other=only).
Proof.
  intros width stores store lane H Hin Hlane.
  destruct (complete_arithmetic_group_lane_once _ _ _ _ H Hin Hlane) as [only Ef].
  assert (Honly:In only (filter (fun item=>Nat.eqb (group_store_view item) (group_store_view store) &&
    (affine_constant (group_store_expression item)=?Z.of_nat lane)) stores)) by (rewrite Ef;left;reflexivity).
  apply filter_In in Honly as [Hmember Hcheck];apply Bool.andb_true_iff in Hcheck as [Hv Hl].
  apply Nat.eqb_eq in Hv;apply Z.eqb_eq in Hl.
  exists only;split;[exact Hmember|];split;[exact Hv|];split;[exact Hl|].
  intros other Hother Hview Hconstant.
  assert (Hfiltered:In other (filter (fun item=>Nat.eqb (group_store_view item) (group_store_view store) &&
    (affine_constant (group_store_expression item)=?Z.of_nat lane)) stores)).
  { apply filter_In;split;[exact Hother|];rewrite Hview,Hconstant,Nat.eqb_refl,Z.eqb_refl;reflexivity. }
  rewrite Ef in Hfiltered;destruct Hfiltered as [Heq|[]];symmetry;exact Heq.
Qed.
Theorem complete_arithmetic_group_lane_provenance : forall body format seed prefix width stores store lane,
  collect_arithmetic_group_stores format seed prefix body=Some stores ->
  complete_arithmetic_groupb width stores=true -> In store stores -> (lane<Z.to_nat width)%nat ->
  exists only before following operation operands,
    In only stores /\ group_store_view only=group_store_view store /\
    affine_row (group_store_expression only)=width /\
    affine_constant (group_store_expression only)=Z.of_nat lane /\
    body=prepend_group_region before (RegionDo (StoreInstruction (group_store_view only)
      (group_store_value only) [group_store_index only]) following) /\
    group_store_prefix only=prefix++before /\
    In (FloatingInstruction (group_store_value only) (FloatBinary format NearestEven operation) operands)
      (group_store_prefix only) /\
    affine_lookup (affine_prefix_facts seed (group_store_prefix only)) (group_store_index only)=Some (group_store_expression only) /\
    arithmetic_group_positionb (group_store_expression only)=true.
Proof.
  intros body format seed prefix width stores store lane Hcollect Hcomplete Hin Hlane.
  destruct (complete_arithmetic_group_lane_member _ _ _ _ Hcomplete Hin Hlane) as [only [Honly [Hview [Hconstant Hunique]]]].
  destruct (collected_arithmetic_group_store_source _ _ _ _ _ _ Hcollect Honly)
    as [before [following [Hbody [Hprefix [Hposition [Hlookup Hresult]]]]]].
  destruct (arithmetic_binary_resultb_sound _ _ _ Hresult) as [operation [operands Hoperation]].
  pose proof Hcomplete as Hwidth;unfold complete_arithmetic_groupb in Hwidth;
    apply Bool.andb_true_iff in Hwidth as [Hwidth _];apply forallb_forall with (x:=only) in Hwidth;[|exact Honly].
  apply Z.eqb_eq in Hwidth.
  exists only,before,following,operation,operands;repeat split;assumption.
Qed.
