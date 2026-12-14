(** * Actual mapped dense-output source, without assuming its loop bounds.
    The source supplies both output loops, the typed K reduction, actual
    A/B loads/arithmetic and the one retained C store. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue RuntimeBinding StructuredIR.
From Kcert.Analyses Require Import prefix.PurePrefix mapping.SerialRectangularForm
 execution.IterationControl staging.DenseDotSourceBody.
Import ListNotations.
Fixpoint describe_mapped_output_grid source : option serial_rectangular_description:=match source with
 |RegionDo instruction following=>if pure_prefix_instruction instruction then
  match describe_mapped_output_grid following with Some description=>Some(prepend_rectangular_prefix instruction description)|None=>None end
  else match instruction,following with
  |ForInstruction lower upper step induction[][][][]body,RegionEnd ReturnExit[]=>
   match describe_rectangular_row body with
   |Some row=>Some{|rectangular_prefix:=[];rectangular_lower:=lower;rectangular_rows:=upper;
    rectangular_step:=step;rectangular_row_induction:=induction;rectangular_row:=row|}
   |None=>None end
  |_,_=>None end
 |_=>None end.
Theorem describe_mapped_output_grid_shape : forall source description,
 describe_mapped_output_grid source=Some description->source=described_rectangular_region description.
Proof.
 induction source as[kind ids|instruction following IH];intros description Described;[discriminate|].
 cbn[describe_mapped_output_grid]in Described;destruct(pure_prefix_instruction instruction).
 - destruct(describe_mapped_output_grid following)as[tail|]eqn:Tail;[|discriminate].
   injection Described as <-;unfold prepend_rectangular_prefix,described_rectangular_region,iteration_prefix_region;
   cbn[rectangular_prefix rectangular_lower rectangular_rows rectangular_step rectangular_row_induction rectangular_row fold_right].
   f_equal;eapply IH;reflexivity.
 - destruct instruction;try discriminate;destruct arguments,initial,results,types;try discriminate.
   destruct following as[exit outputs|next rest];try discriminate;destruct exit,outputs;try discriminate.
   destruct(describe_rectangular_row body)as[row|]eqn:Row;[|discriminate].
   injection Described as <-;cbn[described_rectangular_region iteration_prefix_region fold_right].
   rewrite(describe_rectangular_row_sound _ _ Row);reflexivity.
Qed.

Record dense_output_store:={dense_store_prefix:list structured_instruction;dense_store_view:nat;dense_store_index:nat}.
Definition described_dense_output_store value description:=fold_right RegionDo
 (RegionDo(StoreInstruction(dense_store_view description)value[dense_store_index description])(RegionEnd YieldExit[]))(dense_store_prefix description).
Fixpoint derive_dense_output_store value source:option dense_output_store:=match source with
 |RegionDo(ScalarInstruction result operation operands)following=>
  if scalar_type_eqb(scalar_result operation)Index then
   match derive_dense_output_store value following with
   |Some description=>Some{|dense_store_prefix:=ScalarInstruction result operation operands::dense_store_prefix description;
    dense_store_view:=dense_store_view description;dense_store_index:=dense_store_index description|}|None=>None end
  else None
 |RegionDo(StoreInstruction pointer actual[index])(RegionEnd YieldExit[])=>
  if Nat.eqb actual value then Some{|dense_store_prefix:=[];dense_store_view:=pointer;dense_store_index:=index|}else None
 |_=>None end.
Theorem derive_dense_output_store_shape : forall source value description,
 derive_dense_output_store value source=Some description->source=described_dense_output_store value description.
Proof.
 fix IH 1;intros source value description Derived.
 destruct source as[kind ids|instruction following];[discriminate|].
 destruct instruction;try discriminate.
 - cbn[derive_dense_output_store]in Derived;destruct(scalar_type_eqb(scalar_result operation)Index);[|discriminate].
   destruct(derive_dense_output_store value following)as[tail|]eqn:Tail;[|discriminate].
   injection Derived as <-;cbn[described_dense_output_store dense_store_prefix dense_store_view dense_store_index fold_right].
   f_equal;eapply IH;exact Tail.
 - destruct indices as[|index[|extra rest]];try discriminate.
   destruct following as[exit outputs|next rest];try discriminate;destruct exit,outputs;try discriminate.
   cbn[derive_dense_output_store]in Derived;destruct(Nat.eqb value0 value)eqn:Equal;[|discriminate].
   apply Nat.eqb_eq in Equal;subst value0;injection Derived as <-;reflexivity.
Qed.
Record dense_output_reduction:={
 dense_inner_lower:nat;dense_inner_upper:nat;dense_inner_step:nat;dense_inner_induction:nat;
 dense_inner_argument:nat;dense_inner_initial:nat;dense_inner_result:nat;
 dense_inner_dot:dense_dot_source_body;dense_inner_store:dense_output_store
}.
Definition described_dense_output_reduction description:=RegionDo
 (ForInstruction(dense_inner_lower description)(dense_inner_upper description)(dense_inner_step description)(dense_inner_induction description)
 [dense_inner_argument description][dense_inner_initial description][dense_inner_result description][FloatingType Binary32]
 (described_dense_dot_body(dense_inner_argument description)(dense_inner_dot description)))
 (described_dense_output_store(dense_inner_result description)(dense_inner_store description)).
Definition derive_dense_output_reduction source:option dense_output_reduction:=match source with
 |RegionDo(ForInstruction lower upper step induction[carry][initial][result][FloatingType Binary32]body)suffix=>
  match derive_dense_dot_source_body carry body,derive_dense_output_store result suffix with
  |Some dot,Some store=>Some{|dense_inner_lower:=lower;dense_inner_upper:=upper;dense_inner_step:=step;dense_inner_induction:=induction;
   dense_inner_argument:=carry;dense_inner_initial:=initial;dense_inner_result:=result;dense_inner_dot:=dot;dense_inner_store:=store|}
  |_,_=>None end
 |_=>None end.
Theorem derive_dense_output_reduction_shape : forall source description,
 derive_dense_output_reduction source=Some description->source=described_dense_output_reduction description.
Proof.
 intros source description Derived.
 destruct source as[kind ids|instruction suffix];[discriminate|].
 destruct instruction;try discriminate;destruct arguments as[|carry[|extra rest]],initial as[|seed[|extra' rest']],
 results as[|result[|extra'' rest'']],types as[|ty[|extra_type rest_types]];try discriminate.
 all: (destruct ty;try discriminate;destruct format;try discriminate).
 cbn[derive_dense_output_reduction]in Derived.
 destruct(derive_dense_dot_source_body carry body)as[dot|]eqn:Dot;[|discriminate].
 destruct(derive_dense_output_store result suffix)as[store|]eqn:Store;[|discriminate].
 injection Derived as <-;cbn[described_dense_output_reduction dense_inner_lower dense_inner_upper dense_inner_step dense_inner_induction dense_inner_argument dense_inner_initial dense_inner_result dense_inner_dot dense_inner_store].
 rewrite(derive_dense_dot_source_body_shape _ _ _ Dot),(derive_dense_output_store_shape _ _ _ Store);reflexivity.
Qed.

(** A combined description is obtained from the actual two output loops and
    the actual inner reduction. Its checker neither supplies loop bounds nor
    substitutes a different arithmetic callback. *)
Record dense_output_source := {
 dense_output_grid:serial_rectangular_description;
 dense_output_inner:dense_output_reduction
}.
Definition derive_dense_output_source source:option dense_output_source:=
 match describe_mapped_output_grid source with
 |Some grid=>match derive_dense_output_reduction(rectangular_body(rectangular_row grid))with
  |Some inner=>Some{|dense_output_grid:=grid;dense_output_inner:=inner|}
  |None=>None end
 |None=>None end.
Theorem derive_dense_output_source_shape : forall source description,
 derive_dense_output_source source=Some description->
 source=described_rectangular_region(dense_output_grid description)/\
 rectangular_body(rectangular_row(dense_output_grid description))=
  described_dense_output_reduction(dense_output_inner description).
Proof.
 intros source description Derived;unfold derive_dense_output_source in Derived.
 destruct(describe_mapped_output_grid source)as[grid|]eqn:Grid;[|discriminate].
 destruct(derive_dense_output_reduction(rectangular_body(rectangular_row grid)))as[inner|]eqn:Inner;[|discriminate].
 injection Derived as <-;split;[eapply describe_mapped_output_grid_shape|eapply derive_dense_output_reduction_shape];eassumption.
Qed.
