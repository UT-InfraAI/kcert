(** * Recognizing the serial row-scan source.
    The pass reads the scan's column count, initial carry and operation from
    the decoded source and accepts the source only if it is exactly the
    canonical serial form with those values. It also reads the operation's
    normalized primitive, which the candidate reuses. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits FloatingOps FloatingMode FloatingCompute RuntimeTypes StructuredIR
  NormalizedTypes NormalizedFloating NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteEncoding Memref.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Forms.row_scan_stage Require Import StagedStructured SerialScan.
Import ListNotations.

(** What the column body does after its element: the operation, its operand order and whether the carry
    is stored before it. The carry is identifier [acc]. *)
Definition update_parts (acc:nat) (rest:structured_region) : option (floating_operation*bool*bool) :=
  let acc_first operands:=match operands with [first;_]=>Nat.eqb first acc | _=>true end in
  match rest with
  | RegionDo (FloatingInstruction _ operation operands) _=>Some (operation,acc_first operands,false)
  | RegionDo (StoreInstruction _ _ _) (RegionDo (FloatingInstruction _ operation operands) _)=>Some (operation,acc_first operands,true)
  | _=>None end.
(** A masked element: ten integer instructions starting with a constant, the conversion and the product. *)
Definition element_parts (rest:structured_region) :
  option (bool*floating_rounding*floating_rounding*floating_compute_binary_operation*structured_region) :=
  match rest with
  | RegionDo (ScalarInstruction _ {|scalar_instruction:=Constant _|} _) (RegionDo _ (RegionDo _ (RegionDo _ (RegionDo _
      (RegionDo _ (RegionDo _ (RegionDo _ (RegionDo _ (RegionDo _
      (RegionDo (FloatingInstruction _ (FloatFromInteger signed W32 Binary32 weight_mode) _)
      (RegionDo (FloatingInstruction _ (FloatBinary Binary32 product_mode product_code) _) update)))))))))))=>
      Some (signed,weight_mode,product_mode,product_code,update)
  | _=>None end.

Record serial_kind := {
  kind_operation:floating_operation; kind_acc_first:bool; kind_exclusive:bool; kind_reverse:bool; kind_masked:bool;
  kind_weight_signed:bool; kind_weight_mode:floating_rounding; kind_product_mode:floating_rounding;
  kind_product_code:floating_compute_binary_operation;
}.
Definition plain_kind operation acc_first exclusive reverse :=
  {|kind_operation:=operation;kind_acc_first:=acc_first;kind_exclusive:=exclusive;kind_reverse:=reverse;kind_masked:=false;
    kind_weight_signed:=false;kind_weight_mode:=NearestEven;kind_product_mode:=NearestEven;kind_product_code:=ComputeMultiply|}.
(** The column body: a reverse scan starts with a constant, its mirrored column; a masked scan's
    element follows its input load. *)
Definition column_parts (body:structured_region) : option serial_kind :=
  match body with
  | RegionDo (ScalarInstruction _ {|scalar_instruction:=Constant _|} _) (RegionDo _ (RegionDo _ (RegionDo _ (RegionDo _ (RegionDo _ rest)))))=>
      match update_parts 10%nat rest with Some (operation,acc_first,exclusive)=>Some (plain_kind operation acc_first exclusive true)
      | None=>None end
  | RegionDo _ (RegionDo _ rest)=>
      match element_parts rest with
      | Some (signed,weight_mode,product_mode,product_code,update)=>
          match update_parts 11%nat update with
          | Some (operation,acc_first,exclusive)=>Some {|kind_operation:=operation;kind_acc_first:=acc_first;
              kind_exclusive:=exclusive;kind_reverse:=false;kind_masked:=true;kind_weight_signed:=signed;
              kind_weight_mode:=weight_mode;kind_product_mode:=product_mode;kind_product_code:=product_code|}
          | None=>None end
      | None=>match update_parts 10%nat rest with Some (operation,acc_first,exclusive)=>Some (plain_kind operation acc_first exclusive false)
          | None=>None end end
  | _=>None end.

Definition serial_parts (body:structured_region) : option (Z*Z*serial_kind) :=
  match body with
  | RegionDo _ (RegionDo _ (RegionDo (ScalarInstruction _ {|scalar_instruction:=Constant columns|} _)
      (RegionDo (FloatingInstruction _ (FloatConstant Binary32 bits) _)
      (RegionDo (ForInstruction _ _ _ _ _ _ _ _ (RegionDo _ (RegionDo (ForInstruction _ _ _ _ _ _ _ _ column) _))) _))))=>
      match column_parts column with Some kind=>Some (columns,bits,kind) | None=>None end
  | _=>None end.

Definition serial_shape rows_per_block chunks (parts:Z*Z*serial_kind) : staged_shape :=
  let '(columns,bits,kind):=parts in
  {|shape_rows_per_block:=rows_per_block;shape_chunks:=chunks;shape_columns:=columns;shape_initial_bits:=bits;
    shape_operation:=kind_operation kind;shape_acc_first:=kind_acc_first kind;shape_exclusive:=kind_exclusive kind;
    shape_reverse:=kind_reverse kind;shape_masked:=kind_masked kind;shape_weight_signed:=kind_weight_signed kind;
    shape_weight_mode:=kind_weight_mode kind;shape_product_mode:=kind_product_mode kind;shape_product_code:=kind_product_code kind|}.

Definition serial_match rows_per_block chunks body : option staged_shape :=
  match serial_parts body with
  | Some parts=>let shape:=serial_shape rows_per_block chunks parts in
      if structured_region_equalb body (serial_body shape) then Some shape else None
  | None=>None end.

Theorem serial_match_sound : forall rows_per_block chunks body shape,
  serial_match rows_per_block chunks body=Some shape ->
  body=serial_body shape /\ shape_rows_per_block shape=rows_per_block /\ shape_chunks shape=chunks.
Proof.
  intros rows_per_block chunks body shape Match;unfold serial_match in Match.
  destruct (serial_parts body) as [[[columns bits] kind]|];[|discriminate].
  destruct (structured_region_equalb body _) eqn:Equal;[|discriminate].
  injection Match as <-;apply structured_region_equalb_spec in Equal;split;[exact Equal|split;reflexivity].
Qed.

Definition binary_parts (operation:floating_operation) : option (floating_rounding*floating_compute_binary_operation) :=
  match operation with FloatBinary Binary32 mode code=>Some (mode,code) | _=>None end.
Lemma binary_parts_sound : forall operation mode code,binary_parts operation=Some (mode,code) ->
  operation=FloatBinary Binary32 mode code.
Proof.
  intros operation mode code Parts;destruct operation;cbn in Parts;try discriminate.
  match goal with |- FloatBinary ?format _ _=_=>destruct format;try discriminate end;injection Parts as <- <-;reflexivity.
Qed.

(** The source operation's normalized primitive, which the candidate's scan reuses: the third
    instruction of the column body, or the fourth when the carry is stored first. *)
Fixpoint skip_items (count:nat) (body:normalized_body) : option normalized_body :=
  match count,body with
  | O,_=>Some body
  | S count,NormalizedDo _ rest=>skip_items count rest
  | _,_=>None end.
Definition unmirrored_primitive (exclusive:bool) (column:normalized_body) : option normalized_primitive :=
  match exclusive,column with
  | false,NormalizedDo _ (NormalizedDo _ (NormalizedDo (NormalizedPrimitiveInstruction primitive) _))=>Some primitive
  | true,NormalizedDo _ (NormalizedDo _ (NormalizedDo _ (NormalizedDo (NormalizedPrimitiveInstruction primitive) _)))=>Some primitive
  | _,_=>None end.
Definition column_primitive (exclusive reverse masked:bool) (column:normalized_body) : option normalized_primitive :=
  match skip_items ((if reverse then 4 else 0)+(if masked then 12 else 0))%nat column with
  | Some rest=>unmirrored_primitive exclusive rest | None=>None end.
Definition source_column (source:normalized_module) : option normalized_body :=
  match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with
    | [function]=>match function_body function with
      | NormalizedRegion _ (NormalizedDo _ (NormalizedDo _ (NormalizedDo _ (NormalizedDo _ (NormalizedDo
          (NormalizedForInstruction _ (NormalizedRegion _ (NormalizedDo _ (NormalizedDo
            (NormalizedForInstruction _ (NormalizedRegion _ column)) _)))) _)))))=>Some column
      | _=>None end
    | _=>None end
  | _=>None end.
Definition source_scan_primitive (exclusive reverse masked:bool) (source:normalized_module) : option normalized_primitive :=
  match source_column source with Some column=>column_primitive exclusive reverse masked column | None=>None end.
(** A masked source's conversion and product: the thirteenth and fourteenth instructions of its column body. *)
Definition source_element_primitives (source:normalized_module) : option (normalized_primitive*normalized_primitive) :=
  match source_column source with
  | Some column=>match skip_items 12%nat column with
    | Some (NormalizedDo (NormalizedPrimitiveInstruction weight) (NormalizedDo (NormalizedPrimitiveInstruction product) _))=>
        Some (weight,product)
    | _=>None end
  | None=>None end.
(** The source's input and output views, and a masked source's mask view (the input's, for an unmasked one). *)
Definition source_view_types (source:normalized_module) : option (normalized_type*normalized_type*normalized_type) :=
  match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with
    | [function]=>match function_parameters function with
      | [(0%nat,input);(1%nat,output);(2%nat,NormalizedIndex)]=>Some (input,output,input)
      | [(0%nat,input);(1%nat,output);(2%nat,NormalizedIndex);(3%nat,mask)]=>Some (input,output,mask)
      | _=>None end
    | _=>None end
  | _=>None end.
