(** Real normalized proposal decoding: FMA/separate consumers, private scopes,
    retained typed stores, and source/candidate structural refusals.
    This checks proposal correspondence, not collective source refinement. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue StaticTypes NormalizedTypes NormalizedFloating NormalizedPrimitive NormalizedStructured StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding Memref.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite staging.RegisterProductRegion.
From Kcert.Forms.loop_tile_ordered Require Import Rewrite.
From Kcert.Forms.loop_register_product Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition rp_float:=NormalizedFloating Binary32.
Definition rp_view extent:=NormalizedFloatingMemref Binary32 GlobalSpace[Some extent]NormalizedIdentity.
Definition rp_primitive name operands results attributes:=NormalizedPrimitiveInstruction
 {|primitive_name:=name;primitive_operands:=operands;primitive_results:=results;primitive_attributes:=attributes;
 primitive_region_count:=0;primitive_static_site:=0|}.
Definition rp_parameters:=[(20%nat,rp_view 10);(22%nat,rp_view 15);(33%nat,rp_view 6);(49%nat,NormalizedIndex);(48%nat,NormalizedIndex)].
Definition rp_types:type_environment:=match decode_annotations Index64 rp_parameters with
 |Some types=>match bind_types(fun _=>None)(map fst rp_parameters)types with Some env=>env|None=>fun _=>None end
 |None=>fun _=>None end.
Definition rp_arithmetic(fused wrong:bool):=if fused then
 NormalizedDo(rp_primitive"math.fma"(if wrong then[(7%nat,rp_float);(3%nat,rp_float);(4%nat,rp_float)]
  else[(3%nat,rp_float);(4%nat,rp_float);(7%nat,rp_float)])[(9%nat,rp_float)][])(ordered_tile_yield[(9%nat,rp_float)])
 else NormalizedDo(rp_primitive"arith.mulf"[(3%nat,rp_float);(4%nat,rp_float)][(9%nat,rp_float)][])
  (NormalizedDo(rp_primitive"arith.addf"[(7%nat,rp_float);(9%nat,rp_float)][(11%nat,rp_float)][])(ordered_tile_yield[(11%nat,rp_float)])).
Definition rp_dot(fused wrong:bool):=fold_right NormalizedDo
 (rp_arithmetic fused wrong)
 [normalized_rewrite_index_binary"arith.addi"21 24 25;
  normalized_rewrite_index_binary"arith.muli"26 25 27;
  normalized_rewrite_index_binary"arith.addi"23 26 28;
  rp_primitive"memref.load"[(20%nat,rp_view 10);(21%nat,NormalizedIndex)][(3%nat,rp_float)][];
  rp_primitive"memref.load"[(22%nat,rp_view 15);(23%nat,NormalizedIndex)][(4%nat,rp_float)][]].
Definition rp_source(fused wrong:bool)c_pitch:=fold_right NormalizedDo
 (NormalizedDo(NormalizedForInstruction(ordered_tile_header 40 49 41[][])
  (NormalizedRegion(ordered_tile_block[(30%nat,NormalizedIndex)])
   (fold_right NormalizedDo
    (NormalizedDo(NormalizedForInstruction(ordered_tile_header 40 27 41[][])
     (NormalizedRegion(ordered_tile_block[(28%nat,NormalizedIndex)])
      (NormalizedDo(NormalizedForInstruction(ordered_tile_header 40 48 41[(8%nat,rp_float)][(10%nat,rp_float)])
       (NormalizedRegion(ordered_tile_block[(25%nat,NormalizedIndex);(7%nat,rp_float)])(rp_dot fused wrong)))
       (NormalizedDo(normalized_rewrite_index_binary"arith.addi"32 31 28)
        (NormalizedDo(rp_primitive"memref.store"[(10%nat,rp_float);(33%nat,rp_view 6);(32%nat,NormalizedIndex)][][])(ordered_tile_yield[]))))))
     (ordered_tile_yield[]))
    [normalized_rewrite_index_binary"arith.muli"24 30 29;normalized_rewrite_index_binary"arith.muli"31 30 c_pitch])))
  (NormalizedEnd{|primitive_name:="gpu.return";primitive_operands:=[];primitive_results:=[];primitive_attributes:=[];
   primitive_region_count:=0;primitive_static_site:=0|}))
 [ordered_tile_constant 29 5;ordered_tile_constant 27 3;ordered_tile_constant 40 0;ordered_tile_constant 41 1;
  rp_primitive"arith.constant"[][(8%nat,rp_float)][("value",FloatingAttribute(FloatingLiteral 0 rp_float))]].
Definition rp_geometry rows columns:register_product_geometry:=
 {|product_member_rows:=rows;product_member_columns:=columns;product_maximum_rows:=2;product_maximum_columns:=3|}.
Definition rp_checked base geometry source:=match describe_normalized_product_grid source,
 decode_normalized_body Index64 rp_types KernelTerminator[]source with
 |Some grid,Some original=>match decode_normalized_body Index64 rp_types KernelTerminator[](normalized_register_product_body base geometry grid)with
  |Some candidate=>match certify_register_product_region(map fst rp_parameters)base geometry original candidate with Some _=>true|None=>false end
  |None=>false end
 |_,_=>false end.
Example fma_actual_normalized_product_matches_decoded_source:
 rp_checked 100(rp_geometry 2 3)(rp_source true false 27)=true.
Proof. vm_compute;reflexivity. Qed.
Example separate_mul_add_actual_normalized_product_matches_decoded_source:
 rp_checked 100(rp_geometry 2 3)(rp_source false false 27)=true.
Proof. vm_compute;reflexivity. Qed.
Example overexpanded_tail_slots_keep_real_guarded_source_structure:
 rp_checked 100(rp_geometry 3 4)(rp_source true false 27)=true.
Proof. vm_compute;reflexivity. Qed.
Example generated_ids_cannot_capture_original_source_names:
 rp_checked 3(rp_geometry 2 3)(rp_source true false 27)=false.
Proof. vm_compute;reflexivity. Qed.
Example changed_source_fma_operand_order_refuses:
 rp_checked 100(rp_geometry 2 3)(rp_source true true 27)=false.
Proof. vm_compute;reflexivity. Qed.
Example inconsistent_C_pitch_refuses:
 rp_checked 100(rp_geometry 2 3)(rp_source true false 29)=false.
Proof. vm_compute;reflexivity. Qed.
Example excessive_private_product_refuses:
 rp_checked 100(rp_geometry 9 8)(rp_source true false 27)=false.
Proof. vm_compute;reflexivity. Qed.
