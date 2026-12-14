From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Analyses.warprow Require Import WarpRowPacketOwnership WarpRowPacketVector.
Import ListNotations.
Open Scope Z_scope.

Theorem wrp_packet4_active_same_row:forall groups count rows row lane step columns,
 (0<groups)%nat->columns=(groups*4*count)%nat->(row<rows)%nat->(lane<groups)%nat->(step<count)%nat->
 let start:=(row*columns+wrp_column groups 4 lane(step*4))%nat in
 (start+3<rows*columns)%nat /\
 forall word,(word<4)%nat->
 ((start+word)/columns=row)%nat /\
 ((start+word)mod columns=wrp_column groups 4 lane(step*4+word))%nat.
Proof.
 intros groups count rows row lane step columns Groups Columns Row Lane Step start.
 assert(ColumnBounds:forall word,(word<4)%nat->(wrp_column groups 4 lane(step*4+word)<columns)%nat).
 { intros word Word;rewrite wrp_column_step_packet by lia.
   assert(Product:((step+1)*groups<=count*groups)%nat)by(apply Nat.mul_le_mono_r;lia).
   nia. }
 assert(ColumnsPositive:(0<columns)%nat)by nia.
 assert(At:forall word,(word<4)%nat->(start+word=row*columns+wrp_column groups 4 lane(step*4+word))%nat).
 { intros word Word;unfold start;rewrite wrp_packet4_adjacent by exact Word;lia. }
 split.
 - rewrite At by lia;pose proof(ColumnBounds 3%nat ltac:(lia)).
   assert(Product:((row+1)*columns<=rows*columns)%nat)by(apply Nat.mul_le_mono_r;lia);nia.
 - intros word Word;rewrite At by exact Word;pose proof(ColumnBounds word Word).
   split;[symmetry;apply Nat.div_unique with(r:=wrp_column groups 4 lane(step*4+word))|symmetry;apply Nat.mod_unique with(q:=row)];lia.
Qed.

From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeMemory ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding Memref LaunchContext VectorTransport TypedStorage.
From Kcert.Spec.target Require Import Vector.
From Kcert.Spec.ir Require Import NormalizedVector.
From Kcert.Analyses.warprow Require Import WarpRowSingleFold WarpRowPacketFold.

(** Instantiate the packet update bridge with the actual caller witnesses
    returned by source admission, at the guard's actual allocation address. *)
Theorem wrp_packet4_caller_update:forall capabilities cfg context snapshot view extent allocation active base pitch lane step start,
 vector_transport_capabilities_valid capabilities->Z.log2(vector_required_alignment capabilities)<=64->
 snapshot(view_allocation view)=Some allocation->
 view_element view=Store32->view_offset view=0->view_extents view=[extent]->view_strides view=[1]->
 Z.of_nat start=base+Z.of_nat step*pitch+Z.of_nat(lane*4)->(start+3<active)%nat->
 (forall output,(output<active)%nat->exists raw,floating_raw_valid Binary32 raw /\
  eval_runtime_memref_load Index64 cfg(execution_access_context context)snapshot(FloatingMemrefBinding Binary32 view)
   [Bits Index(Z.of_nat output)]=Returned(FloatingBinding(FloatBits Binary32 raw)))->
 normalized_vector_wrapped_native_guard 64 capabilities(allocation_base allocation)(Z.of_nat start)extent=true->
 exists input,vector_four_load_scalar_expansion Index64 cfg(execution_access_context context)snapshot(view_allocation view)
  (4*Z.of_nat start)(FloatingStorage Binary32)=Returned input /\vector_four_valid input /\
 forall kind exponential maximum carry,
 wrp_lane_step kind exponential cfg context snapshot(FloatingMemrefBinding Binary32 view)base pitch maximum 4 lane step carry=
  fold_left(fun acc word=>wrs_step_word kind exponential maximum acc word)(four_lanes(vector_four_bits input))carry.
Proof.
 intros capabilities cfg context snapshot view extent allocation active base pitch lane step start Caps Fits Present Width Offset Extents Strides
  Index Active Ready Guard.
 destruct(Ready start ltac:(lia))as[a[ValidA A]].
 destruct(Ready(start+1)%nat ltac:(lia))as[b[ValidB B]].
 destruct(Ready(start+2)%nat ltac:(lia))as[c[ValidC C]].
 destruct(Ready(start+3)%nat ltac:(lia))as[d[ValidD D]].
 rewrite !Nat2Z.inj_add in B,C,D;cbn[Z.of_nat Pos.of_succ_nat Pos.succ]in B,C,D.
 destruct(normalized_vector_wrapped_native_guard_sound 64 capabilities(allocation_base allocation)(Z.of_nat start)extent
  ltac:(lia)Caps Fits Guard)as[Low[High Align]].
 destruct(wrp_packet4_source_loads Index64 cfg(execution_access_context context)snapshot view extent(Z.of_nat start)a b c d
  Width Offset Extents Strides Low High A B C D)as[Load Valid].
 exists(wrp_f32_four a b c d);split;[exact Load|split;[exact Valid|]].
 intros kind exponential maximum carry.
 destruct(wrp_packet4_machine_update kind exponential cfg context snapshot view extent base pitch maximum lane step carry
  (Z.of_nat start)a b c d Index Width Offset Extents Strides Low High A B C D)as[value[Same[_ Update]]].
 rewrite Load in Same;injection Same as <-;exact Update.
Qed.
