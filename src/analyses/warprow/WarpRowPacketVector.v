(** Four-word packet transport reuses the existing typed-byte expansion and
    checked target guard. This does not introduce a new native primitive. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue RuntimeBinding RuntimeMemory ExecutionOutcome NormalizedVector.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage TypedMemory VectorTransport.
From Kcert.Spec.target Require Import Vector.
From Kcert.Analyses.memory Require Import RankOneAccess.
From Kcert.Analyses.warprow Require Import WarpRowPacketOwnership.
Import ListNotations.
Open Scope Z_scope.

Definition wrp_f32_storage raw:typed_storage_value:=
 {|typed_storage_kind:=FloatingStorage Binary32;typed_storage_bits:=raw|}.

Theorem wrp_packet4_adjacent:forall groups lane step word,(word<4)%nat->
 wrp_column groups 4 lane(step*4+word)= (wrp_column groups 4 lane(step*4)+word)%nat.
Proof.
 intros groups lane step word Word.
 replace(step*4)%nat with(step*4+0)%nat at 2 by lia.
 rewrite !wrp_column_step_packet by lia;lia.
Qed.
Theorem wrp_packet4_byte_addresses:forall groups lane step base word,(word<4)%nat->
 4*(base+Z.of_nat(wrp_column groups 4 lane(step*4+word)))=
 4*(base+Z.of_nat(wrp_column groups 4 lane(step*4)))+4*Z.of_nat word.
Proof. intros;rewrite wrp_packet4_adjacent by assumption;rewrite Nat2Z.inj_add;ring. Qed.

(** The actual checked fp32 memref load is the typed byte load at exactly
    its source index. No alignment stronger than scalar fp32 is assumed. *)
Theorem wrp_f32_source_byte_load:forall iw cfg ctx memory view extent index raw,
 view_element view=Store32->view_offset view=0->view_extents view=[extent]->view_strides view=[1]->
 0<=index<extent->
 eval_runtime_memref_load iw cfg ctx memory(FloatingMemrefBinding Binary32 view)[Bits Index index]=
  Returned(FloatingBinding(FloatBits Binary32 raw))->
 eval_typed_byte_load iw cfg ctx memory(view_allocation view)(4*index)(FloatingStorage Binary32)=Returned(wrp_f32_storage raw).
Proof.
 intros iw cfg ctx memory view extent index raw Width Offset Extent Strides Range Load.
 destruct(runtime_floating_load_bits _ _ _ _ _ _ _ _ Load)as[bits[Value[Valid Memref]]].
 injection Value as <-.
 unfold eval_memref_load in Memref.
 destruct(admit_descriptor iw cfg memory view)as[[]| | | |]eqn:Admit;cbn[bind_execution]in Memref;try discriminate.
 rewrite(resolve_rank_one_access _ _ _ _ _ _ Admit Offset Extent Strides Range),Width in Memref.
 cbn[bind_execution storage_bytes]in Memref.
 apply typed_byte_load_spec;split;[reflexivity|exact Memref].
Qed.
Definition wrp_f32_four a b c d:vector_four_value:=
 {|vector_four_kind:=FloatingStorage Binary32;vector_four_bits:={|lane_zero:=a;lane_one:=b;lane_two:=c;lane_three:=d|}|}.

(** Instantiate the established four-scalar expansion with the four actual
    source loads. The packet's lane bits are the same words read by its
    checked scalar templates. *)
Theorem wrp_packet4_source_loads:forall iw cfg ctx memory view extent index a b c d,
 view_element view=Store32->view_offset view=0->view_extents view=[extent]->view_strides view=[1]->
 0<=index->index+3<extent->
 eval_runtime_memref_load iw cfg ctx memory(FloatingMemrefBinding Binary32 view)[Bits Index index]=Returned(FloatingBinding(FloatBits Binary32 a))->
 eval_runtime_memref_load iw cfg ctx memory(FloatingMemrefBinding Binary32 view)[Bits Index(index+1)]=Returned(FloatingBinding(FloatBits Binary32 b))->
 eval_runtime_memref_load iw cfg ctx memory(FloatingMemrefBinding Binary32 view)[Bits Index(index+2)]=Returned(FloatingBinding(FloatBits Binary32 c))->
 eval_runtime_memref_load iw cfg ctx memory(FloatingMemrefBinding Binary32 view)[Bits Index(index+3)]=Returned(FloatingBinding(FloatBits Binary32 d))->
 vector_four_load_scalar_expansion iw cfg ctx memory(view_allocation view)(4*index)(FloatingStorage Binary32)=
  Returned(wrp_f32_four a b c d) /\vector_four_valid(wrp_f32_four a b c d).
Proof.
 intros iw cfg ctx memory view extent index a b c d Width Offset Extent Strides Low High A B C D.
 pose proof(wrp_f32_source_byte_load iw cfg ctx memory view extent index a Width Offset Extent Strides ltac:(lia)A)as ByteA.
 pose proof(wrp_f32_source_byte_load iw cfg ctx memory view extent (index+1) b Width Offset Extent Strides ltac:(lia)B)as ByteB.
 pose proof(wrp_f32_source_byte_load iw cfg ctx memory view extent (index+2) c Width Offset Extent Strides ltac:(lia)C)as ByteC.
 pose proof(wrp_f32_source_byte_load iw cfg ctx memory view extent (index+3) d Width Offset Extent Strides ltac:(lia)D)as ByteD.
 replace(4*(index+1))with(4*index+4)in ByteB by ring.
 replace(4*(index+2))with(4*index+8)in ByteC by ring.
 replace(4*(index+3))with(4*index+12)in ByteD by ring.
 assert(Expansion:vector_four_load_scalar_expansion iw cfg ctx memory(view_allocation view)(4*index)(FloatingStorage Binary32)=
  Returned(wrp_f32_four a b c d)).
 { unfold vector_four_load_scalar_expansion;rewrite ByteA;cbn[bind_execution].
   rewrite ByteB;cbn[bind_execution];rewrite ByteC;cbn[bind_execution];rewrite ByteD;reflexivity. }
 split;[exact Expansion|].
 exact(proj1(vector_four_load_lane_correspondence iw cfg ctx memory(view_allocation view)(4*index)(FloatingStorage Binary32)(wrp_f32_four a b c d)eq_refl Expansion)).
Qed.

Theorem wrp_packet4_guarded_load:forall capabilities iw cfg ctx memory view extent index a b c d address,
 vector_transport_capabilities_valid capabilities->Z.log2(vector_required_alignment capabilities)<=64->
 normalized_vector_wrapped_native_guard 64 capabilities address index extent=true->
 view_element view=Store32->view_offset view=0->view_extents view=[extent]->view_strides view=[1]->
 eval_runtime_memref_load iw cfg ctx memory(FloatingMemrefBinding Binary32 view)[Bits Index index]=Returned(FloatingBinding(FloatBits Binary32 a))->
 eval_runtime_memref_load iw cfg ctx memory(FloatingMemrefBinding Binary32 view)[Bits Index(index+1)]=Returned(FloatingBinding(FloatBits Binary32 b))->
 eval_runtime_memref_load iw cfg ctx memory(FloatingMemrefBinding Binary32 view)[Bits Index(index+2)]=Returned(FloatingBinding(FloatBits Binary32 c))->
 eval_runtime_memref_load iw cfg ctx memory(FloatingMemrefBinding Binary32 view)[Bits Index(index+3)]=Returned(FloatingBinding(FloatBits Binary32 d))->
 (address+4*index)mod vector_required_alignment capabilities=0 /\
 vector_four_load_scalar_expansion iw cfg ctx memory(view_allocation view)(4*index)(FloatingStorage Binary32)=
  Returned(wrp_f32_four a b c d) /\vector_four_valid(wrp_f32_four a b c d).
Proof.
 intros capabilities iw cfg ctx memory view extent index a b c d address Caps Fits Guard Width Offset Extent Strides A B C D.
 destruct(normalized_vector_wrapped_native_guard_sound 64 capabilities address index extent ltac:(lia)Caps Fits Guard)as[Low[High Align]].
 split;[exact Align|eapply wrp_packet4_source_loads;eassumption].
Qed.

(** The native four-lane store has exactly the four scalar stores' bytes,
    including their frame. The source rest still computes each fp32 word. *)
Theorem wrp_packet4_store_bytes:forall order cells offset a b c d address,
 vector_four_valid(wrp_f32_four a b c d)->
 vector_four_write_cells order cells offset(wrp_f32_four a b c d)address=
 write_bytes cells offset(vector_four_encode order(wrp_f32_four a b c d))address.
Proof. intros;eapply vector_four_store_byte_expansion;exact H. Qed.
Theorem wrp_packet4_store_frame:forall order cells offset a b c d address,
 vector_four_valid(wrp_f32_four a b c d)->address<offset \/offset+16<=address->
 vector_four_write_cells order cells offset(wrp_f32_four a b c d)address=cells address.
Proof. intros;eapply vector_four_store_frame;eassumption. Qed.

From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses.warprow Require Import WarpRowSingleFold WarpRowPacketWord WarpRowPacketFold.

(** The existing vector expansion feeds exactly the closed packet update
    used by [wrp_machine], in its original step-then-word arithmetic order. *)
Theorem wrp_packet4_machine_update:forall kind exponential cfg context snapshot view extent base pitch maximum lane step carry index a b c d,
 index=base+Z.of_nat step*pitch+Z.of_nat(lane*4)->
 view_element view=Store32->view_offset view=0->view_extents view=[extent]->view_strides view=[1]->
 0<=index->index+3<extent->
 eval_runtime_memref_load Index64 cfg(execution_access_context context)snapshot(FloatingMemrefBinding Binary32 view)[Bits Index index]=Returned(FloatingBinding(FloatBits Binary32 a))->
 eval_runtime_memref_load Index64 cfg(execution_access_context context)snapshot(FloatingMemrefBinding Binary32 view)[Bits Index(index+1)]=Returned(FloatingBinding(FloatBits Binary32 b))->
 eval_runtime_memref_load Index64 cfg(execution_access_context context)snapshot(FloatingMemrefBinding Binary32 view)[Bits Index(index+2)]=Returned(FloatingBinding(FloatBits Binary32 c))->
 eval_runtime_memref_load Index64 cfg(execution_access_context context)snapshot(FloatingMemrefBinding Binary32 view)[Bits Index(index+3)]=Returned(FloatingBinding(FloatBits Binary32 d))->
 exists value,vector_four_load_scalar_expansion Index64 cfg(execution_access_context context)snapshot(view_allocation view)(4*index)(FloatingStorage Binary32)=Returned value /\
 vector_four_valid value /\
 wrp_lane_step kind exponential cfg context snapshot(FloatingMemrefBinding Binary32 view)base pitch maximum 4 lane step carry=
 fold_left(fun acc word=>wrs_step_word kind exponential maximum acc word)(four_lanes(vector_four_bits value))carry.
Proof.
 intros kind exponential cfg context snapshot view extent base pitch maximum lane step carry index a b c d
  Index Width Offset Extent Strides Low High A B C D.
 destruct(wrp_packet4_source_loads Index64 cfg(execution_access_context context)snapshot view extent index a b c d
  Width Offset Extent Strides Low High A B C D)as[Expansion Valid].
 exists(wrp_f32_four a b c d);split;[exact Expansion|split;[exact Valid|]].
 unfold wrp_lane_step,wrp_components_word,wrp_word_columns,wrp_f32_four.
 cbn[seq map fold_left four_lanes vector_four_bits lane_zero lane_one lane_two lane_three].
 rewrite !Nat2Z.inj_succ.
 unfold wrs_load_word.
 repeat match goal with
 | |-context[eval_runtime_memref_load _ _ _ _ _ [Bits _ ?load_index]]=>
   first[replace load_index with index by lia;rewrite A|
     replace load_index with(index+1)by lia;rewrite B|
     replace load_index with(index+2)by lia;rewrite C|
     replace load_index with(index+3)by lia;rewrite D]
 end;reflexivity.
Qed.

From Kcert.Spec.machine Require Import OrderedWarpFold.
From Kcert.Analyses.warpfold Require Import WarpFoldLaunch.
Open Scope Z_scope.
Lemma wrp_constant_root_log_cells:forall payload roots indices cells address,
 warp_fold_log_cells payload(map(fun index=>(index,roots))indices)cells address=
 warp_fold_reference_cells(fun index=>payload index roots)indices cells address.
Proof.
 intros payload roots indices;induction indices as[|index rest IH];intros cells address;[reflexivity|].
 cbn[map warp_fold_log_cells warp_fold_reference_cells fst snd].
 apply warp_fold_write_cells_equiv;intros;apply IH.
Qed.
Lemma wrp_packet4_reverse_log_store:forall payload roots base order cells a b c d address,
 payload base roots=encode_integer order Store32 a->
 payload(base+1)%nat roots=encode_integer order Store32 b->
 payload(base+2)%nat roots=encode_integer order Store32 c->
 payload(base+3)%nat roots=encode_integer order Store32 d->
 warp_fold_log_cells payload[((base+3)%nat,roots);((base+2)%nat,roots);((base+1)%nat,roots);(base,roots)]cells address=
 vector_four_write_cells order cells(4*Z.of_nat base)(wrp_f32_four a b c d)address.
Proof.
 intros payload roots base order cells a b c d address A B C D.
 cbn[warp_fold_log_cells fst snd];rewrite A,B,C,D.
 unfold vector_four_write_cells,vector_four_storage,map_four,wrp_f32_four,typed_storage_encode.
 cbn[lane_zero lane_one lane_two lane_three vector_four_bits vector_four_kind typed_storage_encode typed_storage_kind typed_storage_bits storage_representation].
 rewrite !Nat2Z.inj_add;cbn[Z.of_nat Pos.of_succ_nat Pos.succ].
 replace(4*(Z.of_nat base+1))with(4*Z.of_nat base+4)by ring.
 replace(4*(Z.of_nat base+2))with(4*Z.of_nat base+8)by ring.
 replace(4*(Z.of_nat base+3))with(4*Z.of_nat base+12)by ring.
 reflexivity.
Qed.
Theorem wrp_packet4_publication_store:forall payload roots base order cells a b c d address,
 (forall output,List.length(payload output roots)=4%nat)->
 payload base roots=encode_integer order Store32 a->
 payload(base+1)%nat roots=encode_integer order Store32 b->
 payload(base+2)%nat roots=encode_integer order Store32 c->
 payload(base+3)%nat roots=encode_integer order Store32 d->
 warp_fold_log_cells payload[(base,roots);((base+1)%nat,roots);((base+2)%nat,roots);((base+3)%nat,roots)]cells address=
 vector_four_write_cells order cells(4*Z.of_nat base)(wrp_f32_four a b c d)address.
Proof.
 intros payload roots base order cells a b c d address Length A B C D.
 change(warp_fold_log_cells payload(map(fun index=>(index,roots))[base;(base+1)%nat;(base+2)%nat;(base+3)%nat])cells address=vector_four_write_cells order cells(4*Z.of_nat base)(wrp_f32_four a b c d)address).
 rewrite wrp_constant_root_log_cells.
 transitivity(warp_fold_reference_cells(fun index=>payload index roots)[(base+3)%nat;(base+2)%nat;(base+1)%nat;base]cells address).
 - apply warp_fold_reference_cells_permutation;[exact Length|].
   apply(Permutation.Permutation_rev [base;(base+1)%nat;(base+2)%nat;(base+3)%nat]).
 - rewrite <-(wrp_constant_root_log_cells payload roots[(base+3)%nat;(base+2)%nat;(base+1)%nat;base]).
   apply wrp_packet4_reverse_log_store;assumption.
Qed.

From Kcert.Spec.ir Require Import StaticTypes.
From Kcert.Spec.machine Require Import FiniteMemory.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.execution Require Import IterationFootprints IterationControl.
From Kcert.Analyses.base Require Import ContractArguments.
From Kcert.Analyses.integer Require Import SubgroupCallerViews.

(** Keep the actual caller descriptor, extent and allocation, rather than
    introducing an abstract aligned pointer for the vector guard. *)
Theorem wrp_caller_fp32_view_extent:forall iw cfg parameters schema values entries parent id,
 input_contract_valid iw cfg(map snd parameters)schema values entries->parameter_environment parameters values parent->
 subgroup_caller_fp32_viewb parameters id=true->
 exists view extent allocation,parent id=Some(FloatingMemrefBinding Binary32 view) /\
 view_element view=Store32 /\view_offset view=0 /\view_extents view=[extent] /\view_strides view=[1] /\
 listed_memory entries(view_allocation view)=Some allocation.
Proof.
 intros iw cfg parameters schema values entries parent id Contract Parameters Checked.
 unfold subgroup_caller_fp32_viewb in Checked.
 destruct(find_iteration_view parameters id)as[[[position actual]extent]|]eqn:Found;[|discriminate].
 apply Bool.andb_true_iff in Checked as[Width Kind];apply storage_eqb_spec in Width;subst actual.
 destruct(find_iteration_view_sound _ _ _ _ _ Found)as[ty[Member Shape]].
 rewrite Member in Kind;destruct ty as[scalar|constraints|format|format constraints];try discriminate.
 destruct format;try discriminate.
 destruct(iteration_view_shape_sound _ _ _ Shape)as[Different|[format Same]];[discriminate|].
 injection Same as Format Constraints;subst format constraints.
 destruct(Parameters _ _ _ Member)as[binding[Value Known]].
 assert(Signature:nth_error(map snd parameters)position=Some(FloatingMemrefType Binary32(rank_one_constraints Store32 extent)))
 by(rewrite nth_error_map,Member;reflexivity).
 destruct(input_contract_rank_one_floating_view _ _ _ _ _ _ _ _ _ _ _ Contract Signature Value)
 as[descriptor[allocation[Binding[Argument[Present[Live[Domain[Admit[Element[Space[Offset[Extents[Strides Typed]]]]]]]]]]]]].
 subst binding;exists descriptor,extent,allocation;repeat split;assumption.
Qed.

(** Universal source witnesses are obtained by [wrp_kernel_transport_ready],
    not assumed as a new caller contract. This lemma only groups its four
    consecutive existing accesses at the actual caller allocation address. *)
Theorem wrp_packet4_caller_transport:forall capabilities cfg context snapshot view extent allocation active payload start,
 vector_transport_capabilities_valid capabilities->Z.log2(vector_required_alignment capabilities)<=64->
 snapshot(view_allocation view)=Some allocation->
 view_element view=Store32->view_offset view=0->view_extents view=[extent]->view_strides view=[1]->
 (start+3<active)%nat->
 (forall output,List.length(payload output)=4%nat)->
 (forall output,(output<active)%nat->
  (exists raw,floating_raw_valid Binary32 raw /\
   eval_runtime_memref_load Index64 cfg context snapshot(FloatingMemrefBinding Binary32 view)[Bits Index(Z.of_nat output)]=
    Returned(FloatingBinding(FloatBits Binary32 raw))) /\
  (exists raw,floating_raw_valid Binary32 raw /\payload output=encode_integer(config_byte_order cfg)Store32 raw))->
 exists input output,
 vector_four_valid input /\vector_four_valid output /\
 (normalized_vector_wrapped_native_guard 64 capabilities(allocation_base allocation)(Z.of_nat start)extent=true->
  (allocation_base allocation+4*Z.of_nat start)mod vector_required_alignment capabilities=0 /\
  vector_four_load_scalar_expansion Index64 cfg context snapshot(view_allocation view)(4*Z.of_nat start)(FloatingStorage Binary32)=Returned input) /\
 (forall roots cells address,
  warp_fold_log_cells(fun index _=>payload index)[(start,roots);((start+1)%nat,roots);((start+2)%nat,roots);((start+3)%nat,roots)]cells address=
   vector_four_write_cells(config_byte_order cfg)cells(4*Z.of_nat start)output address).
Proof.
 intros capabilities cfg context snapshot view extent allocation active payload start Caps Fits Present Width Offset Extents Strides Active Length Ready.
 destruct(Ready start ltac:(lia))as[[a[ValidA A]][oa[ValidOA OA]]].
 destruct(Ready(start+1)%nat ltac:(lia))as[[b[ValidB B]][ob[ValidOB OB]]].
 destruct(Ready(start+2)%nat ltac:(lia))as[[c[ValidC C]][oc[ValidOC OC]]].
 destruct(Ready(start+3)%nat ltac:(lia))as[[d[ValidD D]][od[ValidOD OD]]].
 rewrite !Nat2Z.inj_add in B,C,D;cbn[Z.of_nat Pos.of_succ_nat Pos.succ]in B,C,D.
 exists(wrp_f32_four a b c d),(wrp_f32_four oa ob oc od).
 assert(InputValid:vector_four_valid(wrp_f32_four a b c d)).
 { unfold vector_four_valid,wrp_f32_four;cbn[vector_four_kind vector_four_bits four_lanes lane_zero lane_one lane_two lane_three].
   split;[reflexivity|];constructor;[exact ValidA|constructor;[exact ValidB|constructor;[exact ValidC|constructor;[exact ValidD|constructor]]]]. }
 assert(OutputValid:vector_four_valid(wrp_f32_four oa ob oc od)).
 { unfold vector_four_valid,wrp_f32_four;cbn[vector_four_kind vector_four_bits four_lanes lane_zero lane_one lane_two lane_three].
   split;[reflexivity|];constructor;[exact ValidOA|constructor;[exact ValidOB|constructor;[exact ValidOC|constructor;[exact ValidOD|constructor]]]]. }
 split;[exact InputValid|split;[exact OutputValid|split]].
 - intros Guard.
   destruct(wrp_packet4_guarded_load capabilities Index64 cfg context snapshot view extent(Z.of_nat start)a b c d
    (allocation_base allocation)Caps Fits Guard Width Offset Extents Strides A B C D)as[Align[Load _]].
   split;assumption.
 - intros roots cells address.
   apply wrp_packet4_publication_store;[exact Length|exact OA|exact OB|exact OC|exact OD].
Qed.
