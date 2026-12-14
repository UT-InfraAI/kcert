(** The worker's flat index computes the same tile and element address as
    the original lane component. These are actual scalar interpreter results,
    with explicit representability bounds and no floating-point laws. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Spec.machine Require Import LaunchContext.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Analyses.memory Require Import BoundedIndexArithmetic.
From Kcert.Analyses.affine Require Import UnsignedIntegerRanges.
From Kcert.Analyses.coalesce Require Import CoalescedBlockLayout CoalescedIndexArithmetic.
Import ListNotations.
Open Scope Z_scope.

Lemma completed_index_binary_binding:forall iw context code result lhs rhs first second answer environment after,
 check_execution_context iw context=Returned tt->
 environment lhs=Some(ScalarBinding(Bits Index first))->environment rhs=Some(ScalarBinding(Bits Index second))->
 eval_scalar iw(unsigned_index_binary_operation code)[Bits Index first;Bits Index second]=Returned(Bits Index answer)->
 eval_pure_instruction iw context(ScalarInstruction result(unsigned_index_binary_operation code)[lhs;rhs])environment=Returned after->
 after result=Some(ScalarBinding(Bits Index answer)).
Proof.
 intros iw context code result lhs rhs first second answer environment after Context Left Right Scalar Run.
 unfold eval_pure_instruction in Run;rewrite Context in Run;cbn[bind_execution lookup_scalars]in Run.
 rewrite Left,Right in Run;cbn[bind_execution]in Run;rewrite Scalar in Run;cbn[bind_execution]in Run.
 eapply bind_fresh_lookup;exact Run.
Qed.

Theorem affine_carry_coordinate_operations:forall iw lanes elements tile lane,
 0<lanes->1<=elements->0<=tile->0<=lane<lanes->
 lanes*elements<scalar_half iw Index->elements*(lanes*tile+lane)<scalar_half iw Index->
 eval_scalar iw(unsigned_index_binary_operation Mul)[Bits Index tile;Bits Index(lanes*elements)]=
   Returned(Bits Index(tile*(lanes*elements)))/\
 eval_scalar iw(unsigned_index_binary_operation Add)[Bits Index(tile*(lanes*elements));Bits Index(elements*lane)]=
   Returned(Bits Index(elements*(lanes*tile+lane)))/\
 eval_scalar iw(unsigned_index_binary_operation DivU)[Bits Index(lanes*tile+lane);Bits Index lanes]=Returned(Bits Index tile)/\
 eval_scalar iw(unsigned_index_binary_operation Mul)[Bits Index(lanes*tile+lane);Bits Index elements]=
   Returned(Bits Index(elements*(lanes*tile+lane))).
Proof.
 intros iw lanes elements tile lane Lanes Elements Tile Lane Width Address.
 destruct(coalesced_quotient_remainder_unique(lanes*tile+lane)lanes tile lane Lanes Lane ltac:(ring))as[Division Remainder].
 assert(TileRange:0<=tile<scalar_half iw Index)by nia.
 assert(FlatRange:0<=lanes*tile+lane<scalar_half iw Index)by nia.
 split.
 { apply coalesced_index_binary_exact;cbn[unsigned_integer_binary_value];try tauto;try nia.
   all:try(intros[Impossible|Impossible];discriminate). }
 split.
 { replace(elements*(lanes*tile+lane))with(tile*(lanes*elements)+elements*lane)by ring.
   apply coalesced_index_binary_exact;cbn[unsigned_integer_binary_value];try tauto;try nia.
   all:try(intros[Impossible|Impossible];discriminate). }
 split.
 { rewrite <-(Division)at 2.
   apply coalesced_index_binary_exact;cbn[unsigned_integer_binary_value];try tauto;try nia.
   all:try(rewrite Division;exact TileRange). }
 { replace(elements*(lanes*tile+lane))with((lanes*tile+lane)*elements)by ring.
   apply coalesced_index_binary_exact;cbn[unsigned_integer_binary_value];try tauto;try nia.
   all:try(intros[Impossible|Impossible];discriminate). }
Qed.

Definition source_carry_address_prefix induction width offset product address:=
 [ScalarInstruction product(unsigned_index_binary_operation Mul)[induction;width];
  ScalarInstruction address(unsigned_index_binary_operation Add)[product;offset]].
Definition worker_carry_address_prefix induction lanes elements tile address:=
 [ScalarInstruction tile(unsigned_index_binary_operation DivU)[induction;lanes];
  ScalarInstruction address(unsigned_index_binary_operation Mul)[induction;elements]].

Theorem executed_carry_address_prefixes_agree:forall iw source_context worker_context lanes elements tile lane
 source_induction source_width source_offset source_product source_address
 worker_induction worker_lanes worker_elements worker_tile worker_address
 source_initial source_after worker_initial worker_after,
 check_execution_context iw source_context=Returned tt->check_execution_context iw worker_context=Returned tt->
 0<lanes->1<=elements->0<=tile->0<=lane<lanes->
 lanes*elements<scalar_half iw Index->elements*(lanes*tile+lane)<scalar_half iw Index->
 source_initial source_induction=Some(ScalarBinding(Bits Index tile))->
 source_initial source_width=Some(ScalarBinding(Bits Index(lanes*elements)))->
 source_initial source_offset=Some(ScalarBinding(Bits Index(elements*lane)))->
 worker_initial worker_induction=Some(ScalarBinding(Bits Index(lanes*tile+lane)))->
 worker_initial worker_lanes=Some(ScalarBinding(Bits Index lanes))->
 worker_initial worker_elements=Some(ScalarBinding(Bits Index elements))->
 eval_pure_prefix iw source_context(source_carry_address_prefix source_induction source_width source_offset
   source_product source_address)source_initial=Returned source_after->
 eval_pure_prefix iw worker_context(worker_carry_address_prefix worker_induction worker_lanes worker_elements
   worker_tile worker_address)worker_initial=Returned worker_after->
 source_after source_address=worker_after worker_address/\
 worker_after worker_tile=Some(ScalarBinding(Bits Index tile)).
Proof.
 intros iw source_context worker_context lanes elements tile lane source_induction source_width source_offset source_product
 source_address worker_induction worker_lanes worker_elements worker_tile worker_address
 source_initial source_after worker_initial worker_after SourceContext WorkerContext Lanes Elements Tile Lane Width Address
 SourceIndex SourceWidth SourceOffset WorkerIndex WorkerLanes WorkerElements Source Worker.
 destruct(affine_carry_coordinate_operations iw lanes elements tile lane Lanes Elements Tile Lane Width Address)
   as[Product[Sum[Quotient Flat]]].
 cbn[source_carry_address_prefix eval_pure_prefix]in Source.
 destruct(eval_pure_instruction iw source_context
   (ScalarInstruction source_product(unsigned_index_binary_operation Mul)[source_induction;source_width])source_initial)
   as[source_middle|reason| |reason|reason]eqn:SourceProduct;cbn[bind_execution]in Source;try discriminate.
 destruct(eval_pure_instruction iw source_context
   (ScalarInstruction source_address(unsigned_index_binary_operation Add)[source_product;source_offset])source_middle)
   as[source_last|reason| |reason|reason]eqn:SourceAddress;cbn[bind_execution]in Source;try discriminate.
 injection Source as <-.
 pose proof(completed_index_binary_binding iw source_context Mul source_product source_induction source_width
   tile(lanes*elements)(tile*(lanes*elements))source_initial source_middle
   SourceContext SourceIndex SourceWidth Product SourceProduct)as ProductValue.
 assert(SourceValue:source_last source_address=Some(ScalarBinding(Bits Index(elements*(lanes*tile+lane))))).
 { eapply completed_index_binary_binding;[exact SourceContext|exact ProductValue| |exact Sum|exact SourceAddress].
   eapply pure_instruction_preserves_existing;[exact SourceProduct|exact SourceOffset]. }
 cbn[worker_carry_address_prefix eval_pure_prefix]in Worker.
 destruct(eval_pure_instruction iw worker_context
   (ScalarInstruction worker_tile(unsigned_index_binary_operation DivU)[worker_induction;worker_lanes])worker_initial)
   as[worker_middle|reason| |reason|reason]eqn:WorkerTile;cbn[bind_execution]in Worker;try discriminate.
 destruct(eval_pure_instruction iw worker_context
   (ScalarInstruction worker_address(unsigned_index_binary_operation Mul)[worker_induction;worker_elements])worker_middle)
   as[worker_last|reason| |reason|reason]eqn:WorkerAddress;cbn[bind_execution]in Worker;try discriminate.
 injection Worker as <-.
 pose proof(completed_index_binary_binding iw worker_context DivU worker_tile worker_induction worker_lanes
   (lanes*tile+lane)lanes tile worker_initial worker_middle
   WorkerContext WorkerIndex WorkerLanes Quotient WorkerTile)as TileValue.
 assert(WorkerValue:worker_last worker_address=Some(ScalarBinding(Bits Index(elements*(lanes*tile+lane))))).
 { eapply completed_index_binary_binding;[exact WorkerContext| | |exact Flat|exact WorkerAddress].
   - eapply pure_instruction_preserves_existing;[exact WorkerTile|exact WorkerIndex].
   - eapply pure_instruction_preserves_existing;[exact WorkerTile|exact WorkerElements]. }
 split;[rewrite SourceValue,WorkerValue;reflexivity|].
 eapply pure_instruction_preserves_existing;[exact WorkerAddress|exact TileValue].
Qed.
