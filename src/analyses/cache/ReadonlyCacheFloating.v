(** * Exact FP32 interpretation of the shared raw-word cache law.
    No conversion or arithmetic is inserted: both source and cache loads use
    the same floating interpretation of the same actual 32 storage bits. *)
From Stdlib Require Import Lists.List ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AccessEvents.
From Kcert.Analyses.cache Require Import ReadonlyCachePublication.
Import ListNotations.
Open Scope Z_scope.
Lemma cache_fp32_runtime_load_origin : forall iw cfg owner memory view args value event,
 traced_runtime_memref_load iw cfg owner memory(FloatingMemrefBinding Binary32 view)args=Returned(value,event)->
 exists container,read_event_effect iw cfg memory event /\event_value event=container /\
 runtime_load_value(FloatingMemrefBinding Binary32 view)container=Returned value.
Proof.
 intros iw cfg owner memory view args value event Load.
 destruct(traced_runtime_load_origin _ _ _ _ _ _ _ _ Load)as[actual[container[Layout[Traced Runtime]]]].
 cbn[runtime_view_layout]in Layout;injection Layout as <-.
 destruct(traced_memref_load_faithful _ _ _ _ _ _ _ _ Traced)as[Valid[Read[Owner[Allocation[Width[Value Resolve]]]]]].
 exists container;auto.
Qed.
Theorem cache_complete_copy_matches_actual_fp32_value :
 forall iw cfg source origin scratch words slots before copied observed slot
 source_owner cache_owner source_view cache_view source_args cache_args source_value cache_value global cached,
 cache_copy_sequence iw cfg source origin scratch words slots before copied->
 source<>scratch->In slot slots->(slot<List.length words)%nat->
 cache_initialized cfg observed scratch words->observed source=before source->
 traced_runtime_memref_load iw cfg source_owner observed(FloatingMemrefBinding Binary32 source_view)source_args=Returned(source_value,global)->
 event_allocation global=source->event_width global=Store32->event_offset global=origin+4*Z.of_nat slot->
 traced_runtime_memref_load iw cfg cache_owner observed(FloatingMemrefBinding Binary32 cache_view)cache_args=Returned(cache_value,cached)->
 event_allocation cached=scratch->event_width cached=Store32->event_offset cached=4*Z.of_nat slot->
 cache_value=source_value.
Proof.
 intros iw cfg source origin scratch words slots before copied observed slot
 source_owner cache_owner source_view cache_view source_args cache_args source_value cache_value global cached
 Copies Different Member Bound Ready Frame Source GlobalAllocation GlobalWidth GlobalOffset
 Cache CachedAllocation CachedWidth CachedOffset.
 destruct(cache_fp32_runtime_load_origin _ _ _ _ _ _ _ _ Source)as[first[GlobalRead[FirstValue First]]].
 destruct(cache_fp32_runtime_load_origin _ _ _ _ _ _ _ _ Cache)as[second[CachedRead[SecondValue Second]]].
 pose proof(cache_complete_copy_matches_actual_source_load _ _ _ _ _ _ _ _ _ _ _ _ _
  Copies Different Member Bound Ready Frame GlobalRead GlobalAllocation GlobalWidth GlobalOffset
  CachedRead CachedAllocation CachedWidth CachedOffset)as Equal.
 assert(Containers:second=first)by congruence;rewrite Containers in Second.
 change(runtime_load_value(FloatingMemrefBinding Binary32 source_view)first=Returned cache_value)in Second.
 rewrite First in Second;injection Second;auto.
Qed.
