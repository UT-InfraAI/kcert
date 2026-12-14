(** * Physical event headers from successful ReLU memory instructions. *)
From Stdlib Require Import Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding FloatingValue RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AccessEvents.
From Kcert.Spec.profiles.a100_v0 Require Import MemoryLayout.
From Kcert.Policies.kernelbench_relu Require Import Program Model Execution.
Import ListNotations.
Open Scope Z_scope.

Lemma relu_traced_load_shape : forall storage raw memory context index value event,
  relu_model_state storage raw memory -> 0<=index<relu_count ->
  traced_runtime_memref_load Index64 a100_byte_memory_config context memory
    (FloatingMemrefBinding Binary32 (relu_view 0)) [Bits Index index]=Returned (value,event) ->
  event_owner event=context /\ event_width event=Store32 /\ event_offset event=4*index /\
  event_domain event=GlobalDomain /\ event_mode event=ReadAccess /\ event_allocation event=0%nat /\
  event_base event=relu_input_base storage.
Proof.
  intros storage raw memory context index value event [Hinput Hrest] Hindex E.
  destruct (traced_runtime_load_origin _ _ _ _ _ _ _ _ E) as [view [container [Eview [Etrace Evalue]]]].
  cbn [runtime_view_layout] in Eview;inversion Eview;subst view.
  destruct (traced_memref_load_faithful _ _ _ _ _ _ _ _ Etrace) as
    [Hvalid [Hread [Howner [Hallocation [Hwidth [Hvalue Hoffset]]]]]].
  cbn [relu_view view_allocation view_element] in Hallocation,Hwidth.
  rewrite relu_access_resolved in Hoffset by exact Hindex;inversion Hoffset.
  destruct Hvalid as [allocation [Eallocation [Hdomain [Hbase Hvalid]]]].
  rewrite Hallocation,Hinput in Eallocation;inversion Eallocation;subst allocation.
  destruct Hread as [Hmode Hread].
  repeat split;try assumption;reflexivity.
Qed.
Lemma relu_traced_store_shape : forall storage raw memory context index value next event,
  relu_model_state storage raw memory -> 0<=index<relu_count ->
  traced_runtime_memref_store Index64 a100_byte_memory_config context memory
    (FloatingMemrefBinding Binary32 (relu_view 1)) [Bits Index index] value=Returned (next,event) ->
  event_owner event=context /\ event_width event=Store32 /\ event_offset event=4*index /\
  event_domain event=GlobalDomain /\ event_mode event=WriteAccess /\ event_allocation event=1%nat /\
  event_base event=relu_output_base storage.
Proof.
  intros storage raw memory context index value next event [Hinput [[cells Houtput] Hrest]] Hindex E.
  destruct (traced_runtime_store_origin _ _ _ _ _ _ _ _ _ E) as [view [container [Eview [Evalue Etrace]]]].
  cbn [runtime_view_layout] in Eview;inversion Eview;subst view.
  destruct (traced_memref_store_faithful _ _ _ _ _ _ _ _ _ Etrace) as
    [Hvalid [Hwrite [Howner [Hallocation [Hwidth [Hvalue Hoffset]]]]]].
  cbn [relu_view view_allocation view_element] in Hallocation,Hwidth.
  rewrite relu_access_resolved in Hoffset by exact Hindex;inversion Hoffset.
  destruct Hvalid as [allocation [Eallocation [Hdomain [Hbase Hvalid]]]].
  rewrite Hallocation,Houtput in Eallocation;inversion Eallocation;subst allocation.
  destruct Hwrite as [Hmode Hwrite].
  repeat split;try assumption;reflexivity.
Qed.
