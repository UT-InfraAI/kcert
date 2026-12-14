(** * Floating interpretation witnesses for actual shared memory events. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeMemory StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage TypedMemory TypedMemref
  AccessEvents TypedAccess Trace ThreadStep LaunchContext.
Import ListNotations.
Open Scope string_scope.

Definition floating_runtime_storage format raw : typed_storage_value :=
  {|typed_storage_kind:=FloatingStorage format;typed_storage_bits:=raw|}.
Theorem traced_runtime_floating_load_typed : forall iw cfg ctx memory format view args,
  traced_runtime_memref_load iw cfg ctx memory (FloatingMemrefBinding format view) args=
    bind_execution (traced_typed_memref_load iw cfg ctx memory
      {|typed_view_kind:=FloatingStorage format;typed_view_layout:=view|} args)
      (fun '(value,event)=>Returned (FloatingBinding (FloatBits format (typed_storage_bits value)),typed_event_base event)).
Proof.
  intros;unfold traced_runtime_memref_load,traced_typed_memref_load.
  cbn [runtime_view_check runtime_view_layout typed_view_layout typed_view_kind].
  destruct (typed_view_check _);cbn [bind_execution];[|reflexivity].
  destruct (traced_memref_load _ _ _ _ _ _) as [[container event]|r| |r|r];cbn [bind_execution];try reflexivity.
  unfold runtime_load_value;destruct (storage_from_container _ _);reflexivity.
Qed.
Theorem runtime_floating_load_event : forall iw cfg ctx memory format view args binding event,
  traced_runtime_memref_load iw cfg ctx memory (FloatingMemrefBinding format view) args=Returned (binding,event) ->
  exists raw,binding=FloatingBinding (FloatBits format raw) /\ floating_raw_valid format raw /\
    event_valid iw cfg memory event /\ read_event_effect iw cfg memory event /\
    typed_event_consistent iw cfg {|typed_event_base:=event;typed_event_value:=floating_runtime_storage format raw|}.
Proof.
  intros;rewrite traced_runtime_floating_load_typed in H.
  destruct (traced_typed_memref_load _ _ _ _ _ _) as [[value typed]|r| |r|r] eqn:E;cbn [bind_execution] in H;try discriminate.
  inversion H;subst.
  destruct (traced_typed_load_faithful _ _ _ _ _ _ _ _ E) as [Hvalid [Hread [Hvalue [Hkind Hconsistent]]]].
  destruct value as [kind raw];cbn in Hkind;subst kind.
  destruct typed as [base stored];cbn in Hvalue;subst stored;cbn in *.
  exists raw;split;[reflexivity|];split.
  - destruct Hconsistent as [Hv _];unfold typed_storage_valid in Hv;cbn in Hv;rewrite typed_floating_capacity in Hv;exact Hv.
  - split;[exact Hvalid|];split;[exact Hread|exact Hconsistent].
Qed.
Theorem runtime_floating_store_defined : forall format view binding container,
  runtime_store_value (FloatingMemrefBinding format view) binding=Returned container ->
  exists raw,binding=FloatingBinding (FloatBits format raw) /\ floating_raw_valid format raw /\
    container=storage_container (floating_runtime_storage format raw).
Proof.
  intros format view [integer|descriptor|[actual raw|actual]|other descriptor] container H;
    cbn [runtime_store_value] in H;try discriminate.
  destruct (floating_format_eqb actual format && floating_raw_validb actual raw) eqn:E;[|discriminate].
  rewrite Bool.andb_true_iff,floating_format_eqb_spec,floating_raw_validb_spec in E.
  destruct E as [-> Hv];inversion H;subst;exists raw;auto.
Qed.
Theorem runtime_floating_store_event : forall iw cfg ctx memory format view args binding next event,
  traced_runtime_memref_store iw cfg ctx memory (FloatingMemrefBinding format view) args binding=Returned (next,event) ->
  exists raw,binding=FloatingBinding (FloatBits format raw) /\ floating_raw_valid format raw /\
    event_valid iw cfg memory event /\ write_event_effect cfg memory next event /\
    typed_event_consistent iw cfg {|typed_event_base:=event;typed_event_value:=floating_runtime_storage format raw|}.
Proof.
  intros iw cfg ctx memory format view args binding next event H.
  pose proof H as Horigin.
  destruct (traced_runtime_store_origin _ _ _ _ _ _ _ _ _ H) as [layout [container [Hlayout [Hcontainer Hbase]]]].
  cbn in Hlayout;inversion Hlayout;subst layout.
  destruct (runtime_floating_store_defined _ _ _ _ Hcontainer) as [raw [-> [Hraw Hbits]]];subst container.
  assert (Hview:typed_view_check {|typed_view_kind:=FloatingStorage format;typed_view_layout:=view|}=true).
  { unfold traced_runtime_memref_store in Horigin;cbn [runtime_view_check] in Horigin.
    destruct (typed_view_check _) eqn:E;[reflexivity|discriminate]. }
  assert (Hstorage:typed_storage_validb (floating_runtime_storage format raw)=true).
  { apply typed_storage_validb_spec;unfold typed_storage_valid,floating_runtime_storage;cbn;rewrite typed_floating_capacity;exact Hraw. }
  assert (Htyped:traced_typed_memref_store iw cfg ctx memory
      {|typed_view_kind:=FloatingStorage format;typed_view_layout:=view|} args
      (floating_runtime_storage format raw)=Returned (next,
        {|typed_event_base:=event;typed_event_value:=floating_runtime_storage format raw|})).
  { unfold traced_typed_memref_store.
    change ((if typed_view_check {|typed_view_kind:=FloatingStorage format;typed_view_layout:=view|} &&
      storage_kind_eqb (FloatingStorage format) (FloatingStorage format) && typed_storage_validb (floating_runtime_storage format raw)
      then bind_execution (traced_memref_store iw cfg ctx memory view args (storage_container (floating_runtime_storage format raw)))
        (fun '(written,base)=>Returned (written,{|typed_event_base:=base;typed_event_value:=floating_runtime_storage format raw|}))
      else Unsupported "memref store interpretation or bits")=Returned (next,
      {|typed_event_base:=event;typed_event_value:=floating_runtime_storage format raw|})).
    rewrite Hview,(proj2 (storage_kind_eqb_spec _ _) eq_refl),Hstorage;cbn [bind_execution];rewrite Hbase;reflexivity. }
  destruct (traced_typed_store_faithful _ _ _ _ _ _ _ _ _ Htyped) as [Hv [Hw [_ [_ Hconsistent]]]].
  exists raw;split;[reflexivity|];split;[exact Hraw|];auto.
Qed.

(** The source binding supplies interpretation; the event supplies actual bytes. *)
Theorem thread_floating_load_event : forall iw cfg context expected types id view_id indices following env continuation memory event format view,
  env view_id=Some (FloatingMemrefBinding format view) ->
  thread_access iw cfg context (ThreadRunning expected types (RegionDo (LoadInstruction id view_id indices) following) env continuation) memory=Returned (Some event) ->
  exists raw,typed_event_consistent iw cfg
    {|typed_event_base:=event;typed_event_value:=floating_runtime_storage format raw|} /\
    floating_raw_valid format raw /\ event_valid iw cfg memory event.
Proof.
  intros;cbn [thread_access] in H0;unfold lookup_runtime_view in H0;rewrite H in H0;cbn [bind_execution] in H0.
  destruct (lookup_scalars _ _) as [args|r| |r|r];cbn [bind_execution] in H0;try discriminate.
  destruct (traced_runtime_memref_load _ _ _ _ _ _) as [[binding base]|r| |r|r] eqn:E;cbn [bind_execution] in H0;try discriminate.
  inversion H0;subst base.
  destruct (runtime_floating_load_event _ _ _ _ _ _ _ _ _ E) as [raw [_ [Hr [Hv [_ Hconsistent]]]]].
  exists raw;auto.
Qed.
