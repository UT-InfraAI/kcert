(** * Shared runtime adapters for integer and floating-point memory instructions.
    Allocation checks and byte operations use the existing memref model. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding MixedOperands.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref TypedStorage TypedMemory TypedMemref AccessEvents.
Import ListNotations.
Open Scope string_scope.

Definition lookup_runtime_view (env:runtime_environment) id : execution_outcome runtime_binding :=
  match env id with
  | Some (MemrefBinding view)=>Returned (MemrefBinding view)
  | Some (FloatingMemrefBinding format view)=>Returned (FloatingMemrefBinding format view)
  | _=>Unsupported "missing or nonmemref SSA binding" end.

Definition runtime_view_layout binding : option memref_descriptor :=
  match binding with MemrefBinding view | FloatingMemrefBinding _ view=>Some view | _=>None end.
Definition runtime_view_check binding : bool :=
  match binding with
  | MemrefBinding _=>true
  | FloatingMemrefBinding format view=>typed_view_check
      {|typed_view_kind:=FloatingStorage format;typed_view_layout:=view|}
  | _=>false end.
Definition runtime_view_wrap source view : execution_outcome runtime_binding :=
  match source with MemrefBinding _=>Returned (MemrefBinding view)
  | FloatingMemrefBinding format _=>Returned (FloatingMemrefBinding format view)
  | _=>Unsupported "expected ranked memref binding" end.
Definition runtime_load_value source value : execution_outcome runtime_binding :=
  match source with
  | MemrefBinding _=>Returned (ScalarBinding value)
  | FloatingMemrefBinding format _=>
      bind_execution (storage_from_container (FloatingStorage format) value)
        (fun stored=>Returned (FloatingBinding (FloatBits format (typed_storage_bits stored))))
  | _=>Unsupported "expected ranked memref binding" end.
Definition runtime_store_value source value : execution_outcome scalar_value :=
  match source,value with
  | MemrefBinding _,ScalarBinding scalar=>Returned scalar
  | FloatingMemrefBinding format _,FloatingBinding (FloatBits actual raw)=>
      if floating_format_eqb actual format && floating_raw_validb actual raw then
        Returned (Bits (storage_type (storage_representation (FloatingStorage format))) raw)
      else Unsupported "floating store format or representation"
  | FloatingMemrefBinding _ _,FloatingBinding (FloatPoison _)=>Unsupported "poison storage is excluded from the baseline"
  | _,_=>Unsupported "memref store operand interpretation" end.

Definition traced_runtime_memref_load iw cfg ctx memory source args
    : execution_outcome (runtime_binding * byte_access_event) :=
  if runtime_view_check source then
    match runtime_view_layout source with
    | Some view=>bind_execution (traced_memref_load iw cfg ctx memory view args)
        (fun '(value,event)=>bind_execution (runtime_load_value source value)
          (fun binding=>Returned (binding,event)))
    | None=>Unsupported "expected ranked memref binding" end
  else Unsupported "memref interpretation or width".
Definition eval_runtime_memref_load iw cfg ctx memory source args :=
  erase_access (traced_runtime_memref_load iw cfg ctx memory source args).
Definition traced_runtime_memref_store iw cfg ctx memory source args value :=
  if runtime_view_check source then
    match runtime_view_layout source with
    | Some view=>bind_execution (runtime_store_value source value)
        (fun scalar=>traced_memref_store iw cfg ctx memory view args scalar)
    | None=>Unsupported "expected ranked memref binding" end
  else Unsupported "memref interpretation or width".
Definition eval_runtime_memref_store iw cfg ctx memory source args value :=
  erase_access (traced_runtime_memref_store iw cfg ctx memory source args value).
Definition eval_runtime_memref_dim iw source dimension :=
  if runtime_view_check source then match runtime_view_layout source with
    Some view=>eval_memref_dim iw view dimension | None=>Unsupported "expected ranked memref binding" end
  else Unsupported "memref interpretation or width".
Definition eval_runtime_memref_cast iw source ty :=
  if runtime_view_check source then match runtime_view_layout source with
    Some view=>bind_execution (eval_memref_cast iw view ty) (runtime_view_wrap source)
    | None=>Unsupported "expected ranked memref binding" end
  else Unsupported "memref interpretation or width".
Definition eval_runtime_memref_subview iw source offsets sizes steps ty :=
  if runtime_view_check source then match runtime_view_layout source with
    Some view=>bind_execution (eval_memref_subview iw view offsets sizes steps)
      (fun next=>bind_execution (eval_memref_cast iw next ty) (runtime_view_wrap source))
    | None=>Unsupported "expected ranked memref binding" end
  else Unsupported "memref interpretation or width".
Definition eval_runtime_view_cast iw env source ty :=
  bind_execution (lookup_runtime_view env source) (fun binding=>eval_runtime_memref_cast iw binding ty).
Definition eval_runtime_view_subview iw env source offsets sizes steps ty :=
  bind_execution (lookup_runtime_view env source) (fun binding=>
    bind_execution (resolve_index_operands iw env offsets) (fun os=>
      bind_execution (resolve_index_operands iw env sizes) (fun ns=>
        bind_execution (resolve_index_operands iw env steps) (fun ss=>
          eval_runtime_memref_subview iw binding os ns ss ty)))).

Theorem runtime_load_erasure_equation : forall iw cfg ctx memory source args,
  eval_runtime_memref_load iw cfg ctx memory source args =
  if runtime_view_check source then match runtime_view_layout source with
  | Some view=>bind_execution (eval_memref_load iw cfg ctx memory view args) (runtime_load_value source)
  | None=>Unsupported "expected ranked memref binding" end
  else Unsupported "memref interpretation or width".
Proof.
  intros;unfold eval_runtime_memref_load,traced_runtime_memref_load.
  destruct (runtime_view_check source);[|reflexivity].
  destruct (runtime_view_layout source) as [view|];[|reflexivity].
  rewrite <- (traced_memref_load_erasure iw cfg ctx memory view args).
  unfold erase_access;destruct (traced_memref_load _ _ _ _ _ _) as [[container event]|r| |r|r];cbn [bind_execution];try reflexivity.
  destruct (runtime_load_value _ _);reflexivity.
Qed.
Theorem runtime_store_erasure_equation : forall iw cfg ctx memory source args value,
  eval_runtime_memref_store iw cfg ctx memory source args value =
  if runtime_view_check source then match runtime_view_layout source with
  | Some view=>bind_execution (runtime_store_value source value)
      (fun container=>eval_memref_store iw cfg ctx memory view args container)
  | None=>Unsupported "expected ranked memref binding" end
  else Unsupported "memref interpretation or width".
Proof.
  intros;unfold eval_runtime_memref_store,traced_runtime_memref_store.
  destruct (runtime_view_check source);[|reflexivity].
  destruct (runtime_view_layout source) as [view|];[|reflexivity].
  destruct (runtime_store_value _ _);cbn [bind_execution];try reflexivity.
  apply traced_memref_store_erasure.
Qed.
Theorem runtime_load_no_view : forall source container binding,
  runtime_load_value source container=Returned binding ->
  forall descriptor,binding<>MemrefBinding descriptor /\
    forall format,binding<>FloatingMemrefBinding format descriptor.
Proof.
  intros [integer|view|value|format view] container binding H descriptor;cbn in H;try discriminate.
  - inversion H;subst;split;intros;discriminate.
  - destruct (storage_from_container _ _) as [stored|r| |r|r];cbn in H;try discriminate.
    inversion H;subst;split;intros;discriminate.
Qed.
Theorem runtime_load_result_no_view : forall iw cfg ctx memory source args binding descriptor,
  eval_runtime_memref_load iw cfg ctx memory source args=Returned binding ->
  binding<>MemrefBinding descriptor /\ forall format,binding<>FloatingMemrefBinding format descriptor.
Proof.
  intros;rewrite runtime_load_erasure_equation in H.
  destruct (runtime_view_check source);[|discriminate].
  destruct (runtime_view_layout source) as [view|];[|discriminate].
  destruct (eval_memref_load _ _ _ _ _ _) as [container|r| |r|r];cbn in H;try discriminate.
  eapply runtime_load_no_view;exact H.
Qed.

Theorem runtime_integer_load_compatibility : forall iw cfg ctx memory view args,
  eval_runtime_memref_load iw cfg ctx memory (MemrefBinding view) args =
    bind_execution (eval_memref_load iw cfg ctx memory view args) (fun value=>Returned (ScalarBinding value)).
Proof.
  intros;unfold eval_runtime_memref_load,traced_runtime_memref_load;
    cbn [runtime_view_check runtime_view_layout runtime_load_value].
  rewrite <- (traced_memref_load_erasure iw cfg ctx memory view args).
  unfold erase_access;destruct (traced_memref_load _ _ _ _ _ _) as [[value event]|r| |r|r];reflexivity.
Qed.
Theorem runtime_integer_store_compatibility : forall iw cfg ctx memory view args value,
  eval_runtime_memref_store iw cfg ctx memory (MemrefBinding view) args (ScalarBinding value)=
    eval_memref_store iw cfg ctx memory view args value.
Proof.
  intros;unfold eval_runtime_memref_store,traced_runtime_memref_store;
    cbn [runtime_view_check runtime_view_layout runtime_store_value bind_execution].
  apply traced_memref_store_erasure.
Qed.
Theorem traced_runtime_integer_load_compatibility : forall iw cfg ctx memory view args,
  traced_runtime_memref_load iw cfg ctx memory (MemrefBinding view) args=
    bind_execution (traced_memref_load iw cfg ctx memory view args)
      (fun '(value,event)=>Returned (ScalarBinding value,event)).
Proof.
  intros;unfold traced_runtime_memref_load;cbn [runtime_view_check runtime_view_layout].
  destruct (traced_memref_load _ _ _ _ _ _) as [[value event]|r| |r|r];reflexivity.
Qed.
Theorem traced_runtime_integer_store_compatibility : forall iw cfg ctx memory view args value,
  traced_runtime_memref_store iw cfg ctx memory (MemrefBinding view) args (ScalarBinding value)=
    traced_memref_store iw cfg ctx memory view args value.
Proof. intros;reflexivity. Qed.
Theorem runtime_floating_load_compatibility : forall iw cfg ctx memory format view args,
  eval_runtime_memref_load iw cfg ctx memory (FloatingMemrefBinding format view) args=
    bind_execution (eval_typed_memref_load iw cfg ctx memory
      {|typed_view_kind:=FloatingStorage format;typed_view_layout:=view|} args)
      (fun value=>Returned (FloatingBinding (FloatBits format (typed_storage_bits value)))).
Proof.
  intros;unfold eval_runtime_memref_load,traced_runtime_memref_load,eval_typed_memref_load;
    cbn [runtime_view_check runtime_view_layout typed_view_layout typed_view_kind].
  rewrite <- (traced_memref_load_erasure iw cfg ctx memory view args).
  unfold erase_access;destruct (typed_view_check _) ;cbn [bind_execution];[|reflexivity].
  destruct (traced_memref_load _ _ _ _ _ _) as [[value event]|r| |r|r];cbn [bind_execution];try reflexivity.
  unfold runtime_load_value;destruct (storage_from_container _ value);reflexivity.
Qed.
Theorem traced_runtime_load_result : forall iw cfg ctx memory source args value event,
  traced_runtime_memref_load iw cfg ctx memory source args=Returned (value,event) ->
  eval_runtime_memref_load iw cfg ctx memory source args=Returned value.
Proof. intros;unfold eval_runtime_memref_load;rewrite H;reflexivity. Qed.
Theorem traced_runtime_store_result : forall iw cfg ctx memory source args value next event,
  traced_runtime_memref_store iw cfg ctx memory source args value=Returned (next,event) ->
  eval_runtime_memref_store iw cfg ctx memory source args value=Returned next.
Proof. intros;unfold eval_runtime_memref_store;rewrite H;reflexivity. Qed.
Theorem traced_runtime_load_exists : forall iw cfg ctx memory source args value,
  eval_runtime_memref_load iw cfg ctx memory source args=Returned value ->
  exists event,traced_runtime_memref_load iw cfg ctx memory source args=Returned (value,event).
Proof.
  intros;unfold eval_runtime_memref_load,erase_access in H.
  destruct (traced_runtime_memref_load _ _ _ _ _ _) as [[actual event]|r| |r|r];cbn in H;try discriminate.
  inversion H;subst;exists event;reflexivity.
Qed.
Theorem traced_runtime_store_exists : forall iw cfg ctx memory source args value next,
  eval_runtime_memref_store iw cfg ctx memory source args value=Returned next ->
  exists event,traced_runtime_memref_store iw cfg ctx memory source args value=Returned (next,event).
Proof.
  intros;unfold eval_runtime_memref_store,erase_access in H.
  destruct (traced_runtime_memref_store _ _ _ _ _ _ _) as [[actual event]|r| |r|r];cbn in H;try discriminate.
  inversion H;subst;exists event;reflexivity.
Qed.
Theorem traced_runtime_load_origin : forall iw cfg ctx memory source args value event,
  traced_runtime_memref_load iw cfg ctx memory source args=Returned (value,event) ->
  exists view container,runtime_view_layout source=Some view /\
    traced_memref_load iw cfg ctx memory view args=Returned (container,event) /\
    runtime_load_value source container=Returned value.
Proof.
  intros;unfold traced_runtime_memref_load in H;destruct (runtime_view_check source);[|discriminate].
  destruct (runtime_view_layout source) as [view|] eqn:Hv;[|discriminate].
  destruct (traced_memref_load _ _ _ _ _ _) as [[container base]|r| |r|r] eqn:He;cbn in H;try discriminate.
  destruct (runtime_load_value _ _) as [binding|r| |r|r] eqn:Hb;cbn in H;try discriminate.
  inversion H;subst;exists view,container;split;[reflexivity|];split;[exact He|exact Hb].
Qed.
Theorem traced_runtime_store_origin : forall iw cfg ctx memory source args value next event,
  traced_runtime_memref_store iw cfg ctx memory source args value=Returned (next,event) ->
  exists view container,runtime_view_layout source=Some view /\
    runtime_store_value source value=Returned container /\
    traced_memref_store iw cfg ctx memory view args container=Returned (next,event).
Proof.
  intros;unfold traced_runtime_memref_store in H;destruct (runtime_view_check source);[|discriminate].
  destruct (runtime_view_layout source) as [view|] eqn:Hv;[|discriminate].
  destruct (runtime_store_value _ _) as [container|r| |r|r] eqn:Hc;cbn in H;try discriminate.
  exists view,container;split;[reflexivity|];split;[reflexivity|exact H].
Qed.
Theorem traced_runtime_load_faithful : forall iw cfg ctx memory source args value event,
  traced_runtime_memref_load iw cfg ctx memory source args=Returned (value,event) ->
  event_valid iw cfg memory event /\ read_event_effect iw cfg memory event /\
  event_owner event=ctx /\ runtime_load_value source (event_value event)=Returned value.
Proof.
  intros;destruct (traced_runtime_load_origin _ _ _ _ _ _ _ _ H) as [view [container [_ [He Hb]]]].
  destruct (traced_memref_load_faithful _ _ _ _ _ _ _ _ He) as [Hv [Hr [Ho [_ [_ [Hvalue _]]]]]].
  rewrite Hvalue;auto.
Qed.
Theorem traced_runtime_store_faithful : forall iw cfg ctx memory source args value next event,
  traced_runtime_memref_store iw cfg ctx memory source args value=Returned (next,event) ->
  event_valid iw cfg memory event /\ write_event_effect cfg memory next event /\ event_owner event=ctx.
Proof.
  intros;destruct (traced_runtime_store_origin _ _ _ _ _ _ _ _ _ H) as [view [container [_ [_ He]]]].
  destruct (traced_memref_store_faithful _ _ _ _ _ _ _ _ _ He) as [Hv [Hw [Ho _]]];auto.
Qed.
Theorem runtime_floating_load_bits : forall iw cfg ctx memory format view args value,
  eval_runtime_memref_load iw cfg ctx memory (FloatingMemrefBinding format view) args=Returned value ->
  exists raw,value=FloatingBinding (FloatBits format raw) /\ floating_raw_valid format raw /\
    eval_memref_load iw cfg ctx memory view args=Returned (Bits (storage_type (view_element view)) raw).
Proof.
  intros;rewrite runtime_floating_load_compatibility in H.
  destruct (eval_typed_memref_load _ _ _ _ _ _) as [stored|r| |r|r] eqn:Hs;cbn in H;try discriminate.
  pose proof (typed_memref_load_valid _ _ _ _ _ _ _ Hs) as Hvalid.
  apply typed_memref_load_spec in Hs as [Hview [Hkind Hload]].
  destruct stored as [kind raw];cbn in Hkind;subst kind.
  inversion H;subst;exists raw;split;[reflexivity|];split.
  - unfold typed_storage_valid in Hvalid;cbn in Hvalid;rewrite typed_floating_capacity in Hvalid;exact Hvalid.
  - unfold storage_container in Hload;cbn in Hload.
    unfold typed_view_valid in Hview;cbn in Hview;rewrite Hview;exact Hload.
Qed.
Theorem runtime_floating_store_compatibility : forall iw cfg ctx memory format view args raw,
  typed_view_valid {|typed_view_kind:=FloatingStorage format;typed_view_layout:=view|} ->
  floating_raw_valid format raw ->
  eval_runtime_memref_store iw cfg ctx memory (FloatingMemrefBinding format view) args
    (FloatingBinding (FloatBits format raw)) = eval_typed_memref_store iw cfg ctx memory
    {|typed_view_kind:=FloatingStorage format;typed_view_layout:=view|} args
    {|typed_storage_kind:=FloatingStorage format;typed_storage_bits:=raw|}.
Proof.
  intros iw cfg ctx memory format view args raw Hview Hraw.
  apply typed_view_check_spec in Hview;apply floating_raw_validb_spec in Hraw.
  assert (Hkind:storage_kind_eqb (FloatingStorage format) (FloatingStorage format)=true)
    by (apply storage_kind_eqb_spec;reflexivity).
  assert (Hvalid:typed_storage_validb {|typed_storage_kind:=FloatingStorage format;typed_storage_bits:=raw|}=true).
  { apply typed_storage_validb_spec;unfold typed_storage_valid;cbn;rewrite typed_floating_capacity.
    apply floating_raw_validb_spec;exact Hraw. }
  unfold eval_runtime_memref_store,traced_runtime_memref_store,eval_typed_memref_store.
  change (erase_access (if runtime_view_check (FloatingMemrefBinding format view) then
    bind_execution (runtime_store_value (FloatingMemrefBinding format view) (FloatingBinding (FloatBits format raw)))
      (fun scalar=>traced_memref_store iw cfg ctx memory view args scalar)
    else Unsupported "memref interpretation or width") =
    (if typed_view_check {|typed_view_kind:=FloatingStorage format;typed_view_layout:=view|} &&
      storage_kind_eqb (FloatingStorage format) (FloatingStorage format) &&
      typed_storage_validb {|typed_storage_kind:=FloatingStorage format;typed_storage_bits:=raw|} then
      eval_memref_store iw cfg ctx memory view args
        (storage_container {|typed_storage_kind:=FloatingStorage format;typed_storage_bits:=raw|})
    else Unsupported "memref store interpretation or bits")).
  rewrite Hkind,Hvalid,Hview.
  unfold runtime_view_check;rewrite Hview.
  unfold runtime_store_value;rewrite (proj2 (floating_format_eqb_spec _ _) eq_refl),Hraw.
  cbn [bind_execution storage_container typed_storage_kind typed_storage_bits];apply traced_memref_store_erasure.
Qed.
Theorem runtime_cast_preserves_binding : forall iw source ty result,
  eval_runtime_memref_cast iw source ty=Returned result -> result=source.
Proof.
  intros iw source ty result H;unfold eval_runtime_memref_cast in H.
  destruct source as [integer|view|value|format view];cbn [runtime_view_check runtime_view_layout] in H;try discriminate.
  all:try (destruct (typed_view_check _) ;[|discriminate]).
  all:destruct (eval_memref_cast _ _ _) as [cast|r| |r|r] eqn:Hcast;cbn in H;try discriminate;
    apply memref_cast_keeps_descriptor in Hcast;subst cast;inversion H;reflexivity.
Qed.
Theorem runtime_floating_subview_binding : forall iw format source offsets sizes steps ty result,
  eval_runtime_memref_subview iw (FloatingMemrefBinding format source) offsets sizes steps ty=Returned result ->
  exists view,result=FloatingMemrefBinding format view /\
    typed_view_valid {|typed_view_kind:=FloatingStorage format;typed_view_layout:=view|} /\
    view_allocation view=view_allocation source /\ view_space view=view_space source /\ descriptor_shape iw view.
Proof.
  intros;unfold eval_runtime_memref_subview in H;cbn [runtime_view_check runtime_view_layout] in H.
  destruct (typed_view_check _) eqn:E;[|discriminate];apply typed_view_check_spec in E.
  destruct (eval_memref_subview _ _ _ _ _) as [view|r| |r|r] eqn:Es;cbn [bind_execution] in H;try discriminate.
  destruct (eval_memref_cast _ _ _) as [cast|r| |r|r] eqn:Ec;cbn [bind_execution runtime_view_wrap] in H;try discriminate.
  apply memref_cast_keeps_descriptor in Ec;subst cast;inversion H;subst result.
  destruct (subview_keeps_allocation _ _ _ _ _ _ Es) as [Ha [He [Hspace Hshape]]].
  exists view;split;[reflexivity|];split.
  - unfold typed_view_valid in *;cbn in *;rewrite He;exact E.
  - auto.
Qed.
