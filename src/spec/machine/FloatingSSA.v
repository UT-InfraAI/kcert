(** * Floating-point transport through shared SSA and checked typed storage.
    These are runtime adapters for shared bindings. Normalized admission is separate.
    Shared regions and thread continuations use the same runtime bindings. *)
From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome FloatingValue RuntimeBinding
  RuntimeTypes RuntimeStructured StructuredIR NormalizedTypes.
From Kcert.Spec.machine Require Import ByteMemory Memref TypedStorage TypedMemref KernelArguments LaunchContext.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.

Definition floating_storage format raw :=
  {| typed_storage_kind := FloatingStorage format; typed_storage_bits := raw |}.
Definition floating_ssa_load iw cfg ctx memory (view : typed_memref_descriptor) args env id :=
  match typed_view_kind view with
  | FloatingStorage format =>
      bind_execution (eval_typed_memref_load iw cfg ctx memory view args) (fun value =>
        bind_fresh env id (FloatingBinding (FloatBits format (typed_storage_bits value))))
  | IntegerStorage _ => Unsupported "floating SSA load requires floating view" end.
Definition floating_ssa_store iw cfg ctx memory view args (env : runtime_environment) id :=
  match env id with
  | Some (FloatingBinding (FloatBits format raw)) =>
      eval_typed_memref_store iw cfg ctx memory view args (floating_storage format raw)
  | Some (FloatingBinding (FloatPoison _)) => Unsupported "poison storage is excluded from the baseline"
  | _ => Unsupported "missing or nonfloating SSA binding" end.

Theorem floating_storage_valid : forall format raw,
  typed_storage_valid (floating_storage format raw) <-> floating_raw_valid format raw.
Proof. intros; unfold typed_storage_valid, floating_storage, floating_raw_valid; cbn.
  rewrite typed_floating_capacity. reflexivity. Qed.

Theorem floating_ssa_load_spec : forall iw cfg ctx memory format layout args env id next,
  floating_ssa_load iw cfg ctx memory
    {| typed_view_kind := FloatingStorage format; typed_view_layout := layout |} args env id = Returned next <->
  exists raw,
    eval_typed_memref_load iw cfg ctx memory
      {| typed_view_kind := FloatingStorage format; typed_view_layout := layout |} args = Returned (floating_storage format raw) /\
    bind_fresh env id (FloatingBinding (FloatBits format raw)) = Returned next.
Proof.
  intros. unfold floating_ssa_load; cbn -[eval_typed_memref_load bind_fresh].
  destruct (eval_typed_memref_load _ _ _ _ _ _) as [value|r| |r|r] eqn:E; cbn;
    try (split; [discriminate|intros [raw [H _]]; discriminate]).
  pose proof (proj1 (typed_memref_load_spec _ _ _ _ _ _ _) E) as [_ [Ek _]].
  destruct value as [kind bits]; cbn in Ek; subst kind; cbn.
  split.
  - intros H; exists bits; split; [reflexivity|exact H].
  - intros [raw [H Hb]]; inversion H; subst; exact Hb.
Qed.
Theorem floating_ssa_load_binding : forall iw cfg ctx memory format layout args env id next,
  floating_ssa_load iw cfg ctx memory
    {| typed_view_kind := FloatingStorage format; typed_view_layout := layout |} args env id = Returned next ->
  exists raw, next id = Some (FloatingBinding (FloatBits format raw)) /\ floating_raw_valid format raw.
Proof.
  intros. apply floating_ssa_load_spec in H as [raw [Hl Hb]].
  exists raw; split; [eapply bind_fresh_lookup; exact Hb|].
  apply floating_storage_valid; eapply typed_memref_load_valid; exact Hl.
Qed.
Theorem floating_ssa_load_frame : forall iw cfg ctx memory format layout args env id next other,
  floating_ssa_load iw cfg ctx memory
    {| typed_view_kind := FloatingStorage format; typed_view_layout := layout |} args env id = Returned next ->
  other <> id -> next other = env other.
Proof. intros. apply floating_ssa_load_spec in H as [raw [_ Hb]]. eapply bind_fresh_frame; eauto. Qed.
Theorem floating_ssa_load_fresh : forall iw cfg ctx memory format layout args env id next,
  floating_ssa_load iw cfg ctx memory
    {| typed_view_kind := FloatingStorage format; typed_view_layout := layout |} args env id = Returned next -> env id = None.
Proof.
  intros. apply floating_ssa_load_spec in H as [raw [_ Hb]].
  unfold bind_fresh in Hb. destruct (env id); [discriminate|reflexivity].
Qed.

Theorem floating_ssa_store_spec : forall iw cfg ctx memory view args env id next,
  floating_ssa_store iw cfg ctx memory view args env id = Returned next <->
  exists format raw, env id = Some (FloatingBinding (FloatBits format raw)) /\
    eval_typed_memref_store iw cfg ctx memory view args (floating_storage format raw) = Returned next.
Proof.
  intros. unfold floating_ssa_store.
  destruct (env id) as [[integer|descriptor|[format raw|format]|view_format floating_view]|] eqn:E;
    try (split; [discriminate|intros [f [bits [H _]]]; discriminate]).
  split.
  - intros H; exists format,raw; split; [reflexivity|exact H].
  - intros [f [bits [H Hs]]]; inversion H; subst; exact Hs.
Qed.
Theorem floating_ssa_store_valid : forall iw cfg ctx memory view args env id next,
  floating_ssa_store iw cfg ctx memory view args env id = Returned next ->
  exists format raw, env id = Some (FloatingBinding (FloatBits format raw)) /\
    typed_view_kind view = FloatingStorage format /\ floating_raw_valid format raw.
Proof.
  intros. apply floating_ssa_store_spec in H as [format [raw [He Hs]]].
  apply typed_memref_store_spec in Hs as [_ [Hkind [Hv _]]].
  exists format,raw; split; [exact He|]. split; [symmetry; exact Hkind|apply floating_storage_valid; exact Hv].
Qed.
Theorem floating_ssa_store_frame_other : forall iw cfg ctx memory view args env id next other,
  floating_ssa_store iw cfg ctx memory view args env id = Returned next ->
  other <> view_allocation (typed_view_layout view) -> next other = memory other.
Proof.
  intros. apply floating_ssa_store_spec in H as [format [raw [_ Hs]]].
  eapply typed_memref_store_frame_other; eauto.
Qed.
Theorem floating_ssa_load_store_correspondence : forall iw cfg ctx memory format layout args env id next,
  floating_ssa_load iw cfg ctx memory
    {| typed_view_kind := FloatingStorage format; typed_view_layout := layout |} args env id = Returned next ->
  exists raw,
    eval_typed_memref_load iw cfg ctx memory
      {| typed_view_kind := FloatingStorage format; typed_view_layout := layout |} args = Returned (floating_storage format raw) /\
    floating_ssa_store iw cfg ctx memory
      {| typed_view_kind := FloatingStorage format; typed_view_layout := layout |} args next id =
      eval_typed_memref_store iw cfg ctx memory
        {| typed_view_kind := FloatingStorage format; typed_view_layout := layout |} args (floating_storage format raw).
Proof.
  intros. apply floating_ssa_load_spec in H as [raw [Hl Hb]].
  exists raw; split; [exact Hl|]. unfold floating_ssa_store; rewrite (bind_fresh_lookup _ _ _ _ Hb); reflexivity.
Qed.

Theorem floating_runtime_for_result : forall fuel iw format body lower upper step values memory out next,
  eval_runtime_for fuel iw [FloatingType format] body lower upper step values memory = Returned (out,next) ->
  exists value, out = [FloatingBinding value] /\ floating_value_format value = format /\ floating_value_valid value.
Proof.
  intros. apply eval_runtime_for_result_typed in H.
  pose proof (runtime_arguments_length _ _ _ H) as Hlength.
  destruct out as [|binding [|extra rest]]; cbn in Hlength; try discriminate.
  destruct binding as [integer|descriptor|value|view_format floating_view]; cbn [runtime_arguments_check runtime_binding_check] in H; try discriminate.
  rewrite Bool.andb_true_r in H; apply (runtime_floating_binding_spec iw format value) in H.
  exists value; split; [reflexivity|exact H].
Qed.
Theorem floating_runtime_if_result : forall iw format condition yes no memory out next,
  eval_runtime_if iw [FloatingType format] condition yes no memory = Returned (out,next) ->
  exists value, out = [FloatingBinding value] /\ floating_value_format value = format /\ floating_value_valid value.
Proof.
  intros. apply eval_runtime_if_result_typed in H.
  pose proof (runtime_arguments_length _ _ _ H) as Hlength.
  destruct out as [|binding [|extra rest]]; cbn in Hlength; try discriminate.
  destruct binding as [integer|descriptor|value|view_format floating_view]; cbn [runtime_arguments_check runtime_binding_check] in H; try discriminate.
  rewrite Bool.andb_true_r in H; apply (runtime_floating_binding_spec iw format value) in H.
  exists value; split; [reflexivity|exact H].
Qed.

Theorem floating_region_return_exact : forall fuel iw cfg context env id value memory,
  check_execution_context iw context = Returned tt -> env id = Some (FloatingBinding value) ->
  floating_value_valid value ->
  eval_region_in_context (S fuel) iw cfg context ReturnExit [FloatingType (floating_value_format value)]
    (RegionEnd ReturnExit [id]) env memory = Returned ([FloatingBinding value],memory).
Proof.
  intros fuel iw cfg context env id value memory Hcontext Hlookup Hv.
  cbn [eval_region_in_context]; rewrite Hcontext; cbn [bind_execution exit_eqb lookup_bindings].
  rewrite Hlookup; cbn [bind_execution].
  unfold check_runtime_region_result, check_typed_region_result; cbn [bind_execution].
  assert (Hcheck : runtime_arguments_check iw [FloatingType (floating_value_format value)] [FloatingBinding value] = true).
  { cbn [runtime_arguments_check]. rewrite Bool.andb_true_r. apply (runtime_floating_binding_spec iw (floating_value_format value) value). auto. }
  rewrite Hcheck; reflexivity.
Qed.
Theorem floating_identity_loop_total : forall fuel iw format raw iv upper step memory,
  floating_raw_valid format raw -> 0 < step -> upper <= iv + Z.of_nat fuel * step ->
  (forall k, (k <= fuel)%nat -> signed_index_range iw (iv + Z.of_nat k * step)) ->
  run_runtime_for fuel iw [FloatingType format] (fun _ carried m => Returned (carried,m))
    iv upper step [FloatingBinding (FloatBits format raw)] memory =
    Returned ([FloatingBinding (FloatBits format raw)],memory).
Proof.
  intros fuel iw format raw iv upper step memory Hv Hstep Hbound Hrange.
  assert (Hcheck : runtime_arguments_check iw [FloatingType format] [FloatingBinding (FloatBits format raw)] = true).
  { cbn [runtime_arguments_check]. rewrite Bool.andb_true_r. apply (runtime_floating_binding_spec iw format (FloatBits format raw)); auto. }
  destruct (@run_typed_for_bounded_total runtime_binding (runtime_arguments_check iw [FloatingType format])
    fuel iw (fun _ carried m => Returned (carried,m)) iv upper step
    [FloatingBinding (FloatBits format raw)] memory Hstep Hbound Hrange Hcheck
    (fun i vs m Hvs => ex_intro _ vs (ex_intro _ m (conj eq_refl Hvs)))) as [out [next Hrun]].
  pose proof (run_runtime_for_identity_result _ _ _ _ _ _ _ _ _ _ Hrun) as [-> ->]. exact Hrun.
Qed.

(** Integer parameter types cannot carry floating-point scalar arguments. *)
Theorem floating_integer_entry_rejected : forall iw cfg memory ty value,
  (exists scalar,ty=ScalarType scalar) \/ (exists view,ty=MemrefType view) ->
  check_argument iw cfg memory ty (FloatingBinding value)=false.
Proof. intros iw cfg memory ty value [[scalar ->]|[view ->]];reflexivity. Qed.
(** The integer subset of normalized types excludes floating-point scalars. *)
Theorem floating_normalized_type_excluded : forall iw source format,
  (exists width sign,source=NormalizedInteger width sign) \/ source=NormalizedIndex \/
  (exists width space extents layout,source=NormalizedMemref width space extents layout) ->
  decode_normalized_type iw source <> Some (FloatingType format).
Proof.
  intros iw source format Hsubset Hdecode;apply decode_normalized_type_sound in Hdecode.
  destruct Hsubset as [[width [sign ->]]|[->|[width [space [extents [layout ->]]]]]];inversion Hdecode.
Qed.
