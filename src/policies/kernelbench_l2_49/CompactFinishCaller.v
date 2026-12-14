(** Extract the finisher's disjoint compact views from the normal source
    caller contract, and keep the activity bound from the volume binder. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeTypes FloatingBits NormalizedDeclarations ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding FiniteMemory Memref RankedLayout TypedMemref TypedStorage.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.phases Require Import ViewAccess.
From Kcert.Analyses.base Require Import NativeArgumentSeparation.
From Kcert.Analyses.tf32conv Require Import CompactChannelSource.
From Kcert.Emit Require Import CompactVolumeChannelGate.
From Kcert.Policies.kernelbench_l2_49 Require Import CompactMixedFinish.
Import ListNotations.
Local Open Scope Z_scope.

Lemma l49_vcr_flat_view : forall extent ty binding,
  vcr_viewb extent ty=true -> runtime_binding_check Index64 ty binding=true ->
  exists view,binding=FloatingMemrefBinding Binary32 view /\ flat_view view extent.
Proof.
  intros extent [scalar|memref|number|format constraints] binding Shape CheckedType;try discriminate.
  destruct format;try discriminate. unfold vcr_viewb in Shape.
  destruct (constraint_space constraints);try discriminate.
  destruct (constraint_extents constraints) as [|[value|] [|other rest]] eqn:Size;try discriminate.
  apply andb_true_iff in Shape as [Length Identity]. apply Z.eqb_eq in Length. subst value.
  destruct binding as [value|view|value|actual view];try discriminate.
  cbn [runtime_binding_check] in CheckedType. apply andb_true_iff in CheckedType as [Check Cast].
  apply andb_true_iff in Check as [Format View]. apply floating_format_eqb_spec in Format. subst actual.
  destruct (eval_memref_cast Index64 view constraints) as [layout| | | |] eqn:Casted;try discriminate.
  destruct (memref_cast_type_guarantee _ _ _ _ Casted) as (-> & _ & _ & _ & _ & Extents & _ & Major).
  rewrite Size in Extents. pose proof (Forall2_length Extents) as Rank.
  destruct (view_extents view) as [|dimension [|other more]] eqn:ViewSize;cbn in Rank;try discriminate.
  apply Forall2_cons_iff in Extents as [Extent _]. change (dimension=extent) in Extent. subst dimension.
  specialize (Major Identity). unfold row_major_layout in Major.
  destruct Major as [Offset Stride]. apply typed_view_check_spec in View.
  exists view. split;[reflexivity|]. unfold flat_view. repeat split;assumption.
Qed.

Lemma l49_typed_argument_at : forall types values position ty binding,
  runtime_arguments_valid Index64 types values -> nth_error types position=Some ty ->
  nth_error values position=Some binding -> runtime_binding_check Index64 ty binding=true.
Proof.
  intros types values position ty binding Checked. revert position.
  induction Checked as [|source value types values Head Tail IH];intros [|position] CheckedType Value;try discriminate.
  - cbn in CheckedType,Value. congruence.
  - exact (IH position CheckedType Value).
Qed.

Lemma l49_flat_binding_list : forall bindings extent,
  Forall (fun binding=>exists view,binding=FloatingMemrefBinding Binary32 view /\ flat_view view extent) bindings ->
  exists views,bindings=map (FloatingMemrefBinding Binary32) views /\ Forall (fun view=>flat_view view extent) views.
Proof.
  intros bindings extent Typed. induction Typed as [|binding bindings [view [-> Shape]] Tail IH].
  - exists [];split;[reflexivity|constructor].
  - destruct IH as [views [-> Layout]]. exists (view::views). split;[reflexivity|now constructor].
Qed.

Lemma l49_indexed_input_shape : forall decoded values extent pos ty binding,
  runtime_arguments_valid Index64 (map snd (decoded_function_parameters decoded)) values ->
  nth_error (decoded_function_parameters decoded) pos=Some ty -> nth_error values pos=Some binding ->
  vcr_viewb extent (snd ty)=true ->
  exists view,binding=FloatingMemrefBinding Binary32 view /\ flat_view view extent.
Proof.
  intros decoded values extent pos ty binding Checked CheckedType Value Shape. eapply l49_vcr_flat_view;[exact Shape|].
  eapply l49_typed_argument_at;[exact Checked|rewrite nth_error_map,CheckedType;reflexivity|exact Value].
Qed.

Theorem l49_finish_caller_from_contract : forall cfg schema values entries sites function decoded batches,
  decode_normalized_function Index64 function=Some decoded ->
  vcc_source_gateb 64 (native_noalias_mask (map snd (decoded_function_parameters decoded)) schema) sites function=true ->
  input_contract_valid Index64 cfg (map snd (decoded_function_parameters decoded)) schema values entries ->
  nth_error values 10=Some (ScalarBinding (Bits Index (Z.of_nat batches))) -> (batches<=16)%nat ->
  exists caller:l49_finish_caller values (listed_memory entries),l49_finish_active caller=batches.
Proof.
  intros cfg schema values entries sites function decoded batches Decode Gate Contract Activity Capacity.
  pose proof (vcc_source_gate_separation _ _ _ _ _ _ _ Contract Gate) as Separation.
  destruct (vcc_source_gate_sound _ _ _ _ Gate) as [_ [_ [Match _]]].
  destruct (vcr_match_checked function Match) as (actual & root & steps & bias & bias_type & output & output_type &
    count & lower & outer_step & batch_id & inner_begin & inner_end & inner_step & pixel_id & Parsed & Shape).
  rewrite Decode in Parsed. injection Parsed as <-. cbn zeta in Shape.
  destruct Shape as (Tail & PhaseTypes & BiasType & OutType & _).
  destruct Contract as [Typed [_ [_ [Valid _]]]].
  assert (TypeLength:List.length (decoded_function_parameters decoded)=11%nat).
  { pose proof (f_equal (@List.length (nat*runtime_type)) Tail) as Length. rewrite length_skipn in Length. cbn in Length. lia. }
  assert (ValueLength:List.length values=11%nat).
  { apply Forall2_length in Typed. now rewrite length_map,TypeLength in Typed. }
  assert (FirstLength:List.length (firstn 8 values)=8%nat) by (rewrite length_firstn,ValueLength;reflexivity).
  assert (First:Forall (fun binding=>exists view,binding=FloatingMemrefBinding Binary32 view /\ flat_view view 16777216)
    (firstn 8 values)).
  { apply Forall_forall. intros binding Member. apply In_nth_error in Member as [pos Value].
    assert (Position:(pos<8)%nat) by (rewrite <-FirstLength;apply nth_error_Some;congruence).
    rewrite nth_error_firstn,(proj2 (Nat.ltb_lt _ _) Position) in Value.
    destruct (nth_error (decoded_function_parameters decoded) pos) as [ty|] eqn:At.
    - eapply l49_indexed_input_shape;[exact Typed|exact At|exact Value|].
      rewrite forallb_forall in PhaseTypes. destruct ty as [identity ty]. apply (PhaseTypes (identity,ty)).
      eapply nth_error_In. now rewrite nth_error_firstn,(proj2 (Nat.ltb_lt _ _) Position).
    - apply nth_error_None in At. rewrite TypeLength in At. lia. }
  destruct (l49_flat_binding_list _ _ First) as [phases [PhaseArgs PhaseLayout]].
  assert (Count:List.length phases=8%nat) by (rewrite PhaseArgs,length_map in FirstLength;exact FirstLength).
  assert (Argument:forall p,(p<11)%nat -> exists binding,nth_error values p=Some binding).
  { intros p Range. destruct (nth_error values p) as [binding|] eqn:At;[now exists binding|].
    apply nth_error_None in At. rewrite ValueLength in At. lia. }
  destruct (Argument 8%nat ltac:(lia)) as [b BiasArg]. destruct (Argument 9%nat ltac:(lia)) as [o OutArg].
  assert (BiasAt:nth_error (decoded_function_parameters decoded) 8=Some (bias,bias_type)).
  { change 8%nat with (8+0)%nat at 1. now rewrite <-nth_error_skipn,Tail. }
  assert (OutAt:nth_error (decoded_function_parameters decoded) 9=Some (output,output_type)).
  { change 9%nat with (8+1)%nat at 1. now rewrite <-nth_error_skipn,Tail. }
  destruct (l49_indexed_input_shape _ _ _ _ _ _ Typed BiasAt BiasArg BiasType) as [bias_view [-> BiasLayout]].
  destruct (l49_indexed_input_shape _ _ _ _ _ _ Typed OutAt OutArg OutType) as [out_view [-> OutLayout]].
  assert (TailArgs:skipn 8 values=[FloatingMemrefBinding Binary32 bias_view;FloatingMemrefBinding Binary32 out_view;
    ScalarBinding (Bits Index (Z.of_nat batches))]).
  { assert (Length:List.length (skipn 8 values)=3%nat) by (rewrite length_skipn,ValueLength;reflexivity).
    pose proof (nth_error_skipn 8 values 0) as A. pose proof (nth_error_skipn 8 values 1) as B.
    pose proof (nth_error_skipn 8 values 2) as C. cbn [Nat.add] in A,B,C. rewrite BiasArg in A. rewrite OutArg in B.
    rewrite Activity in C. destruct (skipn 8 values) as [|a [|b [|c [|d rest]]]];cbn in *;try discriminate. congruence. }
  assert (Args:values=map (FloatingMemrefBinding Binary32) phases++
    [FloatingMemrefBinding Binary32 bias_view;FloatingMemrefBinding Binary32 out_view;ScalarBinding (Bits Index (Z.of_nat batches))]).
  { rewrite <-PhaseArgs,<-TailArgs,firstn_skipn. reflexivity. }
  pose proof ((proj1 (Forall_forall _ _) Valid) _ (nth_error_In _ _ OutArg)) as OutValid.
  cbn [caller_binding_valid] in OutValid. destruct OutValid as [_ [_ [allocation [Present _]]]].
  assert (Disjoint:Forall (fun input=>view_allocation input<>view_allocation out_view) (bias_view::phases)).
  { destruct (Separation 9%nat ltac:(lia)) as [_ Apart].
    assert (Out:argument_view values 9=Some out_view) by (unfold argument_view;now rewrite OutArg).
    constructor.
    - intro Same. apply (Apart 8%nat out_view bias_view ltac:(lia) Out);[unfold argument_view;now rewrite BiasArg|symmetry;exact Same].
    - apply Forall_forall. intros phase Member. apply In_nth_error in Member as [p At].
      assert (Pos:(p<8)%nat) by (rewrite <-Count;apply nth_error_Some;congruence).
      intro Same. apply (Apart p out_view phase ltac:(lia) Out);[|symmetry;exact Same].
      unfold argument_view. rewrite Args,nth_error_app1 by (rewrite length_map,Count;exact Pos). now rewrite nth_error_map,At. }
  exists {|l49_finish_views:=phases;l49_finish_bias_view:=bias_view;l49_finish_out_view:=out_view;
    l49_finish_allocation:=allocation;l49_finish_active:=batches;l49_finish_views_count:=Count;l49_finish_arguments:=Args;
    l49_finish_live:=Capacity;l49_finish_phase_layouts:=PhaseLayout;l49_finish_bias_layout:=BiasLayout;
    l49_finish_storage:=OutLayout;l49_finish_present:=Present;l49_finish_inputs_separate:=Disjoint|}. reflexivity.
Qed.
