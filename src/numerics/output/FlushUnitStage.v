(** * The output of an exact flushing pointwise stage satisfies the guard-free TF32 premises (#1356)

    A flat same-index stage whose source is a checked flat tail ([GemmFlatTail.gf_decode_tail]: the load of its
    input at the loop index, an optional column remainder, a checked scalar epilogue and the store at the loop index)
    and whose epilogue ends in the flush tail ([FlushUnitTail.ff_checkb]) stores, at each index, a word that is
    [+0] or a normal in [2^-126, 1] ([ff_iteration_premises]). The exact sigmoid stage of L2 #45 with the
    [flush_unit] tail is such a stage. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured RuntimeMemory
  ExecutionOutcome StructuredIR FloatingBits FloatingOps ScalarOps ScalarSemantics.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref Tf32MmaContraction.
From Kcert.Spec.problem Require Import ValuePremise.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameIndexIteration.
From Kcert.Analyses.tf32mma Require Import Tf32SourceIteration Tf32SourceSteps Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmFlatTail GemmEpilogueTemplate GemmEpilogueWord.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord ScalarEpilogueSource.
From Kcert.Analyses.numerics Require Import FlushUnitWord FlushUnitTail.
From Kcert.Numerics.output Require Import WgmmaWidePointwiseRefinement.
Import ListNotations.
Open Scope nat_scope.

(** ** The checked flat tail with the flush tail *)
Definition ff_literalb root id word :=
  match ep_root_environment root id with Some (FloatingBinding (FloatBits Binary32 w))=>Z.eqb w word | _=>false end.
Definition ff_gf_checkb (tail:gf_tail) : bool :=
  let loop:=gf_loop tail in let root:=sl_prefix loop in
  let taken:=gf_dot tail::sl_induction loop::sl_lower loop::
    (match gf_column tail with Some id=>[id] | None=>[] end)++map tc_result (gf_instructions tail) in
  match ff_split (gf_instructions tail) with
  | Some (_,t)=>
    ff_literalb root (ff_floor t) flush_floor_word && ff_literalb root (ff_zero t) flush_zero_word &&
    ff_literalb root (ff_one t) flush_one_word && Nat.eqb (ff_result t) (sl_value loop) &&
    forallb (fun id=>negb (tc_wf_inb id taken)) [ff_floor t;ff_zero t;ff_one t] &&
    negb (Nat.eqb (ff_low t) (ff_value t)) && negb (Nat.eqb (ff_high t) (ff_kept t))
  | None=>false end.

Lemma ff_literal_sound : forall root id word,ff_literalb root id word=true ->
  ep_root_environment root id=Some (ff_word_binding word).
Proof.
  intros root id word L;unfold ff_literalb in L.
  destruct (ep_root_environment root id) as [[| |[fmt w|]|]|];try discriminate.
  destruct fmt;try discriminate;apply Z.eqb_eq in L;subst;reflexivity.
Qed.

Lemma ff_not_in : forall id ids,tc_wf_inb id ids=false -> ~In id ids.
Proof.
  intros id ids N M;unfold tc_wf_inb in N;rewrite <-Bool.not_true_iff_false in N;apply N.
  apply existsb_exists;exists id;split;[exact M|apply Nat.eqb_refl].
Qed.

(** The word of every evaluated flushed epilogue satisfies both premises. *)
Theorem ff_gf_word_premises : forall hw tail load index column acc genv w,
  ff_gf_checkb tail=true ->
  ep_run hw load index (gf_environment tail index column acc) (gf_instructions tail)=Some genv ->
  genv (sl_value (gf_loop tail))=Some (ff_word_binding w) ->
  (0<=w<2^32)%Z /\ value_premise_wordb 54 w=true /\ normal_premise_wordb w=true.
Proof.
  intros hw tail load index column acc genv w Checked Run Value.
  unfold ff_gf_checkb in Checked.
  destruct (ff_split (gf_instructions tail)) as [[pre t]|] eqn:Split;[|discriminate].
  repeat rewrite Bool.andb_true_iff in Checked.
  destruct Checked as [[[[[[Floor Zero] One] Result] Free] D1] D2].
  apply Nat.eqb_eq in Result;rewrite <-Result in Value.
  apply Bool.negb_true_iff,Nat.eqb_neq in D1,D2.
  cbn [forallb] in Free;repeat rewrite Bool.andb_true_iff in Free.
  destruct Free as [FFloor [FZero [FOne _]]];apply Bool.negb_true_iff,ff_not_in in FFloor,FZero,FOne.
  pose proof (ff_split_sound _ _ _ Split) as Instructions.
  rewrite Instructions in Run.
  destruct (ff_run_app _ _ _ _ _ _ _ Run) as [middle [Prefix Tail]].
  assert (Keep:forall id word,ff_literalb (sl_prefix (gf_loop tail)) id word=true ->
    ~In id (gf_dot tail::sl_induction (gf_loop tail)::sl_lower (gf_loop tail)::
      (match gf_column tail with Some id=>[id] | None=>[] end)++map tc_result (gf_instructions tail)) ->
    middle id=Some (ff_word_binding word)).
  { intros id word Literal Out.
    rewrite (ff_run_other _ _ _ _ _ _ _ Prefix).
    2:{ intros M;apply Out;right;right;right;apply in_or_app;right;rewrite Instructions,map_app;apply in_or_app;left;exact M. }
    unfold gf_environment,ep_update.
    destruct (Nat.eqb_spec id (gf_dot tail));[exfalso;apply Out;left;congruence|].
    destruct (gf_column tail) as [c|].
    - destruct (Nat.eqb_spec id c);[exfalso;apply Out;right;right;right;left;congruence|].
      destruct (Nat.eqb_spec id (sl_induction (gf_loop tail)));[exfalso;apply Out;right;left;congruence|].
      destruct (Nat.eqb_spec id (sl_lower (gf_loop tail)));[exfalso;apply Out;right;right;left;congruence|].
      apply ff_literal_sound;exact Literal.
    - destruct (Nat.eqb_spec id (sl_induction (gf_loop tail)));[exfalso;apply Out;right;left;congruence|].
      destruct (Nat.eqb_spec id (sl_lower (gf_loop tail)));[exfalso;apply Out;right;right;left;congruence|].
      apply ff_literal_sound;exact Literal. }
  assert (Results:forall id,In id [ff_low t;ff_kept t;ff_high t;ff_result t] ->
    In id (map tc_result (gf_instructions tail))).
  { intros id M;rewrite Instructions,map_app;apply in_or_app;right;exact M. }
  assert (Tail4:forall id,In id [ff_low t;ff_kept t;ff_high t;ff_result t] -> forall c,
    ~In c (gf_dot tail::sl_induction (gf_loop tail)::sl_lower (gf_loop tail)::
      (match gf_column tail with Some id=>[id] | None=>[] end)++map tc_result (gf_instructions tail)) -> id<>c).
  { intros id M c Out E;subst;apply Out;right;right;right;apply in_or_app;right;apply Results;exact M. }
  destruct (ff_run_word _ _ _ _ _ _ w (Keep _ _ Floor FFloor) (Keep _ _ Zero FZero) (Keep _ _ One FOne) D1
    (Tail4 (ff_low t) ltac:(cbn;tauto) _ FZero) (Tail4 (ff_kept t) ltac:(cbn;tauto) _ FOne) D2
    (Tail4 (ff_high t) ltac:(cbn;tauto) _ FOne) (Tail4 (ff_low t) ltac:(cbn;tauto) _ FOne) Tail Value) as [x [Range ->]].
  split;[apply flush_unit_word_range;exact Range|apply flush_unit_word_premises;exact Range].
Qed.

(** ** The evaluated serial publication
    [WgmmaWidePointwiseRefinement.gf_checked_serial_publication], keeping the evaluated epilogue run: the stored word
    is the epilogue's value. *)
Theorem ff_checked_serial_publication : forall cfg context width body tail load index acc env fuel memory final output,
  gf_decode_tail width body=Some tail ->
  check_execution_context Index64 context=Returned tt ->
  let loop:=gf_loop tail in let root:=sl_prefix loop in
  let fixed:=gf_indices loop (gf_column tail) in
  let genv:=gf_environment tail index (index mod gf_columns tail) acc in
  ep_agree root fixed (gf_initial_scope tail) env genv ->
  ep_indices_valid fixed (gf_initial_scope tail) env ->
  ep_loads_valid cfg context memory env load (ep_tail_views (gf_instructions tail)) ->
  ep_output_valid (sl_induction loop) (sl_lower loop) env index ->
  env (sl_induction loop)=Some (ScalarBinding (Bits Index (Z.of_nat index))) ->
  env (sl_view loop)=Some (FloatingMemrefBinding Binary32 output) ->
  view_element output=Store32 -> view_offset output=0%Z -> view_strides output=[1%Z] ->
  eval_region_in_context fuel Index64 cfg context YieldExit []
    (store_region (sl_view loop) (sl_value loop) (sl_induction loop) (gf_instructions tail)) env memory=
    Returned ([],final) ->
  exists allocation genv' w,memory (view_allocation output)=Some allocation /\
  ep_run (config_hardware cfg) load index genv (gf_instructions tail)=Some genv' /\
  genv' (sl_value loop)=Some (ff_word_binding w) /\
  final=subgroup_output_memory memory (view_allocation output) allocation
    (write_bytes (allocation_cells allocation) (4*Z.of_nat index)%Z (encode_integer (config_byte_order cfg) Store32 w)).
Proof.
  intros cfg context width body tail load index acc env fuel memory final output Decode ContextChecked loop root fixed genv
    Agree Indices Loads Position Index Output Element Offset Strides Run.
  destruct (gf_decode_shape _ _ _ Decode) as [_ [_ [_ [suffix [_ [_ Checked]]]]]].
  destruct (gf_checked_scope tail Checked) as [Value [scope Scope]].
  unfold store_region in Run.
  destruct (ep_tail_agree cfg context root (sl_induction loop) (sl_lower loop) fixed load index
    (gf_instructions tail) (gf_initial_scope tail) scope env genv fuel memory _ [] final
    ContextChecked Scope Agree Indices Loads Position Run) as [rest [local [genv' [Eval [Keep [Agree' Store]]]]]].
  destruct (Agree' (sl_value loop)) as [value [Local Word]].
  { left;exact (ep_value_in_scope _ _ _ _ _ _ _ _ Scope Value). }
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Store) as [f [next [m [_ [Step End]]]]].
  destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [_ ->].
  unfold eval_instruction_in_context in Step;rewrite ContextChecked in Step;cbn [bind_execution] in Step.
  unfold lookup_runtime_view in Step;rewrite (Keep _ _ Output) in Step;cbn [bind_execution] in Step.
  unfold lookup_binding in Step;rewrite Local in Step;cbn [bind_execution] in Step.
  cbn [lookup_scalars] in Step;rewrite (Keep _ _ Index) in Step;cbn [bind_execution] in Step.
  destruct value as [scalar|view|floating|fmt view];cbn [bind_execution] in Step;try discriminate;
  match type of Step with context[eval_runtime_memref_store ?a ?b ?c ?d ?e ?f ?g]=>
    destruct (eval_runtime_memref_store a b c d e f g) as [written|f1| |f1|f1] eqn:Written end;
    cbn [bind_execution] in Step;try discriminate.
  all: injection Step as _ <-;
    destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Element Offset Strides Written)
      as [raw [allocation [Binding [_ [Present Final]]]]];try discriminate Binding.
  injection Binding as ->.
  exists allocation,genv',raw;split;[exact Present|split;[exact Eval|split;[exact Word|exact Final]]].
Qed.

(** One iteration of the original flat source (as [gf_original_source_publication]), with the flush tail: the
    stored word satisfies both premises. *)
Theorem ff_iteration_premises : forall cfg context width body tail load index env fuel memory final input output,
  gf_decode_tail width body=Some tail -> ff_gf_checkb tail=true ->
  check_execution_context Index64 context=Returned tt ->
  let loop:=gf_loop tail in
  env (sl_induction loop)=Some (ScalarBinding (Bits Index (Z.of_nat index))) ->
  env (sl_lower loop)=Some (ScalarBinding (Bits Index 0)) ->
  (Z.of_nat index<scalar_half Index64 Index)%Z ->
  env (gf_input tail)=Some (FloatingMemrefBinding Binary32 input) ->
  env (sl_view loop)=Some (FloatingMemrefBinding Binary32 output) ->
  (forall id,tc_constant_is (sl_prefix loop) id Index (Z.of_nat width)=true ->
    env id=Some (ScalarBinding (Bits Index (Z.of_nat width)))) ->
  (forall id,ep_literalb (sl_prefix loop) id=true ->
    exists b,env id=Some b /\ ep_root_environment (sl_prefix loop) id=Some b) ->
  ep_loads_valid cfg context memory env load (ep_tail_views (gf_instructions tail)) ->
  view_element output=Store32 -> view_offset output=0%Z -> view_strides output=[1%Z] ->
  eval_region_in_context fuel Index64 cfg context YieldExit []
    (store_region (sl_view loop) (sl_value loop) (sl_induction loop) (sl_body loop)) env memory=
    Returned ([],final) ->
  exists allocation w,memory (view_allocation output)=Some allocation /\
  final=subgroup_output_memory memory (view_allocation output) allocation
    (write_bytes (allocation_cells allocation) (4*Z.of_nat index)%Z (encode_integer (config_byte_order cfg) Store32 w)) /\
  (0<=w<2^32)%Z /\ value_premise_wordb 54 w=true /\ normal_premise_wordb w=true.
Proof.
  intros cfg context width body tail load index env fuel memory final input output Decode Flush ContextChecked loop Index
    Zero Bound Input Output WidthLiterals WordLiterals Loads Element Offset Strides Run.
  destruct (gf_decode_shape _ _ _ Decode) as [Width [Positive _]].
  destruct (gf_source_prefix_execution _ _ _ _ _ _ _ _ _ _ _ Decode ContextChecked
    Index Bound Input WidthLiterals Run) as [rest [local [Keep [Word [Columns Suffix]]]]].
  assert (IndexRange:(0<=Z.of_nat index<scalar_half Index64 Scalar.Index)%Z) by lia.
  assert (ColumnRange:(0<=Z.of_nat (index mod width)<scalar_half Index64 Scalar.Index)%Z).
  { assert (Z.of_nat (index mod width)<=Z.of_nat index)%Z
      by (apply Nat2Z.inj_le;apply Nat.Div0.mod_le;lia).
    lia. }
  destruct (ff_checked_serial_publication cfg context width body tail load index (tc_load_word cfg context memory input (Z.of_nat index)) local rest memory final output)
    as [allocation [genv' [w [Present [Eval [Value Final]]]]]];try eassumption.
  - apply gf_environment_agrees;[exact Word| | | |].
    + unfold ep_index_binding;rewrite tc_index_value by exact IndexRange;apply Keep,Index.
    + apply Keep,Zero.
    + intros id Column;unfold ep_index_binding;rewrite Width,tc_index_value by exact ColumnRange;apply Columns,Column.
    + intros id Literal;destruct (WordLiterals id Literal) as [v [Runtime Model]].
      exists v;split;[apply Keep,Runtime|exact Model].
  - intros id [[]|Fixed];unfold gf_indices in Fixed;destruct Fixed as [Base|[Lower|Col]].
    + subst id;eexists;split;[apply Keep,Index|lia].
    + subst id;eexists;split;[apply Keep,Zero|lia].
    + destruct (gf_column tail) as [j|] eqn:Column;[|contradiction].
      destruct Col as [Here|[]];subst id;eexists;split;[apply Columns;reflexivity|lia].
  - eapply ep_loads_keep;eassumption.
  - exists (Z.of_nat index),0%Z;repeat split;try (apply Keep;assumption);lia.
  - apply Keep,Index.
  - apply Keep,Output.
  - exists allocation,w;split;[exact Present|split;[exact Final|]].
    exact (ff_gf_word_premises _ _ _ _ _ _ _ _ Flush Eval Value).
Qed.
