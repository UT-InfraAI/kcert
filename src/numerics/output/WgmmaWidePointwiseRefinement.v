(** The exact pointwise word after the checked consumer's input load and
    optional column remainder. The contraction budget belongs to the
    intermediate word, even when the pointwise function is discontinuous. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeBinding RuntimeStructured RuntimeMemory
  ExecutionOutcome StructuredIR FloatingBits FloatingOps ScalarOps ScalarSemantics.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref Tf32MmaContraction.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameIndexIteration.
From Kcert.Analyses.tf32mma Require Import Tf32SourceIteration Tf32SourceSteps Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmFlatTail GemmEpilogueTemplate GemmEpilogueWord.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord ScalarEpilogueSource.
From Kcert.Analyses.numerics Require Import Tf32MmaNumerics.
Import ListNotations.
Open Scope nat_scope.

Lemma gf_coordinate_prefix_sound : forall root index width prefix column tail,
  gf_coordinate_prefix root index width prefix=(column,tail) ->
  match column with
  | None=>prefix=tail
  | Some id=>exists operation divisor,
    prefix=ScalarInstruction id operation [index;divisor]::tail /\
    scalar_instruction operation=Binary RemU /\ scalar_result operation=Index /\
    tc_constant_is root divisor Index (Z.of_nat width)=true
  end.
Proof.
  intros root index width prefix column tail Prefix.
  destruct prefix as [|head rest];[injection Prefix as <- <-;reflexivity|].
  destruct head as [id operation operands| | | | | | | | | | |];
    try (injection Prefix as <- <-;reflexivity).
  destruct operands as [|source [|divisor [|extra others]]];
    try (injection Prefix as <- <-;reflexivity).
  cbn [gf_coordinate_prefix] in Prefix.
  destruct (_ && _) eqn:Checked;[|injection Prefix as <- <-;reflexivity].
  apply andb_true_iff in Checked as [Instruction Constant].
  apply tc_instructions_equalb_spec in Instruction;injection Instruction as Opcode Types Result ->.
  injection Prefix as <- <-.
  exists operation,divisor;repeat split;assumption.
Qed.

Lemma gf_remainder_binding : forall cfg context fuel continuation env updated memory final
    result operation index divisor address width,
  check_execution_context Index64 context=Returned tt ->
  scalar_instruction operation=Binary RemU -> scalar_result operation=Index ->
  env index=Some (ScalarBinding (Bits Index (Z.of_nat address))) ->
  env divisor=Some (ScalarBinding (Bits Index (Z.of_nat width))) ->
  (0<width)%nat -> (Z.of_nat address<scalar_half Index64 Index)%Z ->
  eval_instruction_in_context Index64 cfg context fuel continuation
    (ScalarInstruction result operation [index;divisor]) env memory=Returned (updated,final) ->
  tc_keeps env updated /\
  updated result=Some (ScalarBinding (Bits Index (Z.of_nat (address mod width)))) /\ final=memory.
Proof.
  intros cfg context fuel continuation env updated memory final result operation index divisor address width
    ContextChecked Opcode Result Address Width Positive Bound Step.
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ ContextChecked Step) as [args [value [Lookup [Eval [Fresh Same]]]]].
  cbn [lookup_scalars] in Lookup;rewrite Address,Width in Lookup;cbn [bind_execution] in Lookup.
  injection Lookup as <-.
  apply (tc_eval_binary _ _ RemU) in Eval;[|exact Opcode|cbn;tauto].
  rewrite Result in Eval;cbn [tc_binary_value] in Eval.
  rewrite <- Nat2Z.inj_mod in Eval.
  rewrite tc_index_value in Eval.
  - subst value;split;[eapply tc_keeps_fresh;eassumption|split;[eapply tc_fresh;eassumption|exact Same]].
  - assert (Z.of_nat (address mod width)<=Z.of_nat address)%Z by
      (apply Nat2Z.inj_le;apply Nat.Div0.mod_le;lia).
    lia.
Qed.

(** A source iteration supplies the contraction word and the true column
    before running the same-index word program. *)
Lemma gf_source_prefix_execution : forall cfg context width body tail index env fuel memory final input,
  gf_decode_tail width body=Some tail ->
  check_execution_context Index64 context=Returned tt ->
  let loop:=gf_loop tail in
  env (sl_induction loop)=Some (ScalarBinding (Bits Index (Z.of_nat index))) ->
  (Z.of_nat index<scalar_half Index64 Index)%Z ->
  env (gf_input tail)=Some (FloatingMemrefBinding Binary32 input) ->
  (forall id,tc_constant_is (sl_prefix loop) id Index (Z.of_nat width)=true ->
      env id=Some (ScalarBinding (Bits Index (Z.of_nat width)))) ->
  eval_region_in_context fuel Index64 cfg context YieldExit []
    (store_region (sl_view loop) (sl_value loop) (sl_induction loop) (sl_body loop)) env memory=
    Returned ([],final) ->
  exists remaining local,
  tc_keeps env local /\
  local (gf_dot tail)=Some (ep_word_binding (tc_load_word cfg context memory input (Z.of_nat index))) /\
  (forall id,gf_column tail=Some id ->
    local id=Some (ScalarBinding (Bits Index (Z.of_nat (index mod width))))) /\
  eval_region_in_context remaining Index64 cfg context YieldExit []
    (store_region (sl_view loop) (sl_value loop) (sl_induction loop) (gf_instructions tail)) local memory=
    Returned ([],final).
Proof.
  intros cfg context width body tail index env fuel memory final input Decode ContextChecked loop Index Bound Input Literals Run.
  destruct (gf_decode_shape _ _ _ Decode) as [Width [Positive [_ [suffix [Body [Coordinate _]]]]]].
  fold loop in Body,Coordinate.
  rewrite Body in Run;unfold store_region in Run;cbn [fold_right] in Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run)
    as [rest [loaded [middle [_ [Read Continue]]]]].
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ ContextChecked Read)
    as [descriptor [indices [value [View [Indices [Load [Fresh ->]]]]]]].
  unfold lookup_runtime_view in View;rewrite Input in View;cbn [bind_execution] in View;injection View as <-.
  cbn [lookup_scalars] in Indices;rewrite Index in Indices;cbn [bind_execution] in Indices;injection Indices as <-.
  destruct (tc_floating_load_word _ _ _ _ _ _ Load) as [Word _];subst value.
  pose proof (tc_keeps_fresh _ _ _ _ Fresh) as Keep.
  pose proof (tc_fresh _ _ _ _ Fresh) as Dot.
  pose proof (gf_coordinate_prefix_sound _ _ _ _ _ _ Coordinate) as Prefix.
  destruct (gf_column tail) as [column|] eqn:Column.
  - destruct Prefix as [op [divisor [Prefix [Opcode [Result Literal]]]]].
    rewrite Prefix in Continue;cbn [fold_right] in Continue.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Continue)
      as [remaining [local [last [_ [Made Final]]]]].
    destruct (gf_remainder_binding cfg context _ _ _ _ _ _ _ _ _ _ index width
      ContextChecked Opcode Result (Keep _ _ Index) (Keep _ _ (Literals _ Literal)) Positive Bound Made)
      as [Keep' [ColumnValue ->]].
    exists remaining,local;repeat split;try exact Final.
    + eapply tc_keeps_trans;eassumption.
    + apply Keep',Dot.
    + intros id E;injection E as <-;exact ColumnValue.
  - rewrite Prefix in Continue.
    exists rest,loaded;repeat split;try exact Keep;try exact Dot;try exact Continue;congruence.
Qed.

Definition gf_initial_scope (tail:gf_tail) :=
  {|eps_floats:=[gf_dot tail];eps_conditions:=[];eps_indices:=[]|}.

Lemma gf_checked_scope : forall tail,
  gf_tail_checkb (gf_loop tail) (gf_input tail) (gf_dot tail) (gf_column tail) (gf_instructions tail)=true ->
  let loop:=gf_loop tail in let root:=sl_prefix loop in
  let fixed:=gf_indices loop (gf_column tail) in
  ep_tail_value (gf_instructions tail)=Some (sl_value loop) /\
  exists scope, ep_tail_scope root (sl_induction loop) (sl_lower loop) fixed
    (gf_initial_scope tail) (gf_instructions tail)=Some scope.
Proof.
  intros tail Checked loop root fixed.
  unfold gf_tail_checkb in Checked;fold loop root fixed in Checked.
  fold (gf_initial_scope tail) in Checked.
  repeat rewrite andb_true_iff in Checked.
  destruct Checked as [[[[_ Scope] Value] _] _].
  destruct (ep_tail_scope root (sl_induction loop) (sl_lower loop) fixed _ _) as [scope|] eqn:S;
    [|discriminate].
  destruct (ep_tail_value (gf_instructions tail)) as [id|] eqn:V;[|discriminate].
  apply Nat.eqb_eq in Value;subst id.
  split;[reflexivity|exists scope;reflexivity].
Qed.

(** The original consumer reaches this suffix with the intermediate word at
    its flat index. The checked optional remainder binds the corresponding
    column. The only memory action in this suffix is its final same-index
    store. No numerical error is attributed to replacing the intermediate
    load by the actual published contraction word. *)
Theorem gf_checked_serial_publication : forall cfg context width body tail load index acc env fuel memory final output,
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
  exists allocation,memory (view_allocation output)=Some allocation /\
  final=subgroup_output_memory memory (view_allocation output) allocation
    (write_bytes (allocation_cells allocation) (4*Z.of_nat index)%Z
      (encode_integer (config_byte_order cfg) Store32 (gf_flat_word (config_hardware cfg) tail load index acc))).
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
  exists allocation;split;[exact Present|rewrite Final].
  unfold gf_flat_word,gf_word_at;fold genv.
  rewrite Eval.
  fold loop;rewrite Word;reflexivity.
Qed.

Lemma gf_environment_agrees : forall tail index column word env,
  env (gf_dot tail)=Some (ep_word_binding word) ->
  env (sl_induction (gf_loop tail))=Some (ep_index_binding index) ->
  env (sl_lower (gf_loop tail))=Some (ep_index_binding 0) ->
  (forall id,gf_column tail=Some id -> env id=Some (ep_index_binding column)) ->
  (forall id,ep_literalb (sl_prefix (gf_loop tail)) id=true ->
    exists b,env id=Some b /\ ep_root_environment (sl_prefix (gf_loop tail)) id=Some b) ->
  ep_agree (sl_prefix (gf_loop tail)) (gf_indices (gf_loop tail) (gf_column tail))
    (gf_initial_scope tail) env (gf_environment tail index column word).
Proof.
  intros tail index column word env Dot Index Zero Columns Literals id Member.
  unfold gf_environment,ep_update.
  destruct (Nat.eqb_spec id (gf_dot tail)) as [->|NotDot];[eauto|].
  destruct (gf_column tail) as [coordinate|] eqn:Coordinate.
  - destruct (Nat.eqb_spec id coordinate) as [->|NotColumn];[eauto|].
    destruct (Nat.eqb_spec id (sl_induction (gf_loop tail))) as [->|NotIndex];[eauto|].
    destruct (Nat.eqb_spec id (sl_lower (gf_loop tail))) as [->|NotZero];[eauto|].
    unfold ep_in_scope,gf_initial_scope,gf_indices in Member;cbn in Member.
    destruct Member as [[D|[]]|[[]|[[]|[[I|[L|[C|[]]]]|Literal]]]];try congruence;auto.
  - destruct (Nat.eqb_spec id (sl_induction (gf_loop tail))) as [->|NotIndex];[eauto|].
    destruct (Nat.eqb_spec id (sl_lower (gf_loop tail))) as [->|NotZero];[eauto|].
    unfold ep_in_scope,gf_initial_scope,gf_indices in Member;cbn in Member.
    destruct Member as [[D|[]]|[[]|[[]|[[I|[L|[]]]|Literal]]]];try congruence;auto.
Qed.

(** Run the original flat iteration against the intermediate word that the
    selected contraction actually published. Only the output allocation
    differs, and it differs by the same four bytes as the fused word. *)
Theorem gf_original_source_publication : forall cfg context width body tail load index env fuel memory final input output,
  gf_decode_tail width body=Some tail ->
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
  exists allocation,memory (view_allocation output)=Some allocation /\
  final=subgroup_output_memory memory (view_allocation output) allocation
    (write_bytes (allocation_cells allocation) (4*Z.of_nat index)%Z
      (encode_integer (config_byte_order cfg) Store32
        (gf_flat_word (config_hardware cfg) tail load index (tc_load_word cfg context memory input (Z.of_nat index))))).
Proof.
  intros cfg context width body tail load index env fuel memory final input output Decode ContextChecked loop Index Zero
    Bound Input Output WidthLiterals WordLiterals Loads Element Offset Strides Run.
  destruct (gf_decode_shape _ _ _ Decode) as [Width [Positive _]].
  destruct (gf_source_prefix_execution _ _ _ _ _ _ _ _ _ _ _ Decode ContextChecked
    Index Bound Input WidthLiterals Run) as [rest [local [Keep [Word [Columns Suffix]]]]].
  assert (IndexRange:(0<=Z.of_nat index<scalar_half Index64 Scalar.Index)%Z) by lia.
  assert (ColumnRange:(0<=Z.of_nat (index mod width)<scalar_half Index64 Scalar.Index)%Z).
  { assert (Z.of_nat (index mod width)<=Z.of_nat index)%Z
      by (apply Nat2Z.inj_le;apply Nat.Div0.mod_le;lia).
    lia. }
  eapply (gf_checked_serial_publication cfg context width body tail load index _ local rest memory final output);try eassumption.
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
Qed.

Definition gfw_published_words hw tail load log :=
  ge_publish_log (gf_flat_word hw tail load) log.

Lemma gfw_publication_at : forall hw tail load log row column acc,
  column<gf_columns tail ->
  tc_log_word log (row*gf_columns tail+column)=Some acc ->
  tc_log_word (gfw_published_words hw tail load log) (row*gf_columns tail+column)=
    Some (gf_tile_word hw tail load row column acc).
Proof.
  intros hw tail load log row column acc Col.
  set (i:=row*gf_columns tail+column).
  assert (Map:forall entries,tc_log_word (gfw_published_words hw tail load entries) i=
      option_map (gf_flat_word hw tail load i) (tc_log_word entries i)).
  { induction entries as [|[index word] rest IH];[reflexivity|].
    cbn [gfw_published_words ge_publish_log map tc_log_word].
    destruct (Nat.eqb_spec index i) as [->|Different];[reflexivity|].
    exact IH. }
  intro Published;rewrite Map,Published;unfold i;cbn.
  rewrite gf_flat_is_tile_word by exact Col;reflexivity.
Qed.

Theorem gfw_budget_then_exact_tail : forall hw tail load log row column acc source budget,
  column<gf_columns tail ->
  tc_log_word log (row*gf_columns tail+column)=Some acc ->
  tc_output_related budget source acc ->
  exists intermediate,tc_output_related budget source intermediate /\
    tc_log_word (gfw_published_words hw tail load log) (row*gf_columns tail+column)=
      Some (gf_flat_word hw tail load (row*gf_columns tail+column) intermediate).
Proof.
  intros hw tail load log row column acc source budget Col InLog Related.
  exists acc;split;[exact Related|rewrite gf_flat_is_tile_word by exact Col].
  apply gfw_publication_at;assumption.
Qed.

(** Carry the existing wide contraction relation through a different
    publication word, preserving the native log's exact write set. *)
From Kcert.Spec.machine Require Import OrderedTileGemm WgmmaTf32Contraction.
From Kcert.Analyses.wgmma Require Import WgmmaGemmPlan WgmmaWidePlan.
From Kcert.Analyses.numerics Require Import WgmmaGemmNumerics WgmmaWideNumerics.

Theorem gfw_wide_publication : forall hw params narrow shape A B rows depth state tail load,
  gf_columns tail=gt_columns shape ->
  ww_outputs_related params narrow shape A B rows depth state ->
  let log:=gfw_published_words hw tail load (wg_log state) in
  map fst log=map fst (wg_log state) /\
  forall index output,In (index,output) log ->
  exists row column acc,row<rows /\ column<gt_columns shape /\
    index=row*gt_columns shape+column /\ In (index,acc) (wg_log state) /\
    tc_output_related (wgg_output_budget params (ww_shape (ww_single_kind narrow) shape rows depth)
      (wgg_a shape A depth) (wgg_b shape B depth) row column)
      (gt_chain shape A B depth row column) acc /\
    output=gf_tile_word hw tail load row column acc.
Proof.
  intros hw params narrow shape A B rows depth state tail load Width Related log.
  split;[apply ge_publish_keys|].
  intros index output Published. unfold log,gfw_published_words,ge_publish_log in Published.
  apply in_map_iff in Published as [[position acc] [Equal Intermediate]].
  injection Equal as <- <-.
  destruct (Related _ _ Intermediate) as [row [column [Active [Column [Position Budget]]]]].
  exists row,column,acc;repeat split;try assumption.
  rewrite Position,<-Width,gf_flat_is_tile_word;lia.
Qed.

Corollary gfw_zero_rows_publish_nothing : forall hw params narrow shape A B depth state tail load,
  gf_columns tail=gt_columns shape ->
  ww_outputs_related params narrow shape A B 0 depth state ->
  gfw_published_words hw tail load (wg_log state)=[].
Proof.
  intros hw params narrow shape A B depth state tail load Width Related.
  destruct (gfw_wide_publication hw params narrow shape A B 0 depth state tail load Width Related) as [_ All].
  destruct (gfw_published_words hw tail load (wg_log state)) as [|[index word] rest] eqn:Empty;[reflexivity|].
  destruct (All index word ltac:(left;reflexivity)) as [row [column [acc [Impossible _]]]];lia.
Qed.

From Kcert.Core Require Import WgmmaWidePointwiseFusion.
From Kcert.Emit Require Import WgmmaWideGemmPrinter.

Corollary gfw_bound_wide_publication : forall hw target gemm consumer plan params A B rows depth state load,
  gfw_bind target gemm consumer=Some plan ->
  let wide:=gfw_gemm plan in let shape:=wwp_shape wide in
  ww_outputs_related params (wwp_narrow wide) shape A B rows depth state ->
  let log:=gfw_published_words hw (gfw_tail plan) load (wg_log state) in
  map fst log=map fst (wg_log state) /\
  forall index output,In (index,output) log ->
  exists row column acc,row<rows /\ column<gt_columns shape /\
    index=row*gt_columns shape+column /\ In (index,acc) (wg_log state) /\
    tc_output_related (wgg_output_budget params (ww_shape (ww_single_kind (wwp_narrow wide)) shape rows depth)
      (wgg_a shape A depth) (wgg_b shape B depth) row column)
      (gt_chain shape A B depth row column) acc /\
    output=gf_tile_word hw (gfw_tail plan) load row column acc.
Proof.
  intros hw target gemm consumer plan params A B rows depth state load Bound wide shape Related log.
  destruct (gfw_bind_decodes _ _ _ _ Bound) as [_ [_ [_ [Decode _]]]].
  destruct (gf_decode_shape _ _ _ Decode) as [Width _].
  exact (gfw_wide_publication hw params (wwp_narrow wide) shape A B rows depth state
    (gfw_tail plan) load Width Related).
Qed.
