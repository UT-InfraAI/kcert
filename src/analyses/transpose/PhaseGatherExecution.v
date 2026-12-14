(** Execution of one decoded gather group. The round graph is the same
    tf32-rna/v1 graph used by the rounded transpose. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
  StructuredIR FloatingBits FloatingValue FloatingCompute FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupEpilogue I32SubgroupMemory.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceIteration Tf32SourceKernel.
From Kcert.Analyses.transpose Require Import PhaseGatherIndex PhaseGatherSource TransposeSource.
Import ListNotations.
Open Scope Z_scope.

Definition pg_models last i (t:pg_table) (env:runtime_environment) := forall id e, t id=Some e ->
  env id=Some (ScalarBinding (Bits Index (pg_eval i e))) /\ 0<=pg_eval i e<=pg_bound last e.
Definition pg_constants root (env:runtime_environment) := forall id ty z, tc_root_constant root id ty=Some z ->
  env id=Some (ScalarBinding (make_bits Index64 ty z)).

Lemma pg_constants_keep : forall root env next, pg_constants root env -> tc_keeps env next -> pg_constants root next.
Proof. unfold pg_constants,tc_keeps; eauto. Qed.
Lemma pg_models_keep : forall last i t env next, pg_models last i t env -> tc_keeps env next -> pg_models last i t next.
Proof. intros * M K id e E. destruct (M _ _ E); split;auto. Qed.

Lemma pg_binary_sound : forall code x y e last i, pg_binary code x y=Some e ->
  0<=pg_eval i x<=pg_bound last x -> 0<=pg_eval i y<=pg_bound last y ->
  In code [Add;Mul;DivU;RemU;And] /\
  tc_binary_value code (pg_eval i x) (pg_eval i y)=pg_eval i e /\ 0<=pg_eval i e<=pg_bound last e.
Proof.
  intros code x y e last i E X Y. destruct code; cbn [pg_binary] in E;try discriminate;
    try (injection E as <-; split;[cbn;tauto|split;[reflexivity|cbn [pg_eval pg_bound];nia]]).
  all: destruct y;try discriminate; destruct (0 <? z)%Z eqn:D in E;
    try discriminate; injection E as <-; apply Z.ltb_lt in D; cbn [pg_eval pg_bound] in *;
    split; [cbn;tauto|split;[reflexivity|]].
  - split;[apply Z.div_pos;lia|apply Z.div_le_mono;lia].
  - pose proof (Z.mod_pos_bound (pg_eval i x) _ D);lia.
Qed.

Section Run.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.

Lemma pg_index_step_sound : forall last i t ins t' fuel run env m local after,
  pg_index_step last t ins=Some t' -> pg_models last i t env ->
  eval_instruction_in_context Index64 cfg context fuel run ins env m=Returned (local,after) ->
  tc_keeps env local /\ pg_models last i t' local /\ after=m.
Proof.
  intros * Check Models Step.
  destruct ins as [id op [|a [|b [|c cs]]]| | | | | | | | | | |];try discriminate.
  unfold pg_index_step in Check.
  destruct (scalar_instruction op) as [|code| | | |] eqn:Op;try discriminate.
  destruct (scalar_result op) eqn:Ty;try discriminate.
  destruct (t a) as [x|] eqn:A, (t b) as [y|] eqn:B;try discriminate.
  destruct (pg_binary code x y) as [e|] eqn:E;try discriminate.
  destruct (pg_bound last e <? scalar_half Index64 Index) eqn:Small;try discriminate.
  injection Check as <-. apply Z.ltb_lt in Small.
  destruct (Models _ _ A) as [Ha X], (Models _ _ B) as [Hb Y].
  destruct (pg_binary_sound _ _ _ _ _ _ E X Y) as [Allowed [Value Range]].
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context Step) as [vs [v [L [V [Bind ->]]]]].
  cbn [lookup_scalars] in L;rewrite Ha,Hb in L;injection L as <-.
  rewrite (tc_eval_binary _ _ _ _ _ _ _ Op Allowed V),Ty,Value,tc_make_index_small in Bind by lia.
  pose proof (tc_keeps_fresh _ _ _ _ Bind) as Keep. split;[exact Keep|split;[|reflexivity]].
  intros id' expr. unfold pg_set;destruct (Nat.eqb_spec id' id) as [->|Other].
  - intros [= <-]; split;[eapply tc_fresh;eassumption|assumption].
  - intros Found;exact (pg_models_keep _ _ _ _ _ Models Keep _ _ Found).
Qed.

Lemma pg_indices_run : forall ins last i t t' fuel env m rest values final,
  pg_indices last t ins=Some t' -> pg_models last i t env ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (fold_right RegionDo rest ins) env m=Returned(values,final) ->
  exists remaining local, tc_keeps env local /\ pg_models last i t' local /\
    eval_region_in_context remaining Index64 cfg context YieldExit [] rest local m=Returned(values,final).
Proof.
  induction ins as [|head tail IH];intros * Check Models Run.
  - injection Check as <-;exists fuel,env;split;[intros id val H;exact H|auto].
  - cbn [pg_indices] in Check. destruct (pg_index_step last t head) as [next|] eqn:E;[|discriminate].
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f [local [after [_ [Step Tail]]]]].
    destruct (pg_index_step_sound _ _ _ _ _ _ _ _ _ _ _ E Models Step) as [K [M ->]].
    destruct (IH _ _ _ _ _ _ _ _ _ _ Check M Tail) as [f' [local' [K' [M' R]]]].
    exists f',local';split;[eapply tc_keeps_trans;eassumption|auto].
Qed.

Lemma pg_rna_constants : forall root ids env, pg_constants root env -> tt_rna_constantsb root ids=true ->
  tc_word_constants ids env.
Proof.
  intros * C R. unfold tt_rna_constantsb in R. repeat rewrite andb_true_iff in R.
  destruct R as [[[[M I] H] K] N]. constructor;
  match goal with H:tc_constant_is ?root ?id ?ty ?z=true |- ?env ?id=_ =>
    unfold tc_constant_is in H;destruct (tc_root_constant root id ty) eqn:E;try discriminate;
    apply Z.eqb_eq in H;subst;rewrite (C _ _ _ E);reflexivity end.
Qed.

Definition pg_written m output allocation i word :=
  subgroup_output_memory m output allocation
    (write_bytes (allocation_cells allocation) (4*i) (encode_integer (config_byte_order cfg) Store32 word)).

Lemma pg_chunk_run : forall ins ids input addr output iv r fuel env m rest values final i index w v,
  map tc_erase ins=pg_chunk_template ids input addr output iv r ->
  tc_word_constants ids env ->
  env addr=Some (ScalarBinding (Bits Index index)) -> env iv=Some (ScalarBinding (Bits Index i)) ->
  env input=Some (FloatingMemrefBinding Binary32 w) -> env output=Some (FloatingMemrefBinding Binary32 v) ->
  view_element v=Store32 -> view_offset v=0 -> view_strides v=[1] ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (fold_right RegionDo rest ins) env m=Returned(values,final) ->
  exists f local a, tc_keeps env local /\ m (view_allocation v)=Some a /\
    eval_region_in_context f Index64 cfg context YieldExit [] rest local
      (pg_written m (view_allocation v) a i (tf32_rna_word (tc_load_word cfg context m w index)))=Returned(values,final).
Proof.
  intros ins ids input addr output iv r fuel env m rest values final i index w v
    T C A Iv W V Width Offset Strides Run.
  destruct ins as [|load [|i0 [|i1 [|i2 [|i3 [|i4 [|i5 [|i6 [|store [|extra tail]]]]]]]]]];try discriminate.
  cbn [map pg_chunk_template tc_rna_template app] in T.
  injection T as Load E0 E1 E2 E3 E4 E5 E6 Store.
  apply tc_erase_load_inv in Load. subst load.
  assert (store=StoreInstruction output (r 7%nat) [iv]) by (destruct store;cbn in Store;congruence).
  subst store. cbn [fold_right] in Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f [local [m' [_ [Step Rna]]]]].
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context Step) as [desc [vs [val [D [L [Read [Bind ->]]]]]]].
  unfold lookup_runtime_view in D; rewrite W in D;injection D as <-.
  cbn [lookup_scalars] in L;rewrite A in L;injection L as <-.
  destruct (tc_floating_load_word _ _ _ _ _ _ Read) as [-> Raw].
  pose proof (tc_keeps_fresh _ _ _ _ Bind) as K.
  destruct (tc_rna_steps cfg context ids Context _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    E0 E1 E2 E3 E4 E5 E6 (tc_word_constants_keep _ _ _ C K) (tc_fresh _ _ _ _ Bind) Raw Rna)
    as [f' [rounded [K' [Word Tail]]]].
  pose proof (tc_keeps_trans _ _ _ K K') as Kept.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Tail) as [f'' [local' [next [_ [Write R]]]]].
  unfold eval_instruction_in_context in Write;rewrite Context in Write;cbn [bind_execution] in Write.
  unfold lookup_runtime_view,lookup_binding in Write;cbn [lookup_scalars] in Write.
  rewrite (Kept _ _ V),(Kept _ _ Iv),Word in Write;cbn [bind_execution] in Write.
  match type of Write with context[eval_runtime_memref_store ?a ?b ?c ?d ?e ?f ?g] =>
    destruct (eval_runtime_memref_store a b c d e f g) as [written| | | |] eqn:S end;try discriminate.
  injection Write as <- <-.
  destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Width Offset Strides S) as [raw [a [B [_ [P Written]]]]].
  injection B as <-. exists f'',rounded,a;split;[exact Kept|split;[exact P|rewrite Written in R;exact R]].
Qed.
Lemma pg_copy_run : forall ins input addr output iv result fuel env m rest values final i index w v,
  map tc_erase ins=pg_copy_template input addr output iv result ->
  env addr=Some (ScalarBinding (Bits Index index)) -> env iv=Some (ScalarBinding (Bits Index i)) ->
  env input=Some (FloatingMemrefBinding Binary32 w) -> env output=Some (FloatingMemrefBinding Binary32 v) ->
  view_element v=Store32 -> view_offset v=0 -> view_strides v=[1] ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (fold_right RegionDo rest ins) env m=Returned(values,final) ->
  exists f local a, tc_keeps env local /\ m (view_allocation v)=Some a /\
    eval_region_in_context f Index64 cfg context YieldExit [] rest local
      (pg_written m (view_allocation v) a i (tc_load_word cfg context m w index))=Returned(values,final).
Proof.
  intros * T A Iv W V Width Offset Strides Run.
  destruct ins as [|load [|store [|extra tail]]];try discriminate.
  injection T as Load Store. apply tc_erase_load_inv in Load;subst load.
  assert (store=StoreInstruction output result [iv]) by (destruct store;cbn in Store;congruence).
  subst store. cbn [fold_right] in Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f [local [m' [_ [Step Tail]]]]].
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context Step) as [desc [vs [val [D [L [Read [Bind ->]]]]]]].
  unfold lookup_runtime_view in D; rewrite W in D;injection D as <-.
  cbn [lookup_scalars] in L;rewrite A in L;injection L as <-.
  destruct (tc_floating_load_word _ _ _ _ _ _ Read) as [-> Raw].
  pose proof (tc_keeps_fresh _ _ _ _ Bind) as Kept.
  pose proof (tc_fresh _ _ _ _ Bind) as Word.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Tail) as [f'' [local' [next [_ [Write R]]]]].
  unfold eval_instruction_in_context in Write;rewrite Context in Write;cbn [bind_execution] in Write.
  unfold lookup_runtime_view,lookup_binding in Write;cbn [lookup_scalars] in Write.
  rewrite (Kept _ _ V),(Kept _ _ Iv),Word in Write;cbn [bind_execution] in Write.
  match type of Write with context[eval_runtime_memref_store ?a ?b ?c ?d ?e ?f ?g] =>
    destruct (eval_runtime_memref_store a b c d e f g) as [written| | | |] eqn:S end;try discriminate.
  injection Write as <- <-.
  destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Width Offset Strides S) as [raw [a [B [_ [P Written]]]]].
  injection B as <-. exists f'',local,a;split;[exact Kept|split;[exact P|rewrite Written in R;exact R]].
Qed.
End Run.
