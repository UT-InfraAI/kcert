(** Every completed source iteration writes one word in every member of the
    group. The induction over iterations keeps the caller's weight snapshot
    and the bytes of all already-written words. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR
  FloatingBits FloatingValue RuntimeTypes.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Analyses.integer Require Import I32SubgroupMemory SubgroupSourceExecution.
From Kcert.Analyses.prefix Require Import PurePrefix PurePrefixCorrespondence FloatingPrefixExecution.
From Kcert.Analyses.execution Require Import IterationControl.
From Kcert.Analyses.mapping Require Import SerialElementwiseForm.
From Kcert.Analyses.halfdot Require Import SerialOutputFoldSourceFocus.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceIteration Tf32SourcePrefix Tf32SourceKernel.
From Kcert.Analyses.transpose Require Import PhaseGatherIndex PhaseGatherSource PhaseGatherExecution.
Import ListNotations.
Open Scope Z_scope.

Section Kernel.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Variable g:pg_geometry.
Variable views:nat->memref_descriptor.
Variable input:nat.
Variable snapshot:byte_memory.

Definition pg_output_allocation (entry:nat*pg_phase) := view_allocation (views (fst entry)).
Definition pg_transform g word := if pg_rounded g then tf32_rna_word word else word.
Definition pg_word p i := pg_transform g (tc_load_word cfg context snapshot (views input) (pg_source_index g p i)).
Definition pg_outputs_bound (env:runtime_environment) (group:list (nat*pg_phase)) := forall id p, In (id,p) group ->
  env id=Some (FloatingMemrefBinding Binary32 (views id)) /\
  view_element (views id)=Store32 /\ view_offset (views id)=0 /\ view_strides (views id)=[1].

Inductive pg_writes (i:Z) : list (nat*pg_phase) -> byte_memory -> byte_memory -> Prop :=
| PgWritesEnd : forall m, pg_writes i [] m m
| PgWritesOne : forall id p tail m a final,
    m (view_allocation (views id))=Some a ->
    pg_writes i tail (pg_written cfg m (view_allocation (views id)) a i (pg_word p i)) final ->
    pg_writes i ((id,p)::tail) m final.

Lemma pg_group_run : forall group n iv root first t body i env m fuel values final,
  check_execution_context Index64 context=Returned tt ->
  pg_groups_ok root g n iv input group first t body=true ->
  pg_constants root env -> pg_models (n-1) i t env ->
  env iv=Some (ScalarBinding (Bits Index i)) -> env input=Some (FloatingMemrefBinding Binary32 (views input)) ->
  pg_outputs_bound env group ->
  ~In (view_allocation (views input)) (map pg_output_allocation group) ->
  m (view_allocation (views input))=snapshot (view_allocation (views input)) ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] body env m=Returned(values,final) ->
  values=[] /\ pg_writes i group m final.
Proof.
  induction group as [|[id p] tail IH];intros * C Checked Constants Models Iv Input Outputs Apart Snap Run.
  - destruct body as [kind args|ins rest];try discriminate;destruct kind,args;try discriminate.
    destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ Run) as [-> ->];split;constructor.
  - cbn [pg_groups_ok] in Checked.
    remember (pg_index_ops first p) as k.
    pose proof (pg_split_sound k body) as Body. destruct (pg_split k body) as [prefix after].
    pose proof (pg_split_sound (pg_chunk_size g) after) as After. destruct (pg_split (pg_chunk_size g) after) as [chunk rest].
    destruct (pg_indices (n-1) t prefix) as [next|] eqn:Index;[|discriminate].
    repeat rewrite andb_true_iff in Checked. destruct Checked as [[Valid Chunk] Tail].
    unfold pg_chunk_ok in Chunk.
    remember (tc_operand (pg_at chunk 0) 0) as addr.
    destruct (next addr) as [expr|] eqn:E;[|discriminate].
    destruct (pg_expr_eq_dec expr (pg_address_expr g p)) as [->|];[|discriminate].
    cbn [fst snd] in Body,After. rewrite Body in Run.
    destruct (pg_indices_run cfg context C _ _ _ _ _ _ _ _ _ _ _ Index Models Run) as [f [local [K [M R]]]].
    destruct (M _ _ E) as [Address _].
    rewrite (pg_address_flipped _ _ _ _ Valid) in Address.
    destruct (Outputs id p (or_introl eq_refl)) as [Output [Width [Offset Strides]]].
    rewrite After in R.
    assert (Written:exists f' local' a, tc_keeps local local' /\ m (view_allocation (views id))=Some a /\
      eval_region_in_context f' Index64 cfg context YieldExit [] rest local'
        (pg_written cfg m (view_allocation (views id)) a i
          (pg_transform g (tc_load_word cfg context m (views input) (pg_source_index g p i))))=Returned(values,final)).
    { unfold pg_transform;destruct (pg_rounded g).
      - apply andb_true_iff in Chunk as [ConstantsOK Template];apply tc_instructions_equalb_spec in Template.
        eapply pg_chunk_run;[exact C|exact Template|eapply pg_rna_constants;[eapply pg_constants_keep;eassumption|exact ConstantsOK]
          |exact Address|apply K,Iv|apply K,Input|apply K,Output|exact Width|exact Offset|exact Strides|exact R].
      - apply tc_instructions_equalb_spec in Chunk.
        eapply pg_copy_run;[exact C|exact Chunk|exact Address|apply K,Iv|apply K,Input|apply K,Output
          |exact Width|exact Offset|exact Strides|exact R]. }
    destruct Written as [f' [local' [a [K' [Present R']]]]].
    rewrite (tc_load_word_frame _ _ _ _ _ _ Snap) in R'.
    pose proof (tc_keeps_trans _ _ _ K K') as Keep.
    change (~(view_allocation (views id)=view_allocation (views input) \/
      In (view_allocation (views input)) (map pg_output_allocation tail))) in Apart.
    assert (NextSnap:pg_written cfg m (view_allocation (views id)) a i (pg_word p i)
      (view_allocation (views input))=snapshot (view_allocation (views input))).
    { unfold pg_written,subgroup_output_memory;rewrite replace_allocation_other;[exact Snap|intro Eql;apply Apart;left;symmetry;exact Eql]. }
    destruct (IH _ _ _ _ _ _ _ _ _ _ _ _ C Tail (pg_constants_keep _ _ _ Constants Keep)
      (pg_models_keep _ _ _ _ _ M K') (Keep _ _ Iv) (Keep _ _ Input)
      ltac:(intros oid phase Member;destruct (Outputs oid phase (or_intror Member)) as [H L];split;[apply Keep,H|exact L])
      ltac:(tauto) NextSnap R') as [-> Writes].
    split;[reflexivity|econstructor;eassumption].
Qed.

Definition pg_at_word (m:byte_memory) alloc i word :=
  exists a,m alloc=Some a /\ read_bytes (allocation_cells a) (4*i) 4 =
    Returned (encode_integer (config_byte_order cfg) Store32 word).

Lemma pg_writes_frame : forall i group m final, pg_writes i group m final ->
  forall alloc,~In alloc (map pg_output_allocation group) -> final alloc=m alloc.
Proof.
  intros * W;induction W;intros alloc Outside;[reflexivity|].
  cbn [map In pg_output_allocation fst] in Outside. rewrite IHW by tauto.
  unfold pg_written,subgroup_output_memory;apply replace_allocation_other;intro Eql;apply Outside;left;symmetry;exact Eql.
Qed.

Lemma pg_writes_previous : forall i group m final, pg_writes i group m final ->
  forall alloc j word, j<i -> pg_at_word m alloc j word -> pg_at_word final alloc j word.
Proof.
  intros * W;induction W;intros alloc j word Earlier Known;[exact Known|].
  apply IHW;[assumption|]. destruct Known as [b [Present Bytes]].
  unfold pg_written,subgroup_output_memory,pg_at_word.
  destruct (Nat.eq_dec alloc (view_allocation (views id))) as [->|Different].
  - rewrite H in Present;injection Present as <-. eexists;split;[apply replace_allocation_same|].
    cbn [with_cells allocation_cells]. rewrite read_bytes_write_disjoint;[assumption|left;change (4*j+4<=4*i);lia].
  - exists b;rewrite replace_allocation_other by assumption;auto.
Qed.

Lemma pg_writes_current : forall i group m final, pg_writes i group m final ->
  NoDup (map pg_output_allocation group) ->
  forall id p,In (id,p) group -> pg_at_word final (view_allocation (views id)) i (pg_word p i).
Proof.
  intros * W;induction W;intros Unique oid phase Member;[contradiction|].
  inversion Unique as [|? ? Apart Tail];subst. destruct Member as [Same|Later].
  - injection Same as <- <-. cbn [pg_output_allocation fst] in Apart. unfold pg_at_word. rewrite (pg_writes_frame _ _ _ _ W (view_allocation (views id)) Apart).
    unfold pg_written,subgroup_output_memory;rewrite replace_allocation_same. eexists;split;[reflexivity|].
    cbn [allocation_cells with_cells]. change 4%nat with (storage_bytes Store32). rewrite <- (encode_integer_length (config_byte_order cfg) Store32 (pg_word p i)).
    apply read_bytes_write_same,encode_integer_valid.
  - apply IHW;assumption.
Qed.

Definition pg_state group i (m:byte_memory) :=
  (forall alloc,~In alloc (map pg_output_allocation group) -> m alloc=snapshot alloc) /\
  (forall id p,In (id,p) group -> forall j,0<=j<i -> pg_at_word m (view_allocation (views id)) j (pg_word p j)).

Lemma pg_state_step : forall group i m final, NoDup (map pg_output_allocation group) ->
  pg_writes i group m final -> pg_state group i m -> pg_state group (i+1) final.
Proof.
  intros * Unique W [Frame Words];split.
  - intros alloc Outside;rewrite (pg_writes_frame _ _ _ _ W _ Outside);auto.
  - intros id p Member j Range;destruct (Z.eq_dec j i) as [->|Earlier].
    + eapply pg_writes_current;eassumption.
    + eapply pg_writes_previous;[exact W|lia|apply Words;auto;lia].
Qed.
End Kernel.

Lemma pg_initial_models : forall root env iv n i, pg_constants root env ->
  env iv=Some (ScalarBinding (Bits Index i)) -> 0<=i<n -> pg_models (n-1) i (pg_initial root iv) env.
Proof.
  intros * C Iv Range id e. unfold pg_initial,pg_set.
  destruct (Nat.eqb_spec id iv) as [->|Other].
  - intros [= <-];cbn [pg_eval pg_bound];auto with zarith.
  - destruct (tc_root_constant root id Index) as [z|] eqn:E;[|discriminate].
    destruct ((0<=?z) && (z<?scalar_half Index64 Index)) eqn:B;[|discriminate].
    apply andb_true_iff in B as [L U];apply Z.leb_le in L;apply Z.ltb_lt in U.
    intros [= <-];cbn [pg_eval pg_bound];rewrite (C _ _ _ E),tc_make_index_small by lia;auto with zarith.
Qed.

Lemma pg_loop_induction : forall (P:Z->byte_memory->Prop) iw body lo hi m entries final,
  empty_source_loop_trace iw body lo hi m entries final -> 0<=lo<=hi -> P lo m ->
  (forall i before after,0<=i<hi -> P i before -> body i [] before=Returned([],after) -> P (i+1) after) ->
  P hi final.
Proof.
  intros * Trace;induction Trace;intros Range Inv Step.
  - replace upper with lower by lia;exact Inv.
  - apply IHTrace;[lia|eapply Step;[lia|exact Inv|eassumption]|exact Step].
Qed.

(** The source semantics already ensures fresh SSA bindings. The descriptor
    hypotheses express the stage's caller ABI (dense, pairwise-separated
    outputs and an input binding); the recognizer proves all index and RNA
    facts from the program. Outputs may be uninitialized before the stage. *)
Theorem phase_krsc_source_words : forall cfg context g views input output first tail kernel
    env snapshot fuel returned final,
  let group := (output,first)::tail in let n := pg_count g first in
  pg_source_check g input group kernel=true ->
  (forall id, pg_upper_parameter g=Some id -> env id=Some (ScalarBinding (Bits Index n))) ->
  check_execution_context Index64 context=Returned tt ->
  env input=Some (FloatingMemrefBinding Binary32 (views input)) ->
  pg_outputs_bound views env group ->
  NoDup (view_allocation (views input)::map (pg_output_allocation views) group) ->
  eval_region_in_context fuel Index64 cfg context ReturnExit [] kernel env snapshot=Returned(returned,final) ->
  returned=[] /\
  (forall id p,In (id,p) group -> forall i,0<=i<n ->
    pg_at_word cfg final (view_allocation (views id)) i
      (pg_transform g (tc_load_word cfg context snapshot (views input) (pg_source_index g p i)))) /\
  (forall alloc,~In alloc (map (pg_output_allocation views) group) -> final alloc=snapshot alloc).
Proof.
  intros cfg context g views input output first tail kernel env snapshot fuel returned final group n
    Checked ParamUpper C Input Outputs Unique Run.
  unfold pg_source_check in Checked;destruct (describe_serial_elementwise kernel) as [d|] eqn:Desc;[|discriminate].
  change ((0<?n) && (n<?scalar_half Index64 Index) && tc_root_constantsb (elementwise_prefix d) &&
    tc_constant_is (elementwise_prefix d) (elementwise_lower d) Index 0 &&
    tc_constant_is (elementwise_prefix d) (elementwise_step d) Index 1 &&
    (match pg_upper_parameter g with Some id=>Nat.eqb (elementwise_upper d) id
     | None=>tc_constant_is (elementwise_prefix d) (elementwise_upper d) Index n end) &&
    pg_groups_ok (elementwise_prefix d) g n (elementwise_induction d) input group true
      (pg_initial (elementwise_prefix d) (elementwise_induction d)) (elementwise_body d)=true) in Checked.
  repeat rewrite andb_true_iff in Checked. destruct Checked as [[[[[[N Small] Roots] Zero] One] Upper] Groups].
  apply Z.ltb_lt in N,Small.
  rewrite (describe_serial_elementwise_sound _ _ Desc) in Run.
  unfold described_elementwise_region,iteration_prefix_region in Run.
  destruct (successful_pure_prefix_entry _ _ _ _ _ _ _ _ _ _ _ _ C (tc_root_constants_pure _ Roots) Run)
    as [remaining [root [Prefix Loop]]].
  assert (Constants:pg_constants (elementwise_prefix d) root).
  { intros id ty z E. destruct (tc_root_constant_member _ _ _ _ Roots E) as [ins [Member Bind]].
    exact (tc_root_prefix _ _ _ _ C Roots Prefix _ _ _ Member Bind). }
  assert (Index:forall id z,tc_constant_is (elementwise_prefix d) id Index z=true ->
    0<=z<scalar_half Index64 Index -> root id=Some (ScalarBinding (Bits Index z))).
  { intros id z Is Range;unfold tc_constant_is in Is.
    destruct (tc_root_constant (elementwise_prefix d) id Scalar.Index) eqn:E;[|discriminate].
    apply Z.eqb_eq in Is;subst. rewrite (Constants _ _ _ E),tc_make_index_small by assumption;reflexivity. }
  assert (UpperValue:root (elementwise_upper d)=Some (ScalarBinding (Bits Scalar.Index n))).
  { destruct (pg_upper_parameter g) as [id|] eqn:U.
    - apply Nat.eqb_eq in Upper;rewrite Upper;apply (tc_pure_keeps _ _ _ _ Prefix),ParamUpper;reflexivity.
    - apply Index;[exact Upper|lia]. }
  assert (Controls:subgroup_source_bounds Index64 root (elementwise_lower d) (elementwise_upper d)
    (elementwise_step d)=Returned(0,n)).
  { apply subgroup_source_bounds_known;try exact UpperValue;try (apply Index;[assumption|]);change (scalar_half Index64 Scalar.Index)
      with 9223372036854775808 in *;lia. }
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Loop) as [f [local [m [_ [For End]]]]].
  destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [-> Same];subst m.
  destruct (subgroup_source_unit_for_run Index64 cfg context f root snapshot (elementwise_lower d) (elementwise_upper d)
    (elementwise_step d) (elementwise_induction d) [] [] [] [] [] (elementwise_body d) 0 n local final Controls eq_refl For)
    as [out [Runtime Bind]].
  destruct (collect_empty_source_loop_complete _ _ _ _ _ _ _ _ Runtime) as [_ [entries Collected]].
  destruct (collect_empty_source_loop_sound _ _ _ _ _ _ _ _ Collected) as [_ [Trace _]].
  set (P:=pg_state cfg context g views input snapshot group).
  assert (Init:P 0 snapshot).
  { split;[reflexivity|intros id p Member j Range;lia]. }
  inversion Unique as [|? ? Apart Separate].
  assert (Done:P n final).
  { eapply (pg_loop_induction P _ _ _ _ _ _ _ Trace);[lia|exact Init|].
    intros i before after Range Inv Body.
    change (empty_source_region_body f Index64 cfg context root (elementwise_induction d) (elementwise_body d)
      i [] before=Returned([],after)) in Body.
    unfold empty_source_region_body in Body;cbn [bind_runtime_values] in Body.
    destruct (bind_fresh root (elementwise_induction d) (ScalarBinding (make_bits Index64 Scalar.Index i)))
      as [entered| | | |] eqn:B;cbn [bind_execution bind_runtime_values] in Body;try discriminate.
    pose proof (tc_keeps_fresh _ _ _ _ B) as KeepRoot.
    pose proof (tc_keeps_trans _ _ _ (tc_pure_keeps _ _ _ _ Prefix) KeepRoot) as Kept.
    pose proof (pg_constants_keep _ _ _ Constants KeepRoot) as EC.
    pose proof (tc_fresh _ _ _ _ B) as Iv;rewrite tc_make_index_small in Iv by lia.
    destruct (pg_group_run cfg context g views input snapshot group n _ _ true _ _ i entered before f [] after
      C Groups EC (pg_initial_models _ _ _ _ _ EC Iv Range) Iv (Kept _ _ Input)
      ltac:(intros id p Member;destruct (Outputs id p Member) as [Held Layout];split;[apply Kept,Held|exact Layout])
      Apart (proj1 Inv _ Apart) Body) as [_ Writes].
    exact (pg_state_step cfg context g views input snapshot group i before after Separate Writes Inv). }
  destruct Done as [Frame Words];auto.
Qed.
