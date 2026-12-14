(** * The staged candidate's prefix run.
    The prefix binds sixteen launch-derived values, then the member, chunk and
    pair indices, and loads the first tile of every active member row. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingOps ExecutionOutcome RuntimeTypes
  RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps ViewAccess.
From Kcert.Forms.row_scan_stage Require Import StagedNormalized StagedStructured StagedSteps StagedThread StagedControl.
Import ListNotations.
Open Scope Z_scope.

Definition binds_exactly (base env:runtime_environment) (assoc:list (nat*runtime_binding)) :=
  (forall id value,In (id,value) assoc -> env id=Some value) /\ (forall id,~In id (map fst assoc) -> env id=base id).

Lemma binds_exactly_nil : forall env,binds_exactly env env [].
Proof. intros env;split;[intros id value []|reflexivity]. Qed.
Lemma binds_exactly_fresh : forall base env assoc id,binds_exactly base env assoc -> base id=None -> ~In id (map fst assoc) -> env id=None.
Proof. intros base env assoc id [_ Frame] Base Out;rewrite (Frame id Out);exact Base. Qed.
Lemma binds_exactly_extend : forall base env assoc id value,
  binds_exactly base env assoc -> ~In id (map fst assoc) -> binds_exactly base (extend env id value) (assoc++[(id,value)]).
Proof.
  intros base env assoc id value [Known Frame] Out;split.
  - intros other bound Member;apply in_app_or in Member as [Old|[New|[]]].
    + assert (other<>id) by (intros ->;apply Out;apply in_map_iff;exists (id,bound);auto).
      rewrite extend_other by exact H;exact (Known other bound Old).
    + injection New as -> ->;apply extend_same.
  - intros other Missing;rewrite map_app,in_app_iff in Missing;cbn in Missing.
    rewrite extend_other by (intros Same;subst;tauto);apply Frame;tauto.
Qed.
Lemma binds_exactly_lookup : forall base env assoc id value,binds_exactly base env assoc -> In (id,value) assoc -> env id=Some value.
Proof. intros base env assoc id value [Known _];apply Known. Qed.
Lemma binds_exactly_base : forall base env assoc id,binds_exactly base env assoc -> ~In id (map fst assoc) -> env id=base id.
Proof. intros base env assoc id [_ Frame];apply Frame. Qed.

Section Indices.
Variable shape:staged_shape.
Local Notation R:=(shape_rows_per_block shape).
Local Notation K:=(shape_chunks shape).
Lemma flat_map_ids : forall (A:Type) (f:A->list (nat*runtime_binding)) items id,
  In id (map fst (flat_map f items)) -> exists item,In item items /\ In id (map fst (f item)).
Proof.
  intros A f items id Member;induction items as [|item items IH];[contradiction|].
  cbn [flat_map] in Member;rewrite map_app in Member;apply in_app_or in Member as [Here|There].
  - exists item;split;[left;reflexivity|exact Here].
  - destruct (IH There) as [other [Inside Found]];exists other;split;[right;exact Inside|exact Found].
Qed.
Lemma split_seq_member : forall count (done after:list nat) item,
  seq 0 count=done++item::after -> (item<count)%nat /\ ~In item done /\ (forall other,In other done -> (other<count)%nat).
Proof.
  intros count done after item Split.
  assert (Inside:In item (seq 0 count)) by (rewrite Split;apply in_or_app;right;left;reflexivity).
  apply in_seq in Inside;split;[lia|];split.
  - pose proof (seq_NoDup count 0) as Unique;rewrite Split in Unique;apply NoDup_remove_2 in Unique;
      intros Member;apply Unique;apply in_or_app;left;exact Member.
  - intros other Member;assert (Other:In other (seq 0 count)) by (rewrite Split;apply in_or_app;left;exact Member).
    apply in_seq in Other;lia.
Qed.
Lemma not_in_map_app : forall (A:list (nat*runtime_binding)) B id,~In id (map fst A) -> ~In id (map fst B) -> ~In id (map fst (A++B)).
Proof. intros A B id Left Right Member;rewrite map_app in Member;apply in_app_or in Member as [M|M];contradiction. Qed.
Lemma not_in_single : forall (id:nat) (value:runtime_binding) (other:nat),other<>id -> ~In other (map fst [(id,value)]).
Proof. intros id value other Different [Same|[]];apply Different;symmetry;exact Same. Qed.
Lemma not_in_family : forall (A:Type) (f:A->list (nat*runtime_binding)) items id,
  (forall item,In item items -> ~In id (map fst (f item))) -> ~In id (map fst (flat_map f items)).
Proof. intros A f items id Out Member;destruct (flat_map_ids _ _ _ _ Member) as [item [Inside Found]];exact (Out item Inside Found). Qed.
Lemma nodup_prod : forall (first second:list nat),NoDup first -> NoDup second -> NoDup (list_prod first second).
Proof.
  induction first as [|head first IH];intros second Unique_first Unique_second;cbn [list_prod];[constructor|].
  inversion Unique_first as [|? ? Out Rest];subst.
  apply NoDup_app;[|apply IH;assumption|].
  - apply NoDup_map_NoDup_ForallPairs;[intros x y _ _ Same;injection Same;auto|exact Unique_second].
  - intros [a b] Left Right;apply in_map_iff in Left as [c [Same _]];injection Same as -> ->.
    apply in_prod_iff in Right as [Hit _];contradiction.
Qed.
Lemma split_pairs_member : forall (done after:list (nat*nat)) pair,
  s_pairs shape=done++pair::after ->
  (fst pair<R)%nat /\ (snd pair<K)%nat /\ ~In pair done /\ (forall other,In other done -> (fst other<R)%nat /\ (snd other<K)%nat).
Proof.
  intros done after pair Split.
  assert (Inside:In pair (s_pairs shape)) by (rewrite Split;apply in_or_app;right;left;reflexivity).
  destruct pair as [member chunk];unfold s_pairs in Inside;apply in_prod_iff in Inside as [Member Chunk];
    apply in_seq in Member;apply in_seq in Chunk;cbn [fst snd].
  split;[lia|];split;[lia|];split.
  - pose proof (nodup_prod (seq 0 R) (seq 0 K) (seq_NoDup R 0) (seq_NoDup K 0)) as Unique.
    change (list_prod (seq 0 R) (seq 0 K)) with (s_pairs shape) in Unique;rewrite Split in Unique.
    apply NoDup_remove_2 in Unique;intros Hit;apply Unique;apply in_or_app;left;exact Hit.
  - intros [other_member other_chunk] Hit;assert (Other:In (other_member,other_chunk) (s_pairs shape)) by (rewrite Split;apply in_or_app;left;exact Hit).
    unfold s_pairs in Other;apply in_prod_iff in Other as [M C'];apply in_seq in M;apply in_seq in C';cbn;lia.
Qed.
Lemma pair_index_injective : forall first second,
  (fst first<R)%nat -> (snd first<K)%nat -> (fst second<R)%nat -> (snd second<K)%nat ->
  s_pair shape first=s_pair shape second -> first=second.
Proof.
  intros [a b] [c d] A B C' D Same;unfold s_pair in Same;cbn [fst snd] in *.
  assert (a=c) by (destruct (Nat.lt_trichotomy a c) as [L|[E|G]];[nia|exact E|nia]);subst c;assert (b=d) by lia;subst d;reflexivity.
Qed.
Lemma map_as_flat_map : forall (A B:Type) (f:A->B) items,map f items=flat_map (fun item=>[f item]) items.
Proof. intros A B f items;induction items as [|item items IH];[reflexivity|cbn;rewrite IH;reflexivity]. Qed.
End Indices.

Section Prefix.
Variable shape:staged_shape.
Local Notation R:=(shape_rows_per_block shape).
Local Notation K:=(shape_chunks shape).
Local Notation C:=(shape_columns shape).
Local Notation W:=(s_width shape).
Local Notation P:=(s_pitch shape).
Variable cfg:byte_memory_config.
Variable limits:launch_limits.
Variable launch:launch_context.
Local Notation context:=(PhysicalContext limits launch).
Hypothesis checked:check_execution_context Index64 context=Returned tt.
Hypothesis width:launch_index_width limits=Index64.
Variable rows block lane:Z.
Hypothesis lane_value:gpu_identity_value launch GpuThreadId AxisX=lane.
Hypothesis block_value:gpu_identity_value launch GpuBlockId AxisX=block.
Hypothesis lane_range:0<=lane<32.
Hypothesis block_range:0<=block.
Hypothesis rows_range:0<=rows.
Hypothesis members_range:(1<=R<=16)%nat.
Hypothesis chunks_range:(1<=K<=8)%nat.
Hypothesis pairs_range:(R*K<=64)%nat.
Hypothesis columns_range:W<=C.
Hypothesis bound:(v_first shape block+Z.of_nat R+1)*(C+W+64)<2^62.
Hypothesis rows_bound:rows<2^62.
Hypothesis initial_valid:floating_raw_validb Binary32 (shape_initial_bits shape)=true.

Local Notation modulus:=(scalar_modulus Index64 Index).
Lemma modulus_big : modulus=2^64. Proof. reflexivity. Qed.

(** ** The sixteen launch-derived values *)
Definition fixed_assoc := [
  (id_zero,ScalarBinding (Bits Index 0));(id_one,ScalarBinding (Bits Index 1));
  (id_group,ScalarBinding (Bits Index (Z.of_nat R)));(id_width,ScalarBinding (Bits Index W));
  (id_pitch,ScalarBinding (Bits Index P));(id_columns,ScalarBinding (Bits Index C));
  (id_initial,FloatingBinding (FloatBits Binary32 (shape_initial_bits shape)));(id_filler,FloatingBinding (FloatBits Binary32 0));
  (id_lane,ScalarBinding (Bits Index lane));(id_block,ScalarBinding (Bits Index block));
  (id_first,ScalarBinding (Bits Index (v_first shape block)));(id_own_row,ScalarBinding (Bits Index (v_first shape block+lane)));
  (id_owner_lane,ScalarBinding (Bits (Integer W1) (flag_value (v_owner_lane shape lane))));
  (id_owner_active,ScalarBinding (Bits (Integer W1) (flag_value (v_owner_active shape rows block lane))));
  (id_owner,ScalarBinding (Bits (Integer W1) (flag_value (v_owner shape rows block lane))));
  (id_own_base,ScalarBinding (Bits Index (lane*P)));
  (id_scan_bound,ScalarBinding (Bits Index (v_scan_bound shape rows block lane)))].

Lemma width_value : W=32*Z.of_nat K. Proof. reflexivity. Qed.
Lemma pitch_value : P=32*Z.of_nat K+1. Proof. reflexivity. Qed.

Ltac fixed_ids := unfold id_input,id_output,id_rows,id_tile,id_zero,id_one,id_group,id_width,id_pitch,id_columns,id_initial,
  id_filler,id_lane,id_block,id_first,id_own_row,id_owner_lane,id_owner_active,id_owner,id_own_base,id_scan_bound in *.
Lemma first_range : 0<=v_first shape block /\ v_first shape block+Z.of_nat R+1<2^62.
Proof. unfold v_first in *;rewrite width_value in *;assert (1<=C+32*Z.of_nat K+64) by lia;split;nia. Qed.
Lemma row_base_range : forall member,(member<R)%nat ->
  0<=v_row_base shape block member /\ v_row_base shape block member+C+W+64<2^62.
Proof.
  intros member Below;destruct first_range as [First Limit];unfold v_row_base,v_row;rewrite width_value in *.
  set (F:=v_first shape block) in *;assert (0<=C) by lia.
  assert (Mono:(F+Z.of_nat member)*C<=(F+Z.of_nat R)*C) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (Expand:(F+Z.of_nat R)*C+C+32*Z.of_nat K+64<=(F+Z.of_nat R+1)*(C+32*Z.of_nat K+64)) by nia.
  split;[nia|lia].
Qed.
Lemma cell_offset_range : forall member chunk,(member<R)%nat -> (chunk<K)%nat ->
  0<=v_cell_offset shape member chunk /\ v_cell_offset shape member chunk+32<=Z.of_nat R*P.
Proof.
  intros member chunk Member Chunk;unfold v_cell_offset;rewrite pitch_value.
  assert (Z.of_nat member+1<=Z.of_nat R) by lia;nia.
Qed.
Lemma pitch_range : 0<P<2^20.
Proof. rewrite pitch_value;lia. Qed.
Lemma columns_bound : 0<C /\ C+W+64<2^62.
Proof. destruct first_range as [First Limit];rewrite width_value in *;split;[lia|nia]. Qed.
Lemma block_bound : block<2^62.
Proof. destruct first_range as [First Limit];unfold v_first in *;nia. Qed.
Ltac facts := pose proof first_range;pose proof pitch_range;pose proof columns_bound;pose proof block_bound.
Ltac solve_range := rewrite ?modulus_big;unfold v_global,v_cell,v_row_base,v_cell_offset,v_column,v_active,v_row in *;
  rewrite ?pitch_value,?width_value in *;lia.

Theorem fixed_run : forall env memory,
  env id_rows=index_value rows -> (forall id,(4<=id<2000)%nat -> env id=None) ->
  exists steps local,code_run Index64 cfg context ReturnExit [] (firstn 17 (s_base_prefix shape)) env memory steps local memory /\
    run_events steps=[] /\ binds_exactly env local fixed_assoc /\ (length steps<=17)%nat.
Proof.
  intros env memory Rows Fresh.
  set (e1:=extend env id_zero (ScalarBinding (Bits Index 0))).
  set (e2:=extend e1 id_one (ScalarBinding (Bits Index 1))).
  set (e3:=extend e2 id_group (ScalarBinding (Bits Index (Z.of_nat R)))).
  set (e4:=extend e3 id_width (ScalarBinding (Bits Index W))).
  set (e5:=extend e4 id_pitch (ScalarBinding (Bits Index P))).
  set (e6:=extend e5 id_columns (ScalarBinding (Bits Index C))).
  set (e7:=extend e6 id_initial (FloatingBinding (FloatBits Binary32 (shape_initial_bits shape)))).
  set (e8:=extend e7 id_filler (FloatingBinding (FloatBits Binary32 0))).
  set (e9:=extend e8 id_lane (ScalarBinding (Bits Index lane))).
  set (e10:=extend e9 id_block (ScalarBinding (Bits Index block))).
  set (e11:=extend e10 id_first (ScalarBinding (Bits Index (v_first shape block)))).
  set (e12:=extend e11 id_own_row (ScalarBinding (Bits Index (v_first shape block+lane)))).
  set (e13:=extend e12 id_owner_lane (ScalarBinding (Bits (Integer W1) (flag_value (v_owner_lane shape lane))))).
  set (e14:=extend e13 id_owner_active (ScalarBinding (Bits (Integer W1) (flag_value (v_owner_active shape rows block lane))))).
  set (e15:=extend e14 id_owner (ScalarBinding (Bits (Integer W1) (flag_value (v_owner shape rows block lane))))).
  set (e16:=extend e15 id_own_base (ScalarBinding (Bits Index (lane*P)))).
  set (e17:=extend e16 id_scan_bound (ScalarBinding (Bits Index (v_scan_bound shape rows block lane)))).
  exists (repeat None 17),e17;split;[|split;[reflexivity|split;[|cbn;lia]]].
  - cbn [firstn s_base_prefix app].
    replace (repeat None 17) with ([None]++[None]++[None]++[None]++[None]++[None]++[None]++[None]++[None]++[None]++[None]++
      [None]++[None]++[None]++[None]++[None]++[None]:list (option byte_access_event)) by reflexivity.

    unfold s_constant,s_add,s_multiply,s_below,s_both,s_choose,s_float,s_query.
    repeat (eapply code_run_cons;[intros rest|]);[..|apply code_run_single;intros rest].
    all: match goal with
      | |- segment_run _ _ _ _ _ (RegionDo (FloatingInstruction _ _ _) _) _ _ _ _ _ _=>
          apply (segment_float_constant cfg limits launch checked);[first [exact initial_valid|reflexivity]|apply bind_fresh_extend]
      | |- segment_run _ _ _ _ _ (RegionDo (GpuIdentityInstruction _ _ _) _) _ _ _ _ _ _=>
          eapply (segment_query_value cfg limits launch checked width);[first [exact lane_value|exact block_value]|apply bind_fresh_extend]
      | |- segment_run _ _ _ _ _ (RegionDo (ScalarInstruction _ _ _) _) _ _ _ _ _ _=>eapply (segment_scalar cfg context checked);[|
          first [apply eval_index_constant|apply eval_index_add|apply eval_index_multiply|apply eval_index_below|apply eval_flag_both|apply eval_index_select]|
          apply bind_fresh_extend]
      | |- _=>idtac
      end.
    all: try (unfold e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17;cbn [extend Nat.eqb]).
    all: try (apply Fresh;cbv;lia).
    all: try reflexivity.
    all: try (facts;unfold v_owner_lane,v_owner_active,v_first in *;solve_range).
    all: try (fixed_ids;cbn [lookup_scalars extend Nat.eqb];rewrite ?Rows;reflexivity).
    all: rewrite modulus_big;facts;nia.
  - split.
    + intros id value Member;cbn [fixed_assoc In] in Member.
      repeat destruct Member as [Member|Member];try contradiction;injection Member as <- <-;
        unfold e17,e16,e15,e14,e13,e12,e11,e10,e9,e8,e7,e6,e5,e4,e3,e2,e1;fixed_ids;cbn [extend Nat.eqb];reflexivity.
    + intros id Missing;cbn [fixed_assoc map fst In] in Missing.
      unfold e17,e16,e15,e14,e13,e12,e11,e10,e9,e8,e7,e6,e5,e4,e3,e2,e1.
      repeat rewrite extend_other by (intros Same;apply Missing;fixed_ids;subst;tauto);reflexivity.
Qed.

(** ** Member, chunk and pair indices *)
Definition member_assoc member := [
  (id_member member,ScalarBinding (Bits Index (Z.of_nat member)));(id_row member,ScalarBinding (Bits Index (v_row shape block member)));
  (id_active member,ScalarBinding (Bits (Integer W1) (flag_value (v_active shape rows block member))));
  (id_row_base member,ScalarBinding (Bits Index (v_row_base shape block member)))].
Definition chunk_assoc chunk := [
  (id_offset chunk,ScalarBinding (Bits Index (v_offset_value shape chunk)));(id_column chunk,ScalarBinding (Bits Index (v_place shape lane chunk)))].
Definition pair_assoc (pair:nat*nat) := let p:=s_pair shape pair in [
  (id_global p,ScalarBinding (Bits Index (v_global shape block lane (fst pair) (snd pair))));
  (id_cell_offset p,ScalarBinding (Bits Index (v_cell_offset shape (fst pair) (snd pair))));
  (id_tile_cell p,ScalarBinding (Bits Index (v_cell shape lane (fst pair) (snd pair))))].

Lemma chunk_values : forall chunk,(chunk<K)%nat ->
  0<=v_offset_value shape chunk<2^62 /\ (shape_reverse shape=true -> lane<=v_offset_value shape chunk) /\
  0<=v_place shape lane chunk<C /\
  v_place shape lane chunk=if shape_reverse shape then v_offset_value shape chunk-lane else v_offset_value shape chunk+lane.
Proof.
  intros chunk Below;pose proof columns_bound as [Columns Bound];pose proof columns_range as Range;rewrite width_value in Range,Bound.
  split;[|split;[intros Reverse|split;[|apply v_offset_place]]];unfold v_offset_value,v_place,v_flip,s_flip,v_column in *;
    destruct (shape_reverse shape);try discriminate;lia.
Qed.

Lemma fixed_assoc_ids : forall id,In id (map fst fixed_assoc) -> (4<=id<21)%nat.
Proof. intros id Member;cbn in Member;fixed_ids;repeat destruct Member as [<-|Member];try lia;contradiction. Qed.

(** One tracked scalar step. *)
Lemma tracked_scalar : forall base env assoc expected types result operation operands memory arguments value,
  binds_exactly base env assoc -> base result=None -> ~In result (map fst assoc) ->
  lookup_scalars env operands=Returned arguments -> eval_scalar Index64 operation arguments=Returned value ->
  (forall rest,segment_run Index64 cfg context expected types (RegionDo (ScalarInstruction result operation operands) rest) env memory
    [None] rest (extend env result (ScalarBinding value)) memory) /\
  binds_exactly base (extend env result (ScalarBinding value)) (assoc++[(result,ScalarBinding value)]).
Proof.
  intros base env assoc expected types result operation operands memory arguments value Binds Base Out Lookup Eval.
  split;[|apply binds_exactly_extend;assumption];intros rest.
  eapply (segment_scalar cfg context checked);[exact Lookup|exact Eval|apply bind_fresh_extend].
  exact (binds_exactly_fresh _ _ _ _ Binds Base Out).
Qed.

Ltac member_ids := unfold id_member,id_row,id_active,id_row_base in *.
Ltac in_fixed := apply in_or_app;left;cbn [fixed_assoc In];fixed_ids;
  repeat first [left;reflexivity|right].

Theorem members_run : forall base env memory,
  binds_exactly base env fixed_assoc -> (forall id,(4<=id<2000)%nat -> base id=None) -> base id_rows=index_value rows ->
  exists steps local,code_run Index64 cfg context ReturnExit [] (flat_map s_member_setup (s_members shape)) env memory steps local memory /\
    run_events steps=[] /\ binds_exactly base local (fixed_assoc++flat_map member_assoc (s_members shape)) /\
    (length steps<=4*R)%nat.
Proof.
  intros base env memory Binds Fresh Rows.
  destruct (code_run_items_bounded nat Index64 cfg context ReturnExit [] s_member_setup
    (fun done local final=>final=memory /\ binds_exactly base local (fixed_assoc++flat_map member_assoc done))
    (fun _=>[]) 4%nat (s_members shape)) with (env:=env) (memory:=memory) as [steps [local [final [Run [Events [[Same Final] Length]]]]]].
  - intros done member after current current_memory Split [Memory Current];subst current_memory.
    destruct (split_seq_member R done after member Split) as [Below [Fresh_done Done_below]].
    set (A:=fixed_assoc++flat_map member_assoc done) in *.
    assert (Outside:forall id,(id=id_member member \/ id=id_row member \/ id=id_active member \/ id=id_row_base member) -> ~In id (map fst A)).
    { intros id Which Member;unfold A in Member;rewrite map_app in Member;apply in_app_or in Member as [Fixed|Members].
      - apply fixed_assoc_ids in Fixed;member_ids;lia.
      - destruct (flat_map_ids _ _ _ _ Members) as [other [Inside Found]];cbn in Found.
        assert (other<>member) by (intros ->;contradiction).
        member_ids;destruct Which as [-> | [-> | [-> | ->]]];repeat destruct Found as [Found|Found];try contradiction;lia. }
    assert (First:current id_first=index_value (v_first shape block)) by (eapply binds_exactly_lookup;[exact Current|in_fixed]).
    assert (Columns:current id_columns=index_value C) by (eapply binds_exactly_lookup;[exact Current|in_fixed]).
    assert (Rows_current:current id_rows=index_value rows).
    { rewrite (binds_exactly_base _ _ _ _ Current);[exact Rows|].
      intros Member;unfold A in Member;rewrite map_app in Member;apply in_app_or in Member as [Fixed|Members].
      - apply fixed_assoc_ids in Fixed;fixed_ids;lia.
      - destruct (flat_map_ids _ _ _ _ Members) as [other [_ Found]];cbn in Found;member_ids;fixed_ids;
          repeat destruct Found as [Found|Found];try contradiction;lia. }
    destruct (tracked_scalar base current A ReturnExit [] (id_member member) (index_constant (Z.of_nat member)) []
      memory [] (Bits Index (Z.of_nat member)) Current ltac:(apply Fresh;member_ids;lia)
      (Outside _ (or_introl eq_refl)) eq_refl ltac:(apply eval_index_constant;facts;solve_range)) as [Seg1 Step1].
    set (e1:=extend current (id_member member) (ScalarBinding (Bits Index (Z.of_nat member)))) in *.
    destruct (tracked_scalar base e1 _ ReturnExit [] (id_row member) (index_binary Add) [id_first;id_member member]
      memory _ (Bits Index (v_row shape block member)) Step1 ltac:(apply Fresh;member_ids;lia)
      ltac:(rewrite map_app;intros Member;apply in_app_or in Member as [M|M];[apply (Outside _ (or_intror (or_introl eq_refl)) M)|
        cbn in M;member_ids;lia])
      ltac:(apply lookup_scalars_two;[unfold e1;rewrite extend_other by (member_ids;fixed_ids;lia);exact First|unfold e1;apply extend_same])
      ltac:(unfold v_row;apply eval_index_add;facts;solve_range)) as [Seg2 Step2].
    set (e2:=extend e1 (id_row member) (ScalarBinding (Bits Index (v_row shape block member)))) in *.
    destruct (tracked_scalar base e2 _ ReturnExit [] (id_active member) index_below [id_row member;id_rows]
      memory _ (Bits (Integer W1) (flag_value (v_active shape rows block member))) Step2
      ltac:(apply Fresh;member_ids;lia)
      ltac:(rewrite !map_app;intros Member;apply in_app_or in Member as [M|M];[apply in_app_or in M as [M|M];
        [apply (Outside _ (or_intror (or_intror (or_introl eq_refl))) M)|cbn in M;member_ids;lia]|cbn in M;member_ids;lia])
      ltac:(apply lookup_scalars_two;[unfold e2;apply extend_same|unfold e2,e1;rewrite !extend_other by (member_ids;fixed_ids;lia);exact Rows_current])
      ltac:(unfold v_active;apply eval_index_below;facts;solve_range)) as [Seg3 Step3].
    set (e3:=extend e2 (id_active member) (ScalarBinding (Bits (Integer W1) (flag_value (v_active shape rows block member))))) in *.
    destruct (tracked_scalar base e3 _ ReturnExit [] (id_row_base member) (index_binary Mul) [id_row member;id_columns]
      memory _ (Bits Index (v_row_base shape block member)) Step3
      ltac:(apply Fresh;member_ids;lia)
      ltac:(rewrite !map_app;intros Member;apply in_app_or in Member as [M|M];[apply in_app_or in M as [M|M];
        [apply in_app_or in M as [M|M];[apply (Outside _ (or_intror (or_intror (or_intror eq_refl))) M)|cbn in M;member_ids;lia]|
        cbn in M;member_ids;lia]|cbn in M;member_ids;lia])
      ltac:(apply lookup_scalars_two;[unfold e3;rewrite extend_other by (member_ids;lia);unfold e2;apply extend_same|
        unfold e3,e2,e1;rewrite !extend_other by (member_ids;fixed_ids;lia);exact Columns])
      ltac:(pose proof (row_base_range member Below) as RB;unfold v_row_base;apply eval_index_multiply;facts;solve_range)) as [Seg4 Step4].
    set (e4:=extend e3 (id_row_base member) (ScalarBinding (Bits Index (v_row_base shape block member)))) in *.
    exists [None;None;None;None],e4,memory;split;[|split;[reflexivity|split;[split;[reflexivity|]|cbn;lia]]].
    + intros rest;unfold s_member_setup,s_constant,s_add,s_below,s_multiply;cbn [fold_right].
      change [None;None;None;None] with ([@None byte_access_event]++[None]++[None]++[None]).
      eapply segment_trans;[apply Seg1|];eapply segment_trans;[apply Seg2|];eapply segment_trans;[apply Seg3|];apply Seg4.
    + replace (fixed_assoc++flat_map member_assoc (done++[member])) with
        ((((A++[(id_member member,ScalarBinding (Bits Index (Z.of_nat member)))])++
          [(id_row member,ScalarBinding (Bits Index (v_row shape block member)))])++
          [(id_active member,ScalarBinding (Bits (Integer W1) (flag_value (v_active shape rows block member))))])++
          [(id_row_base member,ScalarBinding (Bits Index (v_row_base shape block member)))]);[exact Step4|].
      unfold A;rewrite flat_map_app;cbn [flat_map member_assoc];rewrite <-!app_assoc;reflexivity.
  - split;[reflexivity|rewrite app_nil_r;exact Binds].
  - exists steps,local;subst final;split;[exact Run|split;[|split;[exact Final|unfold s_members,s_chunks in *;rewrite ?length_seq in Length;lia]]].
    rewrite Events;clear Run Events Final Length;induction (s_members shape) as [|item items IH];[reflexivity|cbn;exact IH].
Qed.
Ltac all_ids := unfold id_input,id_output,id_rows,id_tile,id_zero,id_one,id_group,id_width,id_pitch,id_columns,id_initial,
  id_filler,id_lane,id_block,id_first,id_own_row,id_owner_lane,id_owner_active,id_owner,id_own_base,
  id_member,id_row,id_active,id_row_base,id_offset,id_column,id_global,id_cell_offset,id_tile_cell,id_first_value,
  id_scan_bound,id_branch,id_start,id_carry,id_last,id_next_start,id_more,id_next,id_j,id_acc,id_cell,id_x,id_sum,
  id_fetch,id_out_index,id_out_value,id_carried,id_result,id_next_index,id_next_value,s_pair in *.

(** Membership in tracked binding lists. *)
Ltac in_list := solve [cbn [In fixed_assoc member_assoc chunk_assoc pair_assoc];fixed_ids;repeat first [left;reflexivity|right]].
Ltac in_auto :=
  first [apply in_or_app;first [left;in_auto|right;in_auto]
        |in_list
        |apply in_flat_map;eexists;split;[|in_list];apply in_seq;cbn;lia
        |apply in_flat_map;eexists;split;[|in_list];apply in_prod;apply in_seq;cbn;lia].

Lemma not_in_fixed : forall id,(id<4 \/ 21<=id)%nat -> ~In id (map fst fixed_assoc).
Proof. intros id Range Member;apply fixed_assoc_ids in Member;lia. Qed.
Ltac out_auto :=
  repeat first [apply not_in_map_app|apply not_in_single;all_ids;lia|apply not_in_fixed;all_ids;lia
    |apply not_in_family;intros ? Inside;try apply in_seq in Inside;try (apply in_prod_iff in Inside as [Left Right];apply in_seq in Left;apply in_seq in Right);
      cbn [member_assoc chunk_assoc pair_assoc map fst In];all_ids;intros Hit;repeat destruct Hit as [Hit|Hit];try contradiction;nia].

(** Generic tracked prefix item runner over scalar code. *)
Theorem chunks_run : forall base env memory,
  binds_exactly base env (fixed_assoc++flat_map member_assoc (s_members shape)) -> (forall id,(4<=id<2000)%nat -> base id=None) ->
  exists steps local,code_run Index64 cfg context ReturnExit [] (flat_map (s_chunk_setup shape) (s_chunks shape)) env memory steps local memory /\
    run_events steps=[] /\
    binds_exactly base local ((fixed_assoc++flat_map member_assoc (s_members shape))++flat_map chunk_assoc (s_chunks shape)) /\
    (length steps<=2*K)%nat.
Proof.
  intros base env memory Binds Fresh.
  destruct (code_run_items_bounded nat Index64 cfg context ReturnExit [] (s_chunk_setup shape)
    (fun done local final=>final=memory /\ binds_exactly base local ((fixed_assoc++flat_map member_assoc (s_members shape))++flat_map chunk_assoc done))
    (fun _=>[]) 2%nat (s_chunks shape)) with (env:=env) (memory:=memory) as [steps [local [final [Run [Events [[Same Final] Length]]]]]].
  - intros done chunk after current current_memory Split [Memory Current];subst current_memory.
    destruct (split_seq_member K done after chunk Split) as [Below [Fresh_done Done_below]].
    set (A:=(fixed_assoc++flat_map member_assoc (s_members shape))++flat_map chunk_assoc done) in *.
    assert (Out_done:forall id,(id=id_offset chunk \/ id=id_column chunk) -> ~In id (map fst (flat_map chunk_assoc done))).
    { intros id Which;apply not_in_family;intros other Inside Hit;assert (other<>chunk) by (intros ->;contradiction).
      cbn in Hit;all_ids;destruct Which as [-> | ->];repeat destruct Hit as [Hit|Hit];try contradiction;lia. }
    destruct (chunk_values chunk Below) as [Offset_range [Offset_lane [Place_range Place]]].
    destruct (tracked_scalar base current A ReturnExit [] (id_offset chunk) (index_constant (v_offset_value shape chunk)) []
      memory [] (Bits Index (v_offset_value shape chunk)) Current ltac:(apply Fresh;all_ids;lia)
      ltac:(unfold A;apply not_in_map_app;[out_auto|apply Out_done;left;reflexivity]) eq_refl
      ltac:(apply eval_index_constant;rewrite modulus_big;lia)) as [Seg1 Step1].
    edestruct (tracked_scalar base _ _ ReturnExit [] (id_column chunk) (index_binary (s_step_code shape)) [id_offset chunk;id_lane]
      memory [Bits Index (v_offset_value shape chunk);Bits Index lane] (Bits Index (v_place shape lane chunk)) Step1) as [Seg2 Step2].
    { apply Fresh;all_ids;lia. }
    { apply not_in_map_app;[unfold A;apply not_in_map_app;[out_auto|apply Out_done;right;reflexivity]|out_auto]. }
    { unfold A in *;apply lookup_scalars_two;[eapply binds_exactly_lookup;[exact Step1|in_auto]|eapply binds_exactly_lookup;[exact Step1|in_auto]]. }
    { rewrite Place;unfold s_step_code;apply eval_index_step;[lia|lia|lia|exact Offset_lane]. }
    eexists [None;None],_,memory;split;[|split;[reflexivity|split;[split;[reflexivity|]|cbn;lia]]].
    + intros rest;unfold s_chunk_setup,s_constant,s_step,s_offset_value;cbn [fold_right].
      replace (if shape_reverse shape then shape_columns shape-1-32*Z.of_nat chunk else 32*Z.of_nat chunk) with (v_offset_value shape chunk)
        by reflexivity.
      change [None;None] with ([@None byte_access_event]++[None]);eapply segment_trans;[apply Seg1|apply Seg2].
    + replace ((fixed_assoc++flat_map member_assoc (s_members shape))++flat_map chunk_assoc (done++[chunk])) with
        ((A++[(id_offset chunk,ScalarBinding (Bits Index (v_offset_value shape chunk)))])++
          [(id_column chunk,ScalarBinding (Bits Index (v_place shape lane chunk)))]);[exact Step2|].
      unfold A;rewrite flat_map_app;cbn [flat_map chunk_assoc];rewrite <-!app_assoc;reflexivity.
  - split;[reflexivity|rewrite app_nil_r;exact Binds].
  - exists steps,local;subst final;split;[exact Run|split;[|split;[exact Final|unfold s_members,s_chunks in *;rewrite ?length_seq in Length;lia]]].
    rewrite Events;clear Run Events Final Length;induction (s_chunks shape) as [|item items IH];[reflexivity|cbn;exact IH].
Qed.

Definition prefix_scalar_assoc := (fixed_assoc++flat_map member_assoc (s_members shape))++flat_map chunk_assoc (s_chunks shape).

Theorem pairs_run : forall base env memory,
  binds_exactly base env prefix_scalar_assoc -> (forall id,(4<=id<2000)%nat -> base id=None) ->
  exists steps local,code_run Index64 cfg context ReturnExit [] (flat_map (s_pair_setup shape) (s_pairs shape)) env memory steps local memory /\
    run_events steps=[] /\ binds_exactly base local (prefix_scalar_assoc++flat_map pair_assoc (s_pairs shape)) /\
    (length steps<=3*length (s_pairs shape))%nat.
Proof.
  intros base env memory Binds Fresh.
  destruct (code_run_items_bounded (nat*nat) Index64 cfg context ReturnExit [] (s_pair_setup shape)
    (fun done local final=>final=memory /\ binds_exactly base local (prefix_scalar_assoc++flat_map pair_assoc done))
    (fun _=>[]) 3%nat (s_pairs shape)) with (env:=env) (memory:=memory) as [steps [local [final [Run [Events [[Same Final] Length]]]]]].
  - intros done pair after current current_memory Split [Memory Current];subst current_memory.
    destruct (split_pairs_member shape done after pair Split) as [Member_below [Chunk_below [Fresh_done Done_below]]].
    destruct pair as [member chunk];cbn [fst snd] in *.
    set (A:=prefix_scalar_assoc++flat_map pair_assoc done) in *.
    assert (Distinct:forall other,In other done -> s_pair shape other<>s_pair shape (member,chunk)).
    { intros other Hit Same;destruct (Done_below other Hit) as [Left Right].
      apply Fresh_done;rewrite <-(pair_index_injective shape other (member,chunk) Left Right Member_below Chunk_below Same);exact Hit. }
    assert (Out_done:forall id,(id=id_global (s_pair shape (member,chunk)) \/ id=id_cell_offset (s_pair shape (member,chunk)) \/
      id=id_tile_cell (s_pair shape (member,chunk))) -> ~In id (map fst (flat_map pair_assoc done))).
    { intros id Which;apply not_in_family;intros other Inside Hit;pose proof (Distinct other Inside) as Different.
      cbn in Hit;unfold id_global,id_cell_offset,id_tile_cell in *;destruct Which as [-> | [-> | ->]];
        repeat destruct Hit as [Hit|Hit];try contradiction;lia. }
    assert (Pair_range:(s_pair shape (member,chunk)<R*K)%nat) by (unfold s_pair;cbn;nia).
    edestruct (tracked_scalar base current A ReturnExit [] (id_global (s_pair shape (member,chunk))) (index_binary Add)
      [id_row_base member;id_column chunk] memory [Bits Index (v_row_base shape block member);Bits Index (v_place shape lane chunk)]
      (Bits Index (v_global shape block lane member chunk)) Current) as [Seg1 Step1].
    { apply Fresh;all_ids;lia. }
    { unfold A;apply not_in_map_app;[unfold prefix_scalar_assoc;out_auto|apply Out_done;left;reflexivity]. }
    { unfold A,prefix_scalar_assoc in *;apply lookup_scalars_two;eapply binds_exactly_lookup;(exact Current||in_auto). }
    { pose proof (row_base_range member Member_below) as [Base_low Base_high];rewrite width_value in Base_high;pose proof (chunk_values chunk Chunk_below) as [_ [_ [Place _]]].
      unfold v_global;apply eval_index_add;rewrite ?modulus_big;lia. }
    edestruct (tracked_scalar base _ _ ReturnExit [] (id_cell_offset (s_pair shape (member,chunk)))
      (index_constant (v_cell_offset shape member chunk)) [] memory [] (Bits Index (v_cell_offset shape member chunk)) Step1) as [Seg2 Step2].
    { apply Fresh;all_ids;lia. }
    { apply not_in_map_app;[unfold A;apply not_in_map_app;[unfold prefix_scalar_assoc;out_auto|apply Out_done;right;left;reflexivity]|out_auto]. }
    { reflexivity. }
    { pose proof (cell_offset_range member chunk Member_below Chunk_below);apply eval_index_constant;facts;solve_range. }
    edestruct (tracked_scalar base _ _ ReturnExit [] (id_tile_cell (s_pair shape (member,chunk))) (index_binary Add)
      [id_cell_offset (s_pair shape (member,chunk));id_lane] memory
      [Bits Index (v_cell_offset shape member chunk);Bits Index lane] (Bits Index (v_cell shape lane member chunk)) Step2) as [Seg3 Step3].
    { apply Fresh;all_ids;lia. }
    { apply not_in_map_app;[apply not_in_map_app;[unfold A;apply not_in_map_app;[unfold prefix_scalar_assoc;out_auto|
        apply Out_done;right;right;reflexivity]|out_auto]|out_auto]. }
    { unfold A,prefix_scalar_assoc in *;apply lookup_scalars_two;eapply binds_exactly_lookup;(exact Step2||in_auto). }
    { pose proof (cell_offset_range member chunk Member_below Chunk_below);unfold v_cell;apply eval_index_add;facts;solve_range. }
    eexists [None;None;None],_,memory;split;[|split;[reflexivity|split;[split;[reflexivity|]|cbn;lia]]].
    + intros rest;unfold s_pair_setup,s_constant,s_add;cbn [fold_right fst snd].
      change [None;None;None] with ([@None byte_access_event]++[None]++[None]).
      eapply segment_trans;[apply Seg1|];eapply segment_trans;[apply Seg2|apply Seg3].
    + match type of Step3 with binds_exactly _ _ ?L=>replace (prefix_scalar_assoc++flat_map pair_assoc (done++[(member,chunk)])) with L;[exact Step3|] end.
      unfold A;rewrite flat_map_app;cbn [flat_map pair_assoc fst snd];rewrite <-!app_assoc;reflexivity.
  - split;[reflexivity|rewrite app_nil_r;exact Binds].
  - exists steps,local;subst final;split;[exact Run|split;[|split;[exact Final|unfold s_members,s_chunks in *;rewrite ?length_seq in Length;lia]]].
    rewrite Events;clear Run Events Final Length;induction (s_pairs shape) as [|item items IH];[reflexivity|cbn;exact IH].
Qed.

(** ** First-tile loads *)
Variable input_descriptor:memref_descriptor.
Variable input_allocation:byte_allocation.
Variable input_bytes:Z->list Z.
Variable capacity:Z.
Hypothesis capacity_range:rows*C<=capacity.
Local Notation owner:=(execution_access_context context).
Definition input_value g:=flat_load_binding Index64 cfg (input_bytes g).
Definition input_event g:=access_event owner ReadAccess (view_allocation input_descriptor) input_allocation (4*g) Store32
  (flat_load_value Index64 cfg (input_bytes g)) (input_bytes g).
Definition first_binding (pair:nat*nat):=
  if v_active shape rows block (fst pair) then input_value (v_global shape block lane (fst pair) (snd pair))
  else FloatingBinding (FloatBits Binary32 0).
Definition first_assoc (pair:nat*nat):=[(id_first_value (s_pair shape pair),first_binding pair)].
Definition first_events (pair:nat*nat):=
  if v_active shape rows block (fst pair) then [input_event (v_global shape block lane (fst pair) (snd pair))] else [].

Lemma global_range : forall member chunk,(member<R)%nat -> (chunk<K)%nat -> v_active shape rows block member=true ->
  0<=v_global shape block lane member chunk<rows*C.
Proof.
  intros member chunk Member Chunk Active;unfold v_active in Active;apply Z.ltb_lt in Active.
  pose proof (row_base_range member Member) as [Base _];pose proof (chunk_values chunk Chunk) as [_ [_ [Place _]]].
  unfold v_global,v_row_base in *.
  assert (v_row shape block member+1<=rows) by lia.
  assert ((v_row shape block member+1)*C<=rows*C) by (apply Z.mul_le_mono_nonneg_r;lia).
  split;[lia|nia].
Qed.

Ltac in_list2 := solve [cbn [In fixed_assoc member_assoc chunk_assoc pair_assoc first_assoc];fixed_ids;repeat first [left;reflexivity|right]].
Ltac in_auto2 :=
  first [apply in_or_app;first [left;in_auto2|right;in_auto2]
        |in_list2
        |apply in_flat_map;eexists;split;[|in_list2];apply in_seq;cbn;lia
        |apply in_flat_map;eexists;split;[|in_list2];apply in_prod;apply in_seq;cbn;lia].
Ltac out_auto2 :=
  repeat first [apply not_in_map_app|apply not_in_single;all_ids;lia|apply not_in_fixed;all_ids;lia
    |apply not_in_family;intros ? Inside;try apply in_seq in Inside;try (apply in_prod_iff in Inside as [Left Right];apply in_seq in Left;apply in_seq in Right);
      cbn [member_assoc chunk_assoc pair_assoc first_assoc map fst In];all_ids;intros Hit;repeat destruct Hit as [Hit|Hit];try contradiction;nia].

Definition prefix_index_assoc:=prefix_scalar_assoc++flat_map pair_assoc (s_pairs shape).

Theorem first_loads_run : forall base env memory,
  binds_exactly base env prefix_index_assoc -> (forall id,(4<=id<2000)%nat -> base id=None) ->
  base id_input=Some (FloatingMemrefBinding Binary32 input_descriptor) ->
  view_ready Index64 cfg owner ReadAccess memory input_descriptor capacity input_allocation ->
  (forall g,0<=g<rows*C -> read_bytes (allocation_cells input_allocation) (4*g) 4=Returned (input_bytes g)) ->
  exists steps local,code_run Index64 cfg context ReturnExit [] (map (s_first_load shape) (s_pairs shape)) env memory steps local memory /\
    run_events steps=flat_map first_events (s_pairs shape) /\
    binds_exactly base local (prefix_index_assoc++flat_map first_assoc (s_pairs shape)) /\
    (length steps<=3*length (s_pairs shape))%nat.
Proof.
  intros base env memory Binds Fresh Input Ready Bytes;rewrite map_as_flat_map.
  destruct (code_run_items_bounded (nat*nat) Index64 cfg context ReturnExit [] (fun pair=>[s_first_load shape pair])
    (fun done local final=>final=memory /\ binds_exactly base local (prefix_index_assoc++flat_map first_assoc done))
    first_events 3%nat (s_pairs shape)) with (env:=env) (memory:=memory) as [steps [local [final [Run [Events [[Same Final] Length]]]]]].
  - intros done pair after current current_memory Split [Memory Current];subst current_memory.
    destruct (split_pairs_member shape done after pair Split) as [Member_below [Chunk_below [Fresh_done Done_below]]].
    destruct pair as [member chunk];cbn [fst snd] in *.
    set (A:=prefix_index_assoc++flat_map first_assoc done) in *.
    assert (Distinct:forall other,In other done -> s_pair shape other<>s_pair shape (member,chunk)).
    { intros other Hit Same;destruct (Done_below other Hit) as [Left Right].
      apply Fresh_done;rewrite <-(pair_index_injective shape other (member,chunk) Left Right Member_below Chunk_below Same);exact Hit. }
    assert (Pair_small:(s_pair shape (member,chunk)<64)%nat) by (unfold s_pair;cbn;nia).
    assert (Out_result:~In (id_first_value (s_pair shape (member,chunk))) (map fst A)).
    { unfold A,prefix_index_assoc,prefix_scalar_assoc;apply not_in_map_app;[out_auto2|].
      apply not_in_family;intros other Inside Hit;pose proof (Distinct other Inside) as Different.
      cbn [first_assoc map fst In] in Hit;unfold id_first_value in *;destruct Hit as [Hit|[]];lia. }
    assert (Result_fresh:current (id_first_value (s_pair shape (member,chunk)))=None)
      by (eapply binds_exactly_fresh;[exact Current|apply Fresh;all_ids;lia|exact Out_result]).
    assert (Active:current (id_active member)=Some (ScalarBinding (Bits (Integer W1) (flag_value (v_active shape rows block member)))))
      by (eapply binds_exactly_lookup;[exact Current|unfold A,prefix_index_assoc,prefix_scalar_assoc;in_auto2]).
    destruct (v_active shape rows block member) eqn:Is_active.
    + pose proof (global_range member chunk Member_below Chunk_below Is_active) as Range.
      set (g:=v_global shape block lane member chunk) in *.
      assert (View:current id_input=Some (FloatingMemrefBinding Binary32 input_descriptor)).
      { rewrite (binds_exactly_base _ _ _ _ Current);[exact Input|unfold A,prefix_index_assoc,prefix_scalar_assoc;out_auto2]. }
      assert (Index:current (id_global (s_pair shape (member,chunk)))=Some (ScalarBinding (Bits Index g)))
        by (eapply binds_exactly_lookup;[exact Current|apply in_or_app;left;apply in_or_app;right;apply in_flat_map;exists (member,chunk);split;[unfold s_pairs;apply in_prod;apply in_seq;lia|left;reflexivity]]).
      assert (Branch_fresh:current id_branch=None)
        by (eapply binds_exactly_fresh;[exact Current|apply Fresh;all_ids;lia|unfold A,prefix_index_assoc,prefix_scalar_assoc;out_auto2]).
      pose proof (segment_flat_load Index64 cfg context YieldExit [f32_type] id_branch id_input (id_global (s_pair shape (member,chunk)))
        (RegionEnd YieldExit [id_branch]) current memory input_descriptor capacity input_allocation g (input_bytes g)
        (extend current id_branch (input_value g)) checked Ready (conj (proj1 Range) (Z.lt_le_trans _ _ _ (proj2 Range) capacity_range)) View Index (Bytes g Range) (bind_fresh_extend _ _ _ Branch_fresh))
        as Load.
      exists (None::[Some (input_event g)]++[None]),(extend current (id_first_value (s_pair shape (member,chunk))) (input_value g)),memory;
        split;[|split;[|split;[split;[reflexivity|]|cbn;lia]]].
      * intros rest;unfold s_first_load;cbn [fold_right fst snd].
        eapply segment_choice;[exact checked|exact Active|exact Load|apply extend_same|apply floating_check_bits,normalized_word_valid|exact Result_fresh].
      * unfold first_events;cbn [fst snd];rewrite Is_active;reflexivity.
      * replace (prefix_index_assoc++flat_map first_assoc (done++[(member,chunk)])) with (A++first_assoc (member,chunk))
          by (unfold A;rewrite flat_map_app;cbn [flat_map];rewrite app_nil_r,<-app_assoc;reflexivity).
        unfold first_assoc,first_binding;cbn [fst snd];rewrite Is_active;apply binds_exactly_extend;[exact Current|exact Out_result].
    + assert (Filler:current id_filler=Some (FloatingBinding (FloatBits Binary32 0)))
        by (eapply binds_exactly_lookup;[exact Current|unfold A,prefix_index_assoc,prefix_scalar_assoc;in_auto2]).
      exists (None::[]++[None]),(extend current (id_first_value (s_pair shape (member,chunk))) (FloatingBinding (FloatBits Binary32 0))),memory;
        split;[|split;[|split;[split;[reflexivity|]|cbn;lia]]].
      * intros rest;unfold s_first_load;cbn [fold_right fst snd].
        eapply segment_choice with (flag:=false);[exact checked|exact Active|apply segment_refl|exact Filler|reflexivity|exact Result_fresh].
      * unfold first_events;cbn [fst snd];rewrite Is_active;reflexivity.
      * replace (prefix_index_assoc++flat_map first_assoc (done++[(member,chunk)])) with (A++first_assoc (member,chunk))
          by (unfold A;rewrite flat_map_app;cbn [flat_map];rewrite app_nil_r,<-app_assoc;reflexivity).
        unfold first_assoc,first_binding;cbn [fst snd];rewrite Is_active;apply binds_exactly_extend;[exact Current|exact Out_result].
  - split;[reflexivity|rewrite app_nil_r;exact Binds].
  - exists steps,local;subst final;split;[exact Run|split;[exact Events|split;[exact Final|exact Length]]].
Qed.

(** ** What the prefix binds *)
Definition prefix_key key := (4<=key<21 \/ 60<=key<124 \/ 150<=key<166 \/ 200<=key<456)%nat.
Lemma prefix_keys : forall key,In key (map fst (prefix_index_assoc++flat_map first_assoc (s_pairs shape))) -> prefix_key key.
Proof.
  intros key Member;unfold prefix_index_assoc,prefix_scalar_assoc in Member;rewrite !map_app in Member.
  repeat (apply in_app_or in Member as [Member|Member]).
  - apply fixed_assoc_ids in Member;unfold prefix_key;lia.
  - destruct (flat_map_ids _ _ _ _ Member) as [member [Inside Found]];unfold s_members in Inside;apply in_seq in Inside.
    cbn in Found;member_ids;unfold prefix_key;repeat destruct Found as [<-|Found];try contradiction;lia.
  - destruct (flat_map_ids _ _ _ _ Member) as [chunk [Inside Found]];unfold s_chunks in Inside;apply in_seq in Inside.
    cbn in Found;unfold id_offset,id_column,prefix_key in *;repeat destruct Found as [<-|Found];try contradiction;lia.
  - destruct (flat_map_ids _ _ _ _ Member) as [[member chunk] [Inside Found]];unfold s_pairs,s_members,s_chunks in Inside.
    apply in_prod_iff in Inside as [M Kk];apply in_seq in M;apply in_seq in Kk.
    assert (s_pair shape (member,chunk)<64)%nat by (unfold s_pair;cbn;nia).
    cbn [pair_assoc map fst In] in Found;unfold id_global,id_cell_offset,id_tile_cell,prefix_key in *;
      repeat destruct Found as [<-|Found];try contradiction;lia.
  - destruct (flat_map_ids _ _ _ _ Member) as [[member chunk] [Inside Found]];unfold s_pairs,s_members,s_chunks in Inside.
    apply in_prod_iff in Inside as [M Kk];apply in_seq in M;apply in_seq in Kk.
    assert (s_pair shape (member,chunk)<64)%nat by (unfold s_pair;cbn;nia).
    cbn [first_assoc map fst In] in Found;unfold id_first_value,prefix_key in *;destruct Found as [<-|[]];lia.
Qed.

Theorem prefix_lookups : forall base env,binds_exactly base env (prefix_index_assoc++flat_map first_assoc (s_pairs shape)) ->
  env id_width=index_value W /\ env id_columns=index_value C /\ env id_zero=index_value 0 /\ env id_one=index_value 1 /\
  env id_initial=Some (FloatingBinding (FloatBits Binary32 (shape_initial_bits shape))) /\
  env id_owner=flag_binding (v_owner shape rows block lane) /\ env id_own_base=index_value (lane*P) /\
  env id_scan_bound=index_value (v_scan_bound shape rows block lane) /\
  (forall member,(member<R)%nat -> env (id_active member)=flag_binding (v_active shape rows block member)) /\
  (forall member chunk,(member<R)%nat -> (chunk<K)%nat ->
    env (id_global (s_pair shape (member,chunk)))=index_value (v_global shape block lane member chunk) /\
    env (id_tile_cell (s_pair shape (member,chunk)))=index_value (v_cell shape lane member chunk) /\
    env (id_first_value (s_pair shape (member,chunk)))=Some (first_binding (member,chunk))) /\
  (forall id,~prefix_key id -> env id=base id).
Proof.
  intros base env Binds.
  assert (Look:forall id value,In (id,value) (prefix_index_assoc++flat_map first_assoc (s_pairs shape)) -> env id=Some value)
    by (intros;eapply binds_exactly_lookup;eassumption).
  unfold prefix_index_assoc,prefix_scalar_assoc in Look.
  split;[apply Look;in_auto2|];split;[apply Look;in_auto2|];split;[apply Look;in_auto2|];split;[apply Look;in_auto2|].
  split;[apply Look;in_auto2|];split;[apply Look;in_auto2|];split;[apply Look;in_auto2|];split;[apply Look;in_auto2|].
  split;[intros member Member;apply Look;apply in_or_app;left;apply in_or_app;left;apply in_or_app;left;
    apply in_or_app;right;apply in_flat_map;exists member;split;[unfold s_members;apply in_seq;lia|cbn;right;right;left;reflexivity]|].
  split.
  - intros member chunk Member Chunk;assert (Pair:In (member,chunk) (s_pairs shape))
      by (unfold s_pairs,s_members,s_chunks;apply in_prod;apply in_seq;lia).
    split;[|split].
    + apply Look;apply in_or_app;left;apply in_or_app;right;apply in_flat_map;exists (member,chunk);split;[exact Pair|left;reflexivity].
    + apply Look;apply in_or_app;left;apply in_or_app;right;apply in_flat_map;exists (member,chunk);split;[exact Pair|right;right;left;reflexivity].
    + apply Look;apply in_or_app;right;apply in_flat_map;exists (member,chunk);split;[exact Pair|left;reflexivity].
  - intros id Out;apply (binds_exactly_base _ _ _ _ Binds);intros Hit;exact (Out (prefix_keys id Hit)).
Qed.

Definition prefix_bound:=(17+4*R+2*K+6*length (s_pairs shape))%nat.
Lemma prefix_split : s_base_prefix shape=firstn 17 (s_base_prefix shape)++flat_map s_member_setup (s_members shape)++
  flat_map (s_chunk_setup shape) (s_chunks shape)++flat_map (s_pair_setup shape) (s_pairs shape)++map (s_first_load shape) (s_pairs shape).
Proof. reflexivity. Qed.

Theorem prefix_run : forall env memory,
  env id_rows=index_value rows -> (forall id,(4<=id<2000)%nat -> env id=None) ->
  env id_input=Some (FloatingMemrefBinding Binary32 input_descriptor) ->
  view_ready Index64 cfg owner ReadAccess memory input_descriptor capacity input_allocation ->
  (forall g,0<=g<rows*C -> read_bytes (allocation_cells input_allocation) (4*g) 4=Returned (input_bytes g)) ->
  exists steps local,code_run Index64 cfg context ReturnExit [] (s_base_prefix shape) env memory steps local memory /\
    run_events steps=flat_map first_events (s_pairs shape) /\
    binds_exactly env local (prefix_index_assoc++flat_map first_assoc (s_pairs shape)) /\ (length steps<=prefix_bound)%nat.
Proof.
  intros env memory Rows Fresh Input Ready Bytes.
  destruct (fixed_run env memory Rows Fresh) as [s1 [e1 [Run1 [Ev1 [B1 L1]]]]].
  destruct (members_run env e1 memory B1 Fresh Rows) as [s2 [e2 [Run2 [Ev2 [B2 L2]]]]].
  destruct (chunks_run env e2 memory B2 Fresh) as [s3 [e3 [Run3 [Ev3 [B3 L3]]]]].
  destruct (pairs_run env e3 memory B3 Fresh) as [s4 [e4 [Run4 [Ev4 [B4 L4]]]]].
  destruct (first_loads_run env e4 memory B4 Fresh Input Ready Bytes) as [s5 [e5 [Run5 [Ev5 [B5 L5]]]]].
  exists (s1++s2++s3++s4++s5),e5;split;[|split;[|split;[exact B5|]]].
  - rewrite prefix_split;eapply code_run_app;[exact Run1|eapply code_run_app;[exact Run2|eapply code_run_app;[exact Run3|
      eapply code_run_app;[exact Run4|exact Run5]]]].
  - rewrite !run_events_app,Ev1,Ev2,Ev3,Ev4,Ev5;reflexivity.
  - rewrite !length_app;unfold prefix_bound;lia.
Qed.
End Prefix.
