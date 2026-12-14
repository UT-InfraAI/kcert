(** * The staged candidate's copy-out phase.
    After the scan barrier every thread reads, for each active member row and
    chunk, its own tile cell and stores it to the output element of that row and
    column. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingOps
  ExecutionOutcome RuntimeTypes RuntimeBinding Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps ViewAccess WordMemory.
From Kcert.Forms.row_scan_stage Require Import StagedNormalized StagedStructured StagedSteps StagedThread StagedControl StagedValues
  StagedPrefix StagedTile StagedScan.
Import ListNotations.
Open Scope Z_scope.

Section Out.
Variable shape:staged_shape.
Local Notation R:=(shape_rows_per_block shape).
Local Notation K:=(shape_chunks shape).
Local Notation C:=(shape_columns shape).
Local Notation W:=(s_width shape).
Local Notation P:=(s_pitch shape).
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis checked:check_execution_context Index64 context=Returned tt.
Local Notation owner:=(execution_access_context context).
Variable rows block lane:Z.
Hypothesis lane_range:0<=lane<32.
Hypothesis members_range:(1<=R<=16)%nat.
Hypothesis chunks_range:(1<=K<=8)%nat.
Variables (tile:memref_descriptor) (tile_domain:memory_domain) (tile_base:Z).
Variables (output:memref_descriptor) (output_domain:memory_domain) (output_base:Z).
Variable start:Z.
Variable capacity:Z.
Hypothesis capacity_range:rows*C<=capacity.
Variable value:nat->nat->Z.
Hypothesis value_ok:forall member chunk,raw_ok (value member chunk).

Definition output_store position raw :=
  word_event owner WriteAccess (view_allocation output) output_domain output_base position (Bits (Integer W32) raw)
    (flat_store_bytes cfg raw).
Definition out_chunk_events member chunk :=
  [tile_load cfg context tile tile_domain tile_base (v_cell shape lane member chunk) (value member chunk);
   output_store (v_at shape block lane member chunk start) (value member chunk)].
Definition out_member_events member :=
  if v_active shape rows block member then flat_map (out_chunk_events member) (s_chunks shape) else [].
Definition out_events := flat_map out_member_events (s_members shape).

Record out_env (env:runtime_environment) : Prop := {
  oe_start:env id_start=index_value start;
  oe_tile:env id_tile=Some (FloatingMemrefBinding Binary32 tile);
  oe_output:env id_output=Some (FloatingMemrefBinding Binary32 output);
  oe_active:forall member,(member<R)%nat -> env (id_active member)=flag_binding (v_active shape rows block member);
  oe_global:forall member chunk,(member<R)%nat -> (chunk<K)%nat ->
    env (id_global (s_pair shape (member,chunk)))=index_value (v_global shape block lane member chunk);
  oe_cell:forall member chunk,(member<R)%nat -> (chunk<K)%nat ->
    env (id_tile_cell (s_pair shape (member,chunk)))=index_value (v_cell shape lane member chunk);
  oe_fresh:forall id,(170<=id<186)%nat -> env id=None;
}.
Definition out_memory memory :=
  view_at Index64 cfg owner ReadAccess memory tile (Z.of_nat R*P) tile_domain tile_base /\
  view_at Index64 cfg owner WriteAccess memory output capacity output_domain output_base /\
  (forall member chunk,(member<R)%nat -> (chunk<K)%nat -> v_active shape rows block member=true ->
    word_at memory (view_allocation tile) (v_cell shape lane member chunk) (flat_store_bytes cfg (value member chunk))).
Hypothesis output_range:forall member chunk,(member<R)%nat -> (chunk<K)%nat -> v_active shape rows block member=true ->
  0<=v_at shape block lane member chunk start<rows*C.
Hypothesis start_range:0<=start /\ start+(2^62)<2^64.
Hypothesis global_small:forall member chunk,(member<R)%nat -> (chunk<K)%nat -> 0<=v_global shape block lane member chunk<2^62.

Ltac out_ids := unfold id_out_index,id_out_value,id_start,id_tile,id_output,id_active,id_global,id_tile_cell in *.

Hypothesis tile_output_distinct:view_allocation tile<>view_allocation output.

Definition out_assoc member chunk :=
  [(id_out_index chunk,ScalarBinding (Bits Index (v_at shape block lane member chunk start)));
   (id_out_value chunk,fb (value member chunk))].
Definition out_code member chunk := let p:=s_pair shape (member,chunk) in [
  s_step shape (id_out_index chunk) (id_global p) id_start;LoadInstruction (id_out_value chunk) id_tile [id_tile_cell p];
  StoreInstruction id_output (id_out_value chunk) [id_out_index chunk]].

Lemma out_tracked : forall base env assoc expected types result op operands memory arguments outcome,
  binds_exactly base env assoc -> base result=None -> ~In result (map fst assoc) ->
  lookup_scalars env operands=Returned arguments -> eval_scalar Index64 op arguments=Returned outcome ->
  (forall rest,segment_run Index64 cfg context expected types (RegionDo (ScalarInstruction result op operands) rest) env memory
    [None] rest (extend env result (ScalarBinding outcome)) memory) /\
  binds_exactly base (extend env result (ScalarBinding outcome)) (assoc++[(result,ScalarBinding outcome)]).
Proof.
  intros base env assoc expected types result op operands memory arguments outcome Binds Base Out Lookup Eval.
  split;[|apply binds_exactly_extend;assumption];intros rest.
  eapply (segment_scalar cfg context checked);[exact Lookup|exact Eval|apply bind_fresh_extend].
  exact (binds_exactly_fresh _ _ _ _ Binds Base Out).
Qed.

Theorem out_member_branch : forall env memory member,(member<R)%nat -> v_active shape rows block member=true ->
  out_env env -> out_memory memory ->
  exists steps local final_memory,
    code_run Index64 cfg context YieldExit [] (flat_map (out_code member) (s_chunks shape)) env memory steps local final_memory /\
    run_events steps=flat_map (out_chunk_events member) (s_chunks shape) /\ memory_headers_equal memory final_memory /\
    (forall position bytes,word_at memory (view_allocation tile) position bytes -> word_at final_memory (view_allocation tile) position bytes) /\
    (length steps<=3*K)%nat.
Proof.
  intros env memory member Member Active Env [Read [Write Cells]].
  destruct (code_run_items_bounded nat Index64 cfg context YieldExit [] (out_code member)
    (fun done local current=>binds_exactly env local (flat_map (out_assoc member) done) /\ memory_headers_equal memory current /\
      forall position bytes,word_at memory (view_allocation tile) position bytes -> word_at current (view_allocation tile) position bytes)
    (out_chunk_events member) 3%nat (s_chunks shape)) with (env:=env) (memory:=memory)
    as [steps [local [final [Run [Events [[_ [Headers Kept]] Length]]]]]].
  - intros done chunk after current current_memory Split [Current [Same Words]].
    destruct (split_seq_member K done after chunk Split) as [Chunk [Fresh_done Done_below]].
    pose proof (global_small member chunk Member Chunk) as [G_low G_high].
    pose proof (output_range member chunk Member Chunk Active) as Out_range.
    pose proof (cell_range shape lane lane_range members_range chunks_range member chunk Member Chunk) as Cell_range.
    set (p:=s_pair shape (member,chunk)) in *.
    set (g:=v_global shape block lane member chunk) in *.
    set (q:=v_at shape block lane member chunk start) in *.
    assert (Q:q=if shape_reverse shape then g-start else g+start) by (unfold q,g;apply v_at_step).
    set (A:=flat_map (out_assoc member) done) in *.
    assert (Keys:forall key,In key (map fst A) -> (170<=key<186)%nat /\ key<>id_out_index chunk /\ key<>id_out_value chunk).
    { intros key Hit;destruct (flat_map_ids _ _ _ _ Hit) as [other [Inside Found]];pose proof (Done_below other Inside).
      assert (other<>chunk) by (intros ->;contradiction).
      cbn in Found;out_ids;destruct Found as [<-|[<-|[]]];lia. }
    assert (Look:forall id,~(170<=id<186)%nat -> current id=env id).
    { intros id Out;apply (binds_exactly_base _ _ _ _ Current);intros Hit;apply Out;exact (proj1 (Keys id Hit)). }
    destruct (out_tracked env current A YieldExit [] (id_out_index chunk) (index_binary (s_step_code shape)) [id_global p;id_start] current_memory
      [Bits Index g;Bits Index start] (Bits Index q) Current ltac:(apply (oe_fresh _ Env);out_ids;lia)
      ltac:(intros Hit;exact (proj1 (proj2 (Keys _ Hit)) eq_refl))
      ltac:(apply lookup_scalars_two;[rewrite Look by (out_ids;unfold p,s_pair;cbn;nia);exact (oe_global _ Env member chunk Member Chunk)|
        rewrite Look by (out_ids;lia);exact (oe_start _ Env)])
      ltac:(rewrite Q;unfold s_step_code;apply eval_index_step;[lia|lia|lia|intros Reverse;rewrite Reverse in Q;lia])) as [Seg1 Bind1].
    set (e1:=extend current (id_out_index chunk) (ScalarBinding (Bits Index q))) in *.
    assert (Value_fresh:e1 (id_out_value chunk)=None).
    { unfold e1;rewrite extend_other by (out_ids;lia);eapply binds_exactly_fresh;[exact Current|apply (oe_fresh _ Env);out_ids;lia|].
      intros Hit;exact (proj2 (proj2 (Keys _ Hit)) eq_refl). }
    assert (Tile1:e1 id_tile=Some (FloatingMemrefBinding Binary32 tile))
      by (unfold e1;rewrite extend_other by (out_ids;lia);rewrite Look by (out_ids;lia);exact (oe_tile _ Env)).
    assert (Cell1:e1 (id_tile_cell p)=Some (ScalarBinding (Bits Index (v_cell shape lane member chunk)))).
    { unfold e1;rewrite extend_other by (out_ids;unfold p,s_pair;cbn;nia);rewrite Look by (out_ids;unfold p,s_pair;cbn;nia).
      exact (oe_cell _ Env member chunk Member Chunk). }
    destruct (load_stored_raw cfg (value member chunk) (value_ok member chunk)) as [Loaded Loaded_value].
    set (e2:=extend e1 (id_out_value chunk) (fb (value member chunk))) in *.
    assert (Output2:e2 id_output=Some (FloatingMemrefBinding Binary32 output))
      by (unfold e2,e1;rewrite !extend_other by (out_ids;lia);rewrite Look by (out_ids;lia);exact (oe_output _ Env)).
    assert (Index2:e2 (id_out_index chunk)=Some (ScalarBinding (Bits Index q)))
      by (unfold e2;rewrite extend_other by (out_ids;lia);unfold e1;apply extend_same).
    exists ([None]++[Some (tile_load cfg context tile tile_domain tile_base (v_cell shape lane member chunk) (value member chunk))]++
      [Some (output_store q (value member chunk))]),e2,
      (store_word current_memory (view_allocation output) q (flat_store_bytes cfg (value member chunk))).
    split;[|split;[reflexivity|split;[split;[|split]|cbn;lia]]].
    + intros rest;unfold out_code;fold p;cbn [fold_right].
      eapply segment_trans;[apply Seg1|].
      pose proof (segment_word_load cfg context checked YieldExit [] (id_out_value chunk) id_tile (id_tile_cell p)
        (RegionDo (StoreInstruction id_output (id_out_value chunk) [id_out_index chunk]) rest)
        e1 current_memory tile (Z.of_nat R*P) tile_domain tile_base (v_cell shape lane member chunk)
        (flat_store_bytes cfg (value member chunk))
        (extend e1 (id_out_value chunk) (flat_load_binding Index64 cfg (flat_store_bytes cfg (value member chunk))))
        (view_at_headers _ _ _ _ _ _ _ _ _ _ Read Same) Cell_range Tile1 Cell1 (Words _ _ (Cells member chunk Member Chunk Active)) (bind_fresh_extend _ _ _ Value_fresh))
        as Load.
      rewrite Loaded,Loaded_value in Load;change (extend e1 (id_out_value chunk) (fb (value member chunk))) with e2 in Load.
      eapply segment_trans;[exact Load|].
      exact (segment_word_store cfg context checked YieldExit [] id_output (id_out_value chunk) (id_out_index chunk)
        rest e2 current_memory output capacity output_domain output_base q
        (value member chunk) (view_at_headers _ _ _ _ _ _ _ _ _ _ Write Same) (conj (proj1 Out_range) (Z.lt_le_trans _ _ _ (proj2 Out_range) capacity_range)) (value_ok member chunk) Output2 Index2
        (extend_same _ _ _)).
    + replace (flat_map (out_assoc member) (done++[chunk])) with ((A++[(id_out_index chunk,ScalarBinding (Bits Index q))])++
        [(id_out_value chunk,fb (value member chunk))]) by (unfold A;rewrite flat_map_app;cbn [flat_map out_assoc app];rewrite ?app_nil_r,<-app_assoc;reflexivity).
      apply binds_exactly_extend;[exact Bind1|].
      apply not_in_map_app;[intros Hit;exact (proj2 (proj2 (Keys _ Hit)) eq_refl)|apply not_in_single;out_ids;lia].
    + eapply headers_trans;[exact Same|apply store_word_headers].
    + intros position bytes Other;apply word_at_store_other;[apply store_bytes_shape|left;intros E;apply tile_output_distinct;exact E|].
      apply Words;exact Other.
  - split;[apply binds_exactly_nil|split;[apply headers_refl|exact (fun position bytes Word=>Word)]].
  - exists steps,local,final;split;[exact Run|split;[exact Events|split;[exact Headers|split;[exact Kept|unfold s_chunks in Length;rewrite length_seq in Length;lia]]]].
Qed.

Theorem out_run : forall env memory,out_env env -> out_memory memory ->
  exists steps final_memory,code_run Index64 cfg context YieldExit (s_tile_types shape) (s_phase_out shape) env memory steps env final_memory /\
    run_events steps=out_events /\ memory_headers_equal memory final_memory /\ (length steps<=(3*K+2)*R)%nat.
Proof.
  intros env memory Env Memory.
  destruct (code_run_items_bounded nat Index64 cfg context YieldExit (s_tile_types shape) (fun member=>[s_copy_out shape member])
    (fun _ local current=>local=env /\ memory_headers_equal memory current /\
      forall position bytes,word_at memory (view_allocation tile) position bytes -> word_at current (view_allocation tile) position bytes)
    out_member_events (3*K+2)%nat (s_members shape)) with (env:=env) (memory:=memory)
    as [steps [local [final [Run [Events [[Same [Headers _]] Length]]]]]].
  - intros done member after current current_memory Split [-> [Current Kept]].
    destruct (split_seq_member R done after member Split) as [Member [_ _]].
    destruct Memory as [Read [Write Cells]].
    assert (Now:out_memory current_memory).
    { split;[exact (view_at_headers _ _ _ _ _ _ _ _ _ _ Read Current)|split;[exact (view_at_headers _ _ _ _ _ _ _ _ _ _ Write Current)|]].
      intros m k M Kk A;apply Kept,Cells;assumption. }
    destruct (v_active shape rows block member) eqn:Active.
    + destruct (out_member_branch env current_memory member Member Active Env Now) as [steps [local [final [Run [Events [Headers [Kept2 Length]]]]]]].
      exists (None::steps++[None]),env,final;split;[|split;[|split;[split;[reflexivity|split;[eapply headers_trans;eassumption|]]|]]].
      * apply code_run_single;intros rest;unfold s_copy_out.
        eapply segment_guard;[exact checked|rewrite (oe_active _ Env member Member),Active;reflexivity|].
        exact (Run (RegionEnd YieldExit [])).
      * replace (None::steps++[None]) with ([None]++steps++[None]) by reflexivity.
        rewrite !run_events_app,Events;cbn [run_events flat_map observation_list app];rewrite app_nil_r.
        unfold out_member_events;rewrite Active;reflexivity.
      * intros position bytes Word;apply Kept2,Kept,Word.
      * cbn [length];rewrite length_app;cbn [length];lia.
    + exists [None;None],env,current_memory;split;[|split;[|split;[split;[reflexivity|split;[exact Current|exact Kept]]|cbn;lia]]].
      * apply code_run_single;intros rest;unfold s_copy_out.
        change [@None byte_access_event;None] with (@None byte_access_event::[]++[None]).
        eapply segment_guard with (flag:=false);[exact checked|rewrite (oe_active _ Env member Member),Active;reflexivity|apply segment_refl].
      * unfold out_member_events;rewrite Active;reflexivity.
  - split;[reflexivity|split;[apply headers_refl|exact (fun position bytes Word=>Word)]].
  - subst local;exists steps,final;split;[unfold s_phase_out;rewrite map_as_flat_map;exact Run|].
    split;[exact Events|split;[exact Headers|unfold s_members in Length;rewrite length_seq in Length;lia]].
Qed.
End Out.
