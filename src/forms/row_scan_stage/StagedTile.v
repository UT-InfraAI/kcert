(** * The staged candidate's tile iterations: shared values and the copy phase.
    In tile [t] a thread carries, for each active member row and chunk, the input
    element at column [t*W+32*chunk+lane], and for a masked scan, for each word
    chunk, the mask word at word column [t*W/4+32*chunk+lane]. The copy phase
    stores those values in the workgroup tiles at the member's padded rows. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingOps ExecutionOutcome RuntimeTypes
  RuntimeBinding Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps ViewAccess WordMemory.
From Kcert.Forms.row_scan_stage Require Import StagedNormalized StagedStructured StagedSteps StagedThread StagedControl StagedValues
  StagedPrefix.
Import ListNotations.
Open Scope Z_scope.

Lemma headers_trans : forall first second third,
  memory_headers_equal first second -> memory_headers_equal second third -> memory_headers_equal first third.
Proof. intros first second third A B id;rewrite A;apply B. Qed.
Lemma headers_refl : forall memory,memory_headers_equal memory memory.
Proof. intros memory id;reflexivity. Qed.

Section Tile.
Variable shape:staged_shape.
Local Notation R:=(shape_rows_per_block shape).
Local Notation K:=(shape_chunks shape).
Local Notation C:=(shape_columns shape).
Local Notation W:=(s_width shape).
Local Notation P:=(s_pitch shape).
Local Notation MP:=(s_mpitch shape).
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis checked:check_execution_context Index64 context=Returned tt.
Local Notation owner:=(execution_access_context context).
Variable rows block lane:Z.
Hypothesis lane_range:0<=lane<32.
Hypothesis members_range:(1<=R<=16)%nat.
Hypothesis chunks_range:(1<=K<=8)%nat.
Variable input_raw:Z->Z.
Hypothesis inputs_ok:forall g,raw_ok (input_raw g).
Variables (tile:memref_descriptor) (tile_domain:memory_domain) (tile_base:Z).
(** A masked scan's word tile and the mask words it stages. *)
Variables (mtile:memref_descriptor) (mtile_domain:memory_domain) (mtile_base:Z).
Variable mask_raw:Z->Z.
Hypothesis masks_ok:forall q,raw_ok (mask_raw q).

Definition tile_word mode position value bytes :=
  word_event owner mode (view_allocation tile) tile_domain tile_base position value bytes.
Definition tile_store position raw := tile_word WriteAccess position (Bits (Integer W32) raw) (flat_store_bytes cfg raw).
Definition tile_load position raw := tile_word ReadAccess position (Bits (Integer W32) raw) (flat_store_bytes cfg raw).
Definition mtile_word mode position raw :=
  word_event owner mode (view_allocation mtile) mtile_domain mtile_base position (Bits (Integer W32) raw) (flat_store_bytes cfg raw).

Definition tile_offset (t:nat) := Z.of_nat t*W.
Definition tile_woffset (t:nat) := Z.of_nat t*(8*Z.of_nat K).
Definition carried_raw (t:nat) (pair:nat*nat) :=
  if v_active shape rows block (fst pair) then input_raw (v_at shape block lane (fst pair) (snd pair) (tile_offset t)) else 0.
Lemma carried_ok : forall t pair,raw_ok (carried_raw t pair).
Proof. intros t pair;unfold carried_raw;destruct (v_active _ _ _ _);[apply inputs_ok|unfold raw_ok;lia]. Qed.
Definition wcarried_raw (t:nat) (pair:nat*nat) :=
  if v_active shape rows block (fst pair) then mask_raw (v_wglobal shape block lane (fst pair) (snd pair)+tile_woffset t) else 0.
Lemma wcarried_ok : forall t pair,raw_ok (wcarried_raw t pair).
Proof. intros t pair;unfold wcarried_raw;destruct (v_active _ _ _ _);[apply masks_ok|unfold raw_ok;lia]. Qed.

Definition copy_word_events t member :=
  map (fun chunk=>mtile_word WriteAccess (v_wcell shape lane member chunk) (wcarried_raw t (member,chunk))) (s_wchunks shape).
Definition copy_member_events t member :=
  if v_active shape rows block member then
    map (fun chunk=>tile_store (v_cell shape lane member chunk) (carried_raw t (member,chunk))) (s_chunks shape)++
    s_masked shape (copy_word_events t member)
  else [].
Definition copy_events t := flat_map (copy_member_events t) (s_members shape).

Lemma cell_range : forall member chunk,(member<R)%nat -> (chunk<K)%nat -> 0<=v_cell shape lane member chunk<Z.of_nat R*P.
Proof.
  intros member chunk Member Chunk;unfold v_cell,v_cell_offset,s_pitch,s_width.
  assert (Z.of_nat member+1<=Z.of_nat R) by lia;assert (32*Z.of_nat chunk+lane<32*Z.of_nat K+1) by lia;nia.
Qed.
Lemma wcell_range : forall member chunk,(member<R)%nat -> (chunk<K/4)%nat -> 0<=v_wcell shape lane member chunk<Z.of_nat R*MP.
Proof.
  intros member chunk Member Chunk;unfold v_wcell,v_wcell_offset,s_mpitch.
  assert (Four:(4*(K/4)<=K)%nat) by (apply Nat.Div0.mul_div_le).
  assert (Z.of_nat member+1<=Z.of_nat R) by lia;assert (32*Z.of_nat chunk+lane<8*Z.of_nat K+1) by lia;nia.
Qed.

(** Environment facts every tile phase reads. *)
Record copy_ready (t:nat) (env:runtime_environment) : Prop := {
  copy_tile:env id_tile=Some (FloatingMemrefBinding Binary32 tile);
  copy_active:forall member,(member<R)%nat -> env (id_active member)=flag_binding (v_active shape rows block member);
  copy_cell:forall member chunk,(member<R)%nat -> (chunk<K)%nat ->
    env (id_tile_cell (s_pair shape (member,chunk)))=index_value (v_cell shape lane member chunk);
  copy_value:forall member chunk,(member<R)%nat -> (chunk<K)%nat ->
    env (id_carried (s_pair shape (member,chunk)))=Some (fb (carried_raw t (member,chunk)));
  copy_mtile:shape_masked shape=true -> env id_mtile=Some (FloatingMemrefBinding Binary32 mtile);
  copy_wcell:shape_masked shape=true -> forall member chunk,(member<R)%nat -> (chunk<K/4)%nat ->
    env (id_wcell (s_wpair shape (member,chunk)))=index_value (v_wcell shape lane member chunk);
  copy_wvalue:shape_masked shape=true -> forall member chunk,(member<R)%nat -> (chunk<K/4)%nat ->
    env (id_wcarried (s_wpair shape (member,chunk)))=Some (fb (wcarried_raw t (member,chunk)));
}.

(** A run of word stores, one per item, through one FP32 view. *)
Lemma stores_run : forall (A:Type) (items:list A) (view:nat) (value cell:A->nat) (descriptor:memref_descriptor) domain base
    extent (position:A->Z) (raw:A->Z) env memory,
  env view=Some (FloatingMemrefBinding Binary32 descriptor) ->
  (forall item,In item items -> env (cell item)=index_value (position item) /\ env (value item)=Some (fb (raw item)) /\
    0<=position item<extent /\ raw_ok (raw item)) ->
  view_at Index64 cfg owner WriteAccess memory descriptor extent domain base ->
  exists steps final,code_run Index64 cfg context YieldExit [] (map (fun item=>StoreInstruction view (value item) [cell item]) items)
    env memory steps env final /\
    run_events steps=map (fun item=>word_event owner WriteAccess (view_allocation descriptor) domain base (position item)
      (Bits (Integer W32) (raw item)) (flat_store_bytes cfg (raw item))) items /\
    memory_headers_equal memory final /\ (length steps<=length items)%nat.
Proof.
  intros A items view value cell descriptor domain base extent position raw env memory View Facts Write.
  rewrite map_as_flat_map.
  destruct (code_run_items_bounded A Index64 cfg context YieldExit [] (fun item=>[StoreInstruction view (value item) [cell item]])
      (fun _ local current=>local=env /\ memory_headers_equal memory current)
      (fun item=>[word_event owner WriteAccess (view_allocation descriptor) domain base (position item)
        (Bits (Integer W32) (raw item)) (flat_store_bytes cfg (raw item))]) 1%nat items)
      with (env:=env) (memory:=memory) as [steps [local [final [Run [Events [[Same Headers] Length]]]]]].
  - intros done item after current current_memory Split [-> Current].
    assert (Inside:In item items) by (rewrite Split;apply in_or_app;right;left;reflexivity).
    destruct (Facts item Inside) as [Cell [Value [Range Raw]]].
    eexists _,env,_;split;[apply code_run_single;intros rest;eapply segment_word_store|].
    + exact checked.
    + exact (view_at_headers _ _ _ _ _ _ _ _ _ _ Write Current).
    + exact Range.
    + exact Raw.
    + exact View.
    + exact Cell.
    + exact Value.
    + split;[reflexivity|split;[split;[reflexivity|eapply headers_trans;[exact Current|apply store_word_headers]]|cbn;lia]].
  - split;[reflexivity|apply headers_refl].
  - subst local;exists steps,final;split;[exact Run|split;[rewrite Events,map_as_flat_map;reflexivity|split;[exact Headers|lia]]].
Qed.

Theorem copy_member_run : forall t env memory member,(member<R)%nat -> copy_ready t env ->
  view_at Index64 cfg owner WriteAccess memory tile (Z.of_nat R*P) tile_domain tile_base ->
  (shape_masked shape=true -> view_at Index64 cfg owner WriteAccess memory mtile (Z.of_nat R*MP) mtile_domain mtile_base) ->
  exists steps final_memory,
    code_run Index64 cfg context YieldExit (s_tile_types shape) [s_copy_in shape member] env memory steps env final_memory /\
    run_events steps=copy_member_events t member /\ memory_headers_equal memory final_memory /\ (length steps<=2*K+2)%nat.
Proof.
  intros t env memory member Member Ready View Mview.
  destruct (v_active shape rows block member) eqn:Active.
  - destruct (stores_run nat (s_chunks shape) id_tile (fun chunk=>id_carried (s_pair shape (member,chunk)))
      (fun chunk=>id_tile_cell (s_pair shape (member,chunk))) tile tile_domain tile_base (Z.of_nat R*P)
      (fun chunk=>v_cell shape lane member chunk) (fun chunk=>carried_raw t (member,chunk)) env memory (copy_tile _ _ Ready))
      as [steps1 [final1 [Run1 [Events1 [Headers1 Length1]]]]].
    { intros chunk Inside;unfold s_chunks in Inside;apply in_seq in Inside.
      split;[exact (copy_cell _ _ Ready member chunk Member ltac:(lia))|split;[exact (copy_value _ _ Ready member chunk Member ltac:(lia))|]].
      split;[apply cell_range;lia|apply carried_ok]. }
    { exact View. }
    assert (Words:exists steps2 final2,code_run Index64 cfg context YieldExit []
        (s_masked shape (s_word_stores shape member)) env final1 steps2 env final2 /\
        run_events steps2=s_masked shape (copy_word_events t member) /\ memory_headers_equal final1 final2 /\
        (length steps2<=K)%nat).
    { unfold s_masked;destruct (shape_masked shape) eqn:Masked.
      - destruct (stores_run nat (s_wchunks shape) id_mtile (fun chunk=>id_wcarried (s_wpair shape (member,chunk)))
          (fun chunk=>id_wcell (s_wpair shape (member,chunk))) mtile mtile_domain mtile_base (Z.of_nat R*MP)
          (fun chunk=>v_wcell shape lane member chunk) (fun chunk=>wcarried_raw t (member,chunk)) env final1 (copy_mtile _ _ Ready Masked))
          as [steps2 [final2 [Run2 [Events2 [Headers2 Length2]]]]].
        + intros chunk Inside;unfold s_wchunks in Inside;apply in_seq in Inside.
          split;[exact (copy_wcell _ _ Ready Masked member chunk Member ltac:(lia))|
            split;[exact (copy_wvalue _ _ Ready Masked member chunk Member ltac:(lia))|]].
          split;[apply wcell_range;lia|apply wcarried_ok].
        + exact (view_at_headers _ _ _ _ _ _ _ _ _ _ (Mview eq_refl) Headers1).
        + exists steps2,final2;split;[exact Run2|split;[exact Events2|split;[exact Headers2|]]].
          unfold s_wchunks in Length2;rewrite length_seq in Length2.
          assert (Four:(4*(K/4)<=K)%nat) by (apply Nat.Div0.mul_div_le);lia.
      - exists [],final1;split;[intros rest;apply segment_refl|split;[reflexivity|split;[apply headers_refl|cbn;lia]]]. }
    destruct Words as [steps2 [final2 [Run2 [Events2 [Headers2 Length2]]]]].
    exists (None::(steps1++steps2)++[None]),final2;split;[|split;[|split;[eapply headers_trans;eassumption|]]].
    + apply code_run_single;intros rest;unfold s_copy_in.
      eapply segment_guard;[exact checked|rewrite (copy_active _ _ Ready member Member),Active;reflexivity|].
      unfold s_block;rewrite fold_right_app;eapply segment_trans;[apply Run1|apply Run2].
    + replace (None::(steps1++steps2)++[None]) with ([None]++steps1++steps2++[None]) by (cbn;rewrite app_assoc;reflexivity).
      rewrite !run_events_app,Events1,Events2;cbn [run_events flat_map observation_list app];rewrite app_nil_r.
      unfold copy_member_events;rewrite Active;reflexivity.
    + cbn [length];rewrite !length_app;cbn [length];unfold s_chunks in Length1;rewrite length_seq in Length1;lia.
  - exists [None;None],memory;split;[|split;[|split;[apply headers_refl|cbn;lia]]].
    + apply code_run_single;intros rest;unfold s_copy_in.
      change [@None byte_access_event;None] with (@None byte_access_event::[]++[None]).
      eapply segment_guard with (flag:=false);[exact checked|rewrite (copy_active _ _ Ready member Member),Active;reflexivity|].
      apply segment_refl.
    + unfold copy_member_events;rewrite Active;reflexivity.
Qed.

Theorem copy_run : forall t env memory,copy_ready t env ->
  view_at Index64 cfg owner WriteAccess memory tile (Z.of_nat R*P) tile_domain tile_base ->
  (shape_masked shape=true -> view_at Index64 cfg owner WriteAccess memory mtile (Z.of_nat R*MP) mtile_domain mtile_base) ->
  exists steps final_memory,
    code_run Index64 cfg context YieldExit (s_tile_types shape) (s_phase_copy shape) env memory steps env final_memory /\
    run_events steps=copy_events t /\ memory_headers_equal memory final_memory /\ (length steps<=(2*K+2)*R)%nat.
Proof.
  intros t env memory Ready View Mview.
  destruct (code_run_items_bounded nat Index64 cfg context YieldExit (s_tile_types shape) (fun member=>[s_copy_in shape member])
    (fun _ local current=>local=env /\ memory_headers_equal memory current) (copy_member_events t) (2*K+2)%nat (s_members shape))
    with (env:=env) (memory:=memory) as [steps [local [final [Run [Events [[Same Headers] Length]]]]]].
  - intros done member after current current_memory Split [-> Current].
    assert (Member:(member<R)%nat) by (assert (In member (s_members shape)) by (rewrite Split;apply in_or_app;right;left;reflexivity);
      unfold s_members in *;apply in_seq in H;lia).
    destruct (copy_member_run t env current_memory member Member Ready (view_at_headers _ _ _ _ _ _ _ _ _ _ View Current)
      (fun Masked=>view_at_headers _ _ _ _ _ _ _ _ _ _ (Mview Masked) Current))
      as [steps [final [Run [Events [Headers Length]]]]].
    exists steps,env,final;split;[exact Run|split;[exact Events|split;[split;[reflexivity|eapply headers_trans;eassumption]|exact Length]]].
  - split;[reflexivity|apply headers_refl].
  - subst local;exists steps,final;split;[unfold s_phase_copy;rewrite map_as_flat_map;exact Run|].
    split;[exact Events|split;[exact Headers|unfold s_members in Length;rewrite length_seq in Length;lia]].
Qed.
End Tile.
