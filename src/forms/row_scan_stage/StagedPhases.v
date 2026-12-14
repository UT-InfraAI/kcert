(** * Phase runs of one staged-candidate thread.
    The first phase runs the prefix, enters the tile loop and copies the first
    tile. Every later phase starts after one barrier and stops at the next: the
    scan, the copy-out, and the yield that either copies the next tile or
    finishes the thread. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingOps FloatingMode FloatingCompute
  ExecutionOutcome RuntimeTypes RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps ViewAccess WordMemory.
From Kcert.Forms.row_scan_stage Require Import StagedNormalized StagedStructured StagedSteps StagedThread StagedControl StagedValues
  StagedPrefix StagedTile StagedScan StagedNext StagedOut StagedLoop StagedMaskPrefix.
Import ListNotations.
Open Scope Z_scope.

Lemma lookup_bindings_map : forall (A:Type) (env:runtime_environment) (ids:A->nat) (values:A->runtime_binding) items,
  (forall item,In item items -> env (ids item)=Some (values item)) ->
  lookup_bindings env (map ids items)=Returned (map values items).
Proof.
  intros A env ids values items Found;induction items as [|item items IH];[reflexivity|].
  cbn [map lookup_bindings];rewrite (Found item (or_introl eq_refl)),IH;[reflexivity|].
  intros other Inside;apply Found;right;exact Inside.
Qed.
Lemma lookup_bindings_app : forall env first second values others,
  lookup_bindings env first=Returned values -> lookup_bindings env second=Returned others ->
  lookup_bindings env (first++second)=Returned (values++others).
Proof.
  intros env first;induction first as [|id first IH];intros second values others First Second;cbn in First.
  - injection First as <-;exact Second.
  - cbn [app lookup_bindings];destruct (env id) as [value|];[|discriminate].
    destruct (lookup_bindings env first) as [rest| | | |] eqn:Rest;cbn in First;try discriminate.
    injection First as <-;rewrite (IH second rest others eq_refl Second);reflexivity.
Qed.
Lemma lookup_bindings_masked : forall (shape:staged_shape) (A:Type) env (ids:A->nat) (values:A->runtime_binding) items,
  (shape_masked shape=true -> forall item,In item items -> env (ids item)=Some (values item)) ->
  lookup_bindings env (s_masked shape (map ids items))=Returned (s_masked shape (map values items)).
Proof.
  intros shape A env ids values items Found;unfold s_masked;destruct (shape_masked shape);[|reflexivity].
  apply lookup_bindings_map;apply Found;reflexivity.
Qed.

Section Phases.
Variable shape:staged_shape.
Local Notation R:=(shape_rows_per_block shape).
Local Notation K:=(shape_chunks shape).
Local Notation C:=(shape_columns shape).
Local Notation W:=(s_width shape).
Local Notation P:=(s_pitch shape).
Local Notation MP:=(s_mpitch shape).
Variable cfg:byte_memory_config.
Variable limits:launch_limits.
Variable launch:launch_context.
Local Notation context:=(PhysicalContext limits launch).
Hypothesis checked:check_execution_context Index64 context=Returned tt.
Hypothesis width:launch_index_width limits=Index64.
Local Notation owner:=(execution_access_context context).
Variable rows block lane:Z.
Hypothesis lane_value:gpu_identity_value launch GpuThreadId AxisX=lane.
Hypothesis block_value:gpu_identity_value launch GpuBlockId AxisX=block.
Hypothesis lane_range:0<=lane<32.
Hypothesis block_range:0<=block.
Hypothesis rows_range:0<=rows.
Hypothesis rows_bound:rows<2^62.
Hypothesis members_range:(1<=R<=16)%nat.
Hypothesis chunks_range:(1<=K<=8)%nat.
Hypothesis pairs_range:(R*K<=64)%nat.
Variable tiles:nat.
Hypothesis tiles_range:(1<=tiles)%nat.
Hypothesis columns_tiles:C=Z.of_nat tiles*W.
Hypothesis bound:(v_first shape block+Z.of_nat R+1)*(C+W+64)<2^62.
Hypothesis masked_forward:shape_masked shape=true -> shape_reverse shape=false.
Variables (input_bytes mask_bytes:Z->list Z).
Local Notation element:=(fun g=>word_raw cfg (input_bytes g)).
Local Notation mask_word:=(fun q=>word_raw cfg (mask_bytes q)).
Local Notation input_raw:=(scan_input shape element mask_word).
Variables (input:memref_descriptor) (input_domain:memory_domain) (input_base:Z).
Variables (output:memref_descriptor) (output_domain:memory_domain) (output_base:Z).
Variable capacity:Z.
Hypothesis capacity_range:rows*C<=capacity.
Variables (mask:memref_descriptor) (mask_domain:memory_domain) (mask_base:Z).
Variable mask_extent:Z.
Hypothesis mask_extent_range:rows*C<=4*mask_extent.
Variables (tile:memref_descriptor) (tile_domain:memory_domain) (tile_base:Z).
Variables (mtile:memref_descriptor) (mtile_domain:memory_domain) (mtile_base:Z).
Variables (mode:floating_rounding) (code:floating_compute_binary_operation).
Hypothesis operation:shape_operation shape=FloatBinary Binary32 mode code.
Hypothesis initial_ok:raw_ok (shape_initial_bits shape).

Local Notation offset:=(tile_offset shape).
Local Notation carried:=(carried_raw shape rows block lane element).
Local Notation wcarried:=(wcarried_raw shape rows block lane mask_word).
Local Notation the_tile_env:=(tile_env shape cfg rows block lane input_bytes mask_bytes input output mask tile mtile).
Local Notation the_prefix_env:=(prefix_env shape cfg rows block lane input_bytes mask_bytes input output tile mask mtile).
Local Notation types:=(s_tile_types shape).
Local Notation the_mask_ready:=(mask_ready shape cfg context mask_bytes mask mask_domain mask_base mask_extent).
Definition mtile_ready memory := shape_masked shape=true ->
  view_at Index64 cfg owner ReadAccess memory mtile (Z.of_nat R*MP) mtile_domain mtile_base /\
  view_at Index64 cfg owner WriteAccess memory mtile (Z.of_nat R*MP) mtile_domain mtile_base.

Lemma columns_range : W<=C.
Proof. rewrite columns_tiles;unfold s_width;nia. Qed.

(** The seed environment of a thread. *)
Record seed_env (env:runtime_environment) : Prop := {
  seed_input:env id_input=Some (FloatingMemrefBinding Binary32 input);
  seed_output:env id_output=Some (FloatingMemrefBinding Binary32 output);
  seed_rows:env id_rows=index_value rows;
  seed_tile:env id_tile=Some (FloatingMemrefBinding Binary32 tile);
  seed_mask:shape_masked shape=true -> env id_mask=Some (MemrefBinding mask);
  seed_mtile:shape_masked shape=true -> env id_mtile=Some (FloatingMemrefBinding Binary32 mtile);
  seed_fresh:forall id,(3<=id)%nat -> id<>id_tile -> (shape_masked shape=true -> id<>id_mtile /\ id<>id_mask) -> env id=None;
}.

Definition prefix_events := flat_map (fun pair=>if v_active shape rows block (fst pair)
  then [input_read cfg context input_bytes input input_domain input_base (v_global shape block lane (fst pair) (snd pair))] else [])
  (s_pairs shape)++
  s_masked shape (flat_map (wfirst_events shape cfg context rows block lane mask mask_domain mask_base mask_bytes) (s_wpairs shape)).
Definition full_prefix_bound:=(prefix_bound shape+mask_prefix_bound shape)%nat.

Lemma seed_base_fresh : forall env,seed_env env -> forall id,(4<=id<2000)%nat -> env id=None.
Proof. intros env Seed id Range;apply (seed_fresh _ Seed);[lia|unfold id_tile;lia|intros _;unfold id_mtile,id_mask;lia]. Qed.

Theorem seeded_prefix : forall env memory,seed_env env ->
  input_ready shape cfg context rows input_bytes input input_domain input_base capacity memory -> the_mask_ready memory ->
  exists steps penv,code_run Index64 cfg context ReturnExit [] (s_prefix shape) env memory steps penv memory /\
    run_events steps=prefix_events /\ the_prefix_env penv /\ (length steps<=full_prefix_bound)%nat.
Proof.
  intros env memory Seed [[allocation [Ready [Domain Base]]] Words] Masks.
  assert (Bytes:forall g,0<=g<rows*C -> read_bytes (allocation_cells allocation) (4*g) 4=Returned (input_bytes g)).
  { intros g Range;destruct (Words g Range) as [actual [Found Read]].
    rewrite (ready_found _ _ _ _ _ _ _ _ Ready) in Found;injection Found as <-;exact Read. }
  destruct (prefix_run shape cfg limits launch checked width rows block lane lane_value block_value lane_range block_range rows_range
    members_range chunks_range pairs_range columns_range bound rows_bound (raw_ok_validb _ initial_ok) input allocation input_bytes
    capacity capacity_range env memory (seed_rows _ Seed) (seed_base_fresh env Seed)
    (seed_input _ Seed) Ready Bytes) as [steps1 [penv1 [Run1 [Events1 [Binds1 Length1]]]]].
  set (BA:=prefix_index_assoc shape rows block lane++flat_map (first_assoc shape cfg rows block lane input_bytes) (s_pairs shape)) in *.
  destruct (prefix_lookups shape cfg rows block lane members_range chunks_range pairs_range input_bytes env penv1 Binds1)
    as [Width [Columns [Zero [One [Initial [Owner [Own_base [Scan_bound [Active [Pairs Frame]]]]]]]]]].
  (** The masked prefix, when there is one, binds only mask keys. *)
  assert (Masked_run:exists steps2 penv,code_run Index64 cfg context ReturnExit [] (s_masked shape (s_mask_prefix shape)) penv1 memory
      steps2 penv memory /\
      run_events steps2=s_masked shape (flat_map (wfirst_events shape cfg context rows block lane mask mask_domain mask_base mask_bytes)
        (s_wpairs shape)) /\
      (forall id,~mask_key id -> penv id=penv1 id) /\
      (shape_masked shape=true ->
        penv id_four=index_value 4 /\ penv id_eight=index_value 8 /\ penv id_byte_mask=Some (ScalarBinding (Bits (Integer W32) 255)) /\
        penv id_own_mbase=index_value (lane*MP) /\
        (forall member chunk,(member<R)%nat -> (chunk<K/4)%nat ->
          penv (id_wglobal (s_wpair shape (member,chunk)))=index_value (v_wglobal shape block lane member chunk) /\
          penv (id_wcell (s_wpair shape (member,chunk)))=index_value (v_wcell shape lane member chunk) /\
          penv (id_wfirst (s_wpair shape (member,chunk)))=Some (fb (wfirst_raw shape cfg rows block lane mask_bytes (member,chunk))))) /\
      (length steps2<=mask_prefix_bound shape)%nat).
  { unfold s_masked;destruct (Bool.bool_dec (shape_masked shape) true) as [Masked|Unmasked].
    - rewrite Masked.
      destruct (Masks Masked) as [Mview Mwords].
      assert (Look:forall id value,In (id,value) BA -> penv1 id=Some value)
        by (intros id value Hit;exact (binds_exactly_lookup _ _ _ _ _ Binds1 Hit)).
      assert (Base_ready:base_env shape rows block lane mask penv1).
      { split.
        - apply Look;unfold BA,prefix_index_assoc,prefix_scalar_assoc;apply in_or_app;left;apply in_or_app;left;apply in_or_app;left;
            apply in_or_app;left;right;right;right;right;right;right;right;right;left;reflexivity.
        - apply Look;unfold BA,prefix_index_assoc,prefix_scalar_assoc;apply in_or_app;left;apply in_or_app;left;apply in_or_app;left;
            apply in_or_app;left;right;right;right;right;right;right;right;left;reflexivity.
        - rewrite Frame by (unfold prefix_key,id_mask;lia);exact (seed_mask _ Seed Masked).
        - intros member Member;split;[|exact (Active member Member)].
          apply Look;unfold BA,prefix_index_assoc,prefix_scalar_assoc;apply in_or_app;left;apply in_or_app;left;apply in_or_app;left;
            apply in_or_app;right;apply in_flat_map;exists member;split;[unfold s_members;apply in_seq;lia|right;left;reflexivity]. }
      destruct (mask_prefix_run shape cfg context checked rows block lane lane_range block_range rows_range members_range chunks_range
        pairs_range columns_range bound mask mask_domain mask_base mask_bytes mask_extent mask_extent_range BA
        (prefix_keys shape cfg rows block lane members_range chunks_range pairs_range input_bytes) env penv1 Binds1
        (seed_base_fresh env Seed) Base_ready memory Mview Mwords) as [steps2 [penv [Run2 [Events2 [Binds2 Length2]]]]].
      destruct (mask_lookups shape cfg rows block lane members_range chunks_range pairs_range mask_bytes BA env penv1 Binds1 penv Binds2)
        as [Four [Eight [Byte_mask [Own_mbase [Wpairs Mframe]]]]].
      exists steps2,penv;split;[exact Run2|split;[exact Events2|split;[exact Mframe|split;[|exact Length2]]]].
      intros _;split;[exact Four|split;[exact Eight|split;[exact Byte_mask|split;[exact Own_mbase|exact Wpairs]]]].
    - apply Bool.not_true_is_false in Unmasked;rewrite Unmasked.
      exists [],penv1;split;[intros rest;apply segment_refl|split;[reflexivity|split;[reflexivity|split;[intros E;discriminate|cbn;lia]]]]. }
  destruct Masked_run as [steps2 [penv [Run2 [Events2 [Mframe [Masked_facts Length2]]]]]].
  assert (Outside:forall id,~prefix_key id -> ~mask_key id -> penv id=env id) by (intros id Out Out';rewrite Mframe,Frame by assumption;reflexivity).
  assert (Keep:forall id,~mask_key id -> penv id=penv1 id) by exact Mframe.
  exists (steps1++steps2),penv;split;[|split;[|split;[|unfold full_prefix_bound;rewrite length_app;lia]]].
  - unfold s_prefix;eapply code_run_app;[exact Run1|exact Run2].
  - rewrite run_events_app,Events1,Events2;unfold prefix_events;f_equal.
    unfold first_events;apply flat_map_ext;intros [member chunk].
    unfold input_event,input_read;rewrite access_event_word,Domain,Base;reflexivity.
  - split.
    + rewrite Keep by (unfold mask_key,id_width;lia);exact Width.
    + rewrite Keep by (unfold mask_key,id_columns;lia);exact Columns.
    + rewrite Keep by (unfold mask_key,id_zero;lia);exact Zero.
    + rewrite Keep by (unfold mask_key,id_one;lia);exact One.
    + rewrite Keep by (unfold mask_key,id_initial;lia);exact Initial.
    + rewrite Outside by (unfold prefix_key,mask_key,id_input;lia);exact (seed_input _ Seed).
    + rewrite Outside by (unfold prefix_key,mask_key,id_output;lia);exact (seed_output _ Seed).
    + rewrite Outside by (unfold prefix_key,mask_key,id_tile;lia);exact (seed_tile _ Seed).
    + intros member Member;rewrite Keep by (unfold mask_key,id_active;lia);exact (Active member Member).
    + intros member chunk Member Chunk;assert (s_pair shape (member,chunk)<64)%nat by (unfold s_pair;cbn;nia).
      rewrite Keep by (unfold mask_key,id_global;lia);exact (proj1 (Pairs member chunk Member Chunk)).
    + intros member chunk Member Chunk;assert (s_pair shape (member,chunk)<64)%nat by (unfold s_pair;cbn;nia).
      rewrite Keep by (unfold mask_key,id_tile_cell;lia);exact (proj1 (proj2 (Pairs member chunk Member Chunk))).
    + intros member chunk Member Chunk;assert (s_pair shape (member,chunk)<64)%nat by (unfold s_pair;cbn;nia).
      rewrite Keep by (unfold mask_key,id_first_value;lia);rewrite (proj2 (proj2 (Pairs member chunk Member Chunk))).
      unfold first_binding,carried_raw,tile_offset;cbn [fst snd];rewrite Z.mul_0_l,v_at_zero.
      destruct (v_active _ _ _ _);reflexivity.
    + rewrite Keep by (unfold mask_key,id_owner;lia);exact Owner.
    + rewrite Keep by (unfold mask_key,id_own_base;lia);exact Own_base.
    + rewrite Keep by (unfold mask_key,id_scan_bound;lia);exact Scan_bound.
    + intros Masked;rewrite Outside by (unfold prefix_key,mask_key,id_mask;lia);exact (seed_mask _ Seed Masked).
    + intros Masked;rewrite Outside by (unfold prefix_key,mask_key,id_mtile;lia);exact (seed_mtile _ Seed Masked).
    + intros Masked;exact (proj1 (Masked_facts Masked)).
    + intros Masked;exact (proj1 (proj2 (Masked_facts Masked))).
    + intros Masked;exact (proj1 (proj2 (proj2 (Masked_facts Masked)))).
    + intros Masked;exact (proj1 (proj2 (proj2 (proj2 (Masked_facts Masked))))).
    + intros Masked member chunk Member Chunk;exact (proj1 (proj2 (proj2 (proj2 (proj2 (Masked_facts Masked)))) member chunk Member Chunk)).
    + intros Masked member chunk Member Chunk;
        exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (Masked_facts Masked)))) member chunk Member Chunk))).
    + intros Masked member chunk Member Chunk;
        rewrite (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (Masked_facts Masked)))) member chunk Member Chunk))).
      unfold wfirst_raw,wcarried_raw,tile_woffset;cbn [fst snd];rewrite Z.mul_0_l,Z.add_0_r;reflexivity.
    + intros id Range;rewrite Outside by (unfold prefix_key,mask_key;lia);apply (seed_fresh _ Seed);[lia|unfold id_tile;lia|intros _;unfold id_mtile,id_mask;lia].
Qed.

Lemma columns_small' : 0<W<=C /\ C<2^61.
Proof.
  assert (0<W) by (unfold s_width;lia);assert (W<=C) by exact columns_range.
  assert (0<=v_first shape block) by (unfold v_first;lia).
  assert (C+W+64<=(v_first shape block+Z.of_nat R+1)*(C+W+64)) by nia.
  lia.
Qed.

Lemma pairs_in : forall pair,In pair (s_pairs shape) -> (fst pair<R)%nat /\ (snd pair<K)%nat.
Proof. intros [m k] Inside;unfold s_pairs,s_members,s_chunks in Inside;apply in_prod_iff in Inside as [M Kk];apply in_seq in M;apply in_seq in Kk;cbn [fst snd];lia. Qed.

Lemma initial_lookup : forall penv,the_prefix_env penv ->
  lookup_bindings penv (id_initial::map (fun pair=>id_first_value (s_pair shape pair)) (s_pairs shape)++
    s_masked shape (map (fun pair=>id_wfirst (s_wpair shape pair)) (s_wpairs shape)))=
  Returned (carry_values shape cfg rows block lane input_bytes mask_bytes 0).
Proof.
  intros penv Prefix;cbn [lookup_bindings];rewrite (pe_initial _ _ _ _ _ _ _ _ _ _ _ _ _ Prefix).
  erewrite lookup_bindings_app.
  - cbn [bind_execution];unfold carry_values,carry_raw;destruct (v_owner _ _ _ _);reflexivity.
  - apply (lookup_bindings_map _ penv (fun pair=>id_first_value (s_pair shape pair)) (fun pair=>fb (carried 0 pair))).
    intros [m k] Inside;destruct (pairs_in _ Inside) as [M Kk];exact (pe_first _ _ _ _ _ _ _ _ _ _ _ _ _ Prefix m k M Kk).
  - apply (lookup_bindings_masked shape _ penv (fun pair=>id_wfirst (s_wpair shape pair)) (fun pair=>fb (wcarried 0 pair))).
    intros Masked [m k] Inside;destruct (wpairs_inside shape _ Inside) as [M Kk];
      exact (pe_wfirst _ _ _ _ _ _ _ _ _ _ _ _ _ Prefix Masked m k M Kk).
Qed.

Lemma loop_lengths : length (id_carry::s_carried_ids shape)=length types /\ length (tile_results shape)=length types.
Proof.
  unfold s_carried_ids,s_tile_types,tile_results;cbn [length];rewrite !length_app,!length_map.
  unfold s_masked;destruct (shape_masked shape);cbn [length];rewrite ?length_map;split;reflexivity.
Qed.

(** Entering the tile loop is one step. *)
Theorem begin_tiles : forall penv memory,the_prefix_env penv -> exists env,
  phase_run Index64 cfg context (ThreadRunning ReturnExit [] (RegionDo (s_tile_loop shape) (RegionEnd ReturnExit [])) penv FinishThread)
    memory [None] (ThreadRunning YieldExit types (s_tile_body shape) env (tile_continuation shape penv 0)) memory /\ the_tile_env 0 env.
Proof.
  intros penv memory Prefix.
  destruct (enter_tile shape cfg rows block lane block_range members_range chunks_range pairs_range tiles tiles_range columns_tiles bound
    input_bytes mask_bytes input output tile mask mtile mode code operation initial_ok penv 0 Prefix ltac:(lia)) as [env [Enter Env]].
  destruct columns_small' as [Width Columns].
  destruct loop_lengths as [Arguments_length Results_length].
  exists env;split;[|exact Env].
  econstructor;[|reflexivity|constructor].
  unfold step_thread;rewrite checked;cbn [bind_execution s_tile_loop].
  unfold lookup_scalar;rewrite (pe_zero _ _ _ _ _ _ _ _ _ _ _ _ _ Prefix),(pe_columns _ _ _ _ _ _ _ _ _ _ _ _ _ Prefix),
    (pe_width _ _ _ _ _ _ _ _ _ _ _ _ _ Prefix).
  cbn [bind_execution index_value];rewrite initial_lookup by exact Prefix;cbn [bind_execution].
  unfold begin_loop;cbn [resume_results].
  rewrite carry_values_check with (tiles:=tiles) (mode:=mode) (code:=code);try assumption.
  replace (id_last::map (fun pair=>id_result (s_pair shape pair)) (s_pairs shape)++
    s_masked shape (map (fun pair=>id_wresult (s_wpair shape pair)) (s_wpairs shape))) with (tile_results shape) by reflexivity.
  rewrite Arguments_length,Results_length,Nat.eqb_refl;cbn [andb].
  cbn [scalar_arguments_check];rewrite !value_wfb_index by (change (scalar_modulus Index64 Index) with (2^64);lia);cbn [andb].
  rewrite !signed_index_small by lia;rewrite (proj2 (Z.ltb_lt _ _) (proj1 Width)).
  change (offset 0) with 0 in Enter;unfold tile_parent in Enter;rewrite Enter;reflexivity.
Qed.

(** ** Canonical stops *)
Local Notation k:=(tile_continuation shape).
Definition copy_stop penv t env := ThreadRunning YieldExit types (RegionDo (s_barrier site_copy) (region_scan shape)) env (k penv t).
Definition scan_start penv t env := ThreadRunning YieldExit types (region_scan shape) env (k penv t).
Definition scan_stop penv t env := ThreadRunning YieldExit types (RegionDo (s_barrier site_scan) (region_out shape)) env (k penv t).
Definition out_start penv t env := ThreadRunning YieldExit types (region_out shape) env (k penv t).
Definition out_stop penv t env := ThreadRunning YieldExit types (RegionDo (s_barrier site_out) (tile_end shape)) env (k penv t).
Definition yield_start penv t env := ThreadRunning YieldExit types (tile_end shape) env (k penv t).
Local Notation copy_events_at:=(copy_events shape cfg context rows block lane element tile tile_domain tile_base
  mtile mtile_domain mtile_base mask_word).

Theorem copy_phase : forall penv t env memory,the_tile_env t env ->
  view_at Index64 cfg owner WriteAccess memory tile (Z.of_nat R*P) tile_domain tile_base -> mtile_ready memory ->
  exists steps final_memory,phase_run Index64 cfg context (ThreadRunning YieldExit types (s_tile_body shape) env (k penv t)) memory steps
    (copy_stop penv t env) final_memory /\ run_events steps=copy_events_at t /\ memory_headers_equal memory final_memory /\
    (length steps<=(2*K+2)*R)%nat.
Proof.
  intros penv t env memory Env View Mview.
  assert (Ready:copy_ready shape rows block lane element tile mtile mask_word t env).
  { split;[exact (te_tile _ _ _ _ _ _ _ _ _ _ _ _ _ _ Env)|exact (te_active _ _ _ _ _ _ _ _ _ _ _ _ _ _ Env)|
      exact (te_cell _ _ _ _ _ _ _ _ _ _ _ _ _ _ Env)|exact (te_carried _ _ _ _ _ _ _ _ _ _ _ _ _ _ Env)|
      exact (te_mtile _ _ _ _ _ _ _ _ _ _ _ _ _ _ Env)|exact (te_wcell _ _ _ _ _ _ _ _ _ _ _ _ _ _ Env)|
      exact (te_wcarried _ _ _ _ _ _ _ _ _ _ _ _ _ _ Env)]. }
  destruct (copy_run shape cfg context checked rows block lane lane_range members_range chunks_range element
    (fun g=>word_raw_ok cfg (input_bytes g)) tile tile_domain tile_base mtile mtile_domain mtile_base mask_word
    (fun q=>word_raw_ok cfg (mask_bytes q)) t env memory Ready View (fun Masked=>proj2 (Mview Masked)))
    as [steps [final [Run [Events [Headers Length]]]]].
  exists steps,final;split;[|split;[exact Events|split;[exact Headers|exact Length]]].
  rewrite tile_body_split;exact (Run _ _).
Qed.

Theorem first_phase : forall env memory,seed_env env ->
  input_ready shape cfg context rows input_bytes input input_domain input_base capacity memory -> the_mask_ready memory ->
  view_at Index64 cfg owner WriteAccess memory tile (Z.of_nat R*P) tile_domain tile_base -> mtile_ready memory ->
  exists steps final_memory penv env0,phase_run Index64 cfg context (ThreadRunning ReturnExit [] (s_staged_body shape) env FinishThread)
    memory steps (copy_stop penv 0 env0) final_memory /\ run_events steps=prefix_events++copy_events_at 0 /\
    the_prefix_env penv /\ the_tile_env 0 env0 /\ memory_headers_equal memory final_memory /\
    (length steps<=full_prefix_bound+1+(2*K+2)*R)%nat.
Proof.
  intros env memory Seed Input Masks View Mview.
  destruct (seeded_prefix env memory Seed Input Masks) as [steps1 [penv [Run1 [Events1 [Prefix Length1]]]]].
  destruct (begin_tiles penv memory Prefix) as [env0 [Run2 Env0]].
  destruct (copy_phase penv 0 env0 memory Env0 View Mview) as [steps3 [final [Run3 [Events3 [Headers Length3]]]]].
  exists (steps1++[None]++steps3),final,penv,env0;split;[|split;[|split;[exact Prefix|split;[exact Env0|split;[exact Headers|]]]]].
  - unfold s_staged_body,s_block;rewrite fold_right_app;cbn [fold_right].
    apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _));eexists _,_;split;[exact (Run1 _ FinishThread)|].
    apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _));eexists _,_;split;[exact Run2|exact Run3].
  - rewrite !run_events_app,Events1,Events3;reflexivity.
  - rewrite !length_app;cbn [length];lia.
Qed.

Local Notation next_events_at:=(next_events shape cfg context rows block lane input_bytes mask_bytes input input_domain input_base
  mask mask_domain mask_base).
Local Notation scan_events_at:=(owner_scan_events shape cfg context rows block lane input_bytes mask_bytes tile tile_domain tile_base
  mtile mtile_domain mtile_base).
Local Notation scan_bindings t:=(scan_assoc shape cfg rows block lane input_bytes mask_bytes t++
  [(id_next,fb (next_carry shape cfg rows block lane input_bytes mask_bytes t))]).

Theorem scan_phase : forall penv t env memory,(t<tiles)%nat -> the_tile_env t env ->
  input_ready shape cfg context rows input_bytes input input_domain input_base capacity memory -> the_mask_ready memory ->
  tile_ready shape cfg context tile tile_domain tile_base memory ->
  mask_view shape cfg context tile mtile mtile_domain mtile_base memory ->
  (v_owner shape rows block lane=true ->
    scan_words shape cfg lane element tile (owner_row_base shape block lane) (t*Z.to_nat W) 0 memory /\
    mask_words shape cfg lane mask_word mtile (owner_row_base shape block lane) (t*Z.to_nat W) memory) ->
  exists steps local final_memory,phase_run Index64 cfg context (scan_start penv t env) memory steps (scan_stop penv t local) final_memory /\
    run_events steps=next_events_at t++scan_events_at t /\
    binds_exactly env local (scan_bindings t) /\
    memory_headers_equal memory final_memory /\ (length steps<=scan_bound shape)%nat.
Proof.
  intros penv t env memory Tile Env Input Masks Ready Mview Words.
  destruct (scan_phase_run shape cfg context checked rows block lane lane_range block_range members_range chunks_range pairs_range tiles
    tiles_range columns_tiles bound masked_forward input_bytes mask_bytes input input_domain input_base output capacity capacity_range
    mask mask_domain mask_base mask_extent mask_extent_range tile tile_domain tile_base mtile mtile_domain mtile_base mode code operation
    initial_ok t env memory Tile Env Input Masks Ready Mview Words) as [steps [local [final [Run [Events [Binds [Headers Length]]]]]]].
  exists steps,local,final;split;[|split;[exact Events|split;[exact Binds|split;[exact Headers|exact Length]]]].
  unfold scan_start,scan_stop;rewrite region_scan_split;exact (Run _ _).
Qed.

Lemma scan_frame : forall t env local id,binds_exactly env local (scan_bindings t) -> ~scan_key id -> id<>id_next -> local id=env id.
Proof.
  intros t env local id Binds Out Next;apply (binds_exactly_base _ _ _ _ Binds).
  rewrite map_app;intros Hit;apply in_app_or in Hit as [Hit|[Hit|[]]].
  - exact (Out (scan_keys shape cfg rows block lane members_range chunks_range pairs_range tiles tiles_range masked_forward
      input_bytes mask_bytes t id Hit)).
  - apply Next;symmetry;exact Hit.
Qed.

Lemma output_index_range : forall t member chunk,(t<tiles)%nat -> (member<R)%nat -> (chunk<K)%nat ->
  v_active shape rows block member=true -> 0<=v_at shape block lane member chunk (offset t)<rows*C.
Proof.
  intros t member chunk Tile Member Chunk Active;unfold v_active in Active;apply Z.ltb_lt in Active.
  destruct (tile_offset_range shape members_range chunks_range pairs_range tiles tiles_range columns_tiles t Tile) as [Low High].
  assert (Column:0<=v_column lane chunk+offset t<C) by (unfold v_column,s_width in *;lia).
  pose proof (v_flip_range shape _ Column) as Flip.
  unfold v_at,v_row_base.
  assert (0<=v_row shape block member) by (unfold v_row,v_first;lia).
  assert ((v_row shape block member+1)*C<=rows*C) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert ((v_row shape block member+1)*C=v_row shape block member*C+C) by ring.
  assert (0<=v_row shape block member*C) by (apply Z.mul_nonneg_nonneg;lia).
  clear columns_tiles bound;lia.
Qed.

Hypothesis tile_output_distinct:view_allocation tile<>view_allocation output.

Lemma global_small : forall member chunk,(member<R)%nat -> (chunk<K)%nat -> 0<=v_global shape block lane member chunk<2^62.
Proof.
  intros member chunk Member Chunk;destruct (global_bound shape block lane lane_range block_range members_range chunks_range pairs_range
    tiles tiles_range columns_tiles bound member chunk Member Chunk) as [G H];destruct columns_small' as [W1 C1];lia.
Qed.

Theorem out_phase : forall penv t env local memory (value:nat->nat->Z),(t<tiles)%nat -> the_tile_env t env ->
  binds_exactly env local (scan_bindings t) -> (forall member chunk,raw_ok (value member chunk)) ->
  out_memory shape cfg context rows block lane tile tile_domain tile_base output output_domain output_base capacity value memory ->
  exists steps final_memory,phase_run Index64 cfg context (out_start penv t local) memory steps (out_stop penv t local) final_memory /\
    run_events steps=out_events shape cfg context rows block lane tile tile_domain tile_base output output_domain output_base (offset t) value /\
    memory_headers_equal memory final_memory /\ (length steps<=(3*K+2)*R)%nat.
Proof.
  intros penv t env local memory value Tile Env Binds Values Memory.
  destruct (tile_offset_range shape members_range chunks_range pairs_range tiles tiles_range columns_tiles t Tile) as [Low High].
  destruct columns_small' as [Width Columns].
  assert (Out:out_env shape rows block lane tile output (offset t) local).
  { split.
    - rewrite (scan_frame t env local id_start Binds) by (unfold scan_key,id_start,id_next;lia);exact (te_start _ _ _ _ _ _ _ _ _ _ _ _ _ _ Env).
    - rewrite (scan_frame t env local id_tile Binds) by (unfold scan_key,id_tile,id_next;lia);exact (te_tile _ _ _ _ _ _ _ _ _ _ _ _ _ _ Env).
    - rewrite (scan_frame t env local id_output Binds) by (unfold scan_key,id_output,id_next;lia);
        exact (te_output _ _ _ _ _ _ _ _ _ _ _ _ _ _ Env).
    - intros member Member;rewrite (scan_frame t env local (id_active member) Binds) by (unfold scan_key,id_active,id_next;lia).
      exact (te_active _ _ _ _ _ _ _ _ _ _ _ _ _ _ Env member Member).
    - intros member chunk Member Chunk;assert (s_pair shape (member,chunk)<64)%nat by (unfold s_pair;cbn;nia).
      rewrite (scan_frame t env local _ Binds) by (unfold scan_key,id_global,id_next;lia).
      exact (te_global _ _ _ _ _ _ _ _ _ _ _ _ _ _ Env member chunk Member Chunk).
    - intros member chunk Member Chunk;assert (s_pair shape (member,chunk)<64)%nat by (unfold s_pair;cbn;nia).
      rewrite (scan_frame t env local _ Binds) by (unfold scan_key,id_tile_cell,id_next;lia).
      exact (te_cell _ _ _ _ _ _ _ _ _ _ _ _ _ _ Env member chunk Member Chunk).
    - intros id Range;rewrite (scan_frame t env local id Binds) by (unfold scan_key,id_next;lia).
      apply (te_fresh _ _ _ _ _ _ _ _ _ _ _ _ _ _ Env);lia. }
  destruct (out_run shape cfg context checked rows block lane lane_range members_range chunks_range tile tile_domain tile_base
    output output_domain output_base (offset t) capacity capacity_range value Values
    (fun member chunk Member Chunk Active=>output_index_range t member chunk Tile Member Chunk Active) ltac:(lia)
    global_small tile_output_distinct local memory Out Memory) as [steps [final [Run [Events [Headers Length]]]]].
  exists steps,final;split;[|split;[exact Events|split;[exact Headers|exact Length]]].
  unfold out_start,out_stop;rewrite region_out_split;exact (Run _ _).
Qed.

(** ** The yield *)
Local Notation next_list t:=(fb (next_carry shape cfg rows block lane input_bytes mask_bytes t)::
  map (fun pair=>fb (next_raw shape cfg rows block lane input_bytes t pair)) (s_pairs shape)++
  s_masked shape (map (fun pair=>fb (wnext_raw shape cfg rows block lane mask_bytes t pair)) (s_wpairs shape))).

Lemma lookup_next : forall t env local,binds_exactly env local (scan_bindings t) ->
  lookup_bindings local (id_next::s_next_values shape)=Returned (next_list t).
Proof.
  intros t env local Binds;cbn [lookup_bindings].
  rewrite (binds_exactly_lookup _ _ _ _ _ Binds) by (apply in_or_app;right;left;reflexivity);cbn [bind_execution].
  unfold s_next_values;erewrite lookup_bindings_app;[reflexivity| |].
  - apply (lookup_bindings_map _ local (fun pair=>id_next_value (s_pair shape pair))
      (fun pair=>fb (next_raw shape cfg rows block lane input_bytes t pair))).
    intros pair Inside;apply (binds_exactly_lookup _ _ _ _ _ Binds);apply in_or_app;left.
    unfold scan_assoc;apply in_or_app;left;apply in_or_app;right;apply in_flat_map;exists pair;split;[exact Inside|right;left;reflexivity].
  - apply (lookup_bindings_masked shape _ local (fun pair=>id_wnext_value (s_wpair shape pair))
      (fun pair=>fb (wnext_raw shape cfg rows block lane mask_bytes t pair))).
    intros Masked pair Inside;apply (binds_exactly_lookup _ _ _ _ _ Binds);apply in_or_app;left.
    unfold scan_assoc;apply in_or_app;right;unfold s_masked;rewrite Masked.
    apply in_flat_map;exists pair;split;[exact Inside|right;left;reflexivity].
Qed.

Lemma offset_succ : forall t,offset (S t)=offset t+W.
Proof. intros t;unfold tile_offset;lia. Qed.

Lemma next_is_carry : forall t,(S t<tiles)%nat -> next_list t=carry_values shape cfg rows block lane input_bytes mask_bytes (S t).
Proof.
  intros t Tile;unfold carry_values.
  assert (More:offset t+W<C).
  { unfold tile_offset;rewrite columns_tiles;replace (Z.of_nat t*W+W) with (Z.of_nat (S t)*W) by lia.
    apply Z.mul_lt_mono_pos_r;[unfold s_width;lia|lia]. }
  f_equal;[|f_equal].
  - unfold next_carry,carry_raw;destruct (v_owner _ _ _ _);[|reflexivity].
    replace (S t*Z.to_nat W)%nat with (t*Z.to_nat W+Z.to_nat W)%nat by lia;reflexivity.
  - apply map_ext_in;intros [member chunk] Inside;f_equal.
    unfold next_raw,carried_raw,fetch_flag,tile_more;cbn [fst snd].
    destruct (v_active shape rows block member);cbn [andb];[|reflexivity].
    rewrite (proj2 (Z.ltb_lt _ _) More),offset_succ;reflexivity.
  - unfold s_masked;destruct (shape_masked shape);[|reflexivity].
    apply map_ext_in;intros [member chunk] Inside;f_equal.
    unfold wnext_raw,wcarried_raw,fetch_flag,tile_more,wnext_index;cbn [fst snd].
    destruct (v_active shape rows block member);cbn [andb];[|reflexivity].
    rewrite (proj2 (Z.ltb_lt _ _) More);reflexivity.
Qed.

Lemma next_list_check : forall t,runtime_arguments_check Index64 types (next_list t)=true.
Proof.
  intros t;unfold s_tile_types;cbn [runtime_arguments_check].
  rewrite f32_check;[|unfold next_carry;destruct (v_owner _ _ _ _);[|exact initial_ok];
    exact (scan_raw_ok shape input_raw mode code operation (scan_input_ok shape element mask_word (fun g=>word_raw_ok cfg (input_bytes g)))
      initial_ok _ _)].
  rewrite arguments_check_app by (rewrite !length_map;reflexivity).
  rewrite f32_arguments;[cbn [andb];rewrite !masked_map;apply f32_arguments|].
  - intros pair;unfold wnext_raw;destruct (fetch_flag _ _ _ _ _);[apply word_raw_ok|].
    unfold wcarried_raw;destruct (v_active _ _ _ _);[apply word_raw_ok|unfold raw_ok;lia].
  - intros pair;unfold next_raw;destruct (fetch_flag _ _ _ _ _);[apply word_raw_ok|].
    exact (carried_good shape cfg rows block lane members_range chunks_range pairs_range tiles tiles_range input_bytes t pair).
Qed.

Hypothesis mtile_output_distinct:shape_masked shape=true -> view_allocation mtile<>view_allocation output.

Theorem yield_next : forall penv t env local memory,(S t<tiles)%nat -> the_prefix_env penv -> binds_exactly env local (scan_bindings t) ->
  view_at Index64 cfg owner WriteAccess memory tile (Z.of_nat R*P) tile_domain tile_base -> mtile_ready memory ->
  exists steps final_memory env2,phase_run Index64 cfg context (yield_start penv t local) memory steps (copy_stop penv (S t) env2) final_memory /\
    run_events steps=copy_events_at (S t) /\ the_tile_env (S t) env2 /\ memory_headers_equal memory final_memory /\
    (length steps<=1+(2*K+2)*R)%nat.
Proof.
  intros penv t env local memory Tile Prefix Binds View Mview.
  destruct (enter_tile shape cfg rows block lane block_range members_range chunks_range pairs_range tiles tiles_range columns_tiles bound
    input_bytes mask_bytes input output tile mask mtile mode code operation initial_ok penv (S t) Prefix Tile) as [env2 [Enter Env2]].
  rewrite offset_succ in Enter.
  pose proof (yield_step shape cfg context checked penv t local (carry_values shape cfg rows block lane input_bytes mask_bytes (S t)) _ memory
    ltac:(rewrite (lookup_next t env local Binds),next_is_carry by exact Tile;reflexivity)
    (carry_values_check shape cfg rows block lane members_range chunks_range pairs_range tiles tiles_range input_bytes mask_bytes mode code
      operation initial_ok (S t)) Enter) as Step.
  destruct (copy_phase penv (S t) env2 memory Env2 View Mview) as [steps [final [Run [Events [Headers Length]]]]].
  exists ([None]++steps),final,env2;split;[|split;[exact Events|split;[exact Env2|split;[exact Headers|cbn;lia]]]].
  apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _));eexists _,_;split;[exact Step|exact Run].
Qed.

Theorem yield_last : forall penv t env local memory,S t=tiles -> the_prefix_env penv -> binds_exactly env local (scan_bindings t) ->
  phase_run Index64 cfg context (yield_start penv t local) memory [None;None] ThreadFinished memory.
Proof.
  intros penv t env local memory Last Prefix Binds.
  assert (Length:length (next_list t)=length (tile_results shape)).
  { unfold tile_results;cbn [length];rewrite !length_app,!length_map;f_equal;f_equal.
    unfold s_masked;destruct (shape_masked shape);rewrite ?length_map;reflexivity. }
  destruct (exit_tiles shape cfg rows block lane members_range chunks_range pairs_range tiles tiles_range input_bytes mask_bytes
    input output tile mask mtile penv (next_list t) Prefix (next_list_check t) Length) as [final Exit].
  assert (End:offset t+W=C) by (unfold tile_offset;rewrite columns_tiles,<-Last;lia).
  assert (Exit':enter_loop Index64 (tile_parent shape penv) id_start (id_carry::s_carried_ids shape) types (s_tile_body shape)
    (offset t+W) C W (next_list t) FinishThread=Returned (ThreadRunning ReturnExit [] (RegionEnd ReturnExit []) final FinishThread))
    by (rewrite End;exact Exit).
  pose proof (yield_step shape cfg context checked penv t local (next_list t) _ memory (lookup_next t env local Binds)
    (next_list_check t) Exit') as Step.
  change [@None byte_access_event;None] with ([@None byte_access_event]++[None]).
  apply (proj2 (phase_run_app _ _ _ _ _ _ _ _ _));eexists _,_;split;[exact Step|apply finish_step;exact checked].
Qed.
End Phases.
