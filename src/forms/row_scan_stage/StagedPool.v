(** * The staged candidate's launch pool and its phase-by-phase runs.
    Every thread of the pool is a lane of a workgroup. A thread's phase run is
    determined by its start and by its block's frozen memory; the tile words a
    phase reads are the ones its block's earlier phase wrote. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith NArith.NArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingOps FloatingMode FloatingCompute
  ExecutionOutcome RuntimeTypes RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext ThreadStep Interleaving Barrier FixedViews PhaseAdmission
  AccessEvents Trace Ordering.
From Kcert.Analyses.phases Require Import PhaseRun PhasePlan PlanBuild SegmentRun SegmentFold ScalarSteps ViewAccess WordMemory WordCells PhaseViews.
From Kcert.Forms.row_scan_stage Require Import StagedNormalized StagedStructured StagedSteps StagedThread StagedControl StagedValues
  StagedPrefix StagedTile StagedScan StagedNext StagedOut StagedLoop StagedMaskPrefix StagedPhases StagedCells StagedViews.
Import ListNotations.
Open Scope Z_scope.

Lemma phase_parts : forall t r,(r<3)%nat -> ((3*t+r)/3=t /\ (3*t+r) mod 3=r)%nat.
Proof.
  intros t r Below;split.
  - symmetry;apply Nat.div_unique with (r:=r);lia.
  - symmetry;apply Nat.mod_unique with (q:=t);lia.
Qed.
Lemma phase_cases : forall ph,ph=0%nat \/ exists t,(ph=3*t+1 \/ ph=3*t+2 \/ ph=3*t+3)%nat.
Proof.
  intros ph;destruct ph as [|ph];[left;reflexivity|right].
  exists (ph/3)%nat;pose proof (Nat.div_mod ph 3 ltac:(lia));pose proof (Nat.mod_upper_bound ph 3 ltac:(lia)).
  destruct (ph mod 3)%nat as [|[|[|m]]] eqn:Mod;lia.
Qed.

Section Pool.
Variable shape:staged_shape.
Local Notation R:=(shape_rows_per_block shape).
Local Notation K:=(shape_chunks shape).
Local Notation C:=(shape_columns shape).
Local Notation W:=(s_width shape).
Local Notation P:=(s_pitch shape).
Local Notation MP:=(s_mpitch shape).
Variable settings:interleaving_settings.
Local Notation limits:=(settings_limits settings).
Local Notation cfg:=(settings_memory settings).
Hypothesis width:launch_index_width limits=Index64.
Variable threads:list barrier_thread.
Variable memory:byte_memory.
Variable rows:Z.
Hypothesis rows_range:0<=rows.
Hypothesis rows_bound:rows<2^62.
Hypothesis members_range:(1<=R<=16)%nat.
Hypothesis chunks_range:(1<=K<=8)%nat.
Hypothesis pairs_range:(R*K<=64)%nat.
Variable tiles:nat.
Hypothesis tiles_range:(1<=tiles)%nat.
Hypothesis columns_tiles:C=Z.of_nat tiles*W.
Variable grid:nat.
Hypothesis grid_bound:(Z.of_nat grid*Z.of_nat R+1)*(C+W+64)<2^62.
Hypothesis masked_forward:shape_masked shape=true -> shape_reverse shape=false.
Hypothesis masked_chunks:shape_masked shape=true -> (4*(K/4)=K)%nat.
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
Variables (tile:Z->memref_descriptor) (tile_domain:Z->memory_domain) (tile_base:Z->Z).
Variables (mtile:Z->memref_descriptor) (mtile_domain:Z->memory_domain) (mtile_base:Z->Z).
Variables (mode:floating_rounding) (code:floating_compute_binary_operation).
Hypothesis operation:shape_operation shape=FloatBinary Binary32 mode code.
Hypothesis initial_ok:raw_ok (shape_initial_bits shape).
Variables (lane_of block_of:barrier_thread->Z).

Local Notation launch thread:=(thread_context (collective_thread thread)).
Local Notation context thread:=(plan_context settings thread).
Local Notation owner thread:=(execution_access_context (context thread)).
Local Notation offset:=(tile_offset shape).
Local Notation woffset:=(tile_woffset shape).

Record pool_thread (thread:barrier_thread) : Prop := {
  pt_checked:check_execution_context Index64 (context thread)=Returned tt;
  pt_lane:gpu_identity_value (launch thread) GpuThreadId AxisX=lane_of thread;
  pt_block:gpu_identity_value (launch thread) GpuBlockId AxisX=block_of thread;
  pt_lane_range:0<=lane_of thread<32;
  pt_block_range:0<=block_of thread<Z.of_nat grid;
  pt_block_id:block_of_thread thread=Z.to_N (block_of thread);
  pt_seed:exists env,thread_state (collective_thread thread)=ThreadRunning ReturnExit [] (s_staged_body shape) env FinishThread /\
    seed_env shape rows input output mask (tile (block_of thread)) (mtile (block_of thread)) env;
  pt_input:input_ready shape cfg (context thread) rows input_bytes input input_domain input_base capacity memory;
  pt_mask:mask_ready shape cfg (context thread) mask_bytes mask mask_domain mask_base mask_extent memory;
  pt_output:view_at Index64 cfg (owner thread) WriteAccess memory output capacity output_domain output_base;
  pt_tile:tile_ready shape cfg (context thread) (tile (block_of thread)) (tile_domain (block_of thread)) (tile_base (block_of thread)) memory;
  pt_mtile:mtile_ready shape cfg limits (launch thread) (mtile (block_of thread)) (mtile_domain (block_of thread))
    (mtile_base (block_of thread)) memory;
}.
Hypothesis pool_threads:forall index thread,nth_error threads index=Some thread -> pool_thread thread.
Hypothesis tile_output_distinct:forall block,view_allocation (tile block)<>view_allocation output.
Hypothesis mtile_output_distinct:forall block,view_allocation (mtile block)<>view_allocation output.
Hypothesis tiles_apart:forall block,0<=block<Z.of_nat grid -> shape_masked shape=true -> view_allocation (mtile block)<>view_allocation (tile block).

Lemma block_bound : forall block,0<=block<Z.of_nat grid -> (v_first shape block+Z.of_nat R+1)*(C+W+64)<2^62.
Proof.
  intros block Range;unfold v_first.
  assert (0<C+W+64) by (rewrite columns_tiles;unfold s_width;nia).
  assert (block*Z.of_nat R+Z.of_nat R+1<=Z.of_nat grid*Z.of_nat R+1) by nia.
  assert ((block*Z.of_nat R+Z.of_nat R+1)*(C+W+64)<=(Z.of_nat grid*Z.of_nat R+1)*(C+W+64)) by (apply Z.mul_le_mono_nonneg_r;lia).
  lia.
Qed.

Lemma at_decompose : forall block lane member chunk start,
  v_at shape block lane member chunk start=v_row shape block member*C+v_flip shape (32*Z.of_nat chunk+lane+start).
Proof. intros;reflexivity. Qed.

(** ** What each thread does in each phase *)
Definition out_value block lane (t:nat) (member chunk:nat) :=
  scan_raw shape input_raw (v_row_base shape block member) (stored_count shape (t*Z.to_nat W+(32*chunk+Z.to_nat lane))).
Definition thread_copy thread t := let b:=block_of thread in
  copy_events shape cfg (context thread) rows b (lane_of thread) element (tile b) (tile_domain b) (tile_base b)
    (mtile b) (mtile_domain b) (mtile_base b) mask_word t.
Definition thread_events thread ph :=
  let b:=block_of thread in let l:=lane_of thread in let t:=(ph/3)%nat in
  match (ph mod 3)%nat with
  | 0%nat=>if Nat.eqb ph 0 then prefix_events shape cfg limits (launch thread) rows b l input_bytes mask_bytes input input_domain input_base
      mask mask_domain mask_base++thread_copy thread 0
    else if Nat.ltb t tiles then thread_copy thread t
    else []
  | 1%nat=>next_events shape cfg (context thread) rows b l input_bytes mask_bytes input input_domain input_base mask mask_domain mask_base t++
      owner_scan_events shape cfg (context thread) rows b l input_bytes mask_bytes (tile b) (tile_domain b) (tile_base b)
        (mtile b) (mtile_domain b) (mtile_base b) t
  | _=>out_events shape cfg (context thread) rows b l (tile b) (tile_domain b) (tile_base b) output output_domain output_base
      (offset t) (out_value b l t) end.
Definition phase_site ph := match (ph mod 3)%nat with 0%nat=>site_copy | 1%nat=>site_scan | _=>site_out end.

Local Notation the_prefix_env thread:=(prefix_env shape cfg rows (block_of thread) (lane_of thread) input_bytes mask_bytes input output
  (tile (block_of thread)) mask (mtile (block_of thread))).
Local Notation the_tile_env thread:=(tile_env shape cfg rows (block_of thread) (lane_of thread) input_bytes mask_bytes input output
  mask (tile (block_of thread)) (mtile (block_of thread))).
Local Notation bindings thread t:=(scan_assoc shape cfg rows (block_of thread) (lane_of thread) input_bytes mask_bytes t++
  [(id_next,fb (next_carry shape cfg rows (block_of thread) (lane_of thread) input_bytes mask_bytes t))]).

Definition thread_spec thread ph control : Prop :=
  (ph=0%nat /\ control=thread_state (collective_thread thread)) \/
  (exists t,ph=(3*t+1)%nat /\ (t<tiles)%nat /\ exists penv env,the_prefix_env thread penv /\ the_tile_env thread t env /\
     control=scan_start shape penv t env) \/
  (exists t,ph=(3*t+2)%nat /\ (t<tiles)%nat /\ exists penv env local,the_prefix_env thread penv /\ the_tile_env thread t env /\
     binds_exactly env local (bindings thread t) /\ control=out_start shape penv t local) \/
  (exists t,ph=(3*t+3)%nat /\ (t<tiles)%nat /\ exists penv env local,the_prefix_env thread penv /\ the_tile_env thread t env /\
     binds_exactly env local (bindings thread t) /\ control=yield_start shape penv t local).

Record frozen_spec block ph frozen : Prop := {
  fs_headers:memory_headers_equal memory frozen;
  fs_input:forall g,0<=g<rows*C -> word_at frozen (view_allocation input) g (input_bytes g);
  fs_mask:shape_masked shape=true -> forall q,0<=q<mask_extent -> word_at frozen (view_allocation mask) q (mask_bytes q);
  fs_copy:forall t member column,ph=(3*t+1)%nat -> (member<R)%nat -> (column<Z.to_nat W)%nat ->
    v_active shape rows block member=true ->
    word_at frozen (view_allocation (tile block)) (Z.of_nat member*P+Z.of_nat column)
      (flat_store_bytes cfg (element (mirror shape (v_row_base shape block member+offset t+Z.of_nat column))));
  fs_mcopy:forall t member column,ph=(3*t+1)%nat -> shape_masked shape=true -> (member<R)%nat -> (column<8*K)%nat ->
    v_active shape rows block member=true ->
    word_at frozen (view_allocation (mtile block)) (Z.of_nat member*MP+Z.of_nat column)
      (flat_store_bytes cfg (mask_word (v_row_wbase shape block member+woffset t+Z.of_nat column)));
  fs_scan:forall t member column,ph=(3*t+2)%nat -> (member<R)%nat -> (column<Z.to_nat W)%nat ->
    v_active shape rows block member=true ->
    word_at frozen (view_allocation (tile block)) (Z.of_nat member*P+Z.of_nat column)
      (flat_store_bytes cfg (scan_raw shape input_raw (v_row_base shape block member) (stored_count shape (t*Z.to_nat W+column))));
}.

Definition fuel:=(full_prefix_bound shape+1+(2*K+2)*R+scan_bound shape+(3*K+2)*R+4)%nat.

Definition barrier_stop ph stop next : Prop :=
  exists operation following env continuation,
    stop=ThreadRunning YieldExit (s_tile_types shape) (RegionDo (BarrierInstruction operation []) following) env continuation /\
    barrier_declaration_check operation=true /\ barrier_site operation=phase_site ph /\
    active_loop_indices continuation=[offset (ph/3)] /\ next=ThreadRunning YieldExit (s_tile_types shape) following env continuation.

Lemma loops_at : forall penv t,active_loop_indices (tile_continuation shape penv t)=[offset t].
Proof. intros penv t;cbn [active_loop_indices tile_continuation tile_loop loop_next_index loop_step];f_equal;lia. Qed.

Lemma frozen_input : forall thread ph frozen,pool_thread thread -> frozen_spec (block_of thread) ph frozen ->
  input_ready shape cfg (context thread) rows input_bytes input input_domain input_base capacity frozen.
Proof.
  intros thread ph frozen Pool Frozen;destruct (pt_input _ Pool) as [View _].
  split;[exact (view_at_headers _ _ _ _ _ _ _ _ _ _ View (fs_headers _ _ _ Frozen))|exact (fs_input _ _ _ Frozen)].
Qed.
Lemma frozen_mask : forall thread ph frozen,pool_thread thread -> frozen_spec (block_of thread) ph frozen ->
  mask_ready shape cfg (context thread) mask_bytes mask mask_domain mask_base mask_extent frozen.
Proof.
  intros thread ph frozen Pool Frozen Masked;destruct (pt_mask _ Pool Masked) as [View _].
  split;[exact (view_at_headers _ _ _ _ _ _ _ _ _ _ View (fs_headers _ _ _ Frozen))|exact (fs_mask _ _ _ Frozen Masked)].
Qed.
Lemma frozen_tile : forall thread ph frozen,pool_thread thread -> frozen_spec (block_of thread) ph frozen ->
  tile_ready shape cfg (context thread) (tile (block_of thread)) (tile_domain (block_of thread)) (tile_base (block_of thread)) frozen.
Proof.
  intros thread ph frozen Pool Frozen;destruct (pt_tile _ Pool) as [Read Write].
  split;[exact (view_at_headers _ _ _ _ _ _ _ _ _ _ Read (fs_headers _ _ _ Frozen))|
    exact (view_at_headers _ _ _ _ _ _ _ _ _ _ Write (fs_headers _ _ _ Frozen))].
Qed.
Lemma frozen_mtile : forall thread ph frozen,pool_thread thread -> frozen_spec (block_of thread) ph frozen ->
  mtile_ready shape cfg limits (launch thread) (mtile (block_of thread)) (mtile_domain (block_of thread)) (mtile_base (block_of thread)) frozen.
Proof.
  intros thread ph frozen Pool Frozen Masked;destruct (pt_mtile _ Pool Masked) as [Read Write].
  split;[exact (view_at_headers _ _ _ _ _ _ _ _ _ _ Read (fs_headers _ _ _ Frozen))|
    exact (view_at_headers _ _ _ _ _ _ _ _ _ _ Write (fs_headers _ _ _ Frozen))].
Qed.

(** An owner's tile row of mask words, read at scan position [column]: word [column/4] of the row's words in the tile. *)
Lemma owner_word_index : forall block lane t column,0<=block -> 0<=lane -> shape_masked shape=true ->
  (owner_row_base shape block lane+Z.of_nat (t*Z.to_nat W+column))/4=
  v_row_wbase shape block (Z.to_nat lane)+woffset t+Z.of_nat column/4.
Proof.
  intros block lane t column Block Lane Masked.
  assert (Quarter:C=4*(Z.of_nat tiles*(8*Z.of_nat K))) by (rewrite columns_tiles;unfold s_width;ring).
  assert (Q:C/4=Z.of_nat tiles*(8*Z.of_nat K)) by (rewrite Quarter;rewrite Z.mul_comm,Z.div_mul;lia).
  unfold owner_row_base,v_row_wbase,v_row,tile_woffset;rewrite Q,Z2Nat.id by lia.
  replace (Z.of_nat (t*Z.to_nat W+column)) with (Z.of_nat t*(32*Z.of_nat K)+Z.of_nat column) by (unfold s_width;lia).
  rewrite Quarter.
  replace ((v_first shape block+lane)*(4*(Z.of_nat tiles*(8*Z.of_nat K)))+(Z.of_nat t*(32*Z.of_nat K)+Z.of_nat column)) with
    (Z.of_nat column+((v_first shape block+lane)*(Z.of_nat tiles*(8*Z.of_nat K))+Z.of_nat t*(8*Z.of_nat K))*4) by ring.
  rewrite Z.div_add by lia;ring.
Qed.

Theorem thread_phase : forall index thread ph control frozen,nth_error threads index=Some thread -> (ph<=3*tiles)%nat ->
  thread_spec thread ph control -> frozen_spec (block_of thread) ph frozen ->
  exists steps stop final_memory,phase_run Index64 cfg (context thread) control frozen steps stop final_memory /\
    at_stop stop=true /\ (length steps<=fuel)%nat /\ run_events steps=thread_events thread ph /\
    ((ph<3*tiles)%nat -> exists next,barrier_stop ph stop next /\ thread_spec thread (S ph) next) /\
    (ph=3*tiles -> stop=ThreadFinished)%nat.
Proof.
  intros index thread ph control frozen Found Bound Spec Frozen.
  pose proof (pool_threads index thread Found) as Pool.
  pose proof (pt_checked _ Pool) as Checked.
  pose proof (pt_lane_range _ Pool) as Lane;pose proof (pt_block_range _ Pool) as Block.
  pose proof (block_bound (block_of thread) Block) as Bound_block.
  pose proof (frozen_input thread ph frozen Pool Frozen) as Input.
  pose proof (frozen_mask thread ph frozen Pool Frozen) as Masks.
  pose proof (frozen_tile thread ph frozen Pool Frozen) as [Read Write].
  pose proof (frozen_mtile thread ph frozen Pool Frozen) as Mtile.
  set (b:=block_of thread) in *;set (l:=lane_of thread) in *.
  destruct Spec as [[-> ->]|[[t [-> [Tile [penv [env [Prefix [Env ->]]]]]]]|[[t [-> [Tile [penv [env [local [Prefix [Env [Binds ->]]]]]]]]]|
    [t [-> [Tile [penv [env [local [Prefix [Env [Binds ->]]]]]]]]]]]].
  - destruct (pt_seed _ Pool) as [seed [State Seed]];rewrite State.
    destruct (first_phase shape cfg limits (launch thread) Checked width rows b l (pt_lane _ Pool) (pt_block _ Pool) Lane ltac:(lia)
      rows_range rows_bound members_range chunks_range pairs_range tiles tiles_range columns_tiles Bound_block masked_forward input_bytes
      mask_bytes input input_domain input_base output capacity capacity_range mask mask_domain mask_base mask_extent mask_extent_range
      (tile b) (tile_domain b) (tile_base b) (mtile b) (mtile_domain b) (mtile_base b) mode code operation initial_ok seed frozen Seed Input
      Masks Write Mtile)
      as [steps [final [penv [env0 [Run [Events [Prefix [Env0 [Headers Length]]]]]]]]].
    exists steps,(copy_stop shape penv 0 env0),final;split;[exact Run|split;[reflexivity|split;[unfold fuel;lia|split;[exact Events|split]]]].
    + intros _;eexists;split;[unfold copy_stop,s_barrier;do 4 eexists;split;[reflexivity|split;[reflexivity|split;[reflexivity|
        split;[apply loops_at|reflexivity]]]]|].
      right;left;exists 0%nat;split;[reflexivity|split;[lia|exists penv,env0;split;[exact Prefix|split;[exact Env0|reflexivity]]]].
    + intros Zero;lia.
  - destruct (phase_parts t 1 ltac:(lia)) as [Div Mod].
    assert (Words:v_owner shape rows b l=true ->
        scan_words shape cfg l element (tile b) (owner_row_base shape b l) (t*Z.to_nat W) 0 frozen /\
        mask_words shape cfg l mask_word (mtile b) (owner_row_base shape b l) (t*Z.to_nat W) frozen).
    { intros Owner;unfold v_owner,v_owner_lane,v_owner_active in Owner;apply Bool.andb_true_iff in Owner as [Lane_owner Active].
      apply Z.ltb_lt in Lane_owner;apply Z.ltb_lt in Active.
      assert (Is_active:v_active shape rows b (Z.to_nat l)=true) by (unfold v_active,v_row;rewrite Z2Nat.id by lia;apply Z.ltb_lt;exact Active).
      split.
      - intros column [_ Column].
        pose proof (fs_copy _ _ _ Frozen t (Z.to_nat l) column eq_refl ltac:(lia) Column Is_active) as Word.
        unfold owner_row_base;unfold v_row_base,v_row,tile_offset in Word;rewrite !Z2Nat.id in Word by lia.
        replace ((v_first shape b+l)*C+Z.of_nat (t*Z.to_nat W+column)) with ((v_first shape b+l)*C+Z.of_nat t*W+Z.of_nat column)
          by (unfold s_width in *;lia).
        exact Word.
      - intros Masked column Column.
        assert (Q:(Z.of_nat column/4<8*Z.of_nat K)) by (apply Z.div_lt_upper_bound;unfold s_width in Column;lia).
        pose proof (fs_mcopy _ _ _ Frozen t (Z.to_nat l) (Z.to_nat (Z.of_nat column/4)) eq_refl Masked ltac:(lia)
          ltac:(pose proof (Z.div_pos (Z.of_nat column) 4);lia) Is_active) as Word.
        rewrite !Z2Nat.id in Word by (try apply Z.div_pos;lia).
        rewrite owner_word_index by (lia||exact Masked).
        exact Word. }
    destruct (scan_phase shape cfg limits (launch thread) Checked rows b l Lane ltac:(lia) members_range chunks_range pairs_range
      tiles tiles_range columns_tiles Bound_block masked_forward input_bytes mask_bytes input input_domain input_base output capacity
      capacity_range mask mask_domain mask_base mask_extent mask_extent_range (tile b) (tile_domain b) (tile_base b) (mtile b)
      (mtile_domain b) (mtile_base b) mode code operation initial_ok penv t env frozen Tile Env Input Masks (conj Read Write)
      (fun Masked=>conj (proj1 (Mtile Masked)) (tiles_apart b Block Masked)) Words)
      as [steps [local [final [Run [Events [Binds [Headers Length]]]]]]].
    exists steps,(scan_stop shape penv t local),final;split;[exact Run|split;[reflexivity|split;[unfold fuel;lia|split]]].
    + rewrite Events;unfold thread_events;rewrite Mod,Div;reflexivity.
    + split;[intros _;eexists;split|intros E;lia].
      * unfold scan_stop,s_barrier;do 4 eexists;split;[reflexivity|split;[reflexivity|split;[unfold phase_site;rewrite Mod;reflexivity|
          split;[rewrite Div;apply loops_at|reflexivity]]]].
      * right;right;left;exists t;split;[lia|split;[exact Tile|exists penv,env,local;split;[exact Prefix|split;[exact Env|split;[exact Binds|reflexivity]]]]].
  - destruct (phase_parts t 2 ltac:(lia)) as [Div Mod].
    assert (Memory:out_memory shape cfg (context thread) rows b l (tile b) (tile_domain b) (tile_base b) output output_domain output_base capacity
      (out_value b l t) frozen).
    { split;[exact Read|split;[exact (view_at_headers _ _ _ _ _ _ _ _ _ _ (pt_output _ Pool) (fs_headers _ _ _ Frozen))|]].
      intros member chunk Member Chunk Active.
      pose proof (fs_scan _ _ _ Frozen t member (32*chunk+Z.to_nat l) eq_refl Member ltac:(unfold s_width;lia) Active) as Word.
      replace (Z.of_nat member*P+Z.of_nat (32*chunk+Z.to_nat l)) with (v_cell shape l member chunk) in Word
        by (unfold v_cell,v_cell_offset;lia).
      exact Word. }
    destruct (out_phase shape cfg limits (launch thread) Checked rows b l (pt_block _ Pool) Lane ltac:(lia) members_range chunks_range
      pairs_range tiles tiles_range columns_tiles Bound_block masked_forward input_bytes mask_bytes input output output_domain output_base
      capacity capacity_range mask (tile b) (tile_domain b) (tile_base b) (mtile b) (tile_output_distinct b) penv t env local frozen
      (out_value b l t) Tile Env Binds
      (fun member chunk=>scan_raw_ok shape input_raw mode code operation (scan_input_ok shape element mask_word
        (fun g=>word_raw_ok cfg (input_bytes g))) initial_ok _ _) Memory)
      as [steps [final [Run [Events [Headers Length]]]]].
    exists steps,(out_stop shape penv t local),final;split;[exact Run|split;[reflexivity|split;[unfold fuel;lia|split]]].
    + rewrite Events;unfold thread_events;rewrite Mod,Div;reflexivity.
    + split;[intros _;eexists;split|intros E;lia].
      * unfold out_stop,s_barrier;do 4 eexists;split;[reflexivity|split;[reflexivity|split;[unfold phase_site;rewrite Mod;reflexivity|
          split;[rewrite Div;apply loops_at|reflexivity]]]].
      * right;right;right;exists t;split;[lia|split;[exact Tile|exists penv,env,local;split;[exact Prefix|split;[exact Env|split;[exact Binds|reflexivity]]]]].
  - destruct (phase_parts (S t) 0 ltac:(lia)) as [Div Mod];replace (3*S t+0)%nat with (3*t+3)%nat in Div,Mod by lia.
    destruct (Nat.lt_ge_cases (S t) tiles) as [More|Last].
    + destruct (yield_next shape cfg limits (launch thread) Checked rows b l Lane ltac:(lia) members_range chunks_range pairs_range tiles
        tiles_range columns_tiles Bound_block masked_forward input_bytes mask_bytes input output mask (tile b) (tile_domain b) (tile_base b)
        (mtile b) (mtile_domain b) (mtile_base b) mode code operation initial_ok (tile_output_distinct b) (fun _=>mtile_output_distinct b)
        penv t env local frozen More Prefix Binds Write Mtile) as [steps [final [env2 [Run [Events [Env2 [Headers Length]]]]]]].
      exists steps,(copy_stop shape penv (S t) env2),final;split;[exact Run|split;[reflexivity|split;[unfold fuel;lia|split]]].
      * rewrite Events;unfold thread_events,thread_copy;rewrite Mod,Div,(proj2 (Nat.eqb_neq (3*t+3) 0) ltac:(lia)),
          (proj2 (Nat.ltb_lt _ _) More);reflexivity.
      * split;[intros _;eexists;split|intros E;lia].
        -- unfold copy_stop,s_barrier;do 4 eexists;split;[reflexivity|split;[reflexivity|split;[unfold phase_site;rewrite Mod;reflexivity|
             split;[rewrite Div;apply loops_at|reflexivity]]]].
        -- right;left;exists (S t);split;[lia|split;[exact More|exists penv,env2;split;[exact Prefix|split;[exact Env2|reflexivity]]]].
    + assert (Tiles:S t=tiles) by lia.
      pose proof (yield_last shape cfg limits (launch thread) Checked rows b l members_range chunks_range pairs_range tiles tiles_range
        columns_tiles masked_forward input_bytes mask_bytes input output mask (tile b) (mtile b) mode code operation initial_ok
        (tile_output_distinct b) (fun _=>mtile_output_distinct b) penv t env local frozen Tiles Prefix Binds) as Run.
      exists [None;None],ThreadFinished,frozen;split;[exact Run|split;[reflexivity|split;[cbn [length];unfold fuel;lia|split]]].
      * unfold thread_events;rewrite Mod,Div,(proj2 (Nat.eqb_neq (3*t+3) 0) ltac:(lia)),(proj2 (Nat.ltb_ge (S t) tiles) ltac:(lia));reflexivity.
      * split;[intros Less;lia|reflexivity].
Qed.

(** ** Frozen memories of a block *)
Hypothesis input_not_tile:forall block,view_allocation input<>view_allocation (tile block).
Hypothesis input_not_mtile:forall block,view_allocation input<>view_allocation (mtile block).
Hypothesis input_not_output:view_allocation input<>view_allocation output.
Hypothesis mask_not_tile:forall block,shape_masked shape=true -> view_allocation mask<>view_allocation (tile block).
Hypothesis mask_not_mtile:forall block,shape_masked shape=true -> view_allocation mask<>view_allocation (mtile block).
Hypothesis mask_not_output:shape_masked shape=true -> view_allocation mask<>view_allocation output.
Hypothesis pool_cover:forall block lane,0<=block<Z.of_nat grid -> 0<=lane<32 ->
  exists index thread,nth_error threads index=Some thread /\ block_of thread=block /\ lane_of thread=lane.
Hypothesis pool_unique:forall first second left right,nth_error threads first=Some left -> nth_error threads second=Some right ->
  block_of left=block_of right -> lane_of left=lane_of right -> first=second.

Lemma prefix_reads : forall thread id,
  writes_into id (prefix_events shape cfg limits (launch thread) rows (block_of thread) (lane_of thread) input_bytes mask_bytes
    input input_domain input_base mask mask_domain mask_base).
Proof.
  intros thread id;unfold prefix_events;apply writes_into_app.
  - apply writes_into_flat_map;intros pair _.
    destruct (v_active _ _ _ _);[intros event [<-|[]] Mode;discriminate|intros e []].
  - unfold s_masked;destruct (shape_masked shape);[|intros e []].
    apply writes_into_flat_map;intros pair _;unfold wfirst_events.
    destruct (v_active _ _ _ _);[intros event [<-|[]] Mode;discriminate|intros e []].
Qed.

Lemma copy_within : forall thread t,writes_within (view_allocation (tile (block_of thread))) (view_allocation (mtile (block_of thread)))
  (thread_copy thread t).
Proof.
  intros thread t event Inside Mode;unfold thread_copy,copy_events in Inside.
  apply in_flat_map in Inside as [member [_ Inside]];unfold copy_member_events in Inside.
  destruct (v_active _ _ _ _);[|contradiction].
  apply in_app_or in Inside as [Inside|Inside].
  - apply in_map_iff in Inside as [chunk [<- _]];left;reflexivity.
  - unfold s_masked in Inside;destruct (shape_masked shape);[|contradiction].
    unfold copy_word_events in Inside;apply in_map_iff in Inside as [chunk [<- _]];right;reflexivity.
Qed.
Lemma scan_into : forall thread t,writes_into (view_allocation (tile (block_of thread)))
  (owner_scan_events shape cfg (context thread) rows (block_of thread) (lane_of thread) input_bytes mask_bytes (tile (block_of thread))
    (tile_domain (block_of thread)) (tile_base (block_of thread)) (mtile (block_of thread)) (mtile_domain (block_of thread))
    (mtile_base (block_of thread)) t).
Proof.
  intros thread t;unfold owner_scan_events;destruct (v_owner _ _ _ _);[|intros e []].
  apply writes_into_flat_map;intros column _ event Inside Mode;unfold scan_cell_events in Inside.
  apply in_app_or in Inside as [[<-|[]]|Inside];[discriminate|].
  apply in_app_or in Inside as [Inside|[<-|[]]];[|reflexivity].
  unfold s_masked in Inside;destruct (shape_masked shape);[destruct Inside as [<-|[]];discriminate|contradiction].
Qed.
Lemma next_into : forall thread t id,writes_into id
  (next_events shape cfg (context thread) rows (block_of thread) (lane_of thread) input_bytes mask_bytes input input_domain input_base
    mask mask_domain mask_base t).
Proof.
  intros thread t id;unfold next_events;apply writes_into_app.
  - apply writes_into_flat_map;intros pair _.
    destruct (fetch_flag _ _ _ _ _);[intros event [<-|[]] Mode;discriminate|intros e []].
  - unfold s_masked;destruct (shape_masked shape);[|intros e []].
    apply writes_into_flat_map;intros pair _.
    destruct (fetch_flag _ _ _ _ _);[intros event [<-|[]] Mode;discriminate|intros e []].
Qed.

Lemma thread_writes_elsewhere : forall thread ph id offset,
  id<>view_allocation (tile (block_of thread)) -> id<>view_allocation (mtile (block_of thread)) -> id<>view_allocation output ->
  cell_writes id offset (thread_events thread ph)=[].
Proof.
  intros thread ph id offset Tile Mtile Output;unfold thread_events.
  destruct (ph mod 3)%nat as [|[|]].
  - destruct (Nat.eqb ph 0);[|destruct (Nat.ltb (ph/3) tiles);[|reflexivity]].
    + rewrite cell_writes_app,(no_writes_elsewhere _ _ _ _ (prefix_reads thread (S id)) (n_Sn id)).
      eapply no_writes_outside;[apply copy_within|exact Tile|exact Mtile].
    + eapply no_writes_outside;[apply copy_within|exact Tile|exact Mtile].
  - rewrite cell_writes_app;erewrite (no_writes_elsewhere _ _ id);[|apply (next_into thread _ (S id))|apply n_Sn].
    eapply no_writes_elsewhere;[apply scan_into|exact Tile].
  - eapply no_writes_elsewhere;[apply out_writes_output|exact Output].
Qed.

Local Notation tile_id block:=(view_allocation (tile block)).
Local Notation mtile_id block:=(view_allocation (mtile block)).
Local Notation store thread:=(tile_store cfg (context thread) (tile (block_of thread)) (tile_domain (block_of thread))
  (tile_base (block_of thread))).
Local Notation mstore thread:=(mtile_word cfg (context thread) (mtile (block_of thread)) (mtile_domain (block_of thread))
  (mtile_base (block_of thread)) WriteAccess).

Lemma thread_copy_cell : forall thread t member chunk cell_lane byte,pool_thread thread -> (t<tiles)%nat ->
  (member<R)%nat -> (chunk<K)%nat -> 0<=cell_lane<32 -> 0<=byte<4 ->
  cell_writes (tile_id (block_of thread)) (4*v_cell shape cell_lane member chunk+byte) (thread_events thread (3*t))=
  if v_active shape rows (block_of thread) member && Z.eqb (lane_of thread) cell_lane then
    [store thread (v_cell shape (lane_of thread) member chunk)
      (carried_raw shape rows (block_of thread) (lane_of thread) element t (member,chunk))] else [].
Proof.
  intros thread t member chunk cell_lane byte Pool Tile Member Chunk Lane Byte.
  destruct (phase_parts t 0 ltac:(lia)) as [Div Mod];rewrite Nat.add_0_r in Div,Mod.
  unfold thread_events;rewrite Mod,Div.
  pose proof (copy_cell_writes shape cfg (context thread) rows (block_of thread) (lane_of thread) (pt_lane_range _ Pool) element mask_word
    (tile (block_of thread)) (tile_domain (block_of thread)) (tile_base (block_of thread)) (mtile (block_of thread))
    (mtile_domain (block_of thread)) (mtile_base (block_of thread)) (tiles_apart (block_of thread) (pt_block_range _ Pool)) t member chunk cell_lane byte
    Member Chunk Lane Byte) as Cells.
  destruct t as [|t].
  - cbn [Nat.eqb Nat.mul Nat.add];rewrite cell_writes_app,(no_writes_elsewhere _ _ _ _ (prefix_reads thread (S (tile_id (block_of thread))))
      (n_Sn _));cbn [app].
    exact Cells.
  - rewrite (proj2 (Nat.eqb_neq (3*S t) 0) ltac:(lia)),(proj2 (Nat.ltb_lt (S t) tiles) Tile).
    exact Cells.
Qed.

Lemma thread_mcopy_cell : forall thread t member chunk cell_lane byte,pool_thread thread -> shape_masked shape=true -> (t<tiles)%nat ->
  (member<R)%nat -> (chunk<K/4)%nat -> 0<=cell_lane<32 -> 0<=byte<4 ->
  cell_writes (mtile_id (block_of thread)) (4*v_wcell shape cell_lane member chunk+byte) (thread_events thread (3*t))=
  if v_active shape rows (block_of thread) member && Z.eqb (lane_of thread) cell_lane then
    [mstore thread (v_wcell shape (lane_of thread) member chunk)
      (wcarried_raw shape rows (block_of thread) (lane_of thread) mask_word t (member,chunk))] else [].
Proof.
  intros thread t member chunk cell_lane byte Pool Masked Tile Member Chunk Lane Byte.
  destruct (phase_parts t 0 ltac:(lia)) as [Div Mod];rewrite Nat.add_0_r in Div,Mod.
  unfold thread_events;rewrite Mod,Div.
  pose proof (copy_wcell_writes shape cfg (context thread) rows (block_of thread) (lane_of thread) (pt_lane_range _ Pool) element mask_word
    (tile (block_of thread)) (tile_domain (block_of thread)) (tile_base (block_of thread)) (mtile (block_of thread))
    (mtile_domain (block_of thread)) (mtile_base (block_of thread)) (tiles_apart (block_of thread) (pt_block_range _ Pool)) t member chunk cell_lane byte
    Masked Member Chunk Lane Byte) as Cells.
  destruct t as [|t].
  - cbn [Nat.eqb Nat.mul Nat.add];rewrite cell_writes_app,(no_writes_elsewhere _ _ _ _ (prefix_reads thread (S (mtile_id (block_of thread))))
      (n_Sn _));cbn [app].
    exact Cells.
  - rewrite (proj2 (Nat.eqb_neq (3*S t) 0) ltac:(lia)),(proj2 (Nat.ltb_lt (S t) tiles) Tile).
    exact Cells.
Qed.

Lemma thread_scan_cell : forall thread t member column byte,pool_thread thread -> (column<Z.to_nat W)%nat -> 0<=byte<4 ->
  cell_writes (tile_id (block_of thread)) (4*(Z.of_nat member*P+Z.of_nat column)+byte) (thread_events thread (3*t+1))=
  if v_owner shape rows (block_of thread) (lane_of thread) && Z.eqb (lane_of thread) (Z.of_nat member) then
    [store thread (lane_of thread*P+Z.of_nat column)
      (scan_raw shape input_raw (owner_row_base shape (block_of thread) (lane_of thread)) (stored_count shape (t*Z.to_nat W+column)))] else [].
Proof.
  intros thread t member column byte Pool Column Byte.
  destruct (phase_parts t 1 ltac:(lia)) as [Div Mod].
  unfold thread_events;rewrite Mod,Div,cell_writes_app.
  erewrite (no_writes_elsewhere _ _ (tile_id (block_of thread)));[|apply (next_into thread _ (S (tile_id (block_of thread))))|apply n_Sn].
  cbn [app].
  exact (scan_cell_writes shape cfg (context thread) rows (block_of thread) (lane_of thread) (pt_lane_range _ Pool)
    (tile (block_of thread)) (tile_domain (block_of thread)) (tile_base (block_of thread)) (mtile (block_of thread))
    (mtile_domain (block_of thread)) (mtile_base (block_of thread)) input_bytes mask_bytes
    t member column byte Column Byte).
Qed.

Lemma same_block : forall thread block,pool_thread thread -> 0<=block ->
  N.eqb (block_of_thread thread) (Z.to_N block)=Z.eqb (block_of thread) block.
Proof.
  intros thread block Pool Block;rewrite (pt_block_id _ Pool);pose proof (pt_block_range _ Pool).
  destruct (Z.eqb_spec (block_of thread) block) as [->|Different];[apply N.eqb_refl|apply N.eqb_neq;lia].
Qed.

Lemma tile_present : forall block frozen ph,0<=block<Z.of_nat grid -> frozen_spec block ph frozen -> frozen (tile_id block)<>None.
Proof.
  intros block frozen ph Block Frozen.
  destruct (pool_cover block 0 Block ltac:(lia)) as [index [thread [Found [Same _]]]].
  destruct (pt_tile _ (pool_threads _ _ Found)) as [[allocation [Ready _]] _];rewrite Same in Ready.
  pose proof (fs_headers _ _ _ Frozen (tile_id block)) as Header;rewrite (ready_found _ _ _ _ _ _ _ _ Ready) in Header.
  destruct (frozen (tile_id block));[discriminate|discriminate].
Qed.
Lemma mtile_present : forall block frozen ph,0<=block<Z.of_nat grid -> shape_masked shape=true -> frozen_spec block ph frozen ->
  frozen (mtile_id block)<>None.
Proof.
  intros block frozen ph Block Masked Frozen.
  destruct (pool_cover block 0 Block ltac:(lia)) as [index [thread [Found [Same _]]]].
  destruct (pt_mtile _ (pool_threads _ _ Found) Masked) as [[allocation [Ready _]] _];rewrite Same in Ready.
  pose proof (fs_headers _ _ _ Frozen (mtile_id block)) as Header;rewrite (ready_found _ _ _ _ _ _ _ _ Ready) in Header.
  destruct (frozen (mtile_id block));[discriminate|discriminate].
Qed.

Theorem frozen_step : forall block ph frozen select,0<=block<Z.of_nat grid -> (ph<3*tiles)%nat -> frozen_spec block ph frozen ->
  (forall index thread,nth_error threads index=Some thread ->
    select index thread=if N.eqb (block_of_thread thread) (Z.to_N block) then thread_events thread ph else []) ->
  frozen_spec block (S ph) (apply_writes frozen (pool_events select 0 threads)).
Proof.
  intros block ph frozen select Block Bound Frozen Select.
  pose proof (tile_present block frozen ph Block Frozen) as Present.
  assert (Untouched:forall id,id<>tile_id block -> id<>mtile_id block -> id<>view_allocation output -> forall position bytes,
      word_at frozen id position bytes -> word_at (apply_writes frozen (pool_events select 0 threads)) id position bytes).
  { intros id Tile Mtile Output position bytes Word;apply word_untouched;[|exact Word].
    intros byte Byte;rewrite pool_events_cell_writes;apply pool_events_nil;intros index thread Found;cbn [Nat.add].
    rewrite (Select index thread Found).
    destruct (N.eqb_spec (block_of_thread thread) (Z.to_N block)) as [Same|];[|reflexivity].
    pose proof (pool_threads _ _ Found) as Pool;rewrite (pt_block_id _ Pool) in Same.
    assert (Eq:block_of thread=block) by (pose proof (pt_block_range _ Pool);lia).
    apply thread_writes_elsewhere;rewrite ?Eq;assumption. }
  split.
  - eapply headers_trans;[exact (fs_headers _ _ _ Frozen)|apply apply_writes_headers].
  - intros g Range;apply Untouched;[apply input_not_tile|apply input_not_mtile|exact input_not_output|exact (fs_input _ _ _ Frozen g Range)].
  - intros Masked q Range;apply Untouched;[apply (mask_not_tile block Masked)|apply (mask_not_mtile block Masked)|
      exact (mask_not_output Masked)|exact (fs_mask _ _ _ Frozen Masked q Range)].
  - intros t member column Phase Member Column Active.
    assert (Ph:ph=(3*t)%nat) by lia;subst ph.
    set (k:=(column/32)%nat);set (l:=(column mod 32)%nat).
    assert (Split:column=(32*k+l)%nat) by (unfold k,l;apply Nat.div_mod;lia).
    assert (L:(l<32)%nat) by (unfold l;apply Nat.mod_upper_bound;lia).
    assert (Kk:(k<K)%nat) by (unfold s_width in Column;lia).
    destruct (pool_cover block (Z.of_nat l) Block ltac:(lia)) as [chosen_index [chosen [Found [Chosen_block Chosen_lane]]]].
    pose proof (pool_threads _ _ Found) as Chosen.
    assert (Cell:Z.of_nat member*P+Z.of_nat column=v_cell shape (Z.of_nat l) member k) by (unfold v_cell,v_cell_offset;lia).
    rewrite Cell.
    assert (Raw:carried_raw shape rows block (Z.of_nat l) element t (member,k)=
      element (mirror shape (v_row_base shape block member+offset t+Z.of_nat column))).
    { assert (Tile:(t<tiles)%nat) by lia.
      assert (Col:0<=offset t+Z.of_nat column<C).
      { unfold tile_offset;assert ((Z.of_nat t+1)*W<=Z.of_nat tiles*W) by (apply Z.mul_le_mono_nonneg_r;[unfold s_width;lia|lia]).
        rewrite columns_tiles;lia. }
      unfold carried_raw;cbn [fst snd];rewrite Active.
      replace (v_row_base shape block member+offset t+Z.of_nat column) with (v_row shape block member*C+(offset t+Z.of_nat column))
        by (unfold v_row_base;lia).
      rewrite mirror_row by exact Col;rewrite at_decompose;unfold v_flip.
      replace (32*Z.of_nat k+Z.of_nat l+offset t) with (offset t+Z.of_nat column) by lia;reflexivity. }
    apply (word_written _ _ _ _ (owner chosen) (tile_domain block) (tile_base block)
      (Bits (Integer W32) (element (mirror shape (v_row_base shape block member+offset t+Z.of_nat column)))));
      [exact Present|apply store_bytes_shape|apply store_bytes_shape|].
    intros byte Byte;rewrite pool_events_cell_writes.
    rewrite (pool_events_single _ 0 threads chosen_index chosen Found);cbn [Nat.add].
    + rewrite (Select _ _ Found),(same_block chosen block Chosen ltac:(lia)),Chosen_block,Z.eqb_refl.
      rewrite <-Chosen_block at 1;rewrite (thread_copy_cell chosen t member k (Z.of_nat l) (Z.of_nat byte) Chosen ltac:(lia) Member Kk
        ltac:(lia) ltac:(lia)).
      rewrite Chosen_block,Active,Chosen_lane,Z.eqb_refl;cbn [andb].
      rewrite Raw;reflexivity.
    + intros index thread Other Different;rewrite (Select _ _ Other).
      pose proof (pool_threads _ _ Other) as Pool.
      rewrite (same_block thread block Pool ltac:(lia));destruct (Z.eqb_spec (block_of thread) block) as [Same|];[|reflexivity].
      rewrite <-Same at 1;rewrite (thread_copy_cell thread t member k (Z.of_nat l) (Z.of_nat byte) Pool ltac:(lia) Member Kk
        ltac:(lia) ltac:(lia)).
      destruct (Z.eqb_spec (lane_of thread) (Z.of_nat l)) as [Lane|];[|rewrite Bool.andb_false_r;reflexivity].
      exfalso;apply Different;apply (pool_unique index chosen_index thread chosen Other Found);congruence.
  - intros t member column Phase Masked Member Column Active.
    assert (Ph:ph=(3*t)%nat) by lia;subst ph.
    pose proof (mtile_present block frozen (3*t) Block Masked Frozen) as Mpresent.
    pose proof (masked_chunks Masked) as Four.
    set (k:=(column/32)%nat);set (l:=(column mod 32)%nat).
    assert (Split:column=(32*k+l)%nat) by (unfold k,l;apply Nat.div_mod;lia).
    assert (L:(l<32)%nat) by (unfold l;apply Nat.mod_upper_bound;lia).
    assert (Kk:(k<K/4)%nat) by lia.
    destruct (pool_cover block (Z.of_nat l) Block ltac:(lia)) as [chosen_index [chosen [Found [Chosen_block Chosen_lane]]]].
    pose proof (pool_threads _ _ Found) as Chosen.
    assert (Cell:Z.of_nat member*MP+Z.of_nat column=v_wcell shape (Z.of_nat l) member k) by (unfold v_wcell,v_wcell_offset;lia).
    rewrite Cell.
    assert (Raw:wcarried_raw shape rows block (Z.of_nat l) mask_word t (member,k)=
      mask_word (v_row_wbase shape block member+woffset t+Z.of_nat column)).
    { unfold wcarried_raw;cbn [fst snd];rewrite Active;unfold v_wglobal,v_wcolumn.
      replace (v_row_wbase shape block member+(32*Z.of_nat k+Z.of_nat l)+woffset t) with
        (v_row_wbase shape block member+woffset t+Z.of_nat column) by lia;reflexivity. }
    apply (word_written _ _ _ _ (owner chosen) (mtile_domain block) (mtile_base block)
      (Bits (Integer W32) (mask_word (v_row_wbase shape block member+woffset t+Z.of_nat column))));
      [exact Mpresent|apply store_bytes_shape|apply store_bytes_shape|].
    intros byte Byte;rewrite pool_events_cell_writes.
    rewrite (pool_events_single _ 0 threads chosen_index chosen Found);cbn [Nat.add].
    + rewrite (Select _ _ Found),(same_block chosen block Chosen ltac:(lia)),Chosen_block,Z.eqb_refl.
      rewrite <-Chosen_block at 1;rewrite (thread_mcopy_cell chosen t member k (Z.of_nat l) (Z.of_nat byte) Chosen Masked ltac:(lia) Member Kk
        ltac:(lia) ltac:(lia)).
      rewrite Chosen_block,Active,Chosen_lane,Z.eqb_refl;cbn [andb].
      rewrite Raw;reflexivity.
    + intros index thread Other Different;rewrite (Select _ _ Other).
      pose proof (pool_threads _ _ Other) as Pool.
      rewrite (same_block thread block Pool ltac:(lia));destruct (Z.eqb_spec (block_of thread) block) as [Same|];[|reflexivity].
      rewrite <-Same at 1;rewrite (thread_mcopy_cell thread t member k (Z.of_nat l) (Z.of_nat byte) Pool Masked ltac:(lia) Member Kk
        ltac:(lia) ltac:(lia)).
      destruct (Z.eqb_spec (lane_of thread) (Z.of_nat l)) as [Lane|];[|rewrite Bool.andb_false_r;reflexivity].
      exfalso;apply Different;apply (pool_unique index chosen_index thread chosen Other Found);congruence.
  - intros t member column Phase Member Column Active.
    assert (Ph:ph=(3*t+1)%nat) by lia;subst ph.
    destruct (pool_cover block (Z.of_nat member) Block ltac:(lia)) as [chosen_index [chosen [Found [Chosen_block Chosen_lane]]]].
    pose proof (pool_threads _ _ Found) as Chosen.
    apply (word_written _ _ _ _ (owner chosen) (tile_domain block) (tile_base block)
      (Bits (Integer W32) (scan_raw shape input_raw (v_row_base shape block member) (stored_count shape (t*Z.to_nat W+column)))));
      [exact Present|apply store_bytes_shape|apply store_bytes_shape|].
    intros byte Byte;rewrite pool_events_cell_writes.
    rewrite (pool_events_single _ 0 threads chosen_index chosen Found);cbn [Nat.add].
    + rewrite (Select _ _ Found),(same_block chosen block Chosen ltac:(lia)),Chosen_block,Z.eqb_refl.
      rewrite <-Chosen_block at 1;rewrite (thread_scan_cell chosen t member column (Z.of_nat byte) Chosen Column ltac:(lia)).
      assert (Owner:v_owner shape rows block (Z.of_nat member)=true).
      { unfold v_owner,v_owner_lane,v_owner_active;unfold v_active,v_row in Active;rewrite Active,(proj2 (Z.ltb_lt _ _)) by lia;reflexivity. }
      rewrite Chosen_block,Chosen_lane,Owner,Z.eqb_refl;cbn [andb];reflexivity.
    + intros index thread Other Different;rewrite (Select _ _ Other).
      pose proof (pool_threads _ _ Other) as Pool.
      rewrite (same_block thread block Pool ltac:(lia));destruct (Z.eqb_spec (block_of thread) block) as [Same|];[|reflexivity].
      rewrite <-Same at 1;rewrite (thread_scan_cell thread t member column (Z.of_nat byte) Pool Column ltac:(lia)).
      destruct (Z.eqb_spec (lane_of thread) (Z.of_nat member)) as [Lane|];[|rewrite Bool.andb_false_r;reflexivity].
      exfalso;apply Different;apply (pool_unique index chosen_index thread chosen Other Found);congruence.
Qed.

(** ** The computed plan follows the canonical phases *)
Local Notation bstart:=(built_start settings threads memory fuel).
Local Notation bfrozen:=(built_frozen settings threads memory fuel).
Local Notation bresult ph index:=(run_result settings threads fuel (fst (built settings threads memory fuel ph))
  (snd (built settings threads memory fuel ph)) index).

Lemma built_frozen_succ : forall block ph,
  bfrozen block (S ph)=apply_writes (bfrozen block ph)
    (built_events settings threads fuel (fst (built settings threads memory fuel ph)) (snd (built settings threads memory fuel ph)) block).
Proof. intros block ph;unfold built_frozen;cbn [built];destruct (built settings threads memory fuel ph);reflexivity. Qed.

Lemma initial_frozen : forall block,0<=block<Z.of_nat grid -> frozen_spec block 0 memory.
Proof.
  intros block Block;destruct (pool_cover block 0 Block ltac:(lia)) as [index [thread [Found _]]].
  destruct (pt_input _ (pool_threads _ _ Found)) as [_ Words].
  split;[intros id;reflexivity|exact Words| |intros;lia|intros;lia|intros;lia].
  intros Masked;exact (proj2 (pt_mask _ (pool_threads _ _ Found) Masked)).
Qed.

Theorem built_follows : forall ph,(ph<=3*tiles)%nat ->
  (forall index thread,nth_error threads index=Some thread -> thread_spec thread ph (bstart index ph)) /\
  (forall block,0<=block<Z.of_nat grid -> frozen_spec block ph (bfrozen (Z.to_N block) ph)).
Proof.
  induction ph as [|ph IH];intros Bound.
  - split.
    + intros index thread Found;left;split;[reflexivity|].
      unfold built_start;cbn [built fst];unfold initial_at,thread_at;rewrite Found;reflexivity.
    + intros block Block;unfold built_frozen;cbn [built snd];exact (initial_frozen block Block).
  - destruct (IH ltac:(lia)) as [Starts Frozens].
    assert (Run:forall index thread,nth_error threads index=Some thread ->
      exists steps stop final,bresult ph index=Some (steps,stop,final) /\ run_events steps=thread_events thread ph /\
        (exists next,barrier_stop ph stop next /\ thread_spec thread (S ph) next)).
    { intros index thread Found;pose proof (pool_threads _ _ Found) as Pool.
      pose proof (Frozens (block_of thread) (pt_block_range _ Pool)) as Frozen.
      rewrite <-(pt_block_id _ Pool) in Frozen.
      destruct (thread_phase index thread ph (bstart index ph) (bfrozen (block_of_thread thread) ph) Found ltac:(lia)
        (Starts index thread Found) Frozen) as [steps [stop [final [Phase [Stop [Length [Events [Next _]]]]]]]].
      exists steps,stop,final;split;[|split;[exact Events|exact (Next ltac:(lia))]].
      unfold run_result;rewrite (context_at_found settings threads _ _ Found),(block_at_found threads _ _ Found).
      apply run_to_stop_complete;[rewrite width;exact Phase|exact Stop|exact Length]. }
    split.
    + intros index thread Found;destruct (Run index thread Found) as [steps [stop [final [Result [_ [next [Barrier Spec]]]]]]].
      rewrite built_start_succ;unfold built_stop;rewrite Result;cbn [result_stop].
      destruct Barrier as [barrier [following [env [continuation [-> [_ [_ [_ ->]]]]]]]];exact Spec.
    + intros block Block;rewrite built_frozen_succ.
      apply frozen_step;[exact Block|lia|exact (Frozens block Block)|].
      intros index thread Found;unfold built_events.
      destruct (Run index thread Found) as [steps [stop [final [Result [Events _]]]]].
      rewrite Result;cbn [result_steps];rewrite Events;reflexivity.
Qed.

Theorem built_thread_events : forall index thread ph,nth_error threads index=Some thread -> (ph<=3*tiles)%nat ->
  run_events (built_steps settings threads memory fuel index ph)=thread_events thread ph /\
  exists steps stop final,bresult ph index=Some (steps,stop,final) /\ phase_run Index64 cfg (context thread) (bstart index ph)
    (bfrozen (block_of_thread thread) ph) steps stop final /\
    ((ph<3*tiles)%nat -> exists next,barrier_stop ph stop next /\ thread_spec thread (S ph) next) /\ (ph=3*tiles -> stop=ThreadFinished)%nat.
Proof.
  intros index thread ph Found Bound;destruct (built_follows ph Bound) as [Starts Frozens].
  pose proof (pool_threads _ _ Found) as Pool.
  pose proof (Frozens (block_of thread) (pt_block_range _ Pool)) as Frozen;rewrite <-(pt_block_id _ Pool) in Frozen.
  destruct (thread_phase index thread ph (bstart index ph) (bfrozen (block_of_thread thread) ph) Found Bound
    (Starts index thread Found) Frozen) as [steps [stop [final [Phase [Stop [Length [Events [Next Last]]]]]]]].
  assert (Result:bresult ph index=Some (steps,stop,final)).
  { unfold run_result;rewrite (context_at_found settings threads _ _ Found),(block_at_found threads _ _ Found).
    apply run_to_stop_complete;[rewrite width;exact Phase|exact Stop|exact Length]. }
  split;[unfold built_steps;rewrite Result;exact Events|].
  exists steps,stop,final;split;[exact Result|split;[exact Phase|split;[exact Next|exact Last]]].
Qed.

(** ** Where each thread's events lie *)
Definition tile_cell_of thread ph cell :=
  (((ph mod 3=0 \/ ph mod 3=2)%nat /\ exists member chunk,(member<R)%nat /\ (chunk<K)%nat /\
     cell=v_cell shape (lane_of thread) member chunk) \/
   ((ph mod 3=1)%nat /\ 0<=lane_of thread<Z.of_nat R /\ exists column,(column<Z.to_nat W)%nat /\ cell=lane_of thread*P+Z.of_nat column)).
Definition mtile_cell_of thread ph access cell :=
  ((ph mod 3=0)%nat /\ exists member chunk,(member<R)%nat /\ (chunk<K/4)%nat /\ cell=v_wcell shape (lane_of thread) member chunk) \/
  ((ph mod 3=1)%nat /\ access=ReadAccess /\ 0<=cell<Z.of_nat R*MP).
Definition output_cell_of thread ph g :=
  (ph mod 3=2)%nat /\ exists member chunk,(member<R)%nat /\ (chunk<K)%nat /\ v_active shape rows (block_of thread) member=true /\
    g=v_at shape (block_of thread) (lane_of thread) member chunk (offset (ph/3)).
Definition event_kind thread ph event :=
  (event_mode event=ReadAccess /\ event_domain event=input_domain /\ event_base event=input_base /\ event_width event=Store32 /\
    exists g,event_offset event=4*g /\ 0<=g<rows*C) \/
  (event_domain event=tile_domain (block_of thread) /\ event_base event=tile_base (block_of thread) /\ event_width event=Store32 /\
    exists cell,event_offset event=4*cell /\ tile_cell_of thread ph cell) \/
  (event_mode event=WriteAccess /\ event_domain event=output_domain /\ event_base event=output_base /\ event_width event=Store32 /\
    exists g,event_offset event=4*g /\ output_cell_of thread ph g) \/
  (shape_masked shape=true /\ event_mode event=ReadAccess /\ event_domain event=mask_domain /\ event_base event=mask_base /\
    event_width event=Store32 /\ exists q,event_offset event=4*q /\ 0<=q<mask_extent) \/
  (shape_masked shape=true /\ event_domain event=mtile_domain (block_of thread) /\ event_base event=mtile_base (block_of thread) /\
    event_width event=Store32 /\ exists cell,event_offset event=4*cell /\ mtile_cell_of thread ph (event_mode event) cell).

Lemma column_range : forall t chunk lane,(t<tiles)%nat -> (chunk<K)%nat -> 0<=lane<32 ->
  0<=32*Z.of_nat chunk+lane+offset t<C.
Proof.
  intros t chunk lane Tile Chunk Lane;unfold tile_offset.
  assert (Le:(Z.of_nat t+1)*W<=Z.of_nat tiles*W) by (apply Z.mul_le_mono_nonneg_r;[unfold s_width;lia|lia]).
  assert (32*Z.of_nat chunk+lane<W) by (unfold s_width;lia).
  assert (0<=Z.of_nat t*W) by (apply Z.mul_nonneg_nonneg;unfold s_width;lia).
  rewrite columns_tiles;lia.
Qed.
Lemma row_index : forall row column,0<=column<C -> 0<=row<rows -> 0<=row*C+column<rows*C.
Proof.
  intros row column Column Row;assert ((row+1)*C<=rows*C) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (0<=row*C) by (apply Z.mul_nonneg_nonneg;lia);lia.
Qed.

Lemma at_row_index : forall block lane member chunk t,0<=block -> 0<=lane<32 -> (chunk<K)%nat -> (t<tiles)%nat ->
  v_row shape block member<rows -> 0<=v_at shape block lane member chunk (offset t)<rows*C.
Proof.
  intros block lane member chunk t Block Lane Chunk Tile Row;rewrite at_decompose.
  apply row_index;[apply v_flip_range,column_range;assumption|unfold v_row,v_first in *;split;[nia|lia]].
Qed.

(** A row's mask words, at word column [w] below [C/4], lie in the mask's first [rows*C/4] words. *)
Lemma word_row_index : forall block member w,0<=block -> v_row shape block member<rows -> 0<=w<C/4 ->
  0<=v_row_wbase shape block member+w<mask_extent.
Proof.
  intros block member w Block Row Range.
  assert (Quarter:C=4*(C/4)) by (rewrite columns_tiles;unfold s_width;
    replace (Z.of_nat tiles*(32*Z.of_nat K)) with (4*(Z.of_nat tiles*(8*Z.of_nat K))) by ring;rewrite Z.mul_comm,Z.div_mul by lia;ring).
  assert (Q:0<=C/4) by lia.
  assert (Rows:(v_row shape block member+1)*(C/4)<=rows*(C/4)) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (Total:rows*(C/4)<=mask_extent) by (assert (rows*C=4*(rows*(C/4))) by (rewrite Quarter at 1;ring);lia).
  assert (0<=v_row shape block member) by (unfold v_row,v_first;nia).
  unfold v_row_wbase;nia.
Qed.
Lemma tile_words : 8*Z.of_nat K<=C/4.
Proof. apply Z.div_le_lower_bound;[lia|rewrite columns_tiles;unfold s_width;nia]. Qed.

Lemma pair_ranges : forall pair,In pair (s_pairs shape) -> (fst pair<R)%nat /\ (snd pair<K)%nat.
Proof. intros [m k] Inside;unfold s_pairs,s_members,s_chunks in Inside;apply in_prod_iff in Inside as [M Kk];apply in_seq in M;apply in_seq in Kk;cbn [fst snd];lia. Qed.

Lemma wcell_bound : forall lane member chunk,0<=lane<32 -> (member<R)%nat -> (chunk<K/4)%nat ->
  0<=v_wcell shape lane member chunk<Z.of_nat R*MP.
Proof.
  intros lane member chunk Lane Member Chunk;unfold v_wcell,v_wcell_offset,s_mpitch.
  assert (Four:(4*(K/4)<=K)%nat) by (apply Nat.Div0.mul_div_le).
  assert (Z.of_nat member+1<=Z.of_nat R) by lia;assert (32*Z.of_nat chunk+lane<8*Z.of_nat K+1) by lia;nia.
Qed.
Lemma tcell_bound : forall thread ph cell,pool_thread thread -> tile_cell_of thread ph cell -> 0<=cell<Z.of_nat R*P.
Proof.
  intros thread ph cell Pool [[_ [member [chunk [Member [Chunk ->]]]]]|[_ [Lane [column [Column ->]]]]].
  - pose proof (pt_lane_range _ Pool);unfold v_cell,v_cell_offset,s_pitch,s_width.
    assert (Z.of_nat member+1<=Z.of_nat R) by lia;assert (32*Z.of_nat chunk+lane_of thread<32*Z.of_nat K+1) by lia;nia.
  - unfold s_pitch,s_width in *;assert (Z.of_nat column<32*Z.of_nat K) by lia;assert (lane_of thread+1<=Z.of_nat R) by lia;nia.
Qed.
Lemma mcell_bound : forall thread ph access cell,pool_thread thread -> mtile_cell_of thread ph access cell -> 0<=cell<Z.of_nat R*MP.
Proof.
  intros thread ph access cell Pool [[_ [member [chunk [Member [Chunk ->]]]]]|[_ [_ Range]]];[|exact Range].
  apply wcell_bound;[exact (pt_lane_range _ Pool)|exact Member|exact Chunk].
Qed.

Theorem thread_events_kinds : forall thread ph event,pool_thread thread -> (ph<=3*tiles)%nat ->
  In event (thread_events thread ph) -> event_kind thread ph event.
Proof.
  intros thread ph event Pool Bound Inside.
  pose proof (pt_lane_range _ Pool) as Lane;pose proof (pt_block_range _ Pool) as Block.
  set (b:=block_of thread) in *;set (l:=lane_of thread) in *.
  assert (Copy:forall t,(t<tiles)%nat -> (ph mod 3=0)%nat -> In event (thread_copy thread t) -> event_kind thread ph event).
  { intros t Tile Mod Event;unfold thread_copy,copy_events in Event;fold b l in Event.
    apply in_flat_map in Event as [member [Member Event]];unfold s_members in Member;apply in_seq in Member.
    unfold copy_member_events in Event;destruct (v_active _ _ _ _);[|contradiction].
    apply in_app_or in Event as [Event|Event].
    - apply in_map_iff in Event as [chunk [<- Chunk]];unfold s_chunks in Chunk;apply in_seq in Chunk.
      right;left;split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
      eexists;split;[reflexivity|left;split;[left;exact Mod|exists member,chunk;split;[lia|split;[lia|reflexivity]]]].
    - unfold s_masked in Event;destruct (Bool.bool_dec (shape_masked shape) true) as [Masked|Unmasked];[rewrite Masked in Event|apply Bool.not_true_is_false in Unmasked;rewrite Unmasked in Event;contradiction].
      unfold copy_word_events in Event;apply in_map_iff in Event as [chunk [<- Chunk]];unfold s_wchunks in Chunk;apply in_seq in Chunk.
      right;right;right;right;split;[exact Masked|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
      eexists;split;[reflexivity|left;split;[exact Mod|exists member,chunk;split;[lia|split;[lia|reflexivity]]]]. }
  unfold thread_events in Inside;fold b l in Inside.
  destruct (phase_cases ph) as [-> | [t [-> | [-> | ->]]]].
  - cbn [Nat.modulo Nat.eqb Nat.divmod fst snd Nat.div] in Inside;apply in_app_or in Inside as [Prefix|Event];[|apply (Copy 0%nat);
      [lia|reflexivity|exact Event]].
    unfold prefix_events in Prefix;apply in_app_or in Prefix as [Prefix|Prefix].
    + apply in_flat_map in Prefix as [[member chunk] [Pair Event]];destruct (pair_ranges
        (member,chunk) Pair) as [Member Chunk];cbn [fst snd] in *.
      destruct (v_active shape rows b member) eqn:Active;[|contradiction];destruct Event as [<-|[]].
      left;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
      eexists;split;[reflexivity|].
      unfold v_active in Active;apply Z.ltb_lt in Active.
      rewrite <-v_at_zero;replace 0 with (offset 0) by reflexivity.
      apply at_row_index;[lia|lia|exact Chunk|lia|exact Active].
    + unfold s_masked in Prefix;destruct (Bool.bool_dec (shape_masked shape) true) as [Masked|Unmasked];[rewrite Masked in Prefix|apply Bool.not_true_is_false in Unmasked;rewrite Unmasked in Prefix;contradiction].
      apply in_flat_map in Prefix as [[member chunk] [Pair Event]];destruct (wpairs_inside shape (member,chunk) Pair) as [Member Chunk].
      cbn [fst snd] in *;unfold wfirst_events in Event;cbn [fst snd] in Event.
      destruct (v_active shape rows b member) eqn:Active;[|contradiction];destruct Event as [<-|[]].
      right;right;right;left;split;[exact Masked|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]]].
      eexists;split;[reflexivity|].
      unfold v_active in Active;apply Z.ltb_lt in Active.
      pose proof tile_words as Words;assert (Four:(4*(K/4)<=K)%nat) by (apply Nat.Div0.mul_div_le).
      unfold v_wglobal;apply word_row_index;[lia|exact Active|unfold v_wcolumn;lia].
  - destruct (phase_parts t 1 ltac:(lia)) as [Div Mod];rewrite Mod,Div in Inside.
    apply in_app_or in Inside as [Next|Scan].
    + unfold next_events in Next;apply in_app_or in Next as [Next|Next].
      * apply in_flat_map in Next as [[member chunk] [Pair Event]];destruct (pair_ranges
          (member,chunk) Pair) as [Member Chunk];cbn [fst snd] in *.
        destruct (fetch_flag shape rows b t member) eqn:Fetch;[|contradiction];destruct Event as [<-|[]].
        left;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
        eexists;split;[reflexivity|].
        unfold fetch_flag,tile_more in Fetch;apply Bool.andb_true_iff in Fetch as [Active More];apply Z.ltb_lt in More.
        unfold v_active in Active;apply Z.ltb_lt in Active.
        assert (Next_tile:(S t<tiles)%nat).
        { destruct (Nat.lt_ge_cases (S t) tiles);[assumption|exfalso].
          assert (Z.of_nat tiles*W<=Z.of_nat (S t)*W) by (apply Z.mul_le_mono_nonneg_r;[unfold s_width;lia|lia]).
          unfold tile_offset in More;rewrite columns_tiles in More;lia. }
        replace (offset t+W) with (offset (S t)) by (unfold tile_offset;lia).
        apply at_row_index;[lia|lia|exact Chunk|exact Next_tile|exact Active].
      * unfold s_masked in Next;destruct (Bool.bool_dec (shape_masked shape) true) as [Masked|Unmasked];[rewrite Masked in Next|apply Bool.not_true_is_false in Unmasked;rewrite Unmasked in Next;contradiction].
        unfold next_word_events in Next.
        apply in_flat_map in Next as [[member chunk] [Pair Event]];destruct (wpairs_inside shape (member,chunk) Pair) as [Member Chunk].
        cbn [fst snd] in *.
        destruct (fetch_flag shape rows b t member) eqn:Fetch;[|contradiction];destruct Event as [<-|[]].
        right;right;right;left;split;[exact Masked|split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]]].
        eexists;split;[reflexivity|].
        unfold fetch_flag,tile_more in Fetch;apply Bool.andb_true_iff in Fetch as [Active More];apply Z.ltb_lt in More.
        unfold v_active in Active;apply Z.ltb_lt in Active.
        assert (Next_tile:(S t<tiles)%nat).
        { destruct (Nat.lt_ge_cases (S t) tiles);[assumption|exfalso].
          assert (Z.of_nat tiles*W<=Z.of_nat (S t)*W) by (apply Z.mul_le_mono_nonneg_r;[unfold s_width;lia|lia]).
          unfold tile_offset in More;rewrite columns_tiles in More;lia. }
        assert (Four:(4*(K/4)<=K)%nat) by (apply Nat.Div0.mul_div_le).
        assert (Q:C/4=Z.of_nat tiles*(8*Z.of_nat K)) by (rewrite columns_tiles;unfold s_width;
          replace (Z.of_nat tiles*(32*Z.of_nat K)) with (Z.of_nat tiles*(8*Z.of_nat K)*4) by ring;apply Z.div_mul;lia).
        unfold wnext_index,v_wglobal,tile_woffset;cbn [fst snd].
        replace (v_row_wbase shape b member+v_wcolumn l chunk+Z.of_nat (S t)*(8*Z.of_nat K)) with
          (v_row_wbase shape b member+(v_wcolumn l chunk+Z.of_nat (S t)*(8*Z.of_nat K))) by ring.
        apply word_row_index;[lia|exact Active|unfold v_wcolumn;rewrite Q;split;[lia|]].
        assert (Z.of_nat (S t)+1<=Z.of_nat tiles) by lia;nia.
    + unfold owner_scan_events in Scan;destruct (v_owner shape rows b l) eqn:Owner;[|contradiction].
      unfold v_owner,v_owner_lane in Owner;apply Bool.andb_true_iff in Owner as [Lane_owner _];apply Z.ltb_lt in Lane_owner.
      apply in_flat_map in Scan as [column [Column Event]];apply in_seq in Column.
      unfold scan_cell_events in Event;apply in_app_or in Event as [Event|Event];[|apply in_app_or in Event as [Event|Event]].
      * right;left;destruct Event as [<-|[]];(split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]).
        eexists;split;[reflexivity|right;split;[exact Mod|split;[lia|exists column;split;[lia|reflexivity]]]].
      * unfold s_masked in Event;destruct (Bool.bool_dec (shape_masked shape) true) as [Masked|Unmasked];[rewrite Masked in Event|apply Bool.not_true_is_false in Unmasked;rewrite Unmasked in Event;contradiction];destruct Event as [<-|[]].
        right;right;right;right;split;[exact Masked|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
        eexists;split;[reflexivity|right;split;[exact Mod|split;[reflexivity|]]].
        assert (Q:0<=Z.of_nat column/4<8*Z.of_nat K) by (split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;unfold s_width in Column;lia]).
        unfold s_mpitch;assert (l+1<=Z.of_nat R) by lia;nia.
      * right;left;destruct Event as [<-|[]];(split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]).
        eexists;split;[reflexivity|right;split;[exact Mod|split;[lia|exists column;split;[lia|reflexivity]]]].
  - destruct (phase_parts t 2 ltac:(lia)) as [Div Mod];rewrite Mod,Div in Inside.
    apply in_flat_map in Inside as [member [Member Event]];unfold s_members in Member;apply in_seq in Member.
    unfold out_member_events in Event;destruct (v_active shape rows b member) eqn:Active;[|contradiction].
    apply in_flat_map in Event as [chunk [Chunk Event]];unfold s_chunks in Chunk;apply in_seq in Chunk.
    destruct Event as [<-|[<-|[]]].
    + right;left;split;[reflexivity|split;[reflexivity|split;[reflexivity|]]].
      eexists;split;[reflexivity|left;split;[right;exact Mod|exists member,chunk;split;[lia|split;[lia|reflexivity]]]].
    + right;right;left;split;[reflexivity|split;[reflexivity|split;[reflexivity|split;[reflexivity|]]]].
      eexists;split;[reflexivity|split;[exact Mod|exists member,chunk;split;[lia|split;[lia|split;[exact Active|rewrite Div;reflexivity]]]]].
  - destruct (phase_parts (S t) 0 ltac:(lia)) as [Div Mod];replace (3*S t+0)%nat with (3*t+3)%nat in Div,Mod by lia.
    rewrite Mod,Div,(proj2 (Nat.eqb_neq (3*t+3) 0) ltac:(lia)) in Inside.
    destruct (Nat.ltb_spec (S t) tiles) as [More|];[|contradiction].
    exact (Copy (S t) More Mod Inside).
Qed.

(** ** Data-race freedom *)
Hypothesis tile_domain_input:forall block,tile_domain block<>input_domain.
Hypothesis tile_domain_output:forall block,tile_domain block<>output_domain.
Hypothesis tile_domain_mask:forall block,shape_masked shape=true -> tile_domain block<>mask_domain.
Hypothesis mtile_domain_same:forall block,mtile_domain block=tile_domain block.
Hypothesis tile_domain_injective:forall first second,0<=first<Z.of_nat grid -> 0<=second<Z.of_nat grid ->
  tile_domain first=tile_domain second -> first=second.
Hypothesis tiles_disjoint:forall block,0<=block<Z.of_nat grid -> shape_masked shape=true ->
  tile_base block+4*(Z.of_nat R*P)<=mtile_base block \/ mtile_base block+4*(Z.of_nat R*MP)<=tile_base block.
Hypothesis input_output_separate:input_domain<>output_domain \/
  input_base+4*(rows*C)<=output_base \/ output_base+4*(rows*C)<=input_base.
Hypothesis mask_output_separate:shape_masked shape=true -> mask_domain<>output_domain \/
  mask_base+4*mask_extent<=output_base \/ output_base+4*(rows*C)<=mask_base.

Lemma rowcol_unique : forall first second left right,0<=left<C -> 0<=right<C -> first*C+left=second*C+right -> first=second /\ left=right.
Proof.
  intros first second left right Left Right Same.
  assert (first=second).
  { destruct (Z.lt_total first second) as [Less|[Equal|Greater]];[|exact Equal|];exfalso.
    - assert ((first+1)*C<=second*C) by (apply Z.mul_le_mono_nonneg_r;lia);lia.
    - assert ((second+1)*C<=first*C) by (apply Z.mul_le_mono_nonneg_r;lia);lia. }
  subst;split;[reflexivity|lia].
Qed.

Lemma output_cell_parts : forall thread ph g,pool_thread thread -> (ph<=3*tiles)%nat -> output_cell_of thread ph g ->
  exists member chunk,(member<R)%nat /\ (chunk<K)%nat /\
    g=(v_first shape (block_of thread)+Z.of_nat member)*C+v_flip shape (32*Z.of_nat chunk+lane_of thread+offset (ph/3)) /\
    0<=32*Z.of_nat chunk+lane_of thread+offset (ph/3)<C.
Proof.
  intros thread ph g Pool Bound [Mod [member [chunk [Member [Chunk [_ ->]]]]]].
  exists member,chunk;split;[exact Member|split;[exact Chunk|split]].
  - rewrite at_decompose;reflexivity.
  - apply column_range;[|exact Chunk|exact (pt_lane_range _ Pool)].
    destruct (phase_cases ph) as [-> | [t [-> | [-> | ->]]]];[discriminate|
      destruct (phase_parts t 1 ltac:(lia)) as [_ M];rewrite M in Mod;discriminate| |
      destruct (phase_parts (S t) 0 ltac:(lia)) as [_ M];replace (3*S t+0)%nat with (3*t+3)%nat in M by lia;rewrite M in Mod;discriminate].
    destruct (phase_parts t 2 ltac:(lia)) as [D _];rewrite D;lia.
Qed.

Lemma overlap_cells : forall a b base first second,event_base a=base -> event_base b=base -> event_width a=Store32 -> event_width b=Store32 ->
  event_offset a=4*first -> event_offset b=4*second -> intervals_overlap a b -> first=second.
Proof.
  intros a b base first second A B Wa Wb Oa Ob [Left Right];unfold event_end,event_address in *.
  rewrite A,B,Wa,Wb,Oa,Ob in *;cbn [storage_bytes] in *;lia.
Qed.

Lemma separate_free : forall a b (first_base second_base first_extent second_extent:Z),
  first_base+4*first_extent<=second_base \/ second_base+4*second_extent<=first_base ->
  (event_base a=first_base /\ event_width a=Store32 /\ exists g,event_offset a=4*g /\ 0<=g<first_extent) ->
  (event_base b=second_base /\ event_width b=Store32 /\ exists g,event_offset b=4*g /\ 0<=g<second_extent) ->
  ~intervals_overlap a b.
Proof.
  intros a b first_base second_base first_extent second_extent Apart [Ba [Wa [g [Oa Ga]]]] [Bb [Wb [h [Ob Hb]]]] [Left Right].
  unfold event_end,event_address in *;rewrite Ba,Bb,Wa,Wb,Oa,Ob in *;cbn [storage_bytes] in *;lia.
Qed.
Lemma overlap_sym : forall a b,intervals_overlap a b -> intervals_overlap b a.
Proof. intros a b [Left Right];split;assumption. Qed.

Lemma input_output_free : forall a b,
  (event_domain a=input_domain /\ event_base a=input_base /\ event_width a=Store32 /\ exists g,event_offset a=4*g /\ 0<=g<rows*C) ->
  (event_domain b=output_domain /\ event_base b=output_base /\ event_width b=Store32 /\ exists g,event_offset b=4*g /\ 0<=g<rows*C) ->
  ~(event_domain a=event_domain b /\ intervals_overlap a b).
Proof.
  intros a b [Da Ra] [Db Rb] [Domain Overlap].
  destruct input_output_separate as [Different|Apart];[apply Different;congruence|].
  exact (separate_free a b _ _ _ _ Apart Ra Rb Overlap).
Qed.
Lemma mask_output_free : forall a b,shape_masked shape=true ->
  (event_domain a=mask_domain /\ event_base a=mask_base /\ event_width a=Store32 /\ exists q,event_offset a=4*q /\ 0<=q<mask_extent) ->
  (event_domain b=output_domain /\ event_base b=output_base /\ event_width b=Store32 /\ exists g,event_offset b=4*g /\ 0<=g<rows*C) ->
  ~(event_domain a=event_domain b /\ intervals_overlap a b).
Proof.
  intros a b Masked [Da Ra] [Db Rb] [Domain Overlap].
  destruct (mask_output_separate Masked) as [Different|Apart];[apply Different;congruence|].
  exact (separate_free a b _ _ _ _ Apart Ra Rb Overlap).
Qed.

Lemma kind_output_view : forall thread ph event,pool_thread thread -> (ph<=3*tiles)%nat ->
  (event_mode event=WriteAccess /\ event_domain event=output_domain /\ event_base event=output_base /\ event_width event=Store32 /\
    exists g,event_offset event=4*g /\ output_cell_of thread ph g) ->
  event_domain event=output_domain /\ event_base event=output_base /\ event_width event=Store32 /\ exists g,event_offset event=4*g /\ 0<=g<rows*C.
Proof.
  intros thread ph event Pool Bound [_ [D [B [Wd [g [O Cell]]]]]];split;[exact D|split;[exact B|split;[exact Wd|exists g;split;[exact O|]]]].
  destruct Cell as [Mod [member [chunk [Member [Chunk [Active ->]]]]]].
  assert (Tile:(ph/3<tiles)%nat).
  { destruct (phase_cases ph) as [-> | [t [-> | [-> | ->]]]];[discriminate|
      destruct (phase_parts t 1 ltac:(lia)) as [_ Mm];rewrite Mm in Mod;discriminate| |
      destruct (phase_parts (S t) 0 ltac:(lia)) as [_ Mm];replace (3*S t+0)%nat with (3*t+3)%nat in Mm by lia;rewrite Mm in Mod;discriminate].
    destruct (phase_parts t 2 ltac:(lia)) as [Dd _];rewrite Dd;lia. }
  unfold v_active in Active;apply Z.ltb_lt in Active.
  apply at_row_index;[pose proof (pt_block_range _ Pool);lia|exact (pt_lane_range _ Pool)|exact Chunk|exact Tile|exact Active].
Qed.

(** A block's input tile and word tile lie apart. *)
Lemma tiles_free : forall left right ph other a b,pool_thread left -> pool_thread right -> block_of left=block_of right ->
  shape_masked shape=true ->
  (event_base a=tile_base (block_of left) /\ event_width a=Store32 /\ exists cell,event_offset a=4*cell /\ tile_cell_of left ph cell) ->
  (event_base b=mtile_base (block_of right) /\ event_width b=Store32 /\
    exists cell,event_offset b=4*cell /\ mtile_cell_of right other (event_mode b) cell) ->
  ~intervals_overlap a b.
Proof.
  intros left right ph other a b Left Right Same Masked [Ba [Wa [ca [Oa Ca]]]] [Bb [Wb [cb [Ob Cb]]]].
  apply (separate_free a b (tile_base (block_of left)) (mtile_base (block_of left)) (Z.of_nat R*P) (Z.of_nat R*MP)).
  - exact (tiles_disjoint (block_of left) (pt_block_range _ Left) Masked).
  - split;[exact Ba|split;[exact Wa|exists ca;split;[exact Oa|exact (tcell_bound left ph ca Left Ca)]]].
  - split;[rewrite Same;exact Bb|split;[exact Wb|exists cb;split;[exact Ob|exact (mcell_bound right other _ cb Right Cb)]]].
Qed.

Ltac reads_free Writes A B := destruct Writes as [Wr|Wr];[rewrite A in Wr|rewrite B in Wr];discriminate.

Theorem kinds_local_free : forall left right ph a b,pool_thread left -> pool_thread right ->
  block_of left=block_of right -> lane_of left<>lane_of right -> (ph<=3*tiles)%nat ->
  event_kind left ph a -> event_kind right ph b -> ~byte_conflict a b.
Proof.
  intros left right ph a b Left Right Same_block Lanes Bound Ka Kb [Domain [Overlap Writes]].
  destruct Ka as [Ia|[Ta|[Oa|[Ma|Xa]]]];destruct Kb as [Ib|[Tb|[Ob|[Mb|Xb]]]].
  - destruct Ia as [Ma _];destruct Ib as [Mb _];reads_free Writes Ma Mb.
  - destruct Ia as [_ [Da _]];destruct Tb as [Db _];apply (tile_domain_input (block_of right));congruence.
  - destruct Ia as [_ Ia];apply (input_output_free a b Ia (kind_output_view right ph b Right Bound Ob));split;assumption.
  - destruct Ia as [Ma _];destruct Mb as [_ [Mb _]];reads_free Writes Ma Mb.
  - destruct Ia as [_ [Da _]];destruct Xb as [_ [Db _]];rewrite mtile_domain_same in Db;apply (tile_domain_input (block_of right));congruence.
  - destruct Ta as [Da _];destruct Ib as [_ [Db _]];apply (tile_domain_input (block_of left));congruence.
  - destruct Ta as [Da [Ba [Wa [ca [Oa Ca]]]]];destruct Tb as [Db [Bb [Wb [cb [Ob Cb]]]]].
    rewrite Same_block in Ba;pose proof (overlap_cells a b _ ca cb Ba Bb Wa Wb Oa Ob Overlap) as Cell;subst cb.
    destruct Ca as [[Mod_a [m1 [k1 [M1 [K1 E1]]]]]|[Mod_a [La [j1 [J1 E1]]]]];
      destruct Cb as [[Mod_b [m2 [k2 [M2 [K2 E2]]]]]|[Mod_b [Lb [j2 [J2 E2]]]]];try lia.
    + rewrite E1 in E2;destruct (cell_injective shape (lane_of left) (pt_lane_range _ Left) m1 k1 (lane_of right) m2 k2 M1 K1 M2 K2
        (pt_lane_range _ Right) E2) as [_ [_ E]];contradiction.
    + rewrite E1 in E2;destruct (row_cell_injective shape (lane_of left) j1 (lane_of right) j2 ltac:(lia) ltac:(lia) J1 J2 E2);contradiction.
  - destruct Ta as [Da _];destruct Ob as [_ [Db _]];apply (tile_domain_output (block_of left));congruence.
  - destruct Ta as [Da _];destruct Mb as [Masked [_ [Db _]]];apply (tile_domain_mask (block_of left) Masked);congruence.
  - destruct Ta as [_ Ta];destruct Xb as [Masked [_ Xb]];exact (tiles_free left right ph ph a b Left Right Same_block Masked Ta Xb Overlap).
  - apply (input_output_free b a (proj2 Ib) (kind_output_view left ph a Left Bound Oa)).
    split;[symmetry;exact Domain|apply overlap_sym;exact Overlap].
  - destruct Oa as [_ [Da _]];destruct Tb as [Db _];apply (tile_domain_output (block_of right));congruence.
  - destruct Oa as [_ [Da [Ba [Wa [ga [Oa Ca]]]]]];destruct Ob as [_ [Db [Bb [Wb [gb [Ob Cb]]]]]].
    pose proof (overlap_cells a b _ ga gb Ba Bb Wa Wb Oa Ob Overlap) as G;subst gb.
    destruct (output_cell_parts left ph ga Left Bound Ca) as [m1 [k1 [M1 [K1 [E1 Col1]]]]].
    destruct (output_cell_parts right ph ga Right Bound Cb) as [m2 [k2 [M2 [K2 [E2 Col2]]]]].
    rewrite E1,Same_block in E2;destruct (rowcol_unique _ _ _ _ (v_flip_range shape _ Col1) (v_flip_range shape _ Col2) E2) as [_ Columns].
    apply v_flip_injective in Columns.
    pose proof (pt_lane_range _ Left);pose proof (pt_lane_range _ Right);apply Lanes;lia.
  - destruct Mb as [Masked [_ Mb]];apply (mask_output_free b a Masked Mb (kind_output_view left ph a Left Bound Oa)).
    split;[symmetry;exact Domain|apply overlap_sym;exact Overlap].
  - destruct Oa as [_ [Da _]];destruct Xb as [_ [Db _]];rewrite mtile_domain_same in Db;apply (tile_domain_output (block_of right));congruence.
  - destruct Ma as [_ [Ma _]];destruct Ib as [Mb _];reads_free Writes Ma Mb.
  - destruct Ma as [Masked [_ [Da _]]];destruct Tb as [Db _];apply (tile_domain_mask (block_of right) Masked);congruence.
  - destruct Ma as [Masked [_ Ma]];apply (mask_output_free a b Masked Ma (kind_output_view right ph b Right Bound Ob));split;assumption.
  - destruct Ma as [_ [Ma _]];destruct Mb as [_ [Mb _]];reads_free Writes Ma Mb.
  - destruct Ma as [Masked [_ [Da _]]];destruct Xb as [_ [Db _]];rewrite mtile_domain_same in Db;
      apply (tile_domain_mask (block_of right) Masked);congruence.
  - destruct Xa as [_ [Da _]];destruct Ib as [_ [Db _]];rewrite mtile_domain_same in Da;apply (tile_domain_input (block_of left));congruence.
  - destruct Xa as [Masked [_ Xa]];destruct Tb as [_ Tb].
    exact (tiles_free right left ph ph b a Right Left (eq_sym Same_block) Masked Tb Xa (overlap_sym a b Overlap)).
  - destruct Xa as [_ [Da _]];destruct Ob as [_ [Db _]];rewrite mtile_domain_same in Da;apply (tile_domain_output (block_of left));congruence.
  - destruct Xa as [_ [Da _]];destruct Mb as [Masked [_ [Db _]]];rewrite mtile_domain_same in Da;
      apply (tile_domain_mask (block_of left) Masked);congruence.
  - destruct Xa as [Masked [Da [Ba [Wa [ca [Oa Ca]]]]]];destruct Xb as [_ [Db [Bb [Wb [cb [Ob Cb]]]]]].
    rewrite Same_block in Ba;pose proof (overlap_cells a b _ ca cb Ba Bb Wa Wb Oa Ob Overlap) as Cell;subst cb.
    destruct Ca as [[Mod_a [m1 [k1 [M1 [K1 E1]]]]]|[Mod_a [Ra _]]];
      destruct Cb as [[Mod_b [m2 [k2 [M2 [K2 E2]]]]]|[Mod_b [Rb _]]];try lia.
    + rewrite E1 in E2;destruct (wcell_injective shape (lane_of left) (pt_lane_range _ Left) m1 k1 (lane_of right) m2 k2 M1 K1 M2 K2
        (pt_lane_range _ Right) E2) as [_ [_ E]];contradiction.
    + reads_free Writes Ra Rb.
Qed.

Theorem kinds_cross_free : forall left right first second a b,pool_thread left -> pool_thread right ->
  block_of left<>block_of right -> (first<=3*tiles)%nat -> (second<=3*tiles)%nat ->
  event_kind left first a -> event_kind right second b -> ~byte_conflict a b.
Proof.
  intros left right first second a b Left Right Blocks First Second Ka Kb [Domain [Overlap Writes]].
  assert (Distinct:tile_domain (block_of left)<>tile_domain (block_of right)).
  { intros Same;apply Blocks;apply tile_domain_injective;[exact (pt_block_range _ Left)|exact (pt_block_range _ Right)|exact Same]. }
  destruct Ka as [Ia|[Ta|[Oa|[Ma|Xa]]]];destruct Kb as [Ib|[Tb|[Ob|[Mb|Xb]]]].
  - destruct Ia as [Ma _];destruct Ib as [Mb _];reads_free Writes Ma Mb.
  - destruct Ia as [_ [Da _]];destruct Tb as [Db _];apply (tile_domain_input (block_of right));congruence.
  - destruct Ia as [_ Ia];apply (input_output_free a b Ia (kind_output_view right second b Right Second Ob));split;assumption.
  - destruct Ia as [Ma _];destruct Mb as [_ [Mb _]];reads_free Writes Ma Mb.
  - destruct Ia as [_ [Da _]];destruct Xb as [_ [Db _]];rewrite mtile_domain_same in Db;apply (tile_domain_input (block_of right));congruence.
  - destruct Ta as [Da _];destruct Ib as [_ [Db _]];apply (tile_domain_input (block_of left));congruence.
  - destruct Ta as [Da _];destruct Tb as [Db _];apply Distinct;congruence.
  - destruct Ta as [Da _];destruct Ob as [_ [Db _]];apply (tile_domain_output (block_of left));congruence.
  - destruct Ta as [Da _];destruct Mb as [Masked [_ [Db _]]];apply (tile_domain_mask (block_of left) Masked);congruence.
  - destruct Ta as [Da _];destruct Xb as [_ [Db _]];rewrite mtile_domain_same in Db;apply Distinct;congruence.
  - apply (input_output_free b a (proj2 Ib) (kind_output_view left first a Left First Oa)).
    split;[symmetry;exact Domain|apply overlap_sym;exact Overlap].
  - destruct Oa as [_ [Da _]];destruct Tb as [Db _];apply (tile_domain_output (block_of right));congruence.
  - destruct Oa as [_ [Da [Ba [Wa [ga [Oa Ca]]]]]];destruct Ob as [_ [Db [Bb [Wb [gb [Ob Cb]]]]]].
    pose proof (overlap_cells a b _ ga gb Ba Bb Wa Wb Oa Ob Overlap) as G;subst gb.
    destruct (output_cell_parts left first ga Left First Ca) as [m1 [k1 [M1 [K1 [E1 Col1]]]]].
    destruct (output_cell_parts right second ga Right Second Cb) as [m2 [k2 [M2 [K2 [E2 Col2]]]]].
    rewrite E1 in E2;destruct (rowcol_unique _ _ _ _ (v_flip_range shape _ Col1) (v_flip_range shape _ Col2) E2) as [Rows _].
    unfold v_first in Rows;pose proof (pt_block_range _ Left);pose proof (pt_block_range _ Right).
    apply Blocks;destruct (Z.lt_total (block_of left) (block_of right)) as [Less|[Equal|Greater]];[exfalso|exact Equal|exfalso].
    + assert ((block_of left+1)*Z.of_nat R<=block_of right*Z.of_nat R) by (apply Z.mul_le_mono_nonneg_r;lia);lia.
    + assert ((block_of right+1)*Z.of_nat R<=block_of left*Z.of_nat R) by (apply Z.mul_le_mono_nonneg_r;lia);lia.
  - destruct Mb as [Masked [_ Mb]];apply (mask_output_free b a Masked Mb (kind_output_view left first a Left First Oa)).
    split;[symmetry;exact Domain|apply overlap_sym;exact Overlap].
  - destruct Oa as [_ [Da _]];destruct Xb as [_ [Db _]];rewrite mtile_domain_same in Db;apply (tile_domain_output (block_of right));congruence.
  - destruct Ma as [_ [Ma _]];destruct Ib as [Mb _];reads_free Writes Ma Mb.
  - destruct Ma as [Masked [_ [Da _]]];destruct Tb as [Db _];apply (tile_domain_mask (block_of right) Masked);congruence.
  - destruct Ma as [Masked [_ Ma]];apply (mask_output_free a b Masked Ma (kind_output_view right second b Right Second Ob));split;assumption.
  - destruct Ma as [_ [Ma _]];destruct Mb as [_ [Mb _]];reads_free Writes Ma Mb.
  - destruct Ma as [Masked [_ [Da _]]];destruct Xb as [_ [Db _]];rewrite mtile_domain_same in Db;
      apply (tile_domain_mask (block_of right) Masked);congruence.
  - destruct Xa as [_ [Da _]];destruct Ib as [_ [Db _]];rewrite mtile_domain_same in Da;apply (tile_domain_input (block_of left));congruence.
  - destruct Xa as [_ [Da _]];destruct Tb as [Db _];rewrite mtile_domain_same in Da;apply Distinct;congruence.
  - destruct Xa as [_ [Da _]];destruct Ob as [_ [Db _]];rewrite mtile_domain_same in Da;apply (tile_domain_output (block_of left));congruence.
  - destruct Xa as [_ [Da _]];destruct Mb as [Masked [_ [Db _]]];rewrite mtile_domain_same in Da;
      apply (tile_domain_mask (block_of left) Masked);congruence.
  - destruct Xa as [_ [Da _]];destruct Xb as [_ [Db _]];rewrite mtile_domain_same in Da,Db;apply Distinct;congruence.
Qed.

(** ** Layouts *)
Lemma seed_views : forall thread,pool_thread thread -> phase_control_views descriptor_injective (thread_state (collective_thread thread)).
Proof.
  intros thread Pool;destruct (pt_seed _ Pool) as [env [State Seed]];rewrite State.
  split;[apply staged_body_views|split;[|exact I]].
  intros id binding Found;destruct id as [|[|[|id]]].
  - pose proof (seed_input _ _ _ _ _ _ _ _ Seed) as E;unfold id_input in E;rewrite E in Found;injection Found as <-;cbn [binding_views].
    destruct (pt_input _ Pool) as [[allocation [Ready _]] _];exact (flat_injective _ _ (ready_flat _ _ _ _ _ _ _ _ Ready)).
  - pose proof (seed_output _ _ _ _ _ _ _ _ Seed) as E;unfold id_output in E;rewrite E in Found;injection Found as <-;cbn [binding_views].
    destruct (pt_output _ Pool) as [allocation [Ready _]];exact (flat_injective _ _ (ready_flat _ _ _ _ _ _ _ _ Ready)).
  - pose proof (seed_rows _ _ _ _ _ _ _ _ Seed) as E;unfold id_rows in E;rewrite E in Found;injection Found as <-;exact I.
  - destruct (Nat.eq_dec (S (S (S id))) id_tile) as [Tile|Not_tile].
    + pose proof (seed_tile _ _ _ _ _ _ _ _ Seed) as E;rewrite <-Tile in E;rewrite E in Found;injection Found as <-;cbn [binding_views].
      destruct (pt_tile _ Pool) as [[allocation [Ready _]] _];exact (flat_injective _ _ (ready_flat _ _ _ _ _ _ _ _ Ready)).
    + destruct (Bool.bool_dec (shape_masked shape) true) as [Masked|Unmasked].
      * destruct (Nat.eq_dec (S (S (S id))) id_mtile) as [Mtile|Not_mtile];[|destruct (Nat.eq_dec (S (S (S id))) id_mask) as [Mask|Not_mask]].
        -- pose proof (seed_mtile _ _ _ _ _ _ _ _ Seed Masked) as E;rewrite <-Mtile in E;rewrite E in Found;injection Found as <-.
           cbn [binding_views].
           destruct (pt_mtile _ Pool Masked) as [[allocation [Ready _]] _];exact (flat_injective _ _ (ready_flat _ _ _ _ _ _ _ _ Ready)).
        -- pose proof (seed_mask _ _ _ _ _ _ _ _ Seed Masked) as E;rewrite <-Mask in E;rewrite E in Found;injection Found as <-.
           cbn [binding_views].
           destruct (pt_mask _ Pool Masked) as [[allocation [Ready _]] _];exact (flat_injective _ _ (ready_flat _ _ _ _ _ _ _ _ Ready)).
        -- rewrite (seed_fresh _ _ _ _ _ _ _ _ Seed) in Found;[discriminate|lia|exact Not_tile|intros _;split;assumption].
      * apply Bool.not_true_is_false in Unmasked.
        rewrite (seed_fresh _ _ _ _ _ _ _ _ Seed) in Found;[discriminate|lia|exact Not_tile|intros M;rewrite Unmasked in M;discriminate].
Qed.

Theorem start_views : forall ph index thread,(ph<=3*tiles)%nat -> nth_error threads index=Some thread ->
  phase_control_views descriptor_injective (bstart index ph).
Proof.
  induction ph as [|ph IH];intros index thread Bound Found.
  - unfold built_start;cbn [built fst];unfold initial_at,thread_at;rewrite Found;exact (seed_views thread (pool_threads _ _ Found)).
  - destruct (built_thread_events index thread ph Found ltac:(lia)) as [_ [steps [stop [final [Result [Run [Next _]]]]]]].
    destruct (Next ltac:(lia)) as [next [[barrier [following [env [continuation [Stop [_ [_ [_ Resume]]]]]]]] _]].
    pose proof (phase_run_views descriptor_injective _ _ _ _ _ _ _ _ Run (IH index thread ltac:(lia) Found)) as Views.
    rewrite built_start_succ;unfold built_stop;rewrite Result;cbn [result_stop];rewrite Stop;cbn [resume_after].
    rewrite Stop in Views;destruct Views as [Region [Env Continuation]].
    cbn [phase_fixed_views_region] in Region;apply Bool.andb_true_iff in Region as [_ Following].
    split;[exact Following|split;[exact Env|exact Continuation]].
Qed.

Lemma views_layouts : forall control,phase_control_views descriptor_injective control -> control_layouts control.
Proof.
  intros [expected types region env continuation|] Views;[|exact I].
  destruct Views as [_ [Env _]];intros id descriptor Found;exact (Env id _ Found).
Qed.

(** ** The plan *)
Definition staged_plan := built_plan settings threads memory fuel (fun _=>(3*tiles)%nat) (fun _ ph=>phase_site ph)
  (fun _ ph=>[offset (ph/3)]).

Hypothesis pool_bound_contexts:forall thread,In thread threads ->
  check_bound_launch_context limits (settings_shape settings) (launch thread)=Returned tt.
Hypothesis pool_fresh:forall index thread,nth_error threads index=Some thread ->
  collective_wait thread=None /\ collective_generation thread=0%N.

Lemma same_block_of : forall left right,pool_thread left -> pool_thread right ->
  block_of_thread left=block_of_thread right -> block_of left=block_of right.
Proof.
  intros left right Left Right Same;rewrite (pt_block_id _ Left),(pt_block_id _ Right) in Same.
  pose proof (pt_block_range _ Left);pose proof (pt_block_range _ Right);lia.
Qed.

Theorem staged_plan_valid : phase_plan_valid settings threads memory staged_plan.
Proof.
  split.
  - exact pool_bound_contexts.
  - intros index thread Found;split;[|exact (pool_fresh index thread Found)].
    cbn [plan_start staged_plan built_plan];unfold built_start;cbn [built fst];unfold initial_at,thread_at;rewrite Found;reflexivity.
  - intros index thread phase Found Bound;cbn [plan_phases staged_plan built_plan] in Bound.
    apply built_run;[|exact Found|exact Bound].
    intros i th ph Found' Bound';destruct (built_thread_events i th ph Found' Bound') as [_ [steps [stop [final [Result _]]]]].
    exists steps,stop,final;exact Result.
  - intros index thread phase Found Bound;cbn [plan_phases plan_start plan_stop plan_site plan_loops staged_plan built_plan] in *.
    destruct (built_thread_events index thread phase Found ltac:(lia)) as [_ [steps [stop [final [Result [_ [Next _]]]]]]].
    destruct (Next Bound) as [next [[barrier [following [env [continuation [Stop [Check [Site [Loops Resume]]]]]]]] _]].
    exists YieldExit,(s_tile_types shape),barrier,following,env,continuation.
    unfold built_stop;rewrite Result;cbn [result_stop].
    split;[exact Stop|split;[exact Check|split;[|split;[exact Site|exact Loops]]]].
    rewrite built_start_succ;unfold built_stop;rewrite Result;cbn [result_stop];rewrite Stop;reflexivity.
  - intros index thread Found;cbn [plan_phases plan_stop staged_plan built_plan].
    destruct (built_thread_events index thread (3*tiles) Found (le_n _)) as [_ [steps [stop [final [Result [_ [_ Last]]]]]]].
    unfold built_stop;rewrite Result;cbn [result_stop];exact (Last eq_refl).
  - intros first second left right phase a b Different Left Right Same Bound A B.
    cbn [plan_phases plan_steps staged_plan built_plan] in *.
    pose proof (pool_threads _ _ Left) as Pool_left;pose proof (pool_threads _ _ Right) as Pool_right.
    rewrite (proj1 (built_thread_events first left phase Left Bound)) in A.
    rewrite (proj1 (built_thread_events second right phase Right Bound)) in B.
    pose proof (same_block_of left right Pool_left Pool_right Same) as Blocks.
    apply (kinds_local_free left right phase a b Pool_left Pool_right Blocks).
    + intros Lanes;exact (Different (pool_unique first second left right Left Right Blocks Lanes)).
    + exact Bound.
    + exact (thread_events_kinds left phase a Pool_left Bound A).
    + exact (thread_events_kinds right phase b Pool_right Bound B).
  - intros first second left right phase other a b Left Right Different Bound Other A B.
    cbn [plan_phases plan_steps staged_plan built_plan] in *.
    pose proof (pool_threads _ _ Left) as Pool_left;pose proof (pool_threads _ _ Right) as Pool_right.
    rewrite (proj1 (built_thread_events first left phase Left Bound)) in A.
    rewrite (proj1 (built_thread_events second right other Right Other)) in B.
    apply (kinds_cross_free left right phase other a b Pool_left Pool_right).
    + intros Blocks;apply Different;rewrite (pt_block_id _ Pool_left),(pt_block_id _ Pool_right),Blocks;reflexivity.
    + exact Bound.
    + exact Other.
    + exact (thread_events_kinds left phase a Pool_left Bound A).
    + exact (thread_events_kinds right other b Pool_right Other B).
  - intros index thread phase steps rest control control_memory Found Bound Split Run.
    cbn [plan_phases plan_start staged_plan built_plan] in *.
    idtac.
    apply views_layouts;eapply phase_run_views;[exact Run|].
    exact (start_views phase index thread Bound Found).
Qed.

(** ** The final memory *)
Definition staged_sequence := flat_map (fun phase=>pool_events (fun index thread=>
  if Nat.leb phase (3*tiles) then run_events (built_steps settings threads memory fuel index phase) else []) 0 threads)
  (seq 0 (plan_bound threads staged_plan)).
Local Notation output_id:=(view_allocation output).

Lemma divmod_unique : forall first second left right divisor,0<divisor -> 0<=left<divisor -> 0<=right<divisor ->
  first*divisor+left=second*divisor+right -> first=second /\ left=right.
Proof.
  intros first second left right divisor Positive Left Right Same.
  assert (first=second).
  { destruct (Z.lt_total first second) as [Less|[Equal|Greater]];[|exact Equal|];exfalso.
    - assert ((first+1)*divisor<=second*divisor) by (apply Z.mul_le_mono_nonneg_r;lia);lia.
    - assert ((second+1)*divisor<=first*divisor) by (apply Z.mul_le_mono_nonneg_r;lia);lia. }
  subst;split;[reflexivity|lia].
Qed.

Hypothesis rows_covered:rows<=Z.of_nat grid*Z.of_nat R.

(** Every output element has one writer: the lane of its column, in its row's workgroup, in its tile's copy-out phase. *)
Record output_owner g (block lane:Z) (member chunk t:nat) : Prop := {
  oo_block:0<=block<Z.of_nat grid; oo_lane:0<=lane<32; oo_member:(member<R)%nat; oo_chunk:(chunk<K)%nat; oo_tile:(t<tiles)%nat;
  oo_active:v_active shape rows block member=true;
  oo_position:v_at shape block lane member chunk (offset t)=g;
}.
Lemma output_owner_exists : forall g,0<=g<rows*C -> exists block lane member chunk t,output_owner g block lane member chunk t.
Proof.
  intros g Range.
  assert (Width:0<W) by (unfold s_width;lia).
  assert (Columns:0<C) by (rewrite columns_tiles;nia).
  set (row:=g/C);set (col:=g mod C).
  assert (G:g=row*C+col) by (unfold row,col;rewrite Z.mul_comm;apply Z.div_mod;lia).
  assert (Col:0<=col<C) by (unfold col;apply Z.mod_pos_bound;lia).
  assert (Row:0<=row<rows) by (unfold row;split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
  set (v:=v_flip shape col).
  assert (V:0<=v<C) by (apply v_flip_range;exact Col).
  assert (Back:v_flip shape v=col) by (unfold v,v_flip;apply s_flip_involutive).
  clearbody v;clear Col;rename V into Col.
  set (t:=v/W);set (w:=v mod W).
  assert (Col_split:v=t*W+w) by (unfold t,w;rewrite Z.mul_comm;apply Z.div_mod;lia).
  assert (Wr:0<=w<W) by (unfold w;apply Z.mod_pos_bound;lia).
  assert (Tr:0<=t<Z.of_nat tiles).
  { unfold t;split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;[lia|rewrite columns_tiles in Col;lia]]. }
  set (k:=w/32);set (l:=w mod 32).
  assert (W_split:w=k*32+l) by (unfold k,l;rewrite Z.mul_comm;apply Z.div_mod;lia).
  assert (Lr:0<=l<32) by (unfold l;apply Z.mod_pos_bound;lia).
  assert (Kr:0<=k<Z.of_nat K) by (unfold k;split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;[lia|unfold s_width in Wr;lia]]).
  set (b:=row/Z.of_nat R);set (i:=row mod Z.of_nat R).
  assert (Row_split:row=b*Z.of_nat R+i) by (unfold b,i;rewrite Z.mul_comm;apply Z.div_mod;lia).
  assert (Ir:0<=i<Z.of_nat R) by (unfold i;apply Z.mod_pos_bound;lia).
  assert (Br:0<=b<Z.of_nat grid) by (unfold b;split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
  exists b,l,(Z.to_nat i),(Z.to_nat k),(Z.to_nat t);split;try lia.
  - unfold v_active,v_row,v_first;rewrite Z2Nat.id by lia;apply Z.ltb_lt;lia.
  - rewrite at_decompose;unfold v_row,v_first,tile_offset;rewrite !Z2Nat.id by lia.
    replace (32*k+l+t*W) with v by lia;rewrite Back,G,Row_split;reflexivity.
Qed.
Lemma output_owner_unique : forall g block lane member chunk t other_block other_lane other_member other_chunk other_t,
  output_owner g block lane member chunk t -> 0<=other_block -> 0<=other_lane<32 -> (other_member<R)%nat -> (other_chunk<K)%nat ->
  (other_t<tiles)%nat -> v_at shape other_block other_lane other_member other_chunk (offset other_t)=g ->
  other_block=block /\ other_lane=lane /\ other_member=member /\ other_chunk=chunk /\ other_t=t.
Proof.
  intros g block lane member chunk t ob ol om oc ot [B L M Kk T A P] OB OL OM OC OT Q.
  rewrite <-P in Q;rewrite !at_decompose in Q;unfold v_row,v_first in Q.
  pose proof (column_range t chunk lane T Kk L) as C1;pose proof (column_range ot oc ol OT OC OL) as C2.
  destruct (divmod_unique _ _ _ _ C ltac:(lia) (v_flip_range shape _ C2) (v_flip_range shape _ C1) Q) as [Rows Cols].
  apply v_flip_injective in Cols.
  destruct (divmod_unique ob block (Z.of_nat om) (Z.of_nat member) (Z.of_nat R) ltac:(lia) ltac:(lia) ltac:(lia) Rows) as [Bb Mm].
  unfold tile_offset in Cols.
  assert (Ot:Z.of_nat ot=Z.of_nat t /\ 32*Z.of_nat oc+ol=32*Z.of_nat chunk+lane).
  { apply (divmod_unique _ _ _ _ W);[unfold s_width;lia|unfold s_width;lia|unfold s_width;lia|lia]. }
  destruct Ot as [Tt Cc].
  destruct (divmod_unique (Z.of_nat oc) (Z.of_nat chunk) ol lane 32 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [Kk2 Ll].
  repeat split;lia.
Qed.

Lemma thread_output_quiet : forall thread ph offset,pool_thread thread -> (ph mod 3<>2)%nat ->
  cell_writes output_id offset (thread_events thread ph)=[].
Proof.
  intros thread ph off Pool Mod;unfold thread_events.
  destruct (ph mod 3)%nat as [|[|n]] eqn:M;[| |exfalso;destruct n;[lia|pose proof (Nat.mod_upper_bound ph 3);lia]].
  - destruct (Nat.eqb ph 0);[|destruct (Nat.ltb (ph/3) tiles);[|reflexivity]].
    + rewrite cell_writes_app,(no_writes_elsewhere _ _ _ _ (prefix_reads thread (S output_id)) (n_Sn _)).
      eapply no_writes_outside;[apply copy_within|intros E;apply (tile_output_distinct (block_of thread));symmetry;exact E|
        intros E;apply (mtile_output_distinct (block_of thread));symmetry;exact E].
    + eapply no_writes_outside;[apply copy_within|intros E;apply (tile_output_distinct (block_of thread));symmetry;exact E|
        intros E;apply (mtile_output_distinct (block_of thread));symmetry;exact E].
  - rewrite cell_writes_app;erewrite (no_writes_elsewhere _ _ output_id);[|apply (next_into thread _ (S output_id))|apply n_Sn].
    eapply no_writes_elsewhere;[apply scan_into|intros E;apply (tile_output_distinct (block_of thread));symmetry;exact E].
Qed.

Lemma thread_output_cells : forall thread t g byte,pool_thread thread -> 0<=byte<4 ->
  cell_writes output_id (4*g+byte) (thread_events thread (3*t+2))=
  flat_map (fun member=>if v_active shape rows (block_of thread) member then flat_map (fun chunk=>
    if Z.eqb (v_at shape (block_of thread) (lane_of thread) member chunk (offset t)) g then
      [output_store cfg (context thread) output output_domain output_base g (out_value (block_of thread) (lane_of thread) t member chunk)]
    else []) (s_chunks shape) else []) (s_members shape).
Proof.
  intros thread t g byte Pool Byte;destruct (phase_parts t 2 ltac:(lia)) as [Div Mod].
  unfold thread_events;rewrite Mod,Div;apply out_cell_writes;exact Byte.
Qed.

Theorem final_output_word : forall g block lane member chunk t,output_owner g block lane member chunk t ->
  word_at (apply_writes memory staged_sequence) output_id g (flat_store_bytes cfg (out_value block lane t member chunk)).
Proof.
  intros g block lane member chunk t Owner;pose proof Owner as [B L M Kk T A P].
  destruct (pool_cover block lane B L) as [chosen_index [chosen [Found [Chosen_block Chosen_lane]]]].
  pose proof (pool_threads _ _ Found) as Chosen.
  assert (Present:memory output_id<>None).
  { destruct (pt_output _ Chosen) as [allocation [Ready _]];rewrite (ready_found _ _ _ _ _ _ _ _ Ready);discriminate. }
  apply (word_written _ _ _ _ (owner chosen) output_domain output_base (Bits (Integer W32) (out_value block lane t member chunk)));
    [exact Present|apply store_bytes_shape|apply store_bytes_shape|].
  intros byte Byte;unfold staged_sequence;rewrite cell_writes_flat_map.
  assert (Bound:(3*t+2<plan_bound threads staged_plan)%nat).
  { pose proof (plan_bound_above threads staged_plan chosen_index chosen Found) as Above;cbn [plan_phases staged_plan built_plan] in Above;lia. }
  rewrite (flat_map_seq_single _ _ _ (3*t+2) Bound).
  - rewrite pool_events_cell_writes,(pool_events_single _ 0 threads chosen_index chosen Found);cbn [Nat.add].
    + rewrite (proj2 (Nat.leb_le (3*t+2) (3*tiles)) ltac:(lia)).
      rewrite (proj1 (built_thread_events chosen_index chosen (3*t+2) Found ltac:(lia))).
      rewrite (thread_output_cells chosen t g (Z.of_nat byte) Chosen ltac:(lia)),Chosen_block,Chosen_lane.
      unfold s_members;rewrite (flat_map_seq_single _ _ R member M).
      * rewrite A;unfold s_chunks;rewrite (flat_map_seq_single _ _ K chunk Kk).
        -- rewrite P,Z.eqb_refl;reflexivity.
        -- intros other Other Different;destruct (Z.eqb_spec (v_at shape block lane member other (offset t)) g) as [E|];[|reflexivity].
           exfalso;destruct (output_owner_unique g block lane member chunk t block lane member other t Owner ltac:(lia) L M Other T E) as
             [_ [_ [_ [Ec _]]]];contradiction.
      * intros other Other Different;destruct (v_active _ _ _ other);[|reflexivity].
        apply flat_map_none;intros k Inside;unfold s_chunks in Inside;apply in_seq in Inside.
        destruct (Z.eqb_spec (v_at shape block lane other k (offset t)) g) as [E|];[|reflexivity].
        exfalso;destruct (output_owner_unique g block lane member chunk t block lane other k t Owner ltac:(lia) L Other ltac:(lia) T E) as
          [_ [_ [Em _]]];contradiction.
    + intros index thread Other Different;pose proof (pool_threads _ _ Other) as Pool.
      rewrite (proj2 (Nat.leb_le (3*t+2) (3*tiles)) ltac:(lia)).
      rewrite (proj1 (built_thread_events index thread (3*t+2) Other ltac:(lia))).
      rewrite (thread_output_cells thread t g (Z.of_nat byte) Pool ltac:(lia)).
      apply flat_map_none;intros m Inside;unfold s_members in Inside;apply in_seq in Inside.
      destruct (v_active _ _ _ m);[|reflexivity].
      apply flat_map_none;intros k Inside_k;unfold s_chunks in Inside_k;apply in_seq in Inside_k.
      destruct (Z.eqb_spec (v_at shape (block_of thread) (lane_of thread) m k (offset t)) g) as [E|];[|reflexivity].
      exfalso;destruct (output_owner_unique g block lane member chunk t (block_of thread) (lane_of thread) m k t Owner
        ltac:(pose proof (pt_block_range _ Pool);lia) (pt_lane_range _ Pool) ltac:(lia) ltac:(lia) T E) as [Eb [El _]].
      apply Different;apply (pool_unique index chosen_index thread chosen Other Found);congruence.
  - intros ph Ph Different;rewrite pool_events_cell_writes;apply pool_events_nil;intros index thread Other;cbn [Nat.add].
    pose proof (pool_threads _ _ Other) as Pool.
    destruct (Nat.leb_spec ph (3*tiles)) as [Le|];[|reflexivity].
    rewrite (proj1 (built_thread_events index thread ph Other Le)).
    destruct (phase_cases ph) as [-> | [t' [-> | [-> | ->]]]].
    + apply thread_output_quiet;[exact Pool|cbn;lia].
    + apply thread_output_quiet;[exact Pool|destruct (phase_parts t' 1 ltac:(lia)) as [_ Mm];rewrite Mm;lia].
    + rewrite (thread_output_cells thread t' g (Z.of_nat byte) Pool ltac:(lia)).
      apply flat_map_none;intros m Inside;unfold s_members in Inside;apply in_seq in Inside.
      destruct (v_active _ _ _ m);[|reflexivity].
      apply flat_map_none;intros k Inside_k;unfold s_chunks in Inside_k;apply in_seq in Inside_k.
      destruct (Z.eqb_spec (v_at shape (block_of thread) (lane_of thread) m k (offset t')) g) as [E|];[|reflexivity].
      exfalso;destruct (output_owner_unique g block lane member chunk t (block_of thread) (lane_of thread) m k t' Owner
        ltac:(pose proof (pt_block_range _ Pool);lia) (pt_lane_range _ Pool) ltac:(lia) ltac:(lia) ltac:(lia) E) as [_ [_ [_ [_ Et]]]].
      apply Different;lia.
    + apply thread_output_quiet;[exact Pool|destruct (phase_parts (S t') 0 ltac:(lia)) as [_ Mm];
        replace (3*S t'+0)%nat with (3*t'+3)%nat in Mm by lia;rewrite Mm;lia].
Qed.

Theorem final_untouched : forall id offset,id<>output_id -> (forall block,0<=block<Z.of_nat grid -> id<>view_allocation (tile block)) ->
  (forall block,0<=block<Z.of_nat grid -> id<>view_allocation (mtile block)) ->
  phase_cell (apply_writes memory staged_sequence) id offset=phase_cell memory id offset.
Proof.
  intros id off Output Tiles Mtiles;apply apply_writes_untouched.
  unfold staged_sequence;rewrite cell_writes_flat_map;apply flat_map_none;intros ph _.
  rewrite pool_events_cell_writes;apply pool_events_nil;intros index thread Found;cbn [Nat.add].
  pose proof (pool_threads _ _ Found) as Pool.
  destruct (Nat.leb_spec ph (3*tiles)) as [Le|];[|reflexivity].
  rewrite (proj1 (built_thread_events index thread ph Found Le)).
  apply thread_writes_elsewhere;[apply Tiles,(pt_block_range _ Pool)|apply Mtiles,(pt_block_range _ Pool)|exact Output].
Qed.

Lemma output_position_range : forall block lane member chunk t,0<=block -> 0<=lane<32 -> (chunk<K)%nat -> (t<tiles)%nat ->
  v_active shape rows block member=true -> 0<=v_at shape block lane member chunk (offset t)<rows*C.
Proof.
  intros block lane member chunk t Block Lane Chunk Tile Active.
  unfold v_active in Active;apply Z.ltb_lt in Active;apply at_row_index;assumption.
Qed.

Theorem final_output_outside : forall offset,offset<0 \/ 4*(rows*C)<=offset ->
  phase_cell (apply_writes memory staged_sequence) output_id offset=phase_cell memory output_id offset.
Proof.
  intros off Outside;apply apply_writes_untouched.
  set (q:=off/4);set (r:=off mod 4).
  assert (Split:off=4*q+r) by (unfold q,r;apply Z.div_mod;lia).
  assert (Rr:0<=r<4) by (unfold r;apply Z.mod_pos_bound;lia).
  assert (Q:q<0 \/ rows*C<=q) by lia.
  rewrite Split.
  unfold staged_sequence;rewrite cell_writes_flat_map;apply flat_map_none;intros ph _.
  rewrite pool_events_cell_writes;apply pool_events_nil;intros index thread Found;cbn [Nat.add].
  pose proof (pool_threads _ _ Found) as Pool.
  destruct (Nat.leb_spec ph (3*tiles)) as [Le|];[|reflexivity].
  rewrite (proj1 (built_thread_events index thread ph Found Le)).
  destruct (phase_cases ph) as [-> | [t' [-> | [-> | ->]]]].
  - apply thread_output_quiet;[exact Pool|cbn;lia].
  - apply thread_output_quiet;[exact Pool|destruct (phase_parts t' 1 ltac:(lia)) as [_ Mm];rewrite Mm;lia].
  - rewrite (thread_output_cells thread t' q r Pool Rr).
    apply flat_map_none;intros m Inside;unfold s_members in Inside;apply in_seq in Inside.
    destruct (v_active shape rows (block_of thread) m) eqn:Active;[|reflexivity].
    apply flat_map_none;intros k Inside_k;unfold s_chunks in Inside_k;apply in_seq in Inside_k.
    destruct (Z.eqb_spec (v_at shape (block_of thread) (lane_of thread) m k (offset t')) q) as [E|];[|reflexivity].
    exfalso;pose proof (output_position_range (block_of thread) (lane_of thread) m k t' ltac:(pose proof (pt_block_range _ Pool);lia)
      (pt_lane_range _ Pool) ltac:(lia) ltac:(lia) Active);lia.
  - apply thread_output_quiet;[exact Pool|destruct (phase_parts (S t') 0 ltac:(lia)) as [_ Mm];
      replace (3*S t'+0)%nat with (3*t'+3)%nat in Mm by lia;rewrite Mm;lia].
Qed.
End Pool.
