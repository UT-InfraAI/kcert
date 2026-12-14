(** * The staged candidate's tile loop.
    Each tile iteration starts from the prefix environment with the tile's start,
    the owner's carry and the prefetched values. Its three barriers split it into
    a copy, a scan and a copy-out phase; the yield either enters the next tile or
    leaves the loop and finishes the thread. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingOps FloatingMode FloatingCompute
  ExecutionOutcome RuntimeTypes RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Barrier.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps ViewAccess WordMemory.
From Kcert.Forms.row_scan_stage Require Import StagedNormalized StagedStructured StagedSteps StagedThread StagedControl StagedValues
  StagedPrefix StagedTile StagedScan StagedNext StagedOut.
Import ListNotations.
Open Scope Z_scope.

Lemma bind_values_spec : forall ids values env,
  length ids=length values -> NoDup ids -> (forall id,In id ids -> env id=None) ->
  exists local,bind_runtime_values env ids values=Returned local /\
    (forall id value,In (id,value) (combine ids values) -> local id=Some value) /\
    (forall id,~In id ids -> local id=env id).
Proof.
  induction ids as [|id ids IH];intros [|value values] env Length Unique Fresh;cbn in Length;try discriminate.
  - exists env;split;[reflexivity|split;[intros ? ? []|reflexivity]].
  - inversion Unique as [|? ? Out Rest];subst.
    cbn [bind_runtime_values];rewrite bind_fresh_extend by (apply Fresh;left;reflexivity);cbn [bind_execution].
    destruct (IH values (extend env id value) ltac:(lia) Rest) as [local [Bind [Known Frame]]].
    { intros other Inside;rewrite extend_other by (intros ->;contradiction);apply Fresh;right;exact Inside. }
    exists local;split;[exact Bind|split].
    + intros other v [Same|Inside].
      * injection Same as <- <-;rewrite Frame by exact Out;apply extend_same.
      * apply Known;exact Inside.
    + intros other Missing;rewrite Frame by (intros I;apply Missing;right;exact I).
      apply extend_other;intros ->;apply Missing;left;reflexivity.
Qed.

Lemma combine_map : forall (A B C:Type) (f:A->B) (g:A->C) items,
  combine (map f items) (map g items)=map (fun item=>(f item,g item)) items.
Proof. intros A B C f g items;induction items as [|item items IH];[reflexivity|cbn;rewrite IH;reflexivity]. Qed.
Lemma combine_app : forall (A B:Type) (first:list A) (second:list B) more others,length first=length second ->
  combine (first++more) (second++others)=combine first second++combine more others.
Proof.
  intros A B first;induction first as [|x xs IH];intros [|y ys] more others Length;cbn in Length;try discriminate;[reflexivity|].
  cbn;rewrite IH by lia;reflexivity.
Qed.
Lemma arguments_check_app : forall iw first second more others,length first=length second ->
  runtime_arguments_check iw (first++more) (second++others)=runtime_arguments_check iw first second && runtime_arguments_check iw more others.
Proof.
  intros iw first;induction first as [|x xs IH];intros [|y ys] more others Length;cbn in Length;try discriminate;[reflexivity|].
  cbn [app runtime_arguments_check];rewrite IH by lia;apply Bool.andb_assoc.
Qed.

Lemma f32_arguments : forall (A:Type) (items:list A) (raw:A->Z),(forall item,raw_ok (raw item)) ->
  runtime_arguments_check Index64 (map (fun _=>f32_type) items) (map (fun item=>fb (raw item)) items)=true.
Proof.
  intros A items raw Ok;induction items as [|item items IH];[reflexivity|].
  cbn [map runtime_arguments_check];rewrite f32_check by apply Ok;exact IH.
Qed.

Lemma nodup_map_in : forall (A B:Type) (f:A->B) items,NoDup items ->
  (forall x y,In x items -> In y items -> f x=f y -> x=y) -> NoDup (map f items).
Proof.
  intros A B f items Unique;induction Unique as [|x xs Out Rest IH];intros Inj;cbn [map];constructor.
  - intros Hit;apply in_map_iff in Hit as [y [Same Inside]].
    assert (y=x) by (apply Inj;[right;exact Inside|left;reflexivity|exact Same]);subst;contradiction.
  - apply IH;intros a b A' B' E;apply Inj;[right;exact A'|right;exact B'|exact E].
Qed.

Lemma masked_in : forall (shape:staged_shape) (A:Type) (items:list A) item,In item (s_masked shape items) ->
  shape_masked shape=true /\ In item items.
Proof. intros shape A items item Hit;unfold s_masked in Hit;destruct (shape_masked shape);[split;[reflexivity|exact Hit]|contradiction]. Qed.
Lemma masked_length : forall (shape:staged_shape) (A B:Type) (first:list A) (second:list B),length first=length second ->
  length (s_masked shape first)=length (s_masked shape second).
Proof. intros shape A B first second Length;unfold s_masked;destruct (shape_masked shape);[exact Length|reflexivity]. Qed.
Lemma masked_map : forall (shape:staged_shape) (A B:Type) (f:A->B) items,s_masked shape (map f items)=map f (s_masked shape items).
Proof. intros shape A B f items;unfold s_masked;destruct (shape_masked shape);reflexivity. Qed.
Lemma masked_nodup : forall (shape:staged_shape) (A:Type) (items:list A),NoDup items -> NoDup (s_masked shape items).
Proof. intros shape A items Unique;unfold s_masked;destruct (shape_masked shape);[exact Unique|constructor]. Qed.

Section Loop.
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
Hypothesis block_range:0<=block.
Hypothesis rows_range:0<=rows.
Hypothesis members_range:(1<=R<=16)%nat.
Hypothesis chunks_range:(1<=K<=8)%nat.
Hypothesis pairs_range:(R*K<=64)%nat.
Variable tiles:nat.
Hypothesis tiles_range:(1<=tiles)%nat.
Hypothesis columns_tiles:C=Z.of_nat tiles*W.
Hypothesis bound:(v_first shape block+Z.of_nat R+1)*(C+W+64)<2^62.
Variables (input_bytes mask_bytes:Z->list Z).
Local Notation element:=(fun g=>word_raw cfg (input_bytes g)).
Local Notation mask_word:=(fun q=>word_raw cfg (mask_bytes q)).
Local Notation input_raw:=(scan_input shape element mask_word).
Variables (input:memref_descriptor) (input_domain:memory_domain) (input_base:Z).
Variables (output:memref_descriptor) (output_domain:memory_domain) (output_base:Z).
Variables (tile:memref_descriptor) (tile_domain:memory_domain) (tile_base:Z).
Variables (mask mtile:memref_descriptor).
Variables (mode:floating_rounding) (code:floating_compute_binary_operation).
Hypothesis operation:shape_operation shape=FloatBinary Binary32 mode code.
Hypothesis initial_ok:raw_ok (shape_initial_bits shape).

Local Notation offset:=(tile_offset shape).
Local Notation carried:=(carried_raw shape rows block lane element).
Local Notation wcarried:=(wcarried_raw shape rows block lane mask_word).
Local Notation carry:=(carry_raw shape cfg rows block lane input_bytes mask_bytes).
Local Notation the_tile_env:=(tile_env shape cfg rows block lane input_bytes mask_bytes input output mask tile mtile).

(** The prefix environment every iteration starts from. *)
Record prefix_env (penv:runtime_environment) : Prop := {
  pe_width:penv id_width=index_value W;
  pe_columns:penv id_columns=index_value C;
  pe_zero:penv id_zero=index_value 0;
  pe_one:penv id_one=index_value 1;
  pe_initial:penv id_initial=Some (fb (shape_initial_bits shape));
  pe_input:penv id_input=Some (FloatingMemrefBinding Binary32 input);
  pe_output:penv id_output=Some (FloatingMemrefBinding Binary32 output);
  pe_tile:penv id_tile=Some (FloatingMemrefBinding Binary32 tile);
  pe_active:forall member,(member<R)%nat -> penv (id_active member)=flag_binding (v_active shape rows block member);
  pe_global:forall member chunk,(member<R)%nat -> (chunk<K)%nat ->
    penv (id_global (s_pair shape (member,chunk)))=index_value (v_global shape block lane member chunk);
  pe_cell:forall member chunk,(member<R)%nat -> (chunk<K)%nat ->
    penv (id_tile_cell (s_pair shape (member,chunk)))=index_value (v_cell shape lane member chunk);
  pe_first:forall member chunk,(member<R)%nat -> (chunk<K)%nat ->
    penv (id_first_value (s_pair shape (member,chunk)))=Some (fb (carried 0 (member,chunk)));
  pe_owner:penv id_owner=flag_binding (v_owner shape rows block lane);
  pe_own_base:penv id_own_base=index_value (lane*P);
  pe_scan_bound:penv id_scan_bound=index_value (v_scan_bound shape rows block lane);
  pe_mask:shape_masked shape=true -> penv id_mask=Some (MemrefBinding mask);
  pe_mtile:shape_masked shape=true -> penv id_mtile=Some (FloatingMemrefBinding Binary32 mtile);
  pe_four:shape_masked shape=true -> penv id_four=index_value 4;
  pe_eight:shape_masked shape=true -> penv id_eight=index_value 8;
  pe_byte_mask:shape_masked shape=true -> penv id_byte_mask=Some (ScalarBinding (Bits (Integer W32) 255));
  pe_own_mbase:shape_masked shape=true -> penv id_own_mbase=index_value (lane*MP);
  pe_wglobal:shape_masked shape=true -> forall member chunk,(member<R)%nat -> (chunk<K/4)%nat ->
    penv (id_wglobal (s_wpair shape (member,chunk)))=index_value (v_wglobal shape block lane member chunk);
  pe_wcell:shape_masked shape=true -> forall member chunk,(member<R)%nat -> (chunk<K/4)%nat ->
    penv (id_wcell (s_wpair shape (member,chunk)))=index_value (v_wcell shape lane member chunk);
  pe_wfirst:shape_masked shape=true -> forall member chunk,(member<R)%nat -> (chunk<K/4)%nat ->
    penv (id_wfirst (s_wpair shape (member,chunk)))=Some (fb (wcarried 0 (member,chunk)));
  pe_fresh:forall id,(40<=id<=59 \/ 130<=id<146 \/ 170<=id<186 \/ 460<=id<728 \/ 900<=id<1012 \/ 1064<=id<1070)%nat -> penv id=None;
}.

Definition tile_results := id_last::map (fun pair=>id_result (s_pair shape pair)) (s_pairs shape)++
  s_masked shape (map (fun pair=>id_wresult (s_wpair shape pair)) (s_wpairs shape)).
Definition tile_parent penv := {|resume_exit:=ReturnExit;resume_types:=[];
  resume_results:=tile_results;resume_region:=RegionEnd ReturnExit [];resume_environment:=penv|}.
Definition tile_loop penv (t:nat) := {|loop_parent:=tile_parent penv;loop_induction:=id_start;
  loop_arguments:=id_carry::s_carried_ids shape;loop_types:=s_tile_types shape;loop_region:=s_tile_body shape;
  loop_next_index:=offset t+W;loop_upper:=C;loop_step:=W|}.
Definition tile_continuation penv t := ResumeLoop (tile_loop penv t) FinishThread.

Definition tile_end := RegionEnd YieldExit (id_next::s_next_values shape).
Definition region_out := s_block (s_phase_out shape++[s_barrier site_out]) tile_end.
Definition region_scan := s_block (s_phase_scan shape++[s_barrier site_scan]++s_phase_out shape++[s_barrier site_out]) tile_end.

Lemma tile_body_split : s_tile_body shape=fold_right RegionDo (RegionDo (s_barrier site_copy) region_scan) (s_phase_copy shape).
Proof. unfold s_tile_body,region_scan,s_block;rewrite fold_right_app;reflexivity. Qed.
Lemma region_scan_split : region_scan=fold_right RegionDo (RegionDo (s_barrier site_scan) region_out) (s_phase_scan shape).
Proof. unfold region_scan,region_out,s_block;rewrite fold_right_app;reflexivity. Qed.
Lemma region_out_split : region_out=fold_right RegionDo (RegionDo (s_barrier site_out) tile_end) (s_phase_out shape).
Proof. unfold region_out,s_block;rewrite fold_right_app;reflexivity. Qed.

Definition carry_values t := fb (carry t)::map (fun pair=>fb (carried t pair)) (s_pairs shape)++
  s_masked shape (map (fun pair=>fb (wcarried t pair)) (s_wpairs shape)).

Lemma pairs_nodup : NoDup (s_pairs shape).
Proof. apply nodup_prod;apply seq_NoDup. Qed.
Lemma wpairs_nodup : NoDup (s_wpairs shape).
Proof. apply nodup_prod;apply seq_NoDup. Qed.
Lemma pairs_inside : forall pair,In pair (s_pairs shape) -> (fst pair<R)%nat /\ (snd pair<K)%nat.
Proof. intros [m k] Inside;unfold s_pairs,s_members,s_chunks in Inside;apply in_prod_iff in Inside as [M Kk];apply in_seq in M;apply in_seq in Kk;cbn [fst snd];lia. Qed.
Lemma pair_small : forall pair,In pair (s_pairs shape) -> (s_pair shape pair<64)%nat.
Proof. intros [m k] Inside;destruct (pairs_inside _ Inside) as [M Kk];unfold s_pair;cbn [fst snd] in *;nia. Qed.
Lemma wpair_small' : forall pair,In pair (s_wpairs shape) -> (s_wpair shape pair<16)%nat.
Proof. intros pair Inside;destruct (wpairs_inside shape pair Inside) as [M Kk];exact (wpair_small shape pairs_range pair M Kk). Qed.

Lemma carried_ids_nodup : NoDup (s_carried_ids shape).
Proof.
  unfold s_carried_ids;apply NoDup_app.
  - apply nodup_map_in;[apply pairs_nodup|].
    intros x y X Y Same;unfold id_carried in Same;destruct (pairs_inside _ X) as [X1 X2];destruct (pairs_inside _ Y) as [Y1 Y2].
    apply (pair_index_injective shape);[exact X1|exact X2|exact Y1|exact Y2|lia].
  - apply masked_nodup,nodup_map_in;[apply wpairs_nodup|].
    intros x y X Y Same;unfold id_wcarried in Same;destruct (wpairs_inside shape x X) as [X1 X2];destruct (wpairs_inside shape y Y) as [Y1 Y2].
    apply (wpair_index_injective shape);[exact X1|exact X2|exact Y1|exact Y2|lia].
  - intros id Left Right;apply in_map_iff in Left as [pair [<- Inside]];pose proof (pair_small _ Inside).
    apply masked_in in Right as [_ Right];apply in_map_iff in Right as [other [Same Other]];pose proof (wpair_small' _ Other).
    unfold id_carried,id_wcarried in Same;lia.
Qed.
Lemma result_ids_nodup : NoDup (map (fun pair=>id_result (s_pair shape pair)) (s_pairs shape)++
  s_masked shape (map (fun pair=>id_wresult (s_wpair shape pair)) (s_wpairs shape))).
Proof.
  apply NoDup_app.
  - apply nodup_map_in;[apply pairs_nodup|].
    intros x y X Y Same;unfold id_result in Same;destruct (pairs_inside _ X) as [X1 X2];destruct (pairs_inside _ Y) as [Y1 Y2].
    apply (pair_index_injective shape);[exact X1|exact X2|exact Y1|exact Y2|lia].
  - apply masked_nodup,nodup_map_in;[apply wpairs_nodup|].
    intros x y X Y Same;unfold id_wresult in Same;destruct (wpairs_inside shape x X) as [X1 X2];destruct (wpairs_inside shape y Y) as [Y1 Y2].
    apply (wpair_index_injective shape);[exact X1|exact X2|exact Y1|exact Y2|lia].
  - intros id Left Right;apply in_map_iff in Left as [pair [<- Inside]];pose proof (pair_small _ Inside).
    apply masked_in in Right as [_ Right];apply in_map_iff in Right as [other [Same Other]];pose proof (wpair_small' _ Other).
    unfold id_result,id_wresult in Same;lia.
Qed.

Lemma carry_ok : forall t,raw_ok (carry t).
Proof.
  intros t;unfold carry_raw;destruct (v_owner shape rows block lane);[|exact initial_ok].
  exact (scan_raw_ok shape input_raw mode code operation (scan_input_ok shape element mask_word (fun g=>word_raw_ok cfg (input_bytes g)))
    initial_ok _ _).
Qed.
Lemma carried_good : forall t pair,raw_ok (carried t pair).
Proof. intros t pair;unfold carried_raw;destruct (v_active _ _ _ _);[apply word_raw_ok|unfold raw_ok;lia]. Qed.
Lemma wcarried_good : forall t pair,raw_ok (wcarried t pair).
Proof. intros t pair;unfold wcarried_raw;destruct (v_active _ _ _ _);[apply word_raw_ok|unfold raw_ok;lia]. Qed.
Lemma carry_values_check : forall t,runtime_arguments_check Index64 (s_tile_types shape) (carry_values t)=true.
Proof.
  intros t;unfold s_tile_types,carry_values;cbn [runtime_arguments_check];rewrite f32_check by apply carry_ok.
  rewrite arguments_check_app by (rewrite !length_map;reflexivity).
  rewrite f32_arguments by (intros;apply carried_good);cbn [andb].
  rewrite !masked_map;apply f32_arguments;intros;apply wcarried_good.
Qed.
Lemma carry_values_length : forall t,length (carry_values t)=length (id_carry::s_carried_ids shape).
Proof.
  intros t;unfold carry_values,s_carried_ids;cbn [length];rewrite !length_app,!length_map;f_equal;f_equal.
  rewrite !masked_map,!length_map;reflexivity.
Qed.

Lemma tile_ids_out : forall id,id<>id_start -> id<>id_carry -> (id<460 \/ 524<=id)%nat -> (id<900 \/ 916<=id)%nat ->
  ~In id (id_start::id_carry::s_carried_ids shape).
Proof.
  intros id Start Carry Range Wrange [E|[E|Hit]];[symmetry in E;contradiction|symmetry in E;contradiction|].
  unfold s_carried_ids in Hit;apply in_app_or in Hit as [Hit|Hit].
  - apply in_map_iff in Hit as [pair [E Inside]];pose proof (pair_small _ Inside);unfold id_carried in E;lia.
  - apply masked_in in Hit as [_ Hit];apply in_map_iff in Hit as [pair [E Inside]];pose proof (wpair_small' _ Inside);
      unfold id_wcarried in E;lia.
Qed.

Theorem tile_entry : forall penv t,prefix_env penv -> (t<tiles)%nat ->
  exists env,bind_runtime_values penv (id_start::id_carry::s_carried_ids shape)
    (ScalarBinding (Bits Index (offset t))::carry_values t)=Returned env /\ the_tile_env t env.
Proof.
  intros penv t Prefix Tile.
  destruct (bind_values_spec (id_start::id_carry::s_carried_ids shape) (ScalarBinding (Bits Index (offset t))::carry_values t) penv)
    as [env [Bind [Known Frame]]].
  - cbn [length];rewrite carry_values_length;reflexivity.
  - constructor;[|constructor;[|exact carried_ids_nodup]].
    + intros [E|Hit];[unfold id_start,id_carry in E;lia|].
      unfold s_carried_ids in Hit;apply in_app_or in Hit as [Hit|Hit];
        [apply in_map_iff in Hit as [pair [E Inside]];pose proof (pair_small _ Inside);unfold id_carried,id_start in E;lia|
         apply masked_in in Hit as [_ Hit];apply in_map_iff in Hit as [pair [E Inside]];pose proof (wpair_small' _ Inside);
           unfold id_wcarried,id_start in E;lia].
    + intros Hit;unfold s_carried_ids in Hit;apply in_app_or in Hit as [Hit|Hit];
        [apply in_map_iff in Hit as [pair [E Inside]];pose proof (pair_small _ Inside);unfold id_carried,id_carry in E;lia|
         apply masked_in in Hit as [_ Hit];apply in_map_iff in Hit as [pair [E Inside]];pose proof (wpair_small' _ Inside);
           unfold id_wcarried,id_carry in E;lia].
  - intros id [<-|[<-|Hit]];[apply (pe_fresh _ Prefix);unfold id_start;lia|apply (pe_fresh _ Prefix);unfold id_carry;lia|].
    unfold s_carried_ids in Hit;apply in_app_or in Hit as [Hit|Hit].
    + apply in_map_iff in Hit as [pair [<- Inside]];pose proof (pair_small _ Inside).
      apply (pe_fresh _ Prefix);unfold id_carried;lia.
    + apply masked_in in Hit as [_ Hit];apply in_map_iff in Hit as [pair [<- Inside]];pose proof (wpair_small' _ Inside).
      apply (pe_fresh _ Prefix);unfold id_wcarried;lia.
  - exists env;split;[exact Bind|].
    assert (Look:forall id,id<>id_start -> id<>id_carry -> (id<460 \/ 524<=id)%nat -> (id<900 \/ 916<=id)%nat -> env id=penv id)
      by (intros id A B Cc D;apply Frame,tile_ids_out;assumption).
    assert (Pairs:combine (s_carried_ids shape) (map (fun pair=>fb (carried t pair)) (s_pairs shape)++
        s_masked shape (map (fun pair=>fb (wcarried t pair)) (s_wpairs shape)))=
      map (fun pair=>(id_carried (s_pair shape pair),fb (carried t pair))) (s_pairs shape)++
      s_masked shape (map (fun pair=>(id_wcarried (s_wpair shape pair),fb (wcarried t pair))) (s_wpairs shape))).
    { unfold s_carried_ids;rewrite combine_app by (rewrite !length_map;reflexivity);rewrite combine_map.
      f_equal;unfold s_masked;destruct (shape_masked shape);[apply combine_map|reflexivity]. }
    split.
    + apply Known;left;reflexivity.
    + rewrite Look by (unfold id_width,id_start,id_carry;lia);exact (pe_width _ Prefix).
    + rewrite Look by (unfold id_columns,id_start,id_carry;lia);exact (pe_columns _ Prefix).
    + rewrite Look by (unfold id_zero,id_start,id_carry;lia);exact (pe_zero _ Prefix).
    + rewrite Look by (unfold id_one,id_start,id_carry;lia);exact (pe_one _ Prefix).
    + rewrite Look by (unfold id_input,id_start,id_carry;lia);exact (pe_input _ Prefix).
    + rewrite Look by (unfold id_output,id_start,id_carry;lia);exact (pe_output _ Prefix).
    + rewrite Look by (unfold id_tile,id_start,id_carry;lia);exact (pe_tile _ Prefix).
    + intros member Member;rewrite Look by (unfold id_active,id_start,id_carry;lia);exact (pe_active _ Prefix member Member).
    + intros member chunk Member Chunk;assert (s_pair shape (member,chunk)<64)%nat by (unfold s_pair;cbn;nia).
      rewrite Look by (unfold id_global,id_start,id_carry;lia);exact (pe_global _ Prefix member chunk Member Chunk).
    + intros member chunk Member Chunk;assert (s_pair shape (member,chunk)<64)%nat by (unfold s_pair;cbn;nia).
      rewrite Look by (unfold id_tile_cell,id_start,id_carry;lia);exact (pe_cell _ Prefix member chunk Member Chunk).
    + intros member chunk Member Chunk;apply Known;right;right.
      unfold carry_values;cbn [map];rewrite Pairs;apply in_or_app;left.
      apply in_map_iff;exists (member,chunk);split;[reflexivity|unfold s_pairs,s_members,s_chunks;apply in_prod;apply in_seq;lia].
    + rewrite Look by (unfold id_owner,id_start,id_carry;lia);exact (pe_owner _ Prefix).
    + rewrite Look by (unfold id_own_base,id_start,id_carry;lia);exact (pe_own_base _ Prefix).
    + rewrite Look by (unfold id_scan_bound,id_start,id_carry;lia);exact (pe_scan_bound _ Prefix).
    + apply Known;right;left;reflexivity.
    + intros Masked;rewrite Look by (unfold id_mask,id_start,id_carry;lia);exact (pe_mask _ Prefix Masked).
    + intros Masked;rewrite Look by (unfold id_mtile,id_start,id_carry;lia);exact (pe_mtile _ Prefix Masked).
    + intros Masked;rewrite Look by (unfold id_four,id_start,id_carry;lia);exact (pe_four _ Prefix Masked).
    + intros Masked;rewrite Look by (unfold id_eight,id_start,id_carry;lia);exact (pe_eight _ Prefix Masked).
    + intros Masked;rewrite Look by (unfold id_byte_mask,id_start,id_carry;lia);exact (pe_byte_mask _ Prefix Masked).
    + intros Masked;rewrite Look by (unfold id_own_mbase,id_start,id_carry;lia);exact (pe_own_mbase _ Prefix Masked).
    + intros Masked member chunk Member Chunk;pose proof (wpair_small shape pairs_range (member,chunk) Member Chunk).
      rewrite Look by (unfold id_wglobal,id_start,id_carry;lia);exact (pe_wglobal _ Prefix Masked member chunk Member Chunk).
    + intros Masked member chunk Member Chunk;pose proof (wpair_small shape pairs_range (member,chunk) Member Chunk).
      rewrite Look by (unfold id_wcell,id_start,id_carry;lia);exact (pe_wcell _ Prefix Masked member chunk Member Chunk).
    + intros Masked member chunk Member Chunk;apply Known;right;right.
      unfold carry_values;cbn [map];rewrite Pairs;apply in_or_app;right;unfold s_masked;rewrite Masked.
      apply in_map_iff;exists (member,chunk);split;[reflexivity|unfold s_wpairs,s_members,s_wchunks;apply in_prod;apply in_seq;lia].
    + intros id Range;rewrite Look by (unfold id_start,id_carry;lia);apply (pe_fresh _ Prefix);lia.
Qed.

Lemma offset_small : forall t,(t<=tiles)%nat -> 0<=offset t<=C.
Proof. intros t Below;unfold tile_offset;rewrite columns_tiles;unfold s_width;split;nia. Qed.
Lemma columns_small : 0<W<=C /\ C<2^61.
Proof.
  assert (0<W) by (unfold s_width;lia);assert (W<=C) by (rewrite columns_tiles;nia).
  assert (0<=v_first shape block) by (unfold v_first;lia).
  assert (C+W+64<=(v_first shape block+Z.of_nat R+1)*(C+W+64)) by nia.
  lia.
Qed.

Theorem enter_tile : forall penv t,prefix_env penv -> (t<tiles)%nat ->
  exists env,enter_loop Index64 (tile_parent penv) id_start (id_carry::s_carried_ids shape) (s_tile_types shape) (s_tile_body shape)
    (offset t) C W (carry_values t) FinishThread=
    Returned (ThreadRunning YieldExit (s_tile_types shape) (s_tile_body shape) env (tile_continuation penv t)) /\ the_tile_env t env.
Proof.
  intros penv t Prefix Tile;destruct (tile_entry penv t Prefix Tile) as [env [Bind Env]].
  destruct (offset_small t ltac:(lia)) as [Low High];destruct columns_small as [Width Columns].
  assert (Less:offset t<C) by (unfold tile_offset in *;rewrite columns_tiles;apply Z.mul_lt_mono_pos_r;lia).
  exists env;split;[|exact Env].
  unfold enter_loop;rewrite carry_values_check,(proj2 (Z.ltb_lt _ _) Less),signed_range_small by lia.
  rewrite make_index_small by lia;cbn [resume_environment tile_parent];rewrite Bind;reflexivity.
Qed.

Theorem exit_tiles : forall penv values,prefix_env penv -> runtime_arguments_check Index64 (s_tile_types shape) values=true ->
  length values=length tile_results ->
  exists local,enter_loop Index64 (tile_parent penv) id_start (id_carry::s_carried_ids shape) (s_tile_types shape) (s_tile_body shape)
    C C W values FinishThread=Returned (ThreadRunning ReturnExit [] (RegionEnd ReturnExit []) local FinishThread).
Proof.
  intros penv values Prefix Check Length.
  destruct (bind_values_spec tile_results values penv) as [local [Bind _]].
  - lia.
  - unfold tile_results;constructor;[|exact result_ids_nodup].
    intros Hit;apply in_app_or in Hit as [Hit|Hit].
    + apply in_map_iff in Hit as [pair [E _]];unfold id_result,id_last in E;lia.
    + apply masked_in in Hit as [_ Hit];apply in_map_iff in Hit as [pair [E _]];unfold id_wresult,id_last in E;lia.
  - unfold tile_results;intros id [<-|Hit];[apply (pe_fresh _ Prefix);unfold id_last;lia|].
    apply in_app_or in Hit as [Hit|Hit].
    + apply in_map_iff in Hit as [pair [<- Inside]];pose proof (pair_small _ Inside);apply (pe_fresh _ Prefix);unfold id_result;lia.
    + apply masked_in in Hit as [_ Hit];apply in_map_iff in Hit as [pair [<- Inside]];pose proof (wpair_small' _ Inside).
      apply (pe_fresh _ Prefix);unfold id_wresult;lia.
  - exists local;unfold enter_loop;rewrite Check,Z.ltb_irrefl;unfold resume_parent;cbn [tile_parent resume_environment resume_results].
    rewrite Bind;reflexivity.
Qed.

Lemma finish_step : forall memory local,
  phase_run Index64 cfg context (ThreadRunning ReturnExit [] (RegionEnd ReturnExit []) local FinishThread) memory [None] ThreadFinished memory.
Proof. intros memory local;econstructor;[unfold step_thread;rewrite checked;reflexivity|reflexivity|constructor]. Qed.

Lemma yield_step : forall penv t env values next memory,
  lookup_bindings env (id_next::s_next_values shape)=Returned values -> runtime_arguments_check Index64 (s_tile_types shape) values=true ->
  enter_loop Index64 (tile_parent penv) id_start (id_carry::s_carried_ids shape) (s_tile_types shape) (s_tile_body shape)
    (offset t+W) C W values FinishThread=Returned next ->
  phase_run Index64 cfg context (ThreadRunning YieldExit (s_tile_types shape) tile_end env (tile_continuation penv t)) memory [None] next memory.
Proof.
  intros penv t env values next memory Lookup Check Enter.
  econstructor;[|reflexivity|constructor].
  unfold step_thread;rewrite checked;cbn [bind_execution exit_eqb tile_end];rewrite Lookup;cbn [bind_execution];rewrite Check.
  cbn [resume_continuation tile_continuation tile_loop loop_parent loop_induction loop_arguments loop_types loop_region
    loop_next_index loop_upper loop_step];rewrite Enter;reflexivity.
Qed.
End Loop.
