(** * The staged candidate's scan phase.
    After the copy barrier every thread computes the next tile's start, decides
    which member rows prefetch, loads its prefetched values for the next tile
    and, if it owns a row, scans that row of the tile. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingOps FloatingMode FloatingCompute
  ExecutionOutcome RuntimeTypes RuntimeBinding Structured StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps ViewAccess WordMemory.
From Kcert.Forms.row_scan_stage Require Import StagedNormalized StagedStructured StagedSteps StagedThread StagedControl StagedValues
  StagedPrefix StagedTile StagedScan StagedWords.
Import ListNotations.
Open Scope Z_scope.

Definition word_raw cfg bytes := normalize_bits Index64 (Integer W32) (decode_integer (config_byte_order cfg) bytes).
Lemma word_raw_ok : forall cfg bytes,raw_ok (word_raw cfg bytes).
Proof.
  intros cfg bytes;unfold raw_ok,word_raw,normalize_bits;change (scalar_modulus Index64 (Integer W32)) with (2^32).
  pose proof (Z.mod_pos_bound (decode_integer (config_byte_order cfg) bytes) (2^32) ltac:(lia));lia.
Qed.
Lemma word_raw_binding : forall cfg bytes,flat_load_binding Index64 cfg bytes=fb (word_raw cfg bytes).
Proof. reflexivity. Qed.

Lemma not_in_range : forall (assoc:list (nat*runtime_binding)) id (inside:nat->Prop),
  (forall key,In key (map fst assoc) -> inside key) -> ~inside id -> ~In id (map fst assoc).
Proof. intros assoc id inside Keys Out Member;exact (Out (Keys id Member)). Qed.
Lemma keys_app : forall (A B:list (nat*runtime_binding)) (inside:nat->Prop),
  (forall key,In key (map fst A) -> inside key) -> (forall key,In key (map fst B) -> inside key) ->
  forall key,In key (map fst (A++B)) -> inside key.
Proof. intros A B inside Left Right key Member;rewrite map_app in Member;apply in_app_or in Member as [M|M];auto. Qed.
Lemma keys_family : forall (T:Type) (f:T->list (nat*runtime_binding)) items (inside:nat->Prop),
  (forall item key,In item items -> In key (map fst (f item)) -> inside key) ->
  forall key,In key (map fst (flat_map f items)) -> inside key.
Proof. intros T f items inside Keys key Member;destruct (flat_map_ids _ _ _ _ Member) as [item [Inside Found]];eauto. Qed.

Section Words.
Variable shape:staged_shape.
Local Notation R:=(shape_rows_per_block shape).
Local Notation K:=(shape_chunks shape).
Lemma wchunks_range : forall chunk,In chunk (s_wchunks shape) -> (chunk<K/4)%nat.
Proof. intros chunk Inside;unfold s_wchunks in Inside;apply in_seq in Inside;lia. Qed.
Lemma split_wpairs_member : forall (done after:list (nat*nat)) pair,
  s_wpairs shape=done++pair::after ->
  (fst pair<R)%nat /\ (snd pair<K/4)%nat /\ ~In pair done /\ (forall other,In other done -> (fst other<R)%nat /\ (snd other<K/4)%nat).
Proof.
  intros done after pair Split.
  assert (Inside:In pair (s_wpairs shape)) by (rewrite Split;apply in_or_app;right;left;reflexivity).
  destruct pair as [member chunk];unfold s_wpairs,s_members,s_wchunks in Inside;apply in_prod_iff in Inside as [Member Chunk];
    apply in_seq in Member;apply in_seq in Chunk;cbn [fst snd].
  split;[lia|];split;[lia|];split.
  - pose proof (nodup_prod (seq 0 R) (seq 0 (K/4)) (seq_NoDup R 0) (seq_NoDup (K/4) 0)) as Unique.
    change (list_prod (seq 0 R) (seq 0 (K/4))) with (s_wpairs shape) in Unique;rewrite Split in Unique.
    apply NoDup_remove_2 in Unique;intros Hit;apply Unique;apply in_or_app;left;exact Hit.
  - intros [other_member other_chunk] Hit;assert (Other:In (other_member,other_chunk) (s_wpairs shape)) by (rewrite Split;apply in_or_app;left;exact Hit).
    unfold s_wpairs,s_members,s_wchunks in Other;apply in_prod_iff in Other as [M C'];apply in_seq in M;apply in_seq in C';cbn [fst snd];lia.
Qed.
Lemma wpair_index_injective : forall first second,
  (fst first<R)%nat -> (snd first<K/4)%nat -> (fst second<R)%nat -> (snd second<K/4)%nat ->
  s_wpair shape first=s_wpair shape second -> first=second.
Proof.
  intros [a b] [c d] A B C' D Same;unfold s_wpair in Same;cbn [fst snd] in *.
  assert (a=c) by (destruct (Nat.lt_trichotomy a c) as [L|[E|G]];[nia|exact E|nia]);subst c;assert (b=d) by lia;subst d;reflexivity.
Qed.
Lemma wpairs_inside : forall pair,In pair (s_wpairs shape) -> (fst pair<R)%nat /\ (snd pair<K/4)%nat.
Proof.
  intros [m k] Inside;unfold s_wpairs,s_members,s_wchunks in Inside;apply in_prod_iff in Inside as [M Kk];
    apply in_seq in M;apply in_seq in Kk;cbn [fst snd];lia.
Qed.
Hypothesis pairs_range:(R*K<=64)%nat.
Lemma wpair_small : forall pair,(fst pair<R)%nat -> (snd pair<K/4)%nat -> (s_wpair shape pair<16)%nat.
Proof.
  intros [m k] M Kk;unfold s_wpair;cbn [fst snd] in *.
  assert (Four:(4*(K/4)<=K)%nat) by (apply Nat.Div0.mul_div_le).
  nia.
Qed.
End Words.

Section Next.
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
Hypothesis masked_forward:shape_masked shape=true -> shape_reverse shape=false.
Variable input_bytes:Z->list Z.
Variable mask_bytes:Z->list Z.
(** Loads read the caller's words at their own positions; the scans fold their elements in scan order. *)
Local Notation element:=(fun g=>word_raw cfg (input_bytes g)).
Local Notation mask_word:=(fun q=>word_raw cfg (mask_bytes q)).
Local Notation input_raw:=(scan_input shape element mask_word).
Variables (input:memref_descriptor) (input_domain:memory_domain) (input_base:Z).
Variable output:memref_descriptor.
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
Local Notation woffset:=(tile_woffset shape).
Local Notation carried:=(carried_raw shape rows block lane element).
Local Notation wcarried:=(wcarried_raw shape rows block lane mask_word).
Definition tile_more t:=offset t+W<?C.
Definition fetch_flag t member:=v_active shape rows block member && tile_more t.
Definition next_raw t (pair:nat*nat):=
  if fetch_flag t (fst pair) then element (v_at shape block lane (fst pair) (snd pair) (offset t+W)) else carried t pair.
(** The next tile's index, computed by every lane; it wraps only when no load uses it. *)
Definition next_index t (pair:nat*nat):=v_at shape block lane (fst pair) (snd pair) (offset t+W) mod 2^64.
(** The next tile's mask word of a word pair, and its index. *)
Definition wnext_index t (pair:nat*nat):=v_wglobal shape block lane (fst pair) (snd pair)+woffset (S t).
Definition wnext_raw t (pair:nat*nat):=if fetch_flag t (fst pair) then mask_word (wnext_index t pair) else wcarried t pair.
Definition owner_row_base:=(v_first shape block+lane)*C.
Definition carry_raw (t:nat):=
  if v_owner shape rows block lane then scan_raw shape input_raw owner_row_base (t*Z.to_nat W) else shape_initial_bits shape.
Definition next_carry t:=
  if v_owner shape rows block lane then scan_raw shape input_raw owner_row_base (t*Z.to_nat W+Z.to_nat W)
  else shape_initial_bits shape.
Definition input_read g:=word_event owner ReadAccess (view_allocation input) input_domain input_base g
  (flat_load_value Index64 cfg (input_bytes g)) (input_bytes g).
Definition mask_read q:=word_event owner ReadAccess (view_allocation mask) mask_domain mask_base q
  (flat_load_value Index64 cfg (mask_bytes q)) (mask_bytes q).
Definition next_word_events t:=flat_map (fun pair=>if fetch_flag t (fst pair) then [mask_read (wnext_index t pair)] else [])
  (s_wpairs shape).
Definition next_events t:=flat_map (fun pair=>if fetch_flag t (fst pair)
  then [input_read (v_at shape block lane (fst pair) (snd pair) (offset t+W))] else []) (s_pairs shape)++
  s_masked shape (next_word_events t).
Definition owner_scan_events t:=if v_owner shape rows block lane then
  flat_map (scan_cell_events shape cfg context lane element mask_word tile tile_domain tile_base mtile mtile_domain mtile_base
    owner_row_base (t*Z.to_nat W)) (seq 0 (Z.to_nat W)) else [].

(** Every lookup a tile iteration makes in its environment. *)
Record tile_env (t:nat) (env:runtime_environment) : Prop := {
  te_start:env id_start=index_value (offset t);
  te_width:env id_width=index_value W;
  te_columns:env id_columns=index_value C;
  te_zero:env id_zero=index_value 0;
  te_one:env id_one=index_value 1;
  te_input:env id_input=Some (FloatingMemrefBinding Binary32 input);
  te_output:env id_output=Some (FloatingMemrefBinding Binary32 output);
  te_tile:env id_tile=Some (FloatingMemrefBinding Binary32 tile);
  te_active:forall member,(member<R)%nat -> env (id_active member)=flag_binding (v_active shape rows block member);
  te_global:forall member chunk,(member<R)%nat -> (chunk<K)%nat ->
    env (id_global (s_pair shape (member,chunk)))=index_value (v_global shape block lane member chunk);
  te_cell:forall member chunk,(member<R)%nat -> (chunk<K)%nat ->
    env (id_tile_cell (s_pair shape (member,chunk)))=index_value (v_cell shape lane member chunk);
  te_carried:forall member chunk,(member<R)%nat -> (chunk<K)%nat ->
    env (id_carried (s_pair shape (member,chunk)))=Some (fb (carried t (member,chunk)));
  te_owner:env id_owner=flag_binding (v_owner shape rows block lane);
  te_own_base:env id_own_base=index_value (lane*P);
  te_scan_bound:env id_scan_bound=index_value (v_scan_bound shape rows block lane);
  te_carry:env id_carry=Some (fb (carry_raw t));
  te_mask:shape_masked shape=true -> env id_mask=Some (MemrefBinding mask);
  te_mtile:shape_masked shape=true -> env id_mtile=Some (FloatingMemrefBinding Binary32 mtile);
  te_four:shape_masked shape=true -> env id_four=index_value 4;
  te_eight:shape_masked shape=true -> env id_eight=index_value 8;
  te_byte_mask:shape_masked shape=true -> env id_byte_mask=Some (ScalarBinding (Bits (Integer W32) 255));
  te_own_mbase:shape_masked shape=true -> env id_own_mbase=index_value (lane*MP);
  te_wglobal:shape_masked shape=true -> forall member chunk,(member<R)%nat -> (chunk<K/4)%nat ->
    env (id_wglobal (s_wpair shape (member,chunk)))=index_value (v_wglobal shape block lane member chunk);
  te_wcell:shape_masked shape=true -> forall member chunk,(member<R)%nat -> (chunk<K/4)%nat ->
    env (id_wcell (s_wpair shape (member,chunk)))=index_value (v_wcell shape lane member chunk);
  te_wcarried:shape_masked shape=true -> forall member chunk,(member<R)%nat -> (chunk<K/4)%nat ->
    env (id_wcarried (s_wpair shape (member,chunk)))=Some (fb (wcarried t (member,chunk)));
  te_fresh:forall id,(43<=id<=59 \/ 130<=id<146 \/ 170<=id<186 \/ 600<=id<728 \/ 980<=id<1012 \/ 1064<=id<1070)%nat -> env id=None;
}.

Lemma tile_offset_range : forall t,(t<tiles)%nat -> 0<=offset t /\ offset t+W<=C.
Proof. intros t Below;unfold tile_offset;rewrite columns_tiles;unfold s_width;split;nia. Qed.
Lemma bound_facts : 0<=v_first shape block /\ v_first shape block+Z.of_nat R+1<2^62 /\ 0<W<=C /\ C+W+64<2^62.
Proof.
  unfold v_first in *;assert (0<W) by (unfold s_width;lia);assert (W<=C) by (rewrite columns_tiles;nia).
  assert (1<=C+W+64) by lia;split;[nia|split;[nia|split;[lia|nia]]].
Qed.
Lemma quarter_columns : C/4=Z.of_nat tiles*(8*Z.of_nat K).
Proof.
  rewrite columns_tiles;unfold s_width.
  replace (Z.of_nat tiles*(32*Z.of_nat K)) with (Z.of_nat tiles*(8*Z.of_nat K)*4) by ring;apply Z.div_mul;lia.
Qed.
Lemma woffset_quarter : forall t,woffset t=offset t/4.
Proof.
  intros t;unfold tile_woffset,tile_offset,s_width.
  replace (Z.of_nat t*(32*Z.of_nat K)) with (Z.of_nat t*(8*Z.of_nat K)*4) by ring;rewrite Z.div_mul by lia;reflexivity.
Qed.
Lemma place_range : forall chunk,(chunk<K)%nat -> 0<=v_place shape lane chunk<C.
Proof.
  intros chunk Chunk;destruct bound_facts as [_ [_ [Width _]]];unfold v_place;apply v_flip_range;unfold v_column,s_width in *;lia.
Qed.
Lemma global_bound : forall member chunk,(member<R)%nat -> (chunk<K)%nat ->
  0<=v_global shape block lane member chunk /\ v_global shape block lane member chunk+C+64<2^62.
Proof.
  intros member chunk Member Chunk;destruct bound_facts as [First [Limit [Width Columns]]].
  pose proof (place_range chunk Chunk) as Place.
  unfold v_global,v_row_base,v_row in *;set (F:=v_first shape block) in *.
  assert ((F+Z.of_nat member)*C<=(F+Z.of_nat R)*C) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert ((F+Z.of_nat member+1)*C<=(F+Z.of_nat R)*C) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert ((F+Z.of_nat member+1)*C=(F+Z.of_nat member)*C+C) by ring.
  assert (Expand:(F+Z.of_nat R+1)*(C+W+64)=(F+Z.of_nat R)*C+(F+Z.of_nat R)*(W+64)+(C+W+64)) by ring.
  assert (0<=(F+Z.of_nat R)*(W+64)) by (apply Z.mul_nonneg_nonneg;lia).
  assert (0<=(F+Z.of_nat member)*C) by (apply Z.mul_nonneg_nonneg;lia).
  split;lia.
Qed.
(** A word pair's word lies in its member row's [C/4] words, at most a tile's [8K] words in. *)
Lemma wglobal_bound : forall member chunk,(member<R)%nat -> (chunk<K/4)%nat ->
  v_row_wbase shape block member<=v_wglobal shape block lane member chunk<v_row_wbase shape block member+8*Z.of_nat K /\
  v_wglobal shape block lane member chunk+C+64<2^62.
Proof.
  intros member chunk Member Chunk;destruct bound_facts as [First [Limit [Width Columns]]].
  assert (Four:(4*(K/4)<=K)%nat) by (apply Nat.Div0.mul_div_le).
  assert (Quarter:0<=C/4<=C) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;lia]).
  unfold v_wglobal,v_wcolumn,v_row_wbase,v_row in *;set (F:=v_first shape block) in *.
  assert ((F+Z.of_nat member)*(C/4)<=(F+Z.of_nat R)*C) by (apply Z.mul_le_mono_nonneg;lia).
  assert (Expand:(F+Z.of_nat R+1)*(C+W+64)=(F+Z.of_nat R)*C+(F+Z.of_nat R)*(W+64)+(C+W+64)) by ring.
  assert (0<=(F+Z.of_nat R)*(W+64)) by (apply Z.mul_nonneg_nonneg;lia).
  unfold s_width in *;split;[split;lia|lia].
Qed.
Lemma at_range : forall member chunk start,(member<R)%nat -> v_active shape rows block member=true ->
  0<=v_column lane chunk+start<C -> 0<=v_at shape block lane member chunk start<rows*C.
Proof.
  intros member chunk start Member Active Column;unfold v_active in Active;apply Z.ltb_lt in Active.
  pose proof (v_flip_range shape _ Column) as Flip;destruct bound_facts as [First [Limit [Width Columns]]].
  unfold v_at,v_row_base.
  assert (0<=v_row shape block member) by (unfold v_row;lia).
  assert ((v_row shape block member+1)*C<=rows*C) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (0<=v_row shape block member*C) by (apply Z.mul_nonneg_nonneg;lia).
  assert ((v_row shape block member+1)*C=v_row shape block member*C+C) by ring.
  lia.
Qed.
Lemma next_tile : forall t,(t<tiles)%nat -> tile_more t=true -> (S t<tiles)%nat.
Proof.
  intros t Tile More;unfold tile_more in More;apply Z.ltb_lt in More.
  destruct bound_facts as [_ [_ [Width _]]].
  destruct (Nat.lt_ge_cases (S t) tiles);[assumption|exfalso].
  assert (Z.of_nat tiles*W<=Z.of_nat (S t)*W) by (apply Z.mul_le_mono_nonneg_r;lia).
  unfold tile_offset in More;rewrite columns_tiles in More;lia.
Qed.
Lemma next_global_range : forall t member chunk,(t<tiles)%nat -> (member<R)%nat -> (chunk<K)%nat ->
  fetch_flag t member=true -> 0<=v_at shape block lane member chunk (offset t+W)<rows*C.
Proof.
  intros t member chunk Tile Member Chunk Fetch;unfold fetch_flag in Fetch;apply Bool.andb_true_iff in Fetch as [Active More].
  pose proof (next_tile t Tile More) as Next;apply Z.ltb_lt in More.
  destruct (tile_offset_range t Tile) as [Low High];destruct bound_facts as [First [Limit [Width Columns]]].
  assert (Two:offset t+W+W<=C).
  { unfold tile_offset in *;rewrite columns_tiles in *.
    assert (Le:(Z.of_nat t+2)*W<=Z.of_nat tiles*W) by (apply Z.mul_le_mono_nonneg_r;lia).
    replace ((Z.of_nat t+2)*W) with (Z.of_nat t*W+W+W) in Le by ring;lia. }
  apply at_range;[exact Member|exact Active|unfold v_column,s_width in *;lia].
Qed.
(** The next tile's mask word of an active, prefetching row lies in the mask's first [rows*C/4] words. *)
Lemma wnext_range : forall t member chunk,(t<tiles)%nat -> (member<R)%nat -> (chunk<K/4)%nat ->
  fetch_flag t member=true -> 0<=wnext_index t (member,chunk)<mask_extent /\ wnext_index t (member,chunk)<2^62.
Proof.
  intros t member chunk Tile Member Chunk Fetch;unfold fetch_flag in Fetch;apply Bool.andb_true_iff in Fetch as [Active More].
  pose proof (next_tile t Tile More) as Next;unfold v_active in Active;apply Z.ltb_lt in Active.
  destruct (wglobal_bound member chunk Member Chunk) as [[Low High] Small].
  destruct bound_facts as [First [Limit [Width Columns]]].
  pose proof quarter_columns as Quarter.
  assert (Rows:(v_row shape block member+1)*(C/4)<=rows*(C/4)) by (apply Z.mul_le_mono_nonneg_r;[lia|lia]).
  assert (Exact:rows*C=4*(rows*(C/4))).
  { rewrite Quarter;rewrite columns_tiles at 1;unfold s_width;ring. }
  assert (Total:rows*(C/4)<=mask_extent) by lia.
  assert (Row:0<=v_row shape block member) by (unfold v_row,v_first in *;lia).
  assert (Base:0<=v_row_wbase shape block member) by (unfold v_row_wbase;nia).
  assert (Offset:woffset (S t)+8*Z.of_nat K<=C/4).
  { rewrite Quarter;unfold tile_woffset.
    assert (Z.of_nat (S t)+1<=Z.of_nat tiles) by lia;nia. }
  unfold wnext_index;cbn [fst snd];unfold v_row_wbase in *;unfold tile_woffset in *.
  assert (0<=Z.of_nat (S t)*(8*Z.of_nat K)) by lia.
  assert ((v_row shape block member+1)*(C/4)=v_row shape block member*(C/4)+C/4) by ring.
  assert (C/4<=C) by (apply Z.div_le_upper_bound;lia).
  split;[split;lia|lia].
Qed.

(** ** Bindings of the scan phase *)
Definition head_assoc t := [(id_next_start,ScalarBinding (Bits Index (offset t+W)));
  (id_more,ScalarBinding (Bits (Integer W1) (flag_value (tile_more t))))].
Definition wstart_assoc t := [(id_next_wstart,ScalarBinding (Bits Index (woffset (S t))))].
Definition fetch_assoc t member := [(id_fetch member,ScalarBinding (Bits (Integer W1) (flag_value (fetch_flag t member))))].
Definition next_assoc t (pair:nat*nat) := let p:=s_pair shape pair in
  [(id_next_index p,ScalarBinding (Bits Index (next_index t pair)));
   (id_next_value p,fb (next_raw t pair))].
Definition wnext_assoc t (pair:nat*nat) := let w:=s_wpair shape pair in
  [(id_wnext_index w,ScalarBinding (Bits Index (wnext_index t pair)));
   (id_wnext_value w,fb (wnext_raw t pair))].
Definition lead_assoc t := head_assoc t++s_masked shape (wstart_assoc t).
Definition scan_assoc t := ((lead_assoc t++flat_map (fetch_assoc t) (s_members shape))++flat_map (next_assoc t) (s_pairs shape))++
  s_masked shape (flat_map (wnext_assoc t) (s_wpairs shape)).
Definition scan_key key := (key=43 \/ key=44 \/ key=46 \/ 130<=key<146 \/ 600<=key<728 \/ 980<=key<1012)%nat.

Lemma pair_below : forall pair,In pair (s_pairs shape) -> (fst pair<R)%nat /\ (snd pair<K)%nat.
Proof. intros [m k] Inside;unfold s_pairs,s_members,s_chunks in Inside;apply in_prod_iff in Inside as [M Kk];apply in_seq in M;apply in_seq in Kk;cbn [fst snd];lia. Qed.
Lemma pair_index_below : forall pair,(fst pair<R)%nat -> (snd pair<K)%nat -> (s_pair shape pair<64)%nat.
Proof. intros [m k] M Kk;unfold s_pair;cbn in *;nia. Qed.

Lemma masked_keys : forall (A:Type) (items:list A) (f:A->nat) (inside:nat->Prop),
  (forall item key,In item items -> key=f item -> inside key) -> forall key,In key (s_masked shape (map f items)) -> inside key.
Proof.
  intros A items f inside Keys key Hit;unfold s_masked in Hit;destruct (shape_masked shape);[|contradiction].
  apply in_map_iff in Hit as [item [<- Inside]];exact (Keys item _ Inside eq_refl).
Qed.
Lemma keys_masked : forall (assoc:list (nat*runtime_binding)) (inside:nat->Prop),
  (forall key,In key (map fst assoc) -> inside key) -> forall key,In key (map fst (s_masked shape assoc)) -> inside key.
Proof. intros assoc inside Keys key Hit;unfold s_masked in Hit;destruct (shape_masked shape);[exact (Keys key Hit)|contradiction]. Qed.

Lemma lead_keys : forall t key,In key (map fst (lead_assoc t)) -> scan_key key.
Proof.
  intros t;unfold lead_assoc;apply keys_app.
  - intros key Member;cbn in Member;unfold scan_key,id_next_start,id_more in *;destruct Member as [<-|[<-|[]]];lia.
  - apply keys_masked;intros key Member;cbn in Member;destruct Member as [<-|[]];unfold scan_key,id_next_wstart;lia.
Qed.
Lemma lead_exact : forall t key,In key (map fst (lead_assoc t)) -> (key=43 \/ key=44 \/ key=46)%nat.
Proof.
  intros t key;unfold lead_assoc;rewrite map_app;intros Hit;apply in_app_or in Hit as [Hit|Hit].
  - cbn in Hit;unfold id_next_start,id_more in Hit;lia.
  - unfold s_masked in Hit;destruct (shape_masked shape);cbn in Hit;unfold id_next_wstart in Hit;lia.
Qed.
Lemma scan_keys : forall t key,In key (map fst (scan_assoc t)) -> scan_key key.
Proof.
  intros t;unfold scan_assoc;apply keys_app;[apply keys_app;[apply keys_app;[apply lead_keys|]|]|].
  - apply keys_family;intros member key Inside Member;unfold s_members in Inside;apply in_seq in Inside.
    cbn in Member;destruct Member as [<-|[]];unfold scan_key,id_fetch;lia.
  - apply keys_family;intros pair key Inside Member;destruct (pair_below pair Inside) as [M Kk].
    pose proof (pair_index_below pair M Kk);cbn in Member;unfold scan_key,id_next_index,id_next_value;
      destruct Member as [<-|[<-|[]]];lia.
  - apply keys_masked,keys_family;intros pair key Inside Member;destruct (wpairs_inside shape pair Inside) as [M Kk].
    pose proof (wpair_small shape pairs_range pair M Kk);cbn [wnext_assoc map fst In] in Member;
      destruct Member as [<-|[<-|[]]];unfold scan_key,id_wnext_index,id_wnext_value;lia.
Qed.

Lemma tracked_step : forall base env assoc expected types result op operands memory arguments value,
  binds_exactly base env assoc -> base result=None -> ~In result (map fst assoc) ->
  lookup_scalars env operands=Returned arguments -> eval_scalar Index64 op arguments=Returned value ->
  (forall rest,segment_run Index64 cfg context expected types (RegionDo (ScalarInstruction result op operands) rest) env memory
    [None] rest (extend env result (ScalarBinding value)) memory) /\
  binds_exactly base (extend env result (ScalarBinding value)) (assoc++[(result,ScalarBinding value)]).
Proof.
  intros base env assoc expected types result op operands memory arguments value Binds Base Out Lookup Eval.
  split;[|apply binds_exactly_extend;assumption];intros rest.
  eapply (segment_scalar cfg context checked);[exact Lookup|exact Eval|apply bind_fresh_extend].
  exact (binds_exactly_fresh _ _ _ _ Binds Base Out).
Qed.

Lemma tile_lookup : forall env local assoc id,binds_exactly env local assoc -> (forall key,In key (map fst assoc) -> scan_key key) ->
  ~scan_key id -> local id=env id.
Proof. intros env local assoc id Binds Keys Out;apply (binds_exactly_base _ _ _ _ Binds);eapply not_in_range;eassumption. Qed.

Ltac scan_ids := unfold scan_key,id_start,id_width,id_columns,id_zero,id_one,id_input,id_tile,id_active,id_global,id_tile_cell,
  id_carried,id_owner,id_own_base,id_carry,id_next_start,id_more,id_fetch,id_next_index,id_next_value,id_next,id_branch,
  id_scan_bound,id_j,id_acc,id_cell,id_x,id_sum,id_next_wstart,id_four,id_mask,id_mtile,id_eight,id_byte_mask,id_own_mbase,
  id_wglobal,id_wcell,id_wcarried,id_wnext_index,id_wnext_value,id_wraw,id_wbranch,id_jq,id_jr,id_mc,id_wf,id_word,
  id_shift_index,id_shift,id_shifted,id_byte,id_weight,id_product in *.

Theorem scan_head_run : forall t env memory,(t<tiles)%nat -> tile_env t env ->
  exists steps local,code_run Index64 cfg context YieldExit (s_tile_types shape)
    ([s_add id_next_start id_start id_width;s_below id_more id_next_start id_columns]++
      s_masked shape [ScalarInstruction id_next_wstart (index_binary DivU) [id_next_start;id_four]]) env memory steps local memory /\
    run_events steps=[] /\ binds_exactly env local (lead_assoc t) /\ (length steps<=3)%nat.
Proof.
  intros t env memory Tile Env.
  destruct (tile_offset_range t Tile) as [Low High];destruct bound_facts as [First [Limit [Width Columns]]].
  destruct (tracked_step env env [] YieldExit (s_tile_types shape) id_next_start (index_binary Add) [id_start;id_width] memory
    [Bits Index (offset t);Bits Index W] (Bits Index (offset t+W)) (binds_exactly_nil env)
    ltac:(apply (te_fresh _ _ Env);scan_ids;lia) ltac:(intros [])
    ltac:(apply lookup_scalars_two;[exact (te_start _ _ Env)|exact (te_width _ _ Env)])
    ltac:(apply eval_index_add;change (scalar_modulus Index64 Index) with (2^64);lia)) as [Seg1 Bind1].
  destruct (tracked_step env _ _ YieldExit (s_tile_types shape) id_more index_below [id_next_start;id_columns] memory
    [Bits Index (offset t+W);Bits Index C] (Bits (Integer W1) (flag_value (tile_more t))) Bind1
    ltac:(apply (te_fresh _ _ Env);scan_ids;lia) ltac:(cbn;scan_ids;lia)
    ltac:(apply lookup_scalars_two;[apply extend_same|rewrite extend_other by (scan_ids;lia);exact (te_columns _ _ Env)])
    ltac:(apply eval_index_below;change (scalar_modulus Index64 Index) with (2^64);lia)) as [Seg2 Bind2].
  unfold lead_assoc,s_masked;destruct (Bool.bool_dec (shape_masked shape) true) as [Masked|Unmasked].
  - rewrite Masked.
    assert (Quarter:(offset t+W)/4=woffset (S t)) by (rewrite woffset_quarter;unfold tile_offset;f_equal;lia).
    destruct (tracked_step env _ _ YieldExit (s_tile_types shape) id_next_wstart (index_binary DivU) [id_next_start;id_four] memory
      [Bits Index (offset t+W);Bits Index 4] (Bits Index (woffset (S t))) Bind2
      ltac:(apply (te_fresh _ _ Env);scan_ids;lia) ltac:(cbn;scan_ids;lia)
      ltac:(apply lookup_scalars_two;[rewrite extend_other by (scan_ids;lia);apply extend_same|
        rewrite !extend_other by (scan_ids;lia);exact (te_four _ _ Env Masked)])
      ltac:(rewrite <-Quarter;apply eval_index_quotient;change (scalar_modulus Index64 Index) with (2^64);lia)) as [Seg3 Bind3].
    eexists [None;None;None],_;split;[|split;[reflexivity|split;[exact Bind3|cbn;lia]]].
    change [@None byte_access_event;None;None] with ([@None byte_access_event]++[None]++[None]).
    eapply code_run_cons;[apply Seg1|eapply code_run_cons;[apply Seg2|apply code_run_single;apply Seg3]].
  - apply Bool.not_true_is_false in Unmasked;rewrite Unmasked,!app_nil_r.
    eexists [None;None],_;split;[|split;[reflexivity|split;[exact Bind2|cbn;lia]]].
    change [@None byte_access_event;None] with ([@None byte_access_event]++[None]).
    eapply code_run_cons;[apply Seg1|apply code_run_single;apply Seg2].
Qed.

Theorem fetch_run : forall t env base memory,tile_env t base -> binds_exactly base env (lead_assoc t) ->
  exists steps local,code_run Index64 cfg context YieldExit (s_tile_types shape) (map s_fetch (s_members shape)) env memory steps local memory /\
    run_events steps=[] /\ binds_exactly base local (lead_assoc t++flat_map (fetch_assoc t) (s_members shape)) /\ (length steps<=R)%nat.
Proof.
  intros t env base memory Env Binds;rewrite map_as_flat_map.
  destruct (code_run_items_bounded nat Index64 cfg context YieldExit (s_tile_types shape) (fun member=>[s_fetch member])
    (fun done local current=>current=memory /\ binds_exactly base local (lead_assoc t++flat_map (fetch_assoc t) done))
    (fun _=>[]) 1%nat (s_members shape)) with (env:=env) (memory:=memory) as [steps [local [final [Run [Events [[Same Final] Length]]]]]].
  - intros done member after current current_memory Split [-> Current].
    destruct (split_seq_member R done after member Split) as [Below [Fresh_done Done_below]].
    assert (Keys:forall key,In key (map fst (lead_assoc t++flat_map (fetch_assoc t) done)) -> scan_key key).
    { apply keys_app;[apply lead_keys|apply keys_family;intros other key Inside Member;
        cbn in Member;destruct Member as [<-|[]];pose proof (Done_below other Inside);scan_ids;lia]. }
    assert (Out:~In (id_fetch member) (map fst (lead_assoc t++flat_map (fetch_assoc t) done))).
    { apply not_in_map_app;[eapply not_in_range;[apply lead_exact|]|].
      - intros Hit;unfold id_fetch in Hit;lia.
      - apply not_in_family;intros other Inside Hit;cbn in Hit;destruct Hit as [Hit|[]];unfold id_fetch in Hit.
        assert (other=member) by lia;subst other;contradiction. }
    destruct (tracked_step base current _ YieldExit (s_tile_types shape) (id_fetch member) flag_both [id_active member;id_more] memory
      [Bits (Integer W1) (flag_value (v_active shape rows block member));Bits (Integer W1) (flag_value (tile_more t))]
      (Bits (Integer W1) (flag_value (fetch_flag t member))) Current ltac:(apply (te_fresh _ _ Env);scan_ids;lia) Out
      ltac:(apply lookup_scalars_two;[rewrite (tile_lookup _ _ _ _ Current Keys) by (scan_ids;lia);exact (te_active _ _ Env member Below)|
        eapply binds_exactly_lookup;[exact Current|apply in_or_app;left;apply in_or_app;left;right;left;reflexivity]])
      ltac:(apply eval_flag_both)) as [Seg Bind].
    eexists [None],_,memory;split;[apply code_run_single;apply Seg|split;[reflexivity|split;[split;[reflexivity|]|cbn;lia]]].
    rewrite flat_map_app;cbn [flat_map];rewrite app_nil_r,app_assoc;exact Bind.
  - split;[reflexivity|rewrite app_nil_r;exact Binds].
  - subst final;exists steps,local;split;[exact Run|split;[|split;[exact Final|unfold s_members in Length;rewrite length_seq in Length;lia]]].
    rewrite Events;clear Run Events Final Length;induction (s_members shape) as [|item items IH];[reflexivity|cbn;exact IH].
Qed.

Definition input_ready memory :=
  view_at Index64 cfg owner ReadAccess memory input capacity input_domain input_base /\
  forall g,0<=g<rows*C -> word_at memory (view_allocation input) g (input_bytes g).
Definition mask_ready memory := shape_masked shape=true ->
  view_at Index64 cfg owner ReadAccess memory mask mask_extent mask_domain mask_base /\
  forall q,0<=q<mask_extent -> word_at memory (view_allocation mask) q (mask_bytes q).

Theorem next_loads_run : forall t env base memory,(t<tiles)%nat -> tile_env t base ->
  binds_exactly base env (lead_assoc t++flat_map (fetch_assoc t) (s_members shape)) -> input_ready memory ->
  exists steps local,code_run Index64 cfg context YieldExit (s_tile_types shape) (flat_map (s_next_load shape) (s_pairs shape))
    env memory steps local memory /\
    run_events steps=flat_map (fun pair=>if fetch_flag t (fst pair)
      then [input_read (v_at shape block lane (fst pair) (snd pair) (offset t+W))] else []) (s_pairs shape) /\
    binds_exactly base local ((lead_assoc t++flat_map (fetch_assoc t) (s_members shape))++flat_map (next_assoc t) (s_pairs shape)) /\
    (length steps<=4*length (s_pairs shape))%nat.
Proof.
  intros t env base memory Tile Env Binds [View Words].
  destruct (tile_offset_range t Tile) as [Low High];destruct bound_facts as [First [Limit [Width Columns]]].
  destruct (code_run_items_bounded (nat*nat) Index64 cfg context YieldExit (s_tile_types shape) (s_next_load shape)
    (fun done local current=>current=memory /\
      binds_exactly base local ((lead_assoc t++flat_map (fetch_assoc t) (s_members shape))++flat_map (next_assoc t) done))
    (fun pair=>if fetch_flag t (fst pair) then [input_read (v_at shape block lane (fst pair) (snd pair) (offset t+W))] else [])
    4%nat (s_pairs shape)) with (env:=env) (memory:=memory) as [steps [local [final [Run [Events [[Same Final] Length]]]]]].
  - intros done pair after current current_memory Split [-> Current].
    destruct (split_pairs_member shape done after pair Split) as [Member_below [Chunk_below [Fresh_done Done_below]]].
    destruct pair as [member chunk];cbn [fst snd] in *.
    set (A:=(lead_assoc t++flat_map (fetch_assoc t) (s_members shape))++flat_map (next_assoc t) done) in *.
    pose proof (pair_index_below (member,chunk) Member_below Chunk_below) as Index_below.
    assert (Distinct:forall other,In other done -> s_pair shape other<>s_pair shape (member,chunk)).
    { intros other Hit Same;destruct (Done_below other Hit) as [Left Right].
      apply Fresh_done;rewrite <-(pair_index_injective shape other (member,chunk) Left Right Member_below Chunk_below Same);exact Hit. }
    assert (Keys:forall key,In key (map fst A) -> scan_key key).
    { unfold A;apply keys_app;[apply keys_app;[apply lead_keys|]|].
      - apply keys_family;intros other key Inside Member;unfold s_members in Inside;apply in_seq in Inside.
        cbn in Member;destruct Member as [<-|[]];unfold scan_key,id_fetch;lia.
      - apply keys_family;intros other key Inside Member;destruct (Done_below other Inside) as [M Kk].
        pose proof (pair_index_below other M Kk);cbn in Member;unfold scan_key,id_next_index,id_next_value;
          destruct Member as [<-|[<-|[]]];lia. }
    set (p:=s_pair shape (member,chunk)) in *.
    set (g:=v_global shape block lane member chunk) in *.
    destruct (global_bound member chunk Member_below Chunk_below) as [G_low G_high].
    assert (Out_index:~In (id_next_index p) (map fst A)).
    { unfold A;apply not_in_map_app;[apply not_in_map_app;[eapply not_in_range;[apply lead_exact|unfold id_next_index;lia]|]|].
      - apply not_in_family;intros other Inside Hit;unfold s_members in Inside;apply in_seq in Inside;cbn in Hit;unfold id_fetch,id_next_index in Hit;destruct Hit as [Hit|[]];lia.
      - apply not_in_family;intros other Inside Hit;pose proof (Distinct other Inside);cbn [next_assoc map fst In] in Hit.
        unfold id_next_index,id_next_value in Hit;fold p in Hit;destruct Hit as [Hit|[Hit|[]]];lia. }
    set (q:=next_index t (member,chunk)) in *.
    assert (Q:q=(if shape_reverse shape then g-(offset t+W) else g+(offset t+W)) mod 2^64)
      by (unfold q,next_index,g;cbn [fst snd];rewrite v_at_step;reflexivity).
    destruct (tracked_step base current A YieldExit (s_tile_types shape) (id_next_index p) (index_binary (s_step_code shape)) [id_global p;id_next_start]
      memory [Bits Index g;Bits Index (offset t+W)] (Bits Index q) Current
      ltac:(apply (te_fresh _ _ Env);unfold id_next_index;lia) Out_index
      ltac:(apply lookup_scalars_two;[rewrite (tile_lookup _ _ _ _ Current Keys) by (scan_ids;lia);exact (te_global _ _ Env member chunk Member_below Chunk_below)|
        eapply binds_exactly_lookup;[exact Current|unfold A,lead_assoc;apply in_or_app;left;apply in_or_app;left;apply in_or_app;left;left;reflexivity]])
      ltac:(rewrite Q;unfold s_step_code;apply eval_index_step_wrap;lia)) as [Seg1 Bind1].
    set (e1:=extend current (id_next_index p) (ScalarBinding (Bits Index q))) in *.
    assert (Out_value:~In (id_next_value p) (map fst (A++[(id_next_index p,ScalarBinding (Bits Index q))]))).
    { apply not_in_map_app;[unfold A;apply not_in_map_app;[apply not_in_map_app;[eapply not_in_range;[apply lead_exact|unfold id_next_value;lia]|]|]|
        apply not_in_single;unfold id_next_value,id_next_index;lia].
      - apply not_in_family;intros other Inside Hit;unfold s_members in Inside;apply in_seq in Inside;cbn in Hit;unfold id_fetch,id_next_value in Hit;destruct Hit as [Hit|[]];lia.
      - apply not_in_family;intros other Inside Hit;pose proof (Distinct other Inside);cbn [next_assoc map fst In] in Hit.
        unfold id_next_index,id_next_value in Hit;fold p in Hit;destruct Hit as [Hit|[Hit|[]]];lia. }
    assert (Value_fresh:e1 (id_next_value p)=None)
      by (eapply binds_exactly_fresh;[exact Bind1|apply (te_fresh _ _ Env);unfold id_next_value;lia|exact Out_value]).
    assert (Fetch:e1 (id_fetch member)=Some (ScalarBinding (Bits (Integer W1) (flag_value (fetch_flag t member))))).
    { eapply binds_exactly_lookup;[exact Bind1|apply in_or_app;left;unfold A;apply in_or_app;left;apply in_or_app;right].
      apply in_flat_map;exists member;split;[unfold s_members;apply in_seq;lia|left;reflexivity]. }
    assert (Keys1:forall key,In key (map fst (A++[(id_next_index p,ScalarBinding (Bits Index q))])) -> scan_key key).
    { apply keys_app;[exact Keys|intros key Member;cbn [map fst In] in Member;destruct Member as [<-|[]];unfold scan_key,id_next_index;lia]. }
    destruct (fetch_flag t member) eqn:Is_fetch.
    + pose proof (next_global_range t member chunk Tile Member_below Chunk_below Is_fetch) as Range.
      set (h:=v_at shape block lane member chunk (offset t+W)) in *.
      assert (H:q=h).
      {
        assert (Small:h<2^62) by (pose proof (v_at_step shape block lane member chunk (offset t+W)) as S;fold h g in S;
          destruct (shape_reverse shape);lia).
        unfold q,next_index;cbn [fst snd];fold h;apply Z.mod_small;lia. }
      assert (Input:e1 id_input=Some (FloatingMemrefBinding Binary32 input))
        by (rewrite (tile_lookup _ _ _ _ Bind1 Keys1) by (scan_ids;lia);exact (te_input _ _ Env)).
      assert (Branch_fresh:e1 id_branch=None) by (rewrite (tile_lookup _ _ _ _ Bind1 Keys1) by (scan_ids;lia);
        apply (te_fresh _ _ Env);scan_ids;lia).
      pose proof (segment_word_load cfg context checked YieldExit [f32_type] id_branch id_input (id_next_index p)
        (RegionEnd YieldExit [id_branch]) e1 memory input capacity input_domain input_base h (input_bytes h)
        (extend e1 id_branch (flat_load_binding Index64 cfg (input_bytes h))) View (conj (proj1 Range) (Z.lt_le_trans _ _ _ (proj2 Range) capacity_range)) Input ltac:(unfold e1;rewrite <-H;apply extend_same)
        (Words _ Range) (bind_fresh_extend _ _ _ Branch_fresh)) as Load.
      exists ([None]++(None::[Some (input_read h)]++[None])),
        (extend e1 (id_next_value p) (flat_load_binding Index64 cfg (input_bytes h))),memory.
      split;[|split;[cbv beta;cbn [fst snd];rewrite ?Is_fetch;reflexivity|split;[split;[reflexivity|]|cbn;lia]]].
      * eapply code_run_cons;[apply Seg1|apply code_run_single;intros rest].
        eapply segment_choice with (flag:=true);[exact checked|exact Fetch|exact Load|apply extend_same| |exact Value_fresh].
        rewrite word_raw_binding;apply f32_check,word_raw_ok.
      * match goal with |- binds_exactly _ _ ?L=>replace L with ((A++[(id_next_index p,ScalarBinding (Bits Index q))])++
          [(id_next_value p,flat_load_binding Index64 cfg (input_bytes h))]) end.
        -- apply binds_exactly_extend;[exact Bind1|exact Out_value].
        -- unfold A;rewrite flat_map_app;cbn [flat_map];unfold next_assoc,next_raw;cbn [fst snd];rewrite Is_fetch,app_nil_r.
           rewrite <-!app_assoc;reflexivity.
    + assert (Carried:e1 (id_carried p)=Some (fb (carried t (member,chunk))))
        by (rewrite (tile_lookup _ _ _ _ Bind1 Keys1) by (scan_ids;lia);exact (te_carried _ _ Env member chunk Member_below Chunk_below)).
      exists ([None]++(None::[]++[None])),(extend e1 (id_next_value p) (fb (carried t (member,chunk)))),memory.
      split;[|split;[cbv beta;cbn [fst snd];rewrite ?Is_fetch;reflexivity|split;[split;[reflexivity|]|cbn;lia]]].
      * eapply code_run_cons;[apply Seg1|apply code_run_single;intros rest].
        eapply segment_choice with (flag:=false);[exact checked|exact Fetch|apply segment_refl|exact Carried| |exact Value_fresh].
        apply f32_check;unfold carried_raw;destruct (v_active _ _ _ _);[apply word_raw_ok|unfold raw_ok;lia].
      * match goal with |- binds_exactly _ _ ?L=>replace L with ((A++[(id_next_index p,ScalarBinding (Bits Index q))])++
          [(id_next_value p,fb (carried t (member,chunk)))]) end.
        -- apply binds_exactly_extend;[exact Bind1|exact Out_value].
        -- unfold A;rewrite flat_map_app;cbn [flat_map];unfold next_assoc,next_raw;cbn [fst snd];rewrite Is_fetch,app_nil_r.
           rewrite <-!app_assoc;reflexivity.
  - split;[reflexivity|rewrite app_nil_r;exact Binds].
  - subst final;exists steps,local;split;[exact Run|split;[exact Events|split;[exact Final|exact Length]]].
Qed.

(** One mask-word load of a word pair: an integer word, moved bit for bit into an FP32 value. *)
Lemma word_branch_run : forall env memory index position,
  env id_mask=Some (MemrefBinding mask) -> env index=index_value position -> 0<=position<mask_extent ->
  view_at Index64 cfg owner ReadAccess memory mask mask_extent mask_domain mask_base ->
  word_at memory (view_allocation mask) position (mask_bytes position) -> env id_wraw=None -> env id_wbranch=None ->
  segment_run Index64 cfg context YieldExit [f32_type] (s_word_branch index) env memory [Some (mask_read position);None]
    (RegionEnd YieldExit [id_wbranch])
    (extend (extend env id_wraw (ScalarBinding (Bits (Integer W32) (mask_word position)))) id_wbranch (fb (mask_word position))) memory.
Proof.
  intros env memory index position Mask Index Range View Word Raw_fresh Branch_fresh.
  unfold s_word_branch;change [Some (mask_read position);None] with ([Some (mask_read position)]++[@None byte_access_event]).
  eapply segment_trans;[eapply (segment_int_word_load cfg context checked);[exact View|exact Range|exact Mask|exact Index|exact Word|]|].
  - rewrite flat_load_word;apply bind_fresh_extend;exact Raw_fresh.
  - eapply (segment_floating_step cfg context checked);[cbn [lookup_bindings];rewrite extend_same;reflexivity|
      apply eval_word_float;apply word_raw_ok|apply bind_fresh_extend;rewrite extend_other by (unfold id_wraw,id_wbranch;lia);exact Branch_fresh].
Qed.

Theorem word_loads_run : forall t env base memory,(t<tiles)%nat -> tile_env t base -> shape_masked shape=true ->
  binds_exactly base env ((lead_assoc t++flat_map (fetch_assoc t) (s_members shape))++flat_map (next_assoc t) (s_pairs shape)) ->
  mask_ready memory ->
  exists steps local,code_run Index64 cfg context YieldExit (s_tile_types shape) (flat_map (s_word_next_load shape) (s_wpairs shape))
    env memory steps local memory /\ run_events steps=next_word_events t /\
    binds_exactly base local (((lead_assoc t++flat_map (fetch_assoc t) (s_members shape))++flat_map (next_assoc t) (s_pairs shape))++
      flat_map (wnext_assoc t) (s_wpairs shape)) /\
    (length steps<=5*length (s_wpairs shape))%nat.
Proof.
  intros t env base memory Tile Env Masked Binds Ready;destruct (Ready Masked) as [View Words].
  destruct (tile_offset_range t Tile) as [Low High];destruct bound_facts as [First [Limit [Width Columns]]].
  set (B:=(lead_assoc t++flat_map (fetch_assoc t) (s_members shape))++flat_map (next_assoc t) (s_pairs shape)) in *.
  assert (KeysB:forall key,In key (map fst B) -> scan_key key).
  { unfold B;apply keys_app;[apply keys_app;[apply lead_keys|]|].
    - apply keys_family;intros other key Inside Member;unfold s_members in Inside;apply in_seq in Inside.
      cbn in Member;destruct Member as [<-|[]];unfold scan_key,id_fetch;lia.
    - apply keys_family;intros other key Inside Member;destruct (pair_below other Inside) as [M Kk].
      pose proof (pair_index_below other M Kk);cbn in Member;unfold scan_key,id_next_index,id_next_value;
        destruct Member as [<-|[<-|[]]];lia. }
  assert (Pair_keys:forall key,In key (map fst B) -> ~(980<=key<1012)%nat).
  { intros key Hit Range;pose proof (KeysB key Hit) as Key;unfold B in Hit;rewrite !map_app in Hit.
    unfold scan_key in Key.
    destruct Key as [K1|[K1|[K1|[K1|[K1|K1]]]]];try lia.
    apply in_app_or in Hit as [Hit|Hit];[apply in_app_or in Hit as [Hit|Hit]|].
    - pose proof (lead_keys t key Hit) as Lead;unfold lead_assoc in Hit;rewrite map_app in Hit;apply in_app_or in Hit as [Hit|Hit].
      + cbn in Hit;unfold id_next_start,id_more in Hit;lia.
      + unfold s_masked in Hit;destruct (shape_masked shape);cbn in Hit;unfold id_next_wstart in Hit;lia.
    - destruct (flat_map_ids _ _ _ _ Hit) as [other [Inside Found]];cbn in Found;unfold id_fetch in Found;destruct Found as [<-|[]];
        unfold s_members in Inside;apply in_seq in Inside;lia.
    - destruct (flat_map_ids _ _ _ _ Hit) as [other [Inside Found]];destruct (pair_below other Inside) as [M Kk].
      pose proof (pair_index_below other M Kk);cbn in Found;unfold id_next_index,id_next_value in Found;
        destruct Found as [<-|[<-|[]]];lia. }
  destruct (code_run_items_bounded (nat*nat) Index64 cfg context YieldExit (s_tile_types shape) (s_word_next_load shape)
    (fun done local current=>current=memory /\ binds_exactly base local (B++flat_map (wnext_assoc t) done))
    (fun pair=>if fetch_flag t (fst pair) then [mask_read (wnext_index t pair)] else [])
    5%nat (s_wpairs shape)) with (env:=env) (memory:=memory) as [steps [local [final [Run [Events [[Same Final] Length]]]]]].
  - intros done pair after current current_memory Split [-> Current].
    destruct (split_wpairs_member shape done after pair Split) as [Member_below [Chunk_below [Fresh_done Done_below]]].
    destruct pair as [member chunk];cbn [fst snd] in *.
    set (A:=B++flat_map (wnext_assoc t) done) in *.
    pose proof (wpair_small shape pairs_range (member,chunk) Member_below Chunk_below) as Index_below.
    assert (Distinct:forall other,In other done -> s_wpair shape other<>s_wpair shape (member,chunk)).
    { intros other Hit Same;destruct (Done_below other Hit) as [Left Right].
      apply Fresh_done;rewrite <-(wpair_index_injective shape other (member,chunk) Left Right Member_below Chunk_below Same);exact Hit. }
    assert (Keys:forall key,In key (map fst A) -> scan_key key).
    { unfold A;apply keys_app;[exact KeysB|].
      apply keys_family;intros other key Inside Member;destruct (Done_below other Inside) as [M Kk].
      pose proof (wpair_small shape pairs_range other M Kk);cbn [wnext_assoc map fst In] in Member;
        destruct Member as [<-|[<-|[]]];unfold scan_key,id_wnext_index,id_wnext_value;lia. }
    set (w:=s_wpair shape (member,chunk)) in *.
    destruct (wglobal_bound member chunk Member_below Chunk_below) as [[G_low G_high] G_small].
    assert (Wrow:0<=v_row_wbase shape block member).
    { unfold v_row_wbase,v_row,v_first;apply Z.mul_nonneg_nonneg;[lia|apply Z.div_pos;lia]. }
    assert (Out_index:~In (id_wnext_index w) (map fst A)).
    { unfold A;apply not_in_map_app;[intros Hit;apply (Pair_keys _ Hit);unfold id_wnext_index;lia|].
      apply not_in_family;intros other Inside Hit;pose proof (Distinct other Inside);cbn [wnext_assoc map fst In] in Hit.
      unfold id_wnext_index,id_wnext_value in Hit;fold w in Hit;destruct Hit as [Hit|[Hit|[]]];lia. }
    set (q:=wnext_index t (member,chunk)) in *.
    assert (Wstart:current id_next_wstart=index_value (woffset (S t))).
    { eapply binds_exactly_lookup;[exact Current|unfold A,B,lead_assoc,s_masked;rewrite Masked].
      apply in_or_app;left;apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;left;reflexivity. }
    assert (Woff:0<=woffset (S t)<=C) by (rewrite woffset_quarter;unfold tile_offset;rewrite columns_tiles;split;
      [apply Z.div_pos;lia|apply Z.div_le_upper_bound;[lia|]];unfold s_width in *;nia).
    destruct (tracked_step base current A YieldExit (s_tile_types shape) (id_wnext_index w) (index_binary Add) [id_wglobal w;id_next_wstart]
      memory [Bits Index (v_wglobal shape block lane member chunk);Bits Index (woffset (S t))] (Bits Index q) Current
      ltac:(apply (te_fresh _ _ Env);unfold id_wnext_index;lia) Out_index
      ltac:(apply lookup_scalars_two;[rewrite (tile_lookup _ _ _ _ Current Keys) by (scan_ids;lia);
        exact (te_wglobal _ _ Env Masked member chunk Member_below Chunk_below)|exact Wstart])
      ltac:(unfold q,wnext_index;cbn [fst snd];apply eval_index_add;change (scalar_modulus Index64 Index) with (2^64);lia)) as [Seg1 Bind1].
    set (e1:=extend current (id_wnext_index w) (ScalarBinding (Bits Index q))) in *.
    assert (Out_value:~In (id_wnext_value w) (map fst (A++[(id_wnext_index w,ScalarBinding (Bits Index q))]))).
    { apply not_in_map_app;[unfold A;apply not_in_map_app;[intros Hit;apply (Pair_keys _ Hit);unfold id_wnext_value;lia|]|
        apply not_in_single;unfold id_wnext_value,id_wnext_index;lia].
      apply not_in_family;intros other Inside Hit;pose proof (Distinct other Inside);cbn [wnext_assoc map fst In] in Hit.
      unfold id_wnext_index,id_wnext_value in Hit;fold w in Hit;destruct Hit as [Hit|[Hit|[]]];lia. }
    assert (Value_fresh:e1 (id_wnext_value w)=None)
      by (eapply binds_exactly_fresh;[exact Bind1|apply (te_fresh _ _ Env);unfold id_wnext_value;lia|exact Out_value]).
    assert (Fetch:e1 (id_fetch member)=Some (ScalarBinding (Bits (Integer W1) (flag_value (fetch_flag t member))))).
    { eapply binds_exactly_lookup;[exact Bind1|apply in_or_app;left;unfold A,B;apply in_or_app;left;apply in_or_app;left;apply in_or_app;right].
      apply in_flat_map;exists member;split;[unfold s_members;apply in_seq;lia|left;reflexivity]. }
    assert (Keys1:forall key,In key (map fst (A++[(id_wnext_index w,ScalarBinding (Bits Index q))])) -> scan_key key).
    { apply keys_app;[exact Keys|intros key Member;cbn [map fst In] in Member;destruct Member as [<-|[]];unfold scan_key,id_wnext_index;lia]. }
    destruct (fetch_flag t member) eqn:Is_fetch.
    + destruct (wnext_range t member chunk Tile Member_below Chunk_below Is_fetch) as [Range Small];fold q in Range,Small.
      assert (Mask:e1 id_mask=Some (MemrefBinding mask))
        by (rewrite (tile_lookup _ _ _ _ Bind1 Keys1) by (scan_ids;lia);exact (te_mask _ _ Env Masked)).
      assert (Raw_fresh:e1 id_wraw=None) by (rewrite (tile_lookup _ _ _ _ Bind1 Keys1) by (scan_ids;lia);
        apply (te_fresh _ _ Env);scan_ids;lia).
      assert (Branch_fresh:e1 id_wbranch=None) by (rewrite (tile_lookup _ _ _ _ Bind1 Keys1) by (scan_ids;lia);
        apply (te_fresh _ _ Env);scan_ids;lia).
      pose proof (word_branch_run e1 memory (id_wnext_index w) q Mask ltac:(unfold e1;apply extend_same) Range View (Words q Range)
        Raw_fresh Branch_fresh) as Load.
      exists ([None]++(None::[Some (mask_read q);None]++[None])),(extend e1 (id_wnext_value w) (fb (mask_word q))),memory.
      split;[|split;[cbv beta;cbn [fst snd];rewrite ?Is_fetch;reflexivity|split;[split;[reflexivity|]|cbn;lia]]].
      * eapply code_run_cons;[apply Seg1|apply code_run_single;intros rest].
        eapply segment_choice with (flag:=true);[exact checked|exact Fetch|exact Load|apply extend_same| |exact Value_fresh].
        apply f32_check,word_raw_ok.
      * match goal with |- binds_exactly _ _ ?L=>replace L with ((A++[(id_wnext_index w,ScalarBinding (Bits Index q))])++
          [(id_wnext_value w,fb (mask_word q))]) end.
        -- apply binds_exactly_extend;[exact Bind1|exact Out_value].
        -- unfold A;rewrite flat_map_app;cbn [flat_map];unfold wnext_assoc,wnext_raw;cbn [fst snd];rewrite Is_fetch,app_nil_r.
           rewrite <-!app_assoc;reflexivity.
    + assert (Carried:e1 (id_wcarried w)=Some (fb (wcarried t (member,chunk))))
        by (rewrite (tile_lookup _ _ _ _ Bind1 Keys1) by (scan_ids;lia);exact (te_wcarried _ _ Env Masked member chunk Member_below Chunk_below)).
      exists ([None]++(None::[]++[None])),(extend e1 (id_wnext_value w) (fb (wcarried t (member,chunk)))),memory.
      split;[|split;[cbv beta;cbn [fst snd];rewrite ?Is_fetch;reflexivity|split;[split;[reflexivity|]|cbn;lia]]].
      * eapply code_run_cons;[apply Seg1|apply code_run_single;intros rest].
        eapply segment_choice with (flag:=false);[exact checked|exact Fetch|apply segment_refl|exact Carried| |exact Value_fresh].
        apply f32_check;unfold wcarried_raw;destruct (v_active _ _ _ _);[apply word_raw_ok|unfold raw_ok;lia].
      * match goal with |- binds_exactly _ _ ?L=>replace L with ((A++[(id_wnext_index w,ScalarBinding (Bits Index q))])++
          [(id_wnext_value w,fb (wcarried t (member,chunk)))]) end.
        -- apply binds_exactly_extend;[exact Bind1|exact Out_value].
        -- unfold A;rewrite flat_map_app;cbn [flat_map];unfold wnext_assoc,wnext_raw;cbn [fst snd];rewrite Is_fetch,app_nil_r.
           rewrite <-!app_assoc;reflexivity.
  - split;[reflexivity|rewrite app_nil_r;exact Binds].
  - subst final;exists steps,local;split;[exact Run|split;[exact Events|split;[exact Final|exact Length]]].
Qed.

Definition tile_ready memory :=
  view_at Index64 cfg owner ReadAccess memory tile (Z.of_nat R*P) tile_domain tile_base /\
  view_at Index64 cfg owner WriteAccess memory tile (Z.of_nat R*P) tile_domain tile_base.
Definition scan_bound:=(3+R+4*R*K+4*R*K+16*Z.to_nat W+3)%nat.

Lemma owner_aligned : shape_masked shape=true -> forall t,(owner_row_base+Z.of_nat (t*Z.to_nat W)) mod 4=0.
Proof.
  intros Masked t;unfold owner_row_base;rewrite columns_tiles;unfold s_width.
  replace (Z.of_nat (t*Z.to_nat (32*Z.of_nat K))) with (Z.of_nat t*(32*Z.of_nat K)) by lia.
  replace ((v_first shape block+lane)*(Z.of_nat tiles*(32*Z.of_nat K))+Z.of_nat t*(32*Z.of_nat K)) with
    (((v_first shape block+lane)*(Z.of_nat tiles*(8*Z.of_nat K))+Z.of_nat t*(8*Z.of_nat K))*4) by ring.
  apply Z.mod_mul;lia.
Qed.

Theorem scan_phase_run : forall t env memory,(t<tiles)%nat -> tile_env t env -> input_ready memory -> mask_ready memory -> tile_ready memory ->
  mask_view shape cfg context tile mtile mtile_domain mtile_base memory ->
  (v_owner shape rows block lane=true -> scan_words shape cfg lane element tile owner_row_base (t*Z.to_nat W) 0 memory /\
    mask_words shape cfg lane mask_word mtile owner_row_base (t*Z.to_nat W) memory) ->
  exists steps local final_memory,code_run Index64 cfg context YieldExit (s_tile_types shape) (s_phase_scan shape) env memory steps
    local final_memory /\ run_events steps=next_events t++owner_scan_events t /\
    binds_exactly env local (scan_assoc t++[(id_next,fb (next_carry t))]) /\ memory_headers_equal memory final_memory /\
    (length steps<=scan_bound)%nat.
Proof.
  intros t env memory Tile Env Input Masks [Read Write] Mview Words.
  destruct (scan_head_run t env memory Tile Env) as [steps1 [e1 [Head [Events1 [Bind1 Length1]]]]].
  destruct (fetch_run t e1 env memory Env Bind1) as [steps2 [e2 [Fetch [Events2 [Bind2 Length2]]]]].
  destruct (next_loads_run t e2 env memory Tile Env Bind2 Input) as [steps3 [e3 [Loads [Events3 [Bind3 Length3]]]]].
  assert (Wloads:exists steps4 e4,code_run Index64 cfg context YieldExit (s_tile_types shape)
      (s_masked shape (flat_map (s_word_next_load shape) (s_wpairs shape))) e3 memory steps4 e4 memory /\
      run_events steps4=s_masked shape (next_word_events t) /\ binds_exactly env e4 (scan_assoc t) /\
      (length steps4<=4*R*K)%nat).
  { unfold scan_assoc,s_masked;destruct (Bool.bool_dec (shape_masked shape) true) as [Masked|Unmasked].
    - rewrite Masked.
      destruct (word_loads_run t e3 env memory Tile Env Masked Bind3 Masks) as [steps4 [e4 [Run4 [Events4 [Bind4 Length4]]]]].
      exists steps4,e4;split;[exact Run4|split;[exact Events4|split;[exact Bind4|]]].
      unfold s_wpairs,s_members,s_wchunks in Length4;rewrite length_prod,!length_seq in Length4.
      assert (Four:(4*(K/4)<=K)%nat) by (apply Nat.Div0.mul_div_le);nia.
    - apply Bool.not_true_is_false in Unmasked;rewrite Unmasked,app_nil_r.
      exists [],e3;split;[intros rest;apply segment_refl|split;[reflexivity|split;[exact Bind3|cbn;lia]]]. }
  destruct Wloads as [steps4 [e4 [Loads4 [Events4 [Bind4 Length4]]]]].
  assert (Keys4:forall key,In key (map fst (scan_assoc t)) -> scan_key key) by apply scan_keys.
  assert (Look:forall id,~scan_key id -> e4 id=env id) by (intros id Out;exact (tile_lookup _ _ _ _ Bind4 Keys4 Out)).
  assert (Next_out:~In id_next (map fst (scan_assoc t))) by (eapply not_in_range;[exact Keys4|scan_ids;lia]).
  assert (Next_fresh:e4 id_next=None) by (rewrite Look by (scan_ids;lia);apply (te_fresh _ _ Env);scan_ids;lia).
  assert (Scan:exists steps5 final_memory,(forall rest,segment_run Index64 cfg context YieldExit (s_tile_types shape)
      (RegionDo (s_scan shape) rest) e4 memory steps5 rest
      (extend e4 id_next (fb (next_carry t))) final_memory) /\ run_events steps5=owner_scan_events t /\
      memory_headers_equal memory final_memory /\ (length steps5<=16*Z.to_nat W+3)%nat).
  { unfold next_carry,owner_scan_events.
    destruct (v_owner shape rows block lane) eqn:Owner.
    - assert (Lane:0<=lane<Z.of_nat R) by (unfold v_owner,v_owner_lane in Owner;apply Bool.andb_true_iff in Owner as [L _];
        apply Z.ltb_lt in L;lia).
      assert (Env4:scan_env shape lane tile mtile e4).
      { split.
        - rewrite Look by (scan_ids;lia);exact (te_own_base _ _ Env).
        - rewrite Look by (scan_ids;lia);exact (te_tile _ _ Env).
        - intros id Which;rewrite Look by (unfold element_key in Which;scan_ids;lia);apply (te_fresh _ _ Env);
            unfold element_key in Which;scan_ids;lia.
        - intros Masked;rewrite Look by (scan_ids;lia);exact (te_four _ _ Env Masked).
        - intros Masked;rewrite Look by (scan_ids;lia);exact (te_eight _ _ Env Masked).
        - intros Masked;rewrite Look by (scan_ids;lia);exact (te_byte_mask _ _ Env Masked).
        - intros Masked;rewrite Look by (scan_ids;lia);exact (te_own_mbase _ _ Env Masked).
        - intros Masked;rewrite Look by (scan_ids;lia);exact (te_mtile _ _ Env Masked). }
      assert (Controls:scan_controls e4 W).
      { split;rewrite Look by (scan_ids;lia);[exact (te_zero _ _ Env)| |exact (te_one _ _ Env)].
        rewrite (te_scan_bound _ _ Env);unfold v_scan_bound;rewrite Owner;reflexivity. }
      assert (Carry4:e4 id_carry=Some (fb (scan_raw shape input_raw owner_row_base (t*Z.to_nat W)))).
      { rewrite Look by (scan_ids;lia);rewrite (te_carry _ _ Env);unfold carry_raw;rewrite Owner;reflexivity. }
      destruct (Words eq_refl) as [Tile_words Mask_words].
      destruct (owner_scan_run shape cfg context checked lane Lane members_range chunks_range masked_forward element mask_word
        (fun g=>word_raw_ok cfg (input_bytes g)) (fun q=>word_raw_ok cfg (mask_bytes q))
        mode code operation initial_ok tile tile_domain tile_base mtile mtile_domain mtile_base owner_row_base
        e4 (t*Z.to_nat W) memory Env4 Controls Carry4 Next_fresh (fun Masked=>owner_aligned Masked t) Read Write Mview Tile_words Mask_words)
        as [steps5 [final [Seg [Events5 [Headers5 Length5]]]]].
      exists steps5,final;split;[intros rest;apply Seg|split;[exact Events5|split;[exact Headers5|exact Length5]]].
    - assert (Controls:scan_controls e4 0).
      { split;rewrite Look by (scan_ids;lia);[exact (te_zero _ _ Env)| |exact (te_one _ _ Env)].
        rewrite (te_scan_bound _ _ Env);unfold v_scan_bound;rewrite Owner;reflexivity. }
      assert (Carry4:e4 id_carry=Some (fb (shape_initial_bits shape))).
      { rewrite Look by (scan_ids;lia);rewrite (te_carry _ _ Env);unfold carry_raw;rewrite Owner;reflexivity. }
      exists [None],memory;split;[intros rest;apply (idle_scan_run shape cfg context checked);assumption|].
      split;[reflexivity|split;[apply headers_refl|cbn;lia]]. }
  destruct Scan as [steps5 [final [Seg5 [Events5 [Headers5 Length5]]]]].
  exists (steps1++steps2++steps3++steps4++steps5),(extend e4 id_next (fb (next_carry t))),final.
  split;[|split;[|split;[|split;[exact Headers5|]]]].
  - unfold s_phase_scan;rewrite (app_assoc [_;_]).
    eapply code_run_app;[exact Head|rewrite map_as_flat_map in Fetch;eapply code_run_app;[exact Fetch|]].
    eapply code_run_app;[exact Loads|eapply code_run_app;[exact Loads4|apply code_run_single;intros rest;exact (Seg5 rest)]].
  - rewrite !run_events_app,Events1,Events2,Events3,Events4,Events5;unfold next_events;rewrite <-!app_assoc;reflexivity.
  - apply binds_exactly_extend;[exact Bind4|exact Next_out].
  - rewrite !length_app;unfold scan_bound;unfold s_pairs,s_members,s_chunks in Length3;
      rewrite length_prod,!length_seq in Length3;lia.
Qed.
End Next.
