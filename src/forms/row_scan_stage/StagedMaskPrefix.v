(** * The masked candidate's prefix.
    A masked scan's prefix binds six more constants, then each member's mask-word
    row, each word chunk's column, each word pair's index and word-tile cell, and
    loads the first mask word of every active member row as an FP32 bit pattern. *)
From Stdlib Require Import Lists.List Arith.Arith ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingOps ExecutionOutcome RuntimeTypes
  RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext ThreadStep AccessEvents Trace.
From Kcert.Analyses.phases Require Import PhaseRun SegmentRun SegmentFold ScalarSteps ViewAccess WordMemory.
From Kcert.Forms.row_scan_stage Require Import StagedNormalized StagedStructured StagedSteps StagedThread StagedControl StagedValues
  StagedPrefix StagedTile StagedScan StagedWords StagedNext.
Import ListNotations.
Open Scope Z_scope.


Section MaskPrefix.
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
Hypothesis columns_range:W<=C.
Hypothesis bound:(v_first shape block+Z.of_nat R+1)*(C+W+64)<2^62.
Variables (mask:memref_descriptor) (mask_domain:memory_domain) (mask_base:Z).
Variable mask_bytes:Z->list Z.
Variable mask_extent:Z.
Hypothesis mask_extent_range:rows*C<=4*mask_extent.

Local Notation modulus:=(scalar_modulus Index64 Index).
Local Notation mask_word:=(fun q=>word_raw cfg (mask_bytes q)).
Local Notation mask_read:=(mask_read cfg context mask_bytes mask mask_domain mask_base).

Definition mask_fixed_assoc := [
  (id_four,ScalarBinding (Bits Index 4));(id_eight,ScalarBinding (Bits Index 8));
  (id_byte_mask,ScalarBinding (Bits (Integer W32) 255));(id_mpitch,ScalarBinding (Bits Index MP));
  (id_wcolumns,ScalarBinding (Bits Index (C/4)));(id_own_mbase,ScalarBinding (Bits Index (lane*MP)))].
Definition wmember_assoc member := [(id_row_wbase member,ScalarBinding (Bits Index (v_row_wbase shape block member)))].
Definition wchunk_assoc chunk := [(id_woffset chunk,ScalarBinding (Bits Index (32*Z.of_nat chunk)));
  (id_wcolumn chunk,ScalarBinding (Bits Index (v_wcolumn lane chunk)))].
Definition wpair_assoc (pair:nat*nat) := let w:=s_wpair shape pair in [
  (id_wglobal w,ScalarBinding (Bits Index (v_wglobal shape block lane (fst pair) (snd pair))));
  (id_wcell_offset w,ScalarBinding (Bits Index (v_wcell_offset shape (fst pair) (snd pair))));
  (id_wcell w,ScalarBinding (Bits Index (v_wcell shape lane (fst pair) (snd pair))))].
Definition wfirst_raw (pair:nat*nat) :=
  if v_active shape rows block (fst pair) then mask_word (v_wglobal shape block lane (fst pair) (snd pair)) else 0.
Definition wfirst_assoc (pair:nat*nat) := [(id_wfirst (s_wpair shape pair),fb (wfirst_raw pair))].
Definition wfirst_events (pair:nat*nat) :=
  if v_active shape rows block (fst pair) then [mask_read (v_wglobal shape block lane (fst pair) (snd pair))] else [].
Definition mask_index_assoc :=
  ((mask_fixed_assoc++flat_map wmember_assoc (s_members shape))++flat_map wchunk_assoc (s_wchunks shape))++
  flat_map wpair_assoc (s_wpairs shape).
Definition mask_assoc := mask_index_assoc++flat_map wfirst_assoc (s_wpairs shape).

(** The masked prefix's identifiers, apart from the base prefix's. *)
Definition mask_key key := (21<=key<27 \/ 740<=key<756 \/ 760<=key<824 \/ 1050<=key<1056)%nat.

Lemma pitch_range' : 0<P<2^20.
Proof. unfold s_pitch,s_width;lia. Qed.
Lemma mpitch_range : 0<MP<2^20.
Proof. unfold s_mpitch;lia. Qed.
Lemma first_range' : 0<=v_first shape block /\ v_first shape block+Z.of_nat R+1<2^62.
Proof. unfold v_first,s_width in *;assert (1<=C+32*Z.of_nat K+64) by lia;split;nia. Qed.
Lemma wrow_range : forall member,(member<R)%nat ->
  0<=v_row_wbase shape block member /\ v_row_wbase shape block member+C+64<2^62.
Proof.
  intros member Member;destruct first_range' as [First Limit];unfold v_row_wbase,v_row.
  assert (0<=C/4<=C) by (split;[apply Z.div_pos;unfold s_width in *;lia|apply Z.div_le_upper_bound;unfold s_width in *;lia]).
  set (F:=v_first shape block) in *.
  assert ((F+Z.of_nat member)*(C/4)<=(F+Z.of_nat R)*C) by (apply Z.mul_le_mono_nonneg;lia).
  assert ((F+Z.of_nat R)*C+C+64<=(F+Z.of_nat R+1)*(C+W+64)) by (unfold s_width in *;nia).
  split;[nia|lia].
Qed.
Lemma wcell_offset_range : forall member chunk,(member<R)%nat -> (chunk<K/4)%nat ->
  0<=v_wcell_offset shape member chunk /\ v_wcell_offset shape member chunk+32<=Z.of_nat R*MP.
Proof.
  intros member chunk Member Chunk;unfold v_wcell_offset,s_mpitch.
  assert (Four:(4*(K/4)<=K)%nat) by (apply Nat.Div0.mul_div_le).
  assert (Z.of_nat member+1<=Z.of_nat R) by lia;assert (32*Z.of_nat chunk+32<=8*Z.of_nat K) by lia;nia.
Qed.

Ltac mask_ids := unfold mask_key,prefix_key,id_four,id_eight,id_byte_mask,id_mpitch,id_wcolumns,id_own_mbase,id_row_wbase,id_woffset,
  id_wcolumn,id_wglobal,id_wcell_offset,id_wcell,id_wfirst,id_mask,id_lane,id_row,id_active,id_filler,id_wraw,id_wbranch in *.

Lemma mask_fixed_keys : forall key,In key (map fst mask_fixed_assoc) -> (21<=key<27)%nat.
Proof. intros key Member;cbn [mask_fixed_assoc map fst In] in Member;mask_ids;repeat destruct Member as [<-|Member];try lia;contradiction. Qed.

Lemma mask_keys : forall key,In key (map fst mask_assoc) -> mask_key key.
Proof.
  intros key Member;unfold mask_assoc,mask_index_assoc in Member;rewrite !map_app in Member.
  repeat (apply in_app_or in Member as [Member|Member]).
  - apply mask_fixed_keys in Member;unfold mask_key;lia.
  - destruct (flat_map_ids _ _ _ _ Member) as [member [Inside Found]];unfold s_members in Inside;apply in_seq in Inside.
    cbn [wmember_assoc map fst In] in Found;mask_ids;destruct Found as [<-|[]];lia.
  - destruct (flat_map_ids _ _ _ _ Member) as [chunk [Inside Found]];apply wchunks_range in Inside.
    assert (Four:(4*(K/4)<=K)%nat) by (apply Nat.Div0.mul_div_le).
    cbn [wchunk_assoc map fst In] in Found;mask_ids;repeat destruct Found as [<-|Found];try contradiction;lia.
  - destruct (flat_map_ids _ _ _ _ Member) as [pair [Inside Found]];destruct (wpairs_inside shape pair Inside) as [M Kk].
    pose proof (wpair_small shape pairs_range pair M Kk).
    cbn [wpair_assoc map fst In] in Found;mask_ids;repeat destruct Found as [<-|Found];try contradiction;lia.
  - destruct (flat_map_ids _ _ _ _ Member) as [pair [Inside Found]];destruct (wpairs_inside shape pair Inside) as [M Kk].
    pose proof (wpair_small shape pairs_range pair M Kk).
    cbn [wfirst_assoc map fst In] in Found;mask_ids;destruct Found as [<-|[]];lia.
Qed.

Lemma mask_prefix_disjoint : forall key,mask_key key -> ~prefix_key key.
Proof. intros key Mask Prefix;unfold mask_key,prefix_key in *;lia. Qed.


(** The masked prefix's run from the environment the base prefix leaves. *)
Variable base_assoc:list (nat*runtime_binding).
Hypothesis base_keys:forall key,In key (map fst base_assoc) -> prefix_key key.
Variables (base env0:runtime_environment).
Hypothesis base_binds:binds_exactly base env0 base_assoc.
Hypothesis base_fresh:forall id,(4<=id<2000)%nat -> base id=None.

Lemma not_in_base : forall id,~prefix_key id -> ~In id (map fst base_assoc).
Proof. intros id Out Hit;exact (Out (base_keys id Hit)). Qed.

Record base_env : Prop := {
  be_lane:env0 id_lane=index_value lane;
  be_filler:env0 id_filler=Some (fb 0);
  be_mask:env0 id_mask=Some (MemrefBinding mask);
  be_member:forall member,(member<R)%nat ->
    env0 (id_row member)=index_value (v_row shape block member) /\ env0 (id_active member)=flag_binding (v_active shape rows block member);
}.
Hypothesis base_ready:base_env.

(** Later bindings leave the base prefix's alone. *)
Lemma base_agree : forall env extra id,binds_exactly base env (base_assoc++extra) -> ~In id (map fst extra) -> env id=env0 id.
Proof.
  intros env extra id Binds Out.
  destruct (in_dec Nat.eq_dec id (map fst base_assoc)) as [Hit|Miss].
  - apply in_map_iff in Hit as [[key value] [Key Inside]];cbn in Key;subst key.
    rewrite (binds_exactly_lookup _ _ _ _ _ Binds (in_or_app _ _ _ (or_introl Inside))).
    rewrite (binds_exactly_lookup _ _ _ _ _ base_binds Inside);reflexivity.
  - rewrite (binds_exactly_base _ _ _ _ Binds) by (apply not_in_map_app;assumption).
    rewrite (binds_exactly_base _ _ _ _ base_binds) by exact Miss;reflexivity.
Qed.

Lemma segment_scalar_step : forall env assoc expected types result operation operands memory arguments value,
  binds_exactly base env assoc -> ~In result (map fst assoc) -> (4<=result<2000)%nat ->
  lookup_scalars env operands=Returned arguments -> eval_scalar Index64 operation arguments=Returned value ->
  (forall rest,segment_run Index64 cfg context expected types (RegionDo (ScalarInstruction result operation operands) rest) env memory
    [None] rest (extend env result (ScalarBinding value)) memory) /\
  binds_exactly base (extend env result (ScalarBinding value)) (assoc++[(result,ScalarBinding value)]).
Proof.
  intros env assoc expected types result operation operands memory arguments value Binds Out Range Lookup Eval.
  split;[|apply binds_exactly_extend;assumption];intros rest.
  eapply (segment_scalar cfg context checked);[exact Lookup|exact Eval|apply bind_fresh_extend].
  exact (binds_exactly_fresh _ _ _ _ Binds (base_fresh _ Range) Out).
Qed.

Ltac out_mask :=
  repeat first [apply not_in_map_app|apply not_in_single;mask_ids;lia|apply not_in_base;mask_ids;lia
    |intros Hit;apply mask_fixed_keys in Hit;mask_ids;lia
    |apply not_in_family;intros ? Inside;try apply in_seq in Inside;try apply wchunks_range in Inside;
      try (apply in_prod_iff in Inside as [Left Right];apply in_seq in Left;try apply in_seq in Right);
      cbn [wmember_assoc wchunk_assoc wpair_assoc wfirst_assoc map fst In];mask_ids;intros Hit;repeat destruct Hit as [Hit|Hit];
      try contradiction;nia].

Theorem mask_fixed_run : forall memory,
  exists steps local,code_run Index64 cfg context ReturnExit [] (firstn 6 (s_mask_prefix shape)) env0 memory steps local memory /\
    run_events steps=[] /\ binds_exactly base local (base_assoc++mask_fixed_assoc) /\ (length steps<=6)%nat.
Proof.
  intros memory.
  assert (Out:forall id,(21<=id<27)%nat -> ~In id (map fst base_assoc)) by (intros id Range;apply not_in_base;unfold prefix_key;lia).
  destruct (segment_scalar_step env0 base_assoc ReturnExit [] id_four (index_constant 4) [] memory [] (Bits Index 4) base_binds
    ltac:(apply Out;mask_ids;lia) ltac:(mask_ids;lia) eq_refl ltac:(apply eval_index_constant;cbn;lia)) as [S1 B1].
  destruct (segment_scalar_step _ _ ReturnExit [] id_eight (index_constant 8) [] memory [] (Bits Index 8) B1
    ltac:(out_mask) ltac:(mask_ids;lia) eq_refl ltac:(apply eval_index_constant;cbn;lia)) as [S2 B2].
  destruct (segment_scalar_step _ _ ReturnExit [] id_byte_mask (word_constant 255) [] memory [] (Bits (Integer W32) 255) B2
    ltac:(out_mask) ltac:(mask_ids;lia) eq_refl ltac:(apply eval_word_constant;lia)) as [S3 B3].
  pose proof mpitch_range as MPr.
  destruct (segment_scalar_step _ _ ReturnExit [] id_mpitch (index_constant MP) [] memory [] (Bits Index MP) B3
    ltac:(out_mask) ltac:(mask_ids;lia) eq_refl ltac:(apply eval_index_constant;change modulus with (2^64);lia)) as [S4 B4].
  assert (Cq:0<=C/4<2^62).
  { destruct first_range' as [F1 F2];split;[apply Z.div_pos;unfold s_width in *;lia|].
    assert (C/4<=C) by (apply Z.div_le_upper_bound;unfold s_width in *;lia).
    assert (C+W+64<=(v_first shape block+Z.of_nat R+1)*(C+W+64)) by (unfold s_width in *;nia);unfold s_width in *;lia. }
  destruct (segment_scalar_step _ _ ReturnExit [] id_wcolumns (index_constant (C/4)) [] memory [] (Bits Index (C/4)) B4
    ltac:(out_mask) ltac:(mask_ids;lia) eq_refl ltac:(apply eval_index_constant;change modulus with (2^64);lia)) as [S5 B5].
  assert (Lane:extend (extend (extend (extend (extend env0 id_four (ScalarBinding (Bits Index 4))) id_eight (ScalarBinding (Bits Index 8)))
    id_byte_mask (ScalarBinding (Bits (Integer W32) 255))) id_mpitch (ScalarBinding (Bits Index MP))) id_wcolumns
    (ScalarBinding (Bits Index (C/4))) id_lane=index_value lane) by (rewrite !extend_other by (mask_ids;lia);exact (be_lane base_ready)).
  destruct (segment_scalar_step _ _ ReturnExit [] id_own_mbase (index_binary Mul) [id_lane;id_mpitch] memory
    [Bits Index lane;Bits Index MP] (Bits Index (lane*MP)) B5 ltac:(out_mask) ltac:(mask_ids;lia)
    ltac:(apply lookup_scalars_two;[exact Lane|rewrite extend_other by (mask_ids;lia);apply extend_same])
    ltac:(apply eval_index_multiply;change modulus with (2^64);nia)) as [S6 B6].
  eexists [None;None;None;None;None;None],_;split;[|split;[reflexivity|split;[|cbn;lia]]].
  - cbn [firstn s_mask_prefix s_mask_constants app].
    change [@None byte_access_event;None;None;None;None;None] with ([@None byte_access_event]++[None]++[None]++[None]++[None]++[None]).
    unfold s_constant,s_multiply.
    eapply code_run_cons;[apply S1|];eapply code_run_cons;[apply S2|];eapply code_run_cons;[apply S3|].
    eapply code_run_cons;[apply S4|];eapply code_run_cons;[apply S5|];apply code_run_single;apply S6.
  - match type of B6 with binds_exactly _ _ ?L=>replace (base_assoc++mask_fixed_assoc) with L;[exact B6|] end.
    unfold mask_fixed_assoc;rewrite <-!app_assoc;reflexivity.
Qed.

Lemma agree_keys : forall env extra id,binds_exactly base env (base_assoc++extra) ->
  (forall key,In key (map fst extra) -> mask_key key) -> ~mask_key id -> env id=env0 id.
Proof. intros env extra id Binds Keys Out;apply (base_agree env extra id Binds);eapply not_in_range;eassumption. Qed.
Lemma fixed_mask_keys : forall key,In key (map fst mask_fixed_assoc) -> mask_key key.
Proof. intros key Hit;apply mask_fixed_keys in Hit;unfold mask_key;lia. Qed.
Lemma quarter_range : 0<=C/4<=C.
Proof. split;[apply Z.div_pos;unfold s_width in *;lia|apply Z.div_le_upper_bound;unfold s_width in *;lia]. Qed.

Theorem wmembers_run : forall env memory,binds_exactly base env (base_assoc++mask_fixed_assoc) ->
  exists steps local,code_run Index64 cfg context ReturnExit [] (flat_map s_word_member_setup (s_members shape)) env memory steps local memory /\
    run_events steps=[] /\ binds_exactly base local (base_assoc++mask_fixed_assoc++flat_map wmember_assoc (s_members shape)) /\
    (length steps<=R)%nat.
Proof.
  intros env memory Binds.
  destruct (code_run_items_bounded nat Index64 cfg context ReturnExit [] s_word_member_setup
    (fun done local final=>final=memory /\ binds_exactly base local (base_assoc++mask_fixed_assoc++flat_map wmember_assoc done))
    (fun _=>[]) 1%nat (s_members shape)) with (env:=env) (memory:=memory) as [steps [local [final [Run [Events [[Same Final] Length]]]]]].
  - intros done member after current current_memory Split [Memory Current];subst current_memory.
    destruct (split_seq_member R done after member Split) as [Below [Fresh_done Done_below]].
    assert (Keys:forall key,In key (map fst (mask_fixed_assoc++flat_map wmember_assoc done)) -> mask_key key).
    { apply keys_app;[exact fixed_mask_keys|apply keys_family;intros other key Inside Hit;pose proof (Done_below other Inside);
        cbn [wmember_assoc map fst In] in Hit;destruct Hit as [<-|[]];mask_ids;lia]. }
    assert (Row:current (id_row member)=index_value (v_row shape block member)).
    { rewrite (agree_keys current _ _ Current Keys) by (mask_ids;lia);exact (proj1 (be_member base_ready member Below)). }
    assert (Columns:current id_wcolumns=index_value (C/4)).
    { eapply binds_exactly_lookup;[exact Current|apply in_or_app;right;apply in_or_app;left;right;right;right;right;left;reflexivity]. }
    destruct (wrow_range member Below) as [Low High];pose proof quarter_range as Quarter;pose proof first_range' as First.
    assert (Out:~In (id_row_wbase member) (map fst (base_assoc++mask_fixed_assoc++flat_map wmember_assoc done))).
    { apply not_in_map_app;[apply not_in_base;mask_ids;lia|apply not_in_map_app;[intros Hit;apply mask_fixed_keys in Hit;mask_ids;lia|]].
      apply not_in_family;intros other Inside Hit;cbn [wmember_assoc map fst In] in Hit;destruct Hit as [Hit|[]];mask_ids.
      assert (other=member) by lia;subst;contradiction. }
    destruct (segment_scalar_step current _ ReturnExit [] (id_row_wbase member) (index_binary Mul) [id_row member;id_wcolumns] memory
      [Bits Index (v_row shape block member);Bits Index (C/4)] (Bits Index (v_row_wbase shape block member)) Current Out
      ltac:(mask_ids;lia) ltac:(apply lookup_scalars_two;[exact Row|exact Columns])
      ltac:(unfold v_row_wbase in *;apply eval_index_multiply;change modulus with (2^64);unfold v_row in *;lia)) as [Seg Step].
    eexists [None],_,memory;split;[apply code_run_single;apply Seg|split;[reflexivity|split;[split;[reflexivity|]|cbn;lia]]].
    match type of Step with binds_exactly _ _ ?L=>replace (base_assoc++mask_fixed_assoc++flat_map wmember_assoc (done++[member])) with L;
      [exact Step|] end.
    rewrite flat_map_app;cbn [flat_map wmember_assoc app];rewrite <-!app_assoc;reflexivity.
  - split;[reflexivity|cbn [flat_map];rewrite app_nil_r;exact Binds].
  - exists steps,local;subst final;split;[exact Run|split;[|split;[exact Final|unfold s_members in Length;rewrite length_seq in Length;lia]]].
    rewrite Events;clear Run Events Final Length;induction (s_members shape) as [|item items IH];[reflexivity|cbn;exact IH].
Qed.

Local Notation A1:=(base_assoc++mask_fixed_assoc++flat_map wmember_assoc (s_members shape)).
Lemma a1_keys : forall key,In key (map fst (mask_fixed_assoc++flat_map wmember_assoc (s_members shape))) ->
  (21<=key<27 \/ 740<=key<756)%nat.
Proof.
  apply keys_app;[intros key Hit;apply mask_fixed_keys in Hit;lia|apply keys_family;intros other key Inside Hit;unfold s_members in Inside;apply in_seq in Inside].
  cbn [wmember_assoc map fst In] in Hit;destruct Hit as [<-|[]];mask_ids;lia.
Qed.

Theorem wchunks_run : forall env memory,binds_exactly base env A1 ->
  exists steps local,code_run Index64 cfg context ReturnExit [] (flat_map s_word_chunk_setup (s_wchunks shape)) env memory steps local memory /\
    run_events steps=[] /\ binds_exactly base local (A1++flat_map wchunk_assoc (s_wchunks shape)) /\
    (length steps<=2*K)%nat.
Proof.
  intros env memory Binds.
  destruct (code_run_items_bounded nat Index64 cfg context ReturnExit [] s_word_chunk_setup
    (fun done local final=>final=memory /\ binds_exactly base local (A1++flat_map wchunk_assoc done))
    (fun _=>[]) 2%nat (s_wchunks shape)) with (env:=env) (memory:=memory) as [steps [local [final [Run [Events [[Same Final] Length]]]]]].
  - intros done chunk after current current_memory Split [Memory Current];subst current_memory.
    destruct (split_seq_member (K/4) done after chunk Split) as [Below [Fresh_done Done_below]].
    assert (Four:(4*(K/4)<=K)%nat) by (apply Nat.Div0.mul_div_le).
    assert (Keys:forall key,In key (map fst ((mask_fixed_assoc++flat_map wmember_assoc (s_members shape))++flat_map wchunk_assoc done)) ->
      mask_key key).
    { apply keys_app;[intros key Hit;apply a1_keys in Hit;unfold mask_key;lia|apply keys_family;intros other key Inside Hit;pose proof (Done_below other Inside);
        cbn [wchunk_assoc map fst In] in Hit;destruct Hit as [<-|[<-|[]]];mask_ids;lia]. }
    assert (Current':binds_exactly base current (base_assoc++((mask_fixed_assoc++flat_map wmember_assoc (s_members shape))++
      flat_map wchunk_assoc done))) by (rewrite <-!app_assoc in *;exact Current).
    assert (Lane:current id_lane=index_value lane) by (rewrite (agree_keys current _ _ Current' Keys) by (mask_ids;lia);exact (be_lane base_ready)).
    assert (Out_done:forall id,(id=id_woffset chunk \/ id=id_wcolumn chunk) -> ~In id (map fst (flat_map wchunk_assoc done))).
    { intros id Which;apply not_in_family;intros other Inside Hit;assert (other<>chunk) by (intros ->;contradiction).
      cbn [wchunk_assoc map fst In] in Hit;mask_ids;destruct Which as [-> | ->];repeat destruct Hit as [Hit|Hit];try contradiction;lia. }
    destruct (segment_scalar_step current _ ReturnExit [] (id_woffset chunk) (index_constant (32*Z.of_nat chunk)) [] memory []
      (Bits Index (32*Z.of_nat chunk)) Current
      ltac:(apply not_in_map_app;[apply not_in_map_app;[apply not_in_base;mask_ids;lia|intros Hit;apply a1_keys in Hit;mask_ids;lia]|
        apply Out_done;left;reflexivity])
      ltac:(mask_ids;lia) eq_refl ltac:(apply eval_index_constant;change modulus with (2^64);lia)) as [Seg1 Step1].
    destruct (segment_scalar_step _ _ ReturnExit [] (id_wcolumn chunk) (index_binary Add) [id_woffset chunk;id_lane] memory
      [Bits Index (32*Z.of_nat chunk);Bits Index lane] (Bits Index (v_wcolumn lane chunk)) Step1
      ltac:(apply not_in_map_app;[apply not_in_map_app;[apply not_in_map_app;[apply not_in_base;mask_ids;lia|
        intros Hit;apply a1_keys in Hit;mask_ids;lia]|apply Out_done;right;reflexivity]|apply not_in_single;mask_ids;lia])
      ltac:(mask_ids;lia) ltac:(apply lookup_scalars_two;[apply extend_same|rewrite extend_other by (mask_ids;lia);exact Lane])
      ltac:(unfold v_wcolumn;apply eval_index_add;change modulus with (2^64);lia)) as [Seg2 Step2].
    eexists [None;None],_,memory;split;[|split;[reflexivity|split;[split;[reflexivity|]|cbn;lia]]].
    + unfold s_word_chunk_setup,s_constant,s_add;change [@None byte_access_event;None] with ([@None byte_access_event]++[None]).
      eapply code_run_cons;[apply Seg1|apply code_run_single;apply Seg2].
    + match type of Step2 with binds_exactly _ _ ?L=>replace (A1++flat_map wchunk_assoc (done++[chunk])) with L;[exact Step2|] end.
      rewrite flat_map_app;cbn [flat_map wchunk_assoc app];rewrite <-!app_assoc;reflexivity.
  - split;[reflexivity|cbn [flat_map];rewrite app_nil_r;exact Binds].
  - exists steps,local;subst final;split;[exact Run|split;[|split;[exact Final|]]].
    + rewrite Events;clear Run Events Final Length;induction (s_wchunks shape) as [|item items IH];[reflexivity|cbn;exact IH].
    + unfold s_wchunks in Length;rewrite length_seq in Length;assert (Four:(4*(K/4)<=K)%nat) by (apply Nat.Div0.mul_div_le);lia.
Qed.

Local Notation A2:=(A1++flat_map wchunk_assoc (s_wchunks shape)).
Lemma a2_keys : forall key,In key (map fst ((mask_fixed_assoc++flat_map wmember_assoc (s_members shape))++
  flat_map wchunk_assoc (s_wchunks shape))) -> (21<=key<27 \/ 740<=key<756 \/ 1050<=key<1056)%nat.
Proof.
  apply keys_app;[intros key Hit;apply a1_keys in Hit;lia|apply keys_family;intros other key Inside Hit;apply wchunks_range in Inside].
  assert (Four:(4*(K/4)<=K)%nat) by (apply Nat.Div0.mul_div_le).
  cbn [wchunk_assoc map fst In] in Hit;destruct Hit as [<-|[<-|[]]];mask_ids;lia.
Qed.

Theorem wpairs_run : forall env memory,binds_exactly base env A2 ->
  exists steps local,code_run Index64 cfg context ReturnExit [] (flat_map (s_word_pair_setup shape) (s_wpairs shape)) env memory steps local memory /\
    run_events steps=[] /\ binds_exactly base local (A2++flat_map wpair_assoc (s_wpairs shape)) /\
    (length steps<=3*length (s_wpairs shape))%nat.
Proof.
  intros env memory Binds.
  destruct (code_run_items_bounded (nat*nat) Index64 cfg context ReturnExit [] (s_word_pair_setup shape)
    (fun done local final=>final=memory /\ binds_exactly base local (A2++flat_map wpair_assoc done))
    (fun _=>[]) 3%nat (s_wpairs shape)) with (env:=env) (memory:=memory) as [steps [local [final [Run [Events [[Same Final] Length]]]]]].
  - intros done pair after current current_memory Split [Memory Current];subst current_memory.
    destruct (split_wpairs_member shape done after pair Split) as [Member_below [Chunk_below [Fresh_done Done_below]]].
    destruct pair as [member chunk];cbn [fst snd] in *.
    assert (Four:(4*(K/4)<=K)%nat) by (apply Nat.Div0.mul_div_le).
    pose proof (wpair_small shape pairs_range (member,chunk) Member_below Chunk_below) as Small.
    assert (Distinct:forall other,In other done -> s_wpair shape other<>s_wpair shape (member,chunk)).
    { intros other Hit Same;destruct (Done_below other Hit) as [Left Right].
      apply Fresh_done;rewrite <-(wpair_index_injective shape other (member,chunk) Left Right Member_below Chunk_below Same);exact Hit. }
    set (w:=s_wpair shape (member,chunk)) in *.
    assert (Keys:forall key,In key (map fst (((mask_fixed_assoc++flat_map wmember_assoc (s_members shape))++
        flat_map wchunk_assoc (s_wchunks shape))++flat_map wpair_assoc done)) -> mask_key key).
    { apply keys_app;[intros key Hit;apply a2_keys in Hit;unfold mask_key;lia|apply keys_family;intros other key Inside Hit;destruct (Done_below other Inside) as [M Kk]].
      pose proof (wpair_small shape pairs_range other M Kk).
      cbn [wpair_assoc map fst In] in Hit;destruct Hit as [<-|[<-|[<-|[]]]];mask_ids;lia. }
    assert (Current':binds_exactly base current (base_assoc++(((mask_fixed_assoc++flat_map wmember_assoc (s_members shape))++
      flat_map wchunk_assoc (s_wchunks shape))++flat_map wpair_assoc done))) by (rewrite <-!app_assoc in *;exact Current).
    assert (Lane:current id_lane=index_value lane) by (rewrite (agree_keys current _ _ Current' Keys) by (mask_ids;lia);exact (be_lane base_ready)).
    assert (Wrow:current (id_row_wbase member)=index_value (v_row_wbase shape block member)).
    { eapply binds_exactly_lookup;[exact Current|apply in_or_app;left;apply in_or_app;left;apply in_or_app;right;apply in_or_app;right].
      apply in_flat_map;exists member;split;[unfold s_members;apply in_seq;lia|left;reflexivity]. }
    assert (Wcol:current (id_wcolumn chunk)=index_value (v_wcolumn lane chunk)).
    { eapply binds_exactly_lookup;[exact Current|apply in_or_app;left;apply in_or_app;right].
      apply in_flat_map;exists chunk;split;[unfold s_wchunks;apply in_seq;lia|right;left;reflexivity]. }
    assert (Out_done:forall id,(id=id_wglobal w \/ id=id_wcell_offset w \/ id=id_wcell w) -> ~In id (map fst (flat_map wpair_assoc done))).
    { intros id Which;apply not_in_family;intros other Inside Hit;pose proof (Distinct other Inside) as Different.
      cbn [wpair_assoc map fst In] in Hit;unfold id_wglobal,id_wcell_offset,id_wcell in *;destruct Which as [-> | [-> | ->]];
        repeat destruct Hit as [Hit|Hit];try contradiction;lia. }
    destruct (wrow_range member Member_below) as [Low High].
    destruct (wcell_offset_range member chunk Member_below Chunk_below) as [Off_low Off_high].
    pose proof mpitch_range as MPr.
    assert (Out_A2:forall id,(760<=id<824)%nat -> ~In id (map fst A2)).
    { intros id Range;apply not_in_map_app;[apply not_in_map_app;[apply not_in_base;unfold prefix_key;lia|intros Hit;apply a1_keys in Hit;lia]|].
      apply not_in_family;intros other Inside Hit;apply wchunks_range in Inside;cbn [wchunk_assoc map fst In] in Hit;mask_ids;
        destruct Hit as [Hit|[Hit|[]]];lia. }
    destruct (segment_scalar_step current _ ReturnExit [] (id_wglobal w) (index_binary Add) [id_row_wbase member;id_wcolumn chunk] memory
      [Bits Index (v_row_wbase shape block member);Bits Index (v_wcolumn lane chunk)] (Bits Index (v_wglobal shape block lane member chunk))
      Current
      ltac:(apply not_in_map_app;[apply Out_A2;mask_ids;lia|apply Out_done;left;reflexivity])
      ltac:(mask_ids;lia) ltac:(apply lookup_scalars_two;[exact Wrow|exact Wcol])
      ltac:(unfold v_wglobal,v_wcolumn;apply eval_index_add;change modulus with (2^64);unfold s_width in *;lia)) as [Seg1 Step1].
    destruct (segment_scalar_step _ _ ReturnExit [] (id_wcell_offset w) (index_constant (v_wcell_offset shape member chunk)) [] memory []
      (Bits Index (v_wcell_offset shape member chunk)) Step1
      ltac:(apply not_in_map_app;[apply not_in_map_app;[apply Out_A2;mask_ids;lia|apply Out_done;right;left;reflexivity]|
        apply not_in_single;mask_ids;lia])
      ltac:(mask_ids;lia) eq_refl ltac:(apply eval_index_constant;change modulus with (2^64);nia)) as [Seg2 Step2].
    destruct (segment_scalar_step _ _ ReturnExit [] (id_wcell w) (index_binary Add) [id_wcell_offset w;id_lane] memory
      [Bits Index (v_wcell_offset shape member chunk);Bits Index lane] (Bits Index (v_wcell shape lane member chunk)) Step2
      ltac:(apply not_in_map_app;[apply not_in_map_app;[apply not_in_map_app;[apply Out_A2;mask_ids;lia|
        apply Out_done;right;right;reflexivity]|apply not_in_single;mask_ids;lia]|apply not_in_single;mask_ids;lia])
      ltac:(mask_ids;lia)
      ltac:(apply lookup_scalars_two;[apply extend_same|rewrite !extend_other by (mask_ids;lia);exact Lane])
      ltac:(unfold v_wcell;apply eval_index_add;change modulus with (2^64);nia)) as [Seg3 Step3].
    eexists [None;None;None],_,memory;split;[|split;[reflexivity|split;[split;[reflexivity|]|cbn;lia]]].
    + unfold s_word_pair_setup,s_constant,s_add;cbn [fst snd].
      change [@None byte_access_event;None;None] with ([@None byte_access_event]++[None]++[None]).
      replace (Z.of_nat member*s_mpitch shape+32*Z.of_nat chunk) with (v_wcell_offset shape member chunk) by reflexivity.
      eapply code_run_cons;[apply Seg1|eapply code_run_cons;[apply Seg2|apply code_run_single;apply Seg3]].
    + match type of Step3 with binds_exactly _ _ ?L=>replace (A2++flat_map wpair_assoc (done++[(member,chunk)])) with L;[exact Step3|] end.
      rewrite flat_map_app;cbn [flat_map wpair_assoc app fst snd];rewrite <-!app_assoc;reflexivity.
  - split;[reflexivity|cbn [flat_map];rewrite app_nil_r;exact Binds].
  - exists steps,local;subst final;split;[exact Run|split;[|split;[exact Final|exact Length]]].
    rewrite Events;clear Run Events Final Length;induction (s_wpairs shape) as [|item items IH];[reflexivity|cbn;exact IH].
Qed.

Local Notation A3:=(A2++flat_map wpair_assoc (s_wpairs shape)).
Lemma a3_keys : forall key,In key (map fst (((mask_fixed_assoc++flat_map wmember_assoc (s_members shape))++
  flat_map wchunk_assoc (s_wchunks shape))++flat_map wpair_assoc (s_wpairs shape))) -> mask_key key.
Proof.
  apply keys_app;[intros key Hit;apply a2_keys in Hit;unfold mask_key;lia|apply keys_family;intros other key Inside Hit;
    destruct (wpairs_inside shape other Inside) as [M Kk]].
  pose proof (wpair_small shape pairs_range other M Kk).
  cbn [wpair_assoc map fst In] in Hit;destruct Hit as [<-|[<-|[<-|[]]]];mask_ids;lia.
Qed.

Theorem wfirst_run : forall env memory,binds_exactly base env A3 ->
  view_at Index64 cfg owner ReadAccess memory mask mask_extent mask_domain mask_base ->
  (forall q,0<=q<mask_extent -> word_at memory (view_allocation mask) q (mask_bytes q)) ->
  exists steps local,code_run Index64 cfg context ReturnExit [] (map (s_word_first_load shape) (s_wpairs shape)) env memory steps local memory /\
    run_events steps=flat_map wfirst_events (s_wpairs shape) /\ binds_exactly base local (A3++flat_map wfirst_assoc (s_wpairs shape)) /\
    (length steps<=4*length (s_wpairs shape))%nat.
Proof.
  intros env memory Binds View Words;rewrite map_as_flat_map.
  destruct (code_run_items_bounded (nat*nat) Index64 cfg context ReturnExit [] (fun pair=>[s_word_first_load shape pair])
    (fun done local final=>final=memory /\ binds_exactly base local (A3++flat_map wfirst_assoc done))
    wfirst_events 4%nat (s_wpairs shape)) with (env:=env) (memory:=memory) as [steps [local [final [Run [Events [[Same Final] Length]]]]]].
  - intros done pair after current current_memory Split [Memory Current];subst current_memory.
    destruct (split_wpairs_member shape done after pair Split) as [Member_below [Chunk_below [Fresh_done Done_below]]].
    destruct pair as [member chunk];cbn [fst snd] in *.
    pose proof (wpair_small shape pairs_range (member,chunk) Member_below Chunk_below) as Small.
    assert (Distinct:forall other,In other done -> s_wpair shape other<>s_wpair shape (member,chunk)).
    { intros other Hit Same;destruct (Done_below other Hit) as [Left Right].
      apply Fresh_done;rewrite <-(wpair_index_injective shape other (member,chunk) Left Right Member_below Chunk_below Same);exact Hit. }
    set (w:=s_wpair shape (member,chunk)) in *.
    assert (Keys:forall key,In key (map fst ((((mask_fixed_assoc++flat_map wmember_assoc (s_members shape))++
        flat_map wchunk_assoc (s_wchunks shape))++flat_map wpair_assoc (s_wpairs shape))++flat_map wfirst_assoc done)) -> mask_key key).
    { apply keys_app;[exact a3_keys|apply keys_family;intros other key Inside Hit;destruct (Done_below other Inside) as [M Kk]].
      pose proof (wpair_small shape pairs_range other M Kk).
      cbn [wfirst_assoc map fst In] in Hit;destruct Hit as [<-|[]];mask_ids;lia. }
    assert (Current':binds_exactly base current (base_assoc++((((mask_fixed_assoc++flat_map wmember_assoc (s_members shape))++
      flat_map wchunk_assoc (s_wchunks shape))++flat_map wpair_assoc (s_wpairs shape))++flat_map wfirst_assoc done)))
      by (rewrite <-!app_assoc in *;exact Current).
    assert (Out_result:~In (id_wfirst w) (map fst (A3++flat_map wfirst_assoc done))).
    { apply not_in_map_app;[apply not_in_map_app;[apply not_in_map_app;[apply not_in_map_app;[apply not_in_base;mask_ids;lia|
        intros Hit;apply a1_keys in Hit;mask_ids;lia]|]|]|].
      - apply not_in_family;intros other Inside Hit;apply wchunks_range in Inside;cbn [wchunk_assoc map fst In] in Hit;
          assert (Four:(4*(K/4)<=K)%nat) by (apply Nat.Div0.mul_div_le);mask_ids;destruct Hit as [Hit|[Hit|[]]];lia.
      - apply not_in_family;intros other Inside Hit;destruct (wpairs_inside shape other Inside) as [M Kk].
        pose proof (wpair_small shape pairs_range other M Kk);cbn [wpair_assoc map fst In] in Hit;mask_ids;
          destruct Hit as [Hit|[Hit|[Hit|[]]]];lia.
      - apply not_in_family;intros other Inside Hit;pose proof (Distinct other Inside) as Different.
        cbn [wfirst_assoc map fst In] in Hit;unfold id_wfirst in Hit;fold w in Hit;destruct Hit as [Hit|[]];lia. }
    assert (Result_fresh:current (id_wfirst w)=None)
      by (eapply binds_exactly_fresh;[exact Current|apply base_fresh;mask_ids;lia|exact Out_result]).
    assert (Active:current (id_active member)=flag_binding (v_active shape rows block member)).
    { rewrite (agree_keys current _ _ Current' Keys) by (mask_ids;lia);exact (proj2 (be_member base_ready member Member_below)). }
    destruct (v_active shape rows block member) eqn:Is_active.
    + set (position:=v_wglobal shape block lane member chunk) in *.
      assert (Range:0<=position<mask_extent).
      { destruct (wrow_range member Member_below) as [Low High].
        assert (Four:(4*(K/4)<=K)%nat) by (apply Nat.Div0.mul_div_le).
        assert (Q:8*Z.of_nat K<=C/4) by (apply Z.div_le_lower_bound;[lia|unfold s_width in *;lia]).
        assert (Div:4*(C/4)<=C) by (apply Z.mul_div_le;lia).
        unfold v_active in Is_active;apply Z.ltb_lt in Is_active.
        assert (Rows:(v_row shape block member+1)*(C/4)<=rows*(C/4)) by (apply Z.mul_le_mono_nonneg_r;[pose proof quarter_range;lia|lia]).
        assert (Scaled:rows*(4*(C/4))<=rows*C) by (apply Z.mul_le_mono_nonneg_l;lia).
        assert (Ext:rows*(C/4)<=mask_extent) by lia.
        unfold position,v_wglobal,v_wcolumn,v_row_wbase in *.
        split;[lia|lia]. }
      assert (Mask:current id_mask=Some (MemrefBinding mask))
        by (rewrite (agree_keys current _ _ Current' Keys) by (mask_ids;lia);exact (be_mask base_ready)).
      assert (Index:current (id_wglobal w)=index_value position).
      { eapply binds_exactly_lookup;[exact Current|apply in_or_app;left;apply in_or_app;right].
        apply in_flat_map;exists (member,chunk);split;[unfold s_wpairs,s_members,s_wchunks;apply in_prod;apply in_seq;lia|left;reflexivity]. }
      assert (Raw_fresh:current id_wraw=None).
      { rewrite (agree_keys current _ _ Current' Keys) by (mask_ids;lia).
        rewrite (binds_exactly_base _ _ _ _ base_binds) by (apply not_in_base;mask_ids;lia);apply base_fresh;mask_ids;lia. }
      assert (Branch_fresh:current id_wbranch=None).
      { rewrite (agree_keys current _ _ Current' Keys) by (mask_ids;lia).
        rewrite (binds_exactly_base _ _ _ _ base_binds) by (apply not_in_base;mask_ids;lia);apply base_fresh;mask_ids;lia. }
      pose proof (Words position Range) as Word.
      exists (None::[Some (mask_read position);None]++[None]),(extend current (id_wfirst w) (fb (mask_word position))),memory;
        split;[|split;[|split;[split;[reflexivity|]|cbn;lia]]].
      * intros rest;unfold s_word_first_load;cbn [fold_right fst snd].
        eapply segment_choice with (flag:=true);[exact checked|exact Active|eapply (word_branch_run shape cfg context checked members_range chunks_range pairs_range 1%nat (le_n 1));eassumption|apply extend_same|
          apply f32_check,word_raw_ok|exact Result_fresh].
      * unfold wfirst_events;cbn [fst snd];rewrite Is_active;reflexivity.
      * replace (A3++flat_map wfirst_assoc (done++[(member,chunk)])) with ((A3++flat_map wfirst_assoc done)++wfirst_assoc (member,chunk))
          by (rewrite flat_map_app;cbn [flat_map];rewrite app_nil_r,<-app_assoc;reflexivity).
        unfold wfirst_assoc,wfirst_raw;cbn [fst snd];rewrite Is_active;apply binds_exactly_extend;[exact Current|exact Out_result].
    + assert (Filler:current id_filler=Some (fb 0)) by (rewrite (agree_keys current _ _ Current' Keys) by (mask_ids;lia);exact (be_filler base_ready)).
      exists (None::[]++[None]),(extend current (id_wfirst w) (fb 0)),memory;
        split;[|split;[|split;[split;[reflexivity|]|cbn;lia]]].
      * intros rest;unfold s_word_first_load;cbn [fold_right fst snd].
        eapply segment_choice with (flag:=false);[exact checked|exact Active|apply segment_refl|exact Filler|apply f32_check;unfold raw_ok;lia|
          exact Result_fresh].
      * unfold wfirst_events;cbn [fst snd];rewrite Is_active;reflexivity.
      * replace (A3++flat_map wfirst_assoc (done++[(member,chunk)])) with ((A3++flat_map wfirst_assoc done)++wfirst_assoc (member,chunk))
          by (rewrite flat_map_app;cbn [flat_map];rewrite app_nil_r,<-app_assoc;reflexivity).
        unfold wfirst_assoc,wfirst_raw;cbn [fst snd];rewrite Is_active;apply binds_exactly_extend;[exact Current|exact Out_result].
  - split;[reflexivity|cbn [flat_map];rewrite app_nil_r;exact Binds].
  - exists steps,local;subst final;split;[exact Run|split;[exact Events|split;[exact Final|exact Length]]].
Qed.

Definition mask_prefix_bound:=(6+R+2*K+7*length (s_wpairs shape))%nat.
Lemma mask_prefix_split : s_mask_prefix shape=firstn 6 (s_mask_prefix shape)++flat_map s_word_member_setup (s_members shape)++
  flat_map s_word_chunk_setup (s_wchunks shape)++flat_map (s_word_pair_setup shape) (s_wpairs shape)++map (s_word_first_load shape) (s_wpairs shape).
Proof. reflexivity. Qed.

Theorem mask_prefix_run : forall memory,
  view_at Index64 cfg owner ReadAccess memory mask mask_extent mask_domain mask_base ->
  (forall q,0<=q<mask_extent -> word_at memory (view_allocation mask) q (mask_bytes q)) ->
  exists steps local,code_run Index64 cfg context ReturnExit [] (s_mask_prefix shape) env0 memory steps local memory /\
    run_events steps=flat_map wfirst_events (s_wpairs shape) /\ binds_exactly base local (base_assoc++mask_assoc) /\
    (length steps<=mask_prefix_bound)%nat.
Proof.
  intros memory View Words.
  destruct (mask_fixed_run memory) as [s1 [e1 [Run1 [Ev1 [B1 L1]]]]].
  destruct (wmembers_run e1 memory B1) as [s2 [e2 [Run2 [Ev2 [B2 L2]]]]].
  destruct (wchunks_run e2 memory B2) as [s3 [e3 [Run3 [Ev3 [B3 L3]]]]].
  destruct (wpairs_run e3 memory B3) as [s4 [e4 [Run4 [Ev4 [B4 L4]]]]].
  destruct (wfirst_run e4 memory B4 View Words) as [s5 [e5 [Run5 [Ev5 [B5 L5]]]]].
  exists (s1++s2++s3++s4++s5),e5;split;[|split;[|split]].
  - rewrite mask_prefix_split;eapply code_run_app;[exact Run1|eapply code_run_app;[exact Run2|eapply code_run_app;[exact Run3|
      eapply code_run_app;[exact Run4|exact Run5]]]].
  - rewrite !run_events_app,Ev1,Ev2,Ev3,Ev4,Ev5;reflexivity.
  - match type of B5 with binds_exactly _ _ ?L=>replace (base_assoc++mask_assoc) with L;[exact B5|] end.
    unfold mask_assoc,mask_index_assoc;rewrite <-!app_assoc;reflexivity.
  - rewrite !length_app;unfold mask_prefix_bound;lia.
Qed.

(** What the masked prefix binds. *)
Theorem mask_lookups : forall env,binds_exactly base env (base_assoc++mask_assoc) ->
  env id_four=index_value 4 /\ env id_eight=index_value 8 /\ env id_byte_mask=Some (ScalarBinding (Bits (Integer W32) 255)) /\
  env id_own_mbase=index_value (lane*MP) /\
  (forall member chunk,(member<R)%nat -> (chunk<K/4)%nat ->
    env (id_wglobal (s_wpair shape (member,chunk)))=index_value (v_wglobal shape block lane member chunk) /\
    env (id_wcell (s_wpair shape (member,chunk)))=index_value (v_wcell shape lane member chunk) /\
    env (id_wfirst (s_wpair shape (member,chunk)))=Some (fb (wfirst_raw (member,chunk)))) /\
  (forall id,~mask_key id -> env id=env0 id).
Proof.
  intros env Binds.
  assert (Look:forall id value,In (id,value) mask_assoc -> env id=Some value)
    by (intros id value Hit;eapply binds_exactly_lookup;[exact Binds|apply in_or_app;right;exact Hit]).
  unfold mask_assoc,mask_index_assoc in Look.
  split;[apply Look;apply in_or_app;left;apply in_or_app;left;apply in_or_app;left;apply in_or_app;left;left;reflexivity|].
  split;[apply Look;apply in_or_app;left;apply in_or_app;left;apply in_or_app;left;apply in_or_app;left;right;left;reflexivity|].
  split;[apply Look;apply in_or_app;left;apply in_or_app;left;apply in_or_app;left;apply in_or_app;left;right;right;left;reflexivity|].
  split;[apply Look;apply in_or_app;left;apply in_or_app;left;apply in_or_app;left;apply in_or_app;left;
    right;right;right;right;right;left;reflexivity|].
  split.
  - intros member chunk Member Chunk;assert (Pair:In (member,chunk) (s_wpairs shape))
      by (unfold s_wpairs,s_members,s_wchunks;apply in_prod;apply in_seq;lia).
    split;[|split].
    + apply Look;apply in_or_app;left;apply in_or_app;right;apply in_flat_map;exists (member,chunk);split;[exact Pair|left;reflexivity].
    + apply Look;apply in_or_app;left;apply in_or_app;right;apply in_flat_map;exists (member,chunk);split;[exact Pair|right;right;left;reflexivity].
    + apply Look;apply in_or_app;right;apply in_flat_map;exists (member,chunk);split;[exact Pair|left;reflexivity].
  - intros id Out;apply (base_agree env mask_assoc id Binds);eapply not_in_range;[exact mask_keys|exact Out].
Qed.
End MaskPrefix.
