(** One output event of the ordered GEMM source: the column region computes
    the declared chain and stores it at [cbase + c]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldFoldRun.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourceEvent.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmSourceIteration GemmSourceFacts.
Import ListNotations.
Open Scope Z_scope.

(** The word indices grow with the K position. *)
Lemma gm_a_word_mono : forall f abase r pitch t k,0<=t<=k -> 0<=pitch -> gm_a_word f abase r pitch t<=gm_a_word f abase r pitch k.
Proof. intros [[] ? ? []] abase r pitch t k T P;unfold gm_a_word;cbn [gf_at gf_ab];nia. Qed.
Lemma gm_b_word_mono : forall f bbat n q c t k,0<=t<=k -> 0<=n -> 0<=q -> gm_b_word f bbat n q c t<=gm_b_word f bbat n q c k.
Proof. intros [? [] []] bbat n q c t k T N Q;unfold gm_b_word,gm_b_inner;cbn [gf_bt gf_batched];nia. Qed.

(** The masked epilogue (#425): the source keeps the chain where its predicate
    holds on the row and column values, and stores +0 elsewhere. *)
Definition gm_keep_z mask (r c:Z) := match mask with
  | GtMaskNone=>true | GtMaskUpper=>Z.leb r c | GtMaskLower=>Z.leb c r end.
Definition gm_masked_word mask (r c w:Z) := if gm_keep_z mask r c then w else 0.
Lemma gm_keep_z_nat : forall mask r c,gm_keep_z mask (Z.of_nat r) (Z.of_nat c)=gt_keepb mask r c.
Proof.
  intros [| |] r c;cbn [gm_keep_z gt_keepb];[reflexivity| |].
  - destruct (Z.leb_spec (Z.of_nat r) (Z.of_nat c));destruct (Nat.leb_spec r c);(reflexivity || lia).
  - destruct (Z.leb_spec (Z.of_nat c) (Z.of_nat r));destruct (Nat.leb_spec c r);(reflexivity || lia).
Qed.
Lemma gm_select_value : forall iw c yes no v,
  eval_floating iw (FloatSelect Binary32) [ScalarBinding (Bits (Integer W1) c);yes;no]=Returned v -> v=if c=?0 then no else yes.
Proof.
  intros iw c yes no v H;unfold eval_floating in H.
  destruct (_ && _);[|discriminate].
  cbn [eval_floating_payload bind_execution] in H.
  destruct (runtime_binding_check _ _ _);[|discriminate].
  injection H as <-;reflexivity.
Qed.
Lemma gm_flag_bits : forall b:bool,make_bits Index64 (Integer W1) (if b then 1 else 0)=Bits (Integer W1) (if b then 1 else 0).
Proof. intros [|];reflexivity. Qed.

Section Event.
Variable f:gm_form.
Variable arith:gt_arithmetic.
Variable syntax:warp_fold_syntax.
Variable ids:gm_ids.
Variable d:gm_dims.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Facts:gm_source_facts f arith syntax ids d.
Hypothesis Context:check_execution_context Index64 context=Returned tt.

Definition gm_event_step memory aview bview abase r pitch bbat n q c t acc :=
  gm_word_step arith (tc_load_word cfg context memory aview (gm_a_word f abase r pitch t))
    (tc_load_word cfg context memory bview (gm_b_word f bbat n q c t)) acc.
Definition gm_event_word memory aview bview kact abase r pitch bbat n q c :=
  tc_zfold (gm_event_step memory aview bview abase r pitch bbat n q c) 0 (Z.to_nat kact) 0.

Theorem gm_event_store : forall parent fuel memory after kact abase r pitch bbat n q cbase c aview bview oview,
  parent (wf_zero syntax)=Some (ScalarBinding (Bits Index 0)) -> parent (wf_one syntax)=Some (ScalarBinding (Bits Index 1)) ->
  parent (wf_count syntax)=Some (ScalarBinding (Bits Index kact)) ->
  parent (gid_columns ids)=Some (ScalarBinding (Bits Index n)) ->
  (gm_at_row f=false -> parent (gid_abase ids)=Some (ScalarBinding (Bits Index abase))) ->
  (gf_at f=true -> parent (gid_pitch ids)=Some (ScalarBinding (Bits Index pitch))) ->
  parent (wf_row syntax)=Some (ScalarBinding (Bits Index r)) ->
  (gf_bt f=true -> parent (gid_bpitch ids)=Some (ScalarBinding (Bits Index q))) ->
  (gf_batched f=true -> parent (gid_bbat ids)=Some (ScalarBinding (Bits Index bbat))) ->
  parent (gid_cbase ids)=Some (ScalarBinding (Bits Index cbase)) ->
  parent (wf_column syntax)=Some (ScalarBinding (Bits Index c)) ->
  (forall init,wf_initial syntax=[init] -> parent init=Some (FloatingBinding (FloatBits Binary32 0))) ->
  (gm_roundedb arith=true -> tc_word_constants (gm_word_ids (gid_split ids)) parent) ->
  parent (gid_a ids)=Some (FloatingMemrefBinding Binary32 aview) ->
  parent (gid_b ids)=Some (FloatingMemrefBinding Binary32 bview) ->
  parent (wf_view syntax)=Some (FloatingMemrefBinding Binary32 oview) ->
  view_element oview=Store32 -> view_offset oview=0 -> view_strides oview=[1] ->
  0<=kact<scalar_half Index64 Index -> 0<=abase -> 0<=r -> 0<=pitch -> 0<=bbat -> 0<=n -> 0<=q -> 0<=cbase -> 0<=c ->
  gm_a_word f abase r pitch kact<scalar_half Index64 Index -> gm_b_word f bbat n q c kact<scalar_half Index64 Index ->
  cbase+c<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (wf_column_region syntax) parent memory=Returned ([],after) ->
  exists allocation,memory (view_allocation oview)=Some allocation /\
  after=subgroup_output_memory memory (view_allocation oview) allocation
    (write_bytes (allocation_cells allocation) (4*(cbase+c))
      (encode_integer (config_byte_order cfg) Store32
        (gm_masked_word (gm_mask_of syntax) r c (gm_event_word memory aview bview kact abase r pitch bbat n q c)))).
Proof.
  intros parent fuel memory after kact abase r pitch bbat n q cbase c aview bview oview Hzero Hone Hcount Hn Habase Hpitch Hr
    Hq Hbbat Hcbase Hc Hinit Hwords Ha Hb Hout Element Offset Strides K0 A0 R0 P0 BB0 N0 Q0 CB0 C0 ABound BBound OutputBound Run.
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  unfold wf_column_region in Run;rewrite (gsf_column _ _ _ _ _ Facts) in Run;cbn [fold_right] in Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [local [state [_ [Fold After]]]]];clear Run.
  unfold wf_fold_instruction in Fold.
  assert (CountRange:0<=kact<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
  destruct (warp_fold_unit_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ kact _ _ Hzero Hcount Hone CountRange Fold)
    as [values [out [Initial [Typed [Loop Results]]]]];clear Fold.
  destruct (gsf_initial _ _ _ _ _ Facts) as [init [Init _]].
  rewrite Init in Initial;cbn [lookup_bindings] in Initial;rewrite (Hinit init Init) in Initial;cbn [bind_execution] in Initial.
  injection Initial as <-.
  rewrite (gsf_arguments _ _ _ _ _ Facts) in Loop.
  set (acc_id:=nth 0 (wf_arguments syntax) 0%nat) in Loop.
  match type of Loop with run_runtime_for _ _ _ ?body _ _ _ _ _=Returned _=>
    assert (BodyHyp:forall index acc returned next,0<=index<kact -> floating_raw_valid Binary32 acc ->
      body index [tc_word_binding acc] memory=Returned (returned,next) ->
      returned=[tc_word_binding (gm_event_step memory aview bview abase r pitch bbat n q c index acc)] /\ next=memory) end.
  { intros index acc returned next IndexRange Valid Body.
    destruct (bind_runtime_values parent [wf_induction syntax;acc_id] [ScalarBinding (make_bits Index64 Index index);
      tc_word_binding acc]) as [env|e| |e|e] eqn:Bind;cbn [bind_execution] in Body;try discriminate.
    destruct (tc_bind_two _ _ _ _ _ _ Bind) as [Ht [Hacc Keep]].
    rewrite tc_index_value in Ht by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
    pose proof (gm_a_word_mono f abase r pitch index kact ltac:(lia) P0) as AI.
    pose proof (gm_b_word_mono f bbat n q c index kact ltac:(lia) N0 Q0) as BI.
    destruct (gm_iteration cfg context ids Context f arith syntax _ env memory _ returned next index acc abase r pitch bbat n q c
      aview bview (gsf_body _ _ _ _ _ Facts) (gsf_yields _ _ _ _ _ Facts)
      (fun E=>tc_word_constants_keep _ _ _ (Hwords E) Keep) Ht Hacc Valid
      (Keep _ _ Hn) (fun E=>Keep _ _ (Habase E)) (fun E=>Keep _ _ (Hpitch E)) (fun _=>Keep _ _ Hr)
      (fun E=>Keep _ _ (Hq E)) (fun E=>Keep _ _ (Hbbat E)) (Keep _ _ Hc) (Keep _ _ Ha) (Keep _ _ Hb)
      ltac:(lia) A0 R0 P0 BB0 N0 Q0 C0 ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
      ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia) Body) as [Returned Same].
    split;[rewrite Returned;reflexivity|exact Same]. }
  assert (SeedValid:floating_raw_valid Binary32 0) by (unfold floating_raw_valid;cbn;lia).
  destruct (tc_unit_fold (floating_raw_valid Binary32) _ _ _ _ kact (gm_event_step memory aview bview abase r pitch bbat n q c)
    memory 0 0 out state (fun index acc _=>gm_word_step_valid _ _ _ _) BodyHyp SeedValid Loop) as [Out State].
  { subst state;rewrite Z.sub_0_r in Out.
    (* the fold result *)
    rewrite (gsf_results _ _ _ _ _ Facts) in Results;subst out.
    cbn [bind_runtime_values] in Results.
    destruct (bind_fresh parent (gm_fold_result (gm_mask_of syntax) syntax ids) _) as [bound|x| |x|x] eqn:BindSum;
      cbn [bind_execution] in Results;try discriminate.
    injection Results as <-.
    pose proof (tc_fresh _ _ _ _ BindSum) as Hsum;pose proof (tc_keeps_fresh _ _ _ _ BindSum) as K1.
    set (word:=tc_zfold (gm_event_step memory aview bview abase r pitch bbat n q c) 0 (Z.to_nat kact) 0) in *.
    change (gm_event_word memory aview bview kact abase r pitch bbat n q c) with word.
    unfold wf_after_fold in After.
    pose proof (gsf_tail _ _ _ _ _ Facts) as Tail.
    pose proof (Hinit init Init) as HInit0.
    destruct (gm_mask_of syntax);cbn [gm_tail_template gm_fold_result gm_mask_predicate app] in Tail,Hsum;
      unfold gm_masked_word;cbn [gm_keep_z].
  - (* the stored word is the fold result *)
    destruct (wf_tail syntax) as [|tail0 [|]];cbn [map] in Tail;try discriminate.
    injection Tail as Tail0.
    destruct (tc_erase_scalar_inv _ _ _ _ Tail0) as [o [-> [O Rs]]];cbn in O,Rs.
    cbn [fold_right] in After.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ After) as [f2 [e2 [m2 [_ [I Store]]]]];clear After.
    destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I.
    cbn [lookup_scalars] in L;rewrite (K1 _ _ Hcbase),(K1 _ _ Hc) in L;cbn [bind_execution] in L;injection L as <-.
    apply (tc_eval_binary _ _ Add) in V;[|exact O|cbn;tauto].
    rewrite Rs,tc_index_value in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;lia).
    cbn [tc_binary_value] in V;subst v.
    pose proof (tc_fresh _ _ _ _ B) as Hidx;pose proof (tc_keeps_fresh _ _ _ _ B) as K2;clear B.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Store) as [f3 [e3 [m3 [_ [I End]]]]];clear Store.
    destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [_ ->];clear End.
    unfold wf_store,eval_instruction_in_context in I;rewrite Context in I;cbn [bind_execution] in I.
    unfold lookup_runtime_view in I;rewrite (K2 _ _ (K1 _ _ Hout)) in I;cbn [bind_execution] in I.
    unfold lookup_binding in I;rewrite (K2 _ _ Hsum) in I;cbn [bind_execution] in I.
    rewrite (gsf_index _ _ _ _ _ Facts) in I;cbn [lookup_scalars] in I;rewrite Hidx in I;cbn [bind_execution] in I.
    unfold tc_word_binding in I;cbn [bind_execution] in I.
    match type of I with context[eval_runtime_memref_store ?a ?b ?c ?d ?e ?f ?g]=>
      destruct (eval_runtime_memref_store a b c d e f g) as [written|x| |x|x] eqn:Written end;
      cbn [bind_execution] in I;try discriminate.
    injection I as _ <-.
    destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Element Offset Strides Written)
      as [raw [allocation [Binding [Range [Present Final]]]]].
    injection Binding as <-.
    exists allocation;split;[exact Present|rewrite Final;reflexivity].
  - (* masked epilogue (#425): [keep = cmpi uge, c, r; value = select keep, dot, +0; cidx; store value] *)
    destruct (wf_tail syntax) as [|t0 [|t1 [|t2 [|]]]];cbn [map] in Tail;try discriminate.
    injection Tail as T0 T1 T2.
    destruct (tc_erase_scalar_inv _ _ _ _ T0) as [o0 [-> [O0 R0']]];cbn in O0,R0'.
    apply tc_erase_floating_inv in T1;subst t1.
    destruct (tc_erase_scalar_inv _ _ _ _ T2) as [o2 [-> [O2 R2']]];cbn in O2,R2'.
    cbn [fold_right] in After.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ After) as [f2 [e2 [m2 [_ [I Next]]]]];clear After.
    destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I.
    cbn [lookup_scalars] in L;rewrite (K1 _ _ Hc),(K1 _ _ Hr) in L;cbn [bind_execution] in L;injection L as <-.
    apply (tc_eval_compare _ _ UGe) in V;[|exact O0].
    rewrite R0',gm_flag_bits in V;cbn [compare_bits] in V;subst v.
    pose proof (tc_fresh _ _ _ _ B) as Hkeep;pose proof (tc_keeps_fresh _ _ _ _ B) as K2;clear B.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Next) as [f3 [e3 [m3 [_ [I Next2]]]]];clear Next.
    destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I;floating_in_reduce_in V.
    rewrite Init in L;cbn [nth lookup_bindings] in L.
    rewrite Hkeep,(K2 _ _ Hsum),(K2 _ _ (K1 _ _ HInit0)) in L;cbn [bind_execution] in L;injection L as <-.
    apply gm_select_value in V.
    assert (Stored:v=tc_word_binding (if r<=?c then word else 0)) by (subst v;destruct (r<=?c);reflexivity).
    pose proof (tc_fresh _ _ _ _ B) as Hvalue;pose proof (tc_keeps_fresh _ _ _ _ B) as K3;clear B.
    rewrite Stored in Hvalue;clear V Stored.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Next2) as [f4 [e4 [m4 [_ [I Store]]]]];clear Next2.
    destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v4 [L [V [B ->]]]]];clear I.
    cbn [lookup_scalars] in L;rewrite (K3 _ _ (K2 _ _ (K1 _ _ Hcbase))),(K3 _ _ (K2 _ _ (K1 _ _ Hc))) in L;
      cbn [bind_execution] in L;injection L as <-.
    apply (tc_eval_binary _ _ Add) in V;[|exact O2|cbn;tauto].
    rewrite R2',tc_index_value in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;lia).
    cbn [tc_binary_value] in V;subst v4.
    pose proof (tc_fresh _ _ _ _ B) as Hidx;pose proof (tc_keeps_fresh _ _ _ _ B) as K4;clear B.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Store) as [f5 [e5 [m5 [_ [I End]]]]];clear Store.
    destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [_ ->];clear End.
    unfold wf_store,eval_instruction_in_context in I;rewrite Context in I;cbn [bind_execution] in I.
    unfold lookup_runtime_view in I;rewrite (K4 _ _ (K3 _ _ (K2 _ _ (K1 _ _ Hout)))) in I;cbn [bind_execution] in I.
    unfold lookup_binding in I;rewrite (K4 _ _ Hvalue) in I;cbn [bind_execution] in I.
    rewrite (gsf_index _ _ _ _ _ Facts) in I;cbn [lookup_scalars] in I;rewrite Hidx in I;cbn [bind_execution] in I.
    unfold tc_word_binding in I;cbn [bind_execution] in I.
    match type of I with context[eval_runtime_memref_store ?a ?b ?c ?d ?e ?f ?g]=>
      destruct (eval_runtime_memref_store a b c d e f g) as [written|x| |x|x] eqn:Written end;
      cbn [bind_execution] in I;try discriminate.
    injection I as _ <-.
    destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Element Offset Strides Written)
      as [raw [allocation [Binding [Range [Present Final]]]]].
    injection Binding as <-.
    exists allocation;split;[exact Present|rewrite Final;reflexivity].
  - (* masked epilogue (#425): [keep = cmpi ule, c, r; value = select keep, dot, +0; cidx; store value] *)
    destruct (wf_tail syntax) as [|t0 [|t1 [|t2 [|]]]];cbn [map] in Tail;try discriminate.
    injection Tail as T0 T1 T2.
    destruct (tc_erase_scalar_inv _ _ _ _ T0) as [o0 [-> [O0 R0']]];cbn in O0,R0'.
    apply tc_erase_floating_inv in T1;subst t1.
    destruct (tc_erase_scalar_inv _ _ _ _ T2) as [o2 [-> [O2 R2']]];cbn in O2,R2'.
    cbn [fold_right] in After.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ After) as [f2 [e2 [m2 [_ [I Next]]]]];clear After.
    destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I.
    cbn [lookup_scalars] in L;rewrite (K1 _ _ Hc),(K1 _ _ Hr) in L;cbn [bind_execution] in L;injection L as <-.
    apply (tc_eval_compare _ _ ULe) in V;[|exact O0].
    rewrite R0',gm_flag_bits in V;cbn [compare_bits] in V;subst v.
    pose proof (tc_fresh _ _ _ _ B) as Hkeep;pose proof (tc_keeps_fresh _ _ _ _ B) as K2;clear B.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Next) as [f3 [e3 [m3 [_ [I Next2]]]]];clear Next.
    destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I;floating_in_reduce_in V.
    rewrite Init in L;cbn [nth lookup_bindings] in L.
    rewrite Hkeep,(K2 _ _ Hsum),(K2 _ _ (K1 _ _ HInit0)) in L;cbn [bind_execution] in L;injection L as <-.
    apply gm_select_value in V.
    assert (Stored:v=tc_word_binding (if c<=?r then word else 0)) by (subst v;destruct (c<=?r);reflexivity).
    pose proof (tc_fresh _ _ _ _ B) as Hvalue;pose proof (tc_keeps_fresh _ _ _ _ B) as K3;clear B.
    rewrite Stored in Hvalue;clear V Stored.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Next2) as [f4 [e4 [m4 [_ [I Store]]]]];clear Next2.
    destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v4 [L [V [B ->]]]]];clear I.
    cbn [lookup_scalars] in L;rewrite (K3 _ _ (K2 _ _ (K1 _ _ Hcbase))),(K3 _ _ (K2 _ _ (K1 _ _ Hc))) in L;
      cbn [bind_execution] in L;injection L as <-.
    apply (tc_eval_binary _ _ Add) in V;[|exact O2|cbn;tauto].
    rewrite R2',tc_index_value in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;lia).
    cbn [tc_binary_value] in V;subst v4.
    pose proof (tc_fresh _ _ _ _ B) as Hidx;pose proof (tc_keeps_fresh _ _ _ _ B) as K4;clear B.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Store) as [f5 [e5 [m5 [_ [I End]]]]];clear Store.
    destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [_ ->];clear End.
    unfold wf_store,eval_instruction_in_context in I;rewrite Context in I;cbn [bind_execution] in I.
    unfold lookup_runtime_view in I;rewrite (K4 _ _ (K3 _ _ (K2 _ _ (K1 _ _ Hout)))) in I;cbn [bind_execution] in I.
    unfold lookup_binding in I;rewrite (K4 _ _ Hvalue) in I;cbn [bind_execution] in I.
    rewrite (gsf_index _ _ _ _ _ Facts) in I;cbn [lookup_scalars] in I;rewrite Hidx in I;cbn [bind_execution] in I.
    unfold tc_word_binding in I;cbn [bind_execution] in I.
    match type of I with context[eval_runtime_memref_store ?a ?b ?c ?d ?e ?f ?g]=>
      destruct (eval_runtime_memref_store a b c d e f g) as [written|x| |x|x] eqn:Written end;
      cbn [bind_execution] in I;try discriminate.
    injection I as _ <-.
    destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Element Offset Strides Written)
      as [raw [allocation [Binding [Range [Present Final]]]]].
    injection Binding as <-.
    exists allocation;split;[exact Present|rewrite Final;reflexivity].
  }
Qed.
End Event.
