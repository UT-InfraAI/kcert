(** One output event of the strict 2D/3D convolution source (#434): the column region computes the
    declared sequential FP32 chain and stores it at [obase + j]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref.
From Kcert.Spec.machine Require Import Tf32MmaContraction OrderedTileConv.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldFoldRun.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourceEvent.
From Kcert.Analyses.ordered_conv Require Import ConvShape ConvSourceTemplate ConvSourceFacts ConvSourceIteration.
Import ListNotations.
Open Scope Z_scope.

(** The in-batch input offset the source computes for position [j] and term [t]. *)
Definition cs_zlocal s (dims:nat) (j t:Z) :=
  if Nat.eqb dims 2 then
    cs_zlocal2 (Z.of_nat (oc_taps s)) (Z.of_nat (oc_plane s)) (Z.of_nat (oc_kernel_w s)) (Z.of_nat (oc_out_w s))
      (Z.of_nat (oc_width s)) j t
  else cs_zlocal3 (Z.of_nat (oc_taps s)) (Z.of_nat (oc_plane s)) (Z.of_nat (oc_kernel_w s)) (Z.of_nat (oc_kernel_h s))
    (Z.of_nat (oc_out_w s)) (Z.of_nat (oc_out_h s)) (Z.of_nat (oc_width s)) (Z.of_nat (oc_height s*oc_width s)) j t.

(** For a position and a term in range it is the model's in-batch input index. *)
Lemma cs_zlocal_index : forall s (dims p k:nat),oc_shape_facts s -> (dims=2%nat -> oc_depth s=1%nat /\ oc_kernel_d s=1%nat) ->
  (p<oc_out_plane s)%nat -> (k<oc_terms s)%nat ->
  cs_zlocal s dims (Z.of_nat p) (Z.of_nat k)=Z.of_nat (oc_input_index s 0 p k).
Proof.
  intros s dims p k Shape Flat P K.
  pose proof (oc_taps_positive s Shape) as T0;destruct (oc_out_positive s Shape) as [D0 [H0 W0]].
  pose proof (ocs_kw _ Shape) as Kw;pose proof (ocs_kh _ Shape) as Kh.
  unfold cs_zlocal,oc_input_index,oc_term_channel,oc_term_kd,oc_term_kh,oc_term_kw,oc_pos_d,oc_pos_h,oc_pos_w.
  destruct (Nat.eqb_spec dims 2) as [Two|Three].
  - destruct (Flat Two) as [D1 K1].
    assert (Taps:oc_taps s=(oc_kernel_h s*oc_kernel_w s)%nat) by (unfold oc_taps;rewrite K1;lia).
    assert (Od:oc_out_d s=1%nat) by (unfold oc_out_d;lia).
    assert (Plane:oc_plane s=(oc_height s*oc_width s)%nat) by (unfold oc_plane;rewrite D1;lia).
    assert (Pq:(p/oc_out_w s<oc_out_h s)%nat).
    { apply Nat.Div0.div_lt_upper_bound;unfold oc_out_plane in P;rewrite Od in P;nia. }
    assert (Kq:((k mod oc_taps s)/oc_kernel_w s<oc_kernel_h s)%nat).
    { apply Nat.Div0.div_lt_upper_bound;pose proof (Nat.mod_upper_bound k (oc_taps s) ltac:(lia));rewrite Taps in *;nia. }
    rewrite (Nat.mod_small (p/oc_out_w s) (oc_out_h s)) by exact Pq.
    rewrite (Nat.div_small (p/oc_out_w s) (oc_out_h s)) by exact Pq.
    rewrite (Nat.mod_small ((k mod oc_taps s)/oc_kernel_w s) (oc_kernel_h s)) by exact Kq.
    rewrite (Nat.div_small ((k mod oc_taps s)/oc_kernel_w s) (oc_kernel_h s)) by exact Kq.
    unfold cs_zlocal2.
    rewrite ?Nat2Z.inj_add,?Nat2Z.inj_mul,?Nat2Z.inj_div,?Nat2Z.inj_mod;rewrite ?Nat2Z.inj_add,?Nat2Z.inj_mul,?Nat2Z.inj_div,?Nat2Z.inj_mod;rewrite ?Nat2Z.inj_add,?Nat2Z.inj_mul,?Nat2Z.inj_div,?Nat2Z.inj_mod;rewrite ?Nat2Z.inj_add,?Nat2Z.inj_mul,?Nat2Z.inj_div,?Nat2Z.inj_mod;lia.
  - unfold cs_zlocal3.
    rewrite ?Nat2Z.inj_add,?Nat2Z.inj_mul,?Nat2Z.inj_div,?Nat2Z.inj_mod;rewrite ?Nat2Z.inj_add,?Nat2Z.inj_mul,?Nat2Z.inj_div,?Nat2Z.inj_mod;rewrite ?Nat2Z.inj_add,?Nat2Z.inj_mul,?Nat2Z.inj_div,?Nat2Z.inj_mod;rewrite ?Nat2Z.inj_add,?Nat2Z.inj_mul,?Nat2Z.inj_div,?Nat2Z.inj_mod;lia.
Qed.
Lemma cs_zlocal_range : forall s (dims:nat) j t,oc_shape_facts s -> (dims=2%nat -> oc_depth s=1%nat /\ oc_kernel_d s=1%nat) ->
  0<=j<Z.of_nat (oc_out_plane s) -> 0<=t<Z.of_nat (oc_terms s) ->
  0<=cs_zlocal s dims j t<Z.of_nat (oc_in_channels s*oc_plane s).
Proof.
  intros s dims j t Shape Flat J T.
  replace j with (Z.of_nat (Z.to_nat j)) by lia;replace t with (Z.of_nat (Z.to_nat t)) by lia.
  rewrite cs_zlocal_index by (assumption||lia).
  pose proof (oc_input_index_bound s Shape (Z.to_nat j) (Z.to_nat t) ltac:(lia) ltac:(lia));lia.
Qed.

Lemma cs_fp32_fma_word_valid : forall a b c,floating_raw_valid Binary32 (fp32_fma_word a b c).
Proof.
  intros a b c;unfold fp32_fma_word.
  destruct (floating_compute_fma Binary32 NearestEven a b c) eqn:E;[eapply floating_compute_fma_valid;exact E|].
  unfold floating_raw_valid;cbn;lia.
Qed.

Section Event.
Variable syntax:warp_fold_syntax.
Variable ids:cs_ids.
Variable s:oc_shape.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Facts:cs_source_facts syntax ids s.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Let terms:=Z.of_nat (oc_terms s).
Let lout:=Z.of_nat (oc_out_plane s).
Let dims:=csi_dims ids.

Definition cs_event_step memory xview wview base wbase j t acc :=
  fp32_fma_word (tc_load_word cfg context memory wview (wbase+t))
    (tc_load_word cfg context memory xview (base+cs_zlocal s dims j t)) acc.
Definition cs_event_word memory xview wview base wbase j :=
  tc_zfold (cs_event_step memory xview wview base wbase j) 0 (Z.to_nat terms) 0.

(** The window constants the event reads from its environment. *)
Record cs_window_env (parent:runtime_environment) : Prop := {
  cwe_taps:parent (tid_kw (csi_base ids))=Some (ScalarBinding (Bits Index (Z.of_nat (oc_taps s))));
  cwe_plane:parent (tid_len (csi_base ids))=Some (ScalarBinding (Bits Index (Z.of_nat (oc_plane s))));
  cwe_kw:parent (csi_kernel_w ids)=Some (ScalarBinding (Bits Index (Z.of_nat (oc_kernel_w s))));
  cwe_ow:parent (csi_out_w ids)=Some (ScalarBinding (Bits Index (Z.of_nat (oc_out_w s))));
  cwe_sh:parent (csi_stride_h ids)=Some (ScalarBinding (Bits Index (Z.of_nat (oc_width s))));
  cwe_kh:dims=3%nat -> parent (csi_kernel_h ids)=Some (ScalarBinding (Bits Index (Z.of_nat (oc_kernel_h s))));
  cwe_oh:dims=3%nat -> parent (csi_out_h ids)=Some (ScalarBinding (Bits Index (Z.of_nat (oc_out_h s))));
  cwe_sd:dims=3%nat -> parent (csi_stride_d ids)=Some (ScalarBinding (Bits Index (Z.of_nat (oc_height s*oc_width s))))}.
Lemma cs_window_env_keep : forall first second,cs_window_env first -> tc_keeps first second -> cs_window_env second.
Proof. intros first second [A B C D E F G H] Keep;constructor;intros;apply Keep;auto. Qed.

(** The ordered fold binds its exact accumulator before executing the
    following region. This lemma shares the same dot proof for both final stores. *)
Theorem cs_event_fold_prefix : forall parent fuel memory after base wbase j xview wview tail,
  cs_window_env parent ->
  parent (wf_zero syntax)=Some (ScalarBinding (Bits Index 0)) ->
  parent (wf_one syntax)=Some (ScalarBinding (Bits Index 1)) ->
  parent (tid_terms (csi_base ids))=Some (ScalarBinding (Bits Index terms)) ->
  parent (tid_base (csi_base ids))=Some (ScalarBinding (Bits Index base)) ->
  parent (tid_wbase (csi_base ids))=Some (ScalarBinding (Bits Index wbase)) ->
  parent (wf_column syntax)=Some (ScalarBinding (Bits Index j)) ->
  (forall init,wf_initial syntax=[init] -> parent init=Some (FloatingBinding (FloatBits Binary32 0))) ->
  parent (tid_input (csi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  parent (tid_weight (csi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  0<=base -> 0<=wbase -> 0<=j<lout -> j<scalar_half Index64 Index ->
  base+Z.of_nat (oc_in_channels s*oc_plane s)<scalar_half Index64 Index -> wbase+terms<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit []
    (RegionDo (wf_fold_instruction syntax) tail) parent memory=Returned ([],after) ->
  exists remaining local,tc_keeps parent local /\
    local (wf_value syntax)=Some (tc_word_binding (cs_event_word memory xview wview base wbase j)) /\
    eval_region_in_context remaining Index64 cfg context YieldExit [] tail local memory=Returned ([],after).
Proof.
  intros parent fuel memory after base wbase j xview wview tail Window Hzero Hone Hterms Hbase Hwbase
    Hj Hinit Hx Hw B0 W0 J0 JBound AddressBound WeightBound Run.
  pose proof (oc_shape_validb_facts _ (csf_shape _ _ _ Facts)) as Shape.
  pose proof (oc_terms_positive s Shape) as Terms0;pose proof (oc_taps_positive s Shape) as Taps0.
  pose proof (oc_plane_positive s Shape) as Plane0;destruct (oc_out_positive s Shape) as [Od0 [Oh0 Ow0]].
  pose proof (ocs_kw _ Shape) as Kw;pose proof (ocs_kh _ Shape) as Kh.
  assert (T0:0<=terms) by (unfold terms;lia).
  assert (Lout0:lout<=Z.of_nat (oc_out_plane s)) by (unfold lout;lia).
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [local [state [_ [Fold After]]]]];clear Run.
  unfold wf_fold_instruction in Fold;rewrite (csf_count _ _ _ Facts) in Fold.
  assert (TermsRange:0<=terms<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
  destruct (warp_fold_unit_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ terms _ _ Hzero Hterms Hone TermsRange Fold)
    as [values [out [Initial [Typed [Loop Results]]]]];clear Fold.
  destruct (csf_initial _ _ _ Facts) as [init [Init _]].
  rewrite Init in Initial;cbn [lookup_bindings] in Initial;rewrite (Hinit init Init) in Initial;cbn [bind_execution] in Initial.
  injection Initial as <-.
  rewrite (csf_arguments _ _ _ Facts) in Loop.
  set (acc_id:=nth 0 (wf_arguments syntax) 0%nat) in Loop.
  match type of Loop with run_runtime_for _ _ _ ?body _ _ _ _ _=Returned _=>
    assert (BodyHyp:forall index acc returned next,0<=index<terms -> floating_raw_valid Binary32 acc ->
      body index [tc_word_binding acc] memory=Returned (returned,next) ->
      returned=[tc_word_binding (cs_event_step memory xview wview base wbase j index acc)] /\ next=memory) end.
  { intros index acc returned next IndexRange Valid Body.
    destruct (bind_runtime_values parent [wf_induction syntax;acc_id] [ScalarBinding (make_bits Index64 Index index);
      tc_word_binding acc]) as [env|r| |r|r] eqn:Bind;cbn [bind_execution] in Body;try discriminate.
    destruct (tc_bind_two _ _ _ _ _ _ Bind) as [Ht [Hacc Keep]].
    rewrite tc_index_value in Ht by (change (scalar_half Index64 Index) with 9223372036854775808;lia).
    pose proof (cs_window_env_keep _ _ Window Keep) as W.
    pose proof (cs_zlocal_range s dims j index Shape (csf_flat _ _ _ Facts) ltac:(unfold lout in J0;lia)
      ltac:(unfold terms in IndexRange;lia)) as Range.
    unfold cs_event_step,cs_zlocal in Range|-*.
    pose proof (csf_body _ _ _ Facts) as BodyEq;unfold cs_body_template,cs_window_template in BodyEq.
    destruct (csf_dims _ _ _ Facts) as [Two|Three].
    - assert (D2:dims=2%nat) by exact Two;rewrite Two in BodyEq;rewrite D2 in Range|-*;cbn [Nat.eqb] in BodyEq,Range|-*.
      destruct (cs_iteration2 cfg context ids Context syntax _ env memory _ returned next index acc _ _ _ _ _ base wbase j xview wview
        BodyEq (csf_yields _ _ _ Facts) Ht Hacc Valid
        (cwe_taps _ W) (cwe_plane _ W) (cwe_kw _ W) (cwe_ow _ W) (cwe_sh _ W) (Keep _ _ Hbase) (Keep _ _ Hwbase) (Keep _ _ Hj)
        (Keep _ _ Hx) (Keep _ _ Hw) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) B0 W0
        ltac:(change (scalar_half Index64 Index) with 9223372036854775808;unfold lout in J0;lia)
        ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
        ltac:(change (scalar_half Index64 Index) with 9223372036854775808;unfold terms in *;lia) Body) as [Returned Same].
      split;[rewrite Returned;reflexivity|exact Same].
    - assert (Hd:dims=3%nat) by exact Three;rewrite Three in BodyEq;rewrite Hd in Range|-*;cbn [Nat.eqb] in BodyEq,Range|-*.
      destruct (cs_iteration3 cfg context ids Context syntax _ env memory _ returned next index acc _ _ _ _ _ _ _ _ base wbase j
        xview wview BodyEq (csf_yields _ _ _ Facts) Ht Hacc Valid
        (cwe_taps _ W) (cwe_plane _ W) (cwe_kw _ W) (cwe_kh _ W Hd) (cwe_ow _ W) (cwe_oh _ W Hd) (cwe_sh _ W) (cwe_sd _ W Hd)
        (Keep _ _ Hbase) (Keep _ _ Hwbase) (Keep _ _ Hj) (Keep _ _ Hx) (Keep _ _ Hw)
        ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(nia) B0 W0
        ltac:(change (scalar_half Index64 Index) with 9223372036854775808;unfold lout in J0;lia)
        ltac:(change (scalar_half Index64 Index) with 9223372036854775808;lia)
        ltac:(change (scalar_half Index64 Index) with 9223372036854775808;unfold terms in *;lia) Body) as [Returned Same].
      split;[rewrite Returned;reflexivity|exact Same]. }
  assert (SeedValid:floating_raw_valid Binary32 0) by (unfold floating_raw_valid;cbn;lia).
  destruct (tc_unit_fold (floating_raw_valid Binary32) _ _ _ _ terms (cs_event_step memory xview wview base wbase j)
    memory 0 0 out state (fun index acc _=>cs_fp32_fma_word_valid _ _ _) BodyHyp SeedValid Loop) as [Out State].
  subst state;rewrite Z.sub_0_r in Out.
  rewrite (csf_results _ _ _ Facts) in Results;subst out.
  cbn [bind_runtime_values] in Results.
  destruct (bind_fresh parent (wf_value syntax) _) as [bound|r| |r|r] eqn:BindSum;cbn [bind_execution] in Results;try discriminate.
  injection Results as <-.
  pose proof (tc_fresh _ _ _ _ BindSum) as Hsum;pose proof (tc_keeps_fresh _ _ _ _ BindSum) as K1.
  exists f1,bound;repeat split;assumption.
Qed.

(** A successful publication writes just its chosen FP32 value at the checked index. *)
Lemma cs_store_after_index : forall actual env fuel memory after obase j oview word,
  tc_erase actual=ScalarInstruction (tid_outidx (csi_base ids)) (tc_index_op Add)
    [tid_obase (csi_base ids);wf_column syntax] ->
  wf_index syntax=tid_outidx (csi_base ids) ->
  env (tid_obase (csi_base ids))=Some (ScalarBinding (Bits Index obase)) ->
  env (wf_column syntax)=Some (ScalarBinding (Bits Index j)) ->
  env (wf_view syntax)=Some (FloatingMemrefBinding Binary32 oview) ->
  env (wf_value syntax)=Some (tc_word_binding word) ->
  view_element oview=Store32 -> view_offset oview=0 -> view_strides oview=[1] ->
  0<=obase -> 0<=j -> obase+j<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit []
    (RegionDo actual (RegionDo (wf_store syntax) (RegionEnd YieldExit []))) env memory=Returned ([],after) ->
  exists allocation,memory (view_allocation oview)=Some allocation /\
  after=subgroup_output_memory memory (view_allocation oview) allocation
    (write_bytes (allocation_cells allocation) (4*(obase+j)) (encode_integer (config_byte_order cfg) Store32 word)).
Proof using syntax ids cfg context Context.
  intros actual env fuel memory after obase j oview word Tail0 IndexIs Hobase Hj Hout Hsum Element Offset Strides O0 J0 OutputBound After.
  clear Facts dims terms lout s.
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  destruct (tc_erase_scalar_inv _ _ _ _ Tail0) as [o [-> [O Rs]]];cbn in O,Rs.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ After) as [f2 [e2 [m2 [_ [I Store]]]]];clear After.
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];clear I.
  cbn [lookup_scalars] in L;rewrite Hobase,Hj in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ Add) in V;[|exact O|cbn;tauto].
  rewrite Rs,tc_index_value in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;lia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hidx;pose proof (tc_keeps_fresh _ _ _ _ B) as K2;clear B.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Store) as [f3 [e3 [m3 [_ [I End]]]]];clear Store.
  destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [_ ->];clear End.
  unfold wf_store,eval_instruction_in_context in I;rewrite Context in I;cbn [bind_execution] in I.
  unfold lookup_runtime_view in I;rewrite (K2 _ _ Hout) in I;cbn [bind_execution] in I.
  unfold lookup_binding in I;rewrite (K2 _ _ Hsum) in I;cbn [bind_execution] in I.
  rewrite IndexIs in I;cbn [lookup_scalars] in I;rewrite Hidx in I;cbn [bind_execution] in I.
  unfold tc_word_binding in I;cbn [bind_execution] in I.
  match type of I with context[eval_runtime_memref_store ?a ?b ?c ?d ?e ?f ?g]=>
    destruct (eval_runtime_memref_store a b c d e f g) as [written|r| |r|r] eqn:Written end;
    cbn [bind_execution] in I;try discriminate.
  injection I as _ <-.
  destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Element Offset Strides Written)
    as [raw [allocation [Binding [Range [Present Final]]]]].
  injection Binding as <-.
  exists allocation;split;[exact Present|rewrite Final;reflexivity].
Qed.

Theorem cs_event_store : forall parent fuel memory after base wbase obase j xview wview oview,
  cs_window_env parent ->
  parent (wf_zero syntax)=Some (ScalarBinding (Bits Index 0)) -> parent (wf_one syntax)=Some (ScalarBinding (Bits Index 1)) ->
  parent (tid_terms (csi_base ids))=Some (ScalarBinding (Bits Index terms)) ->
  parent (tid_base (csi_base ids))=Some (ScalarBinding (Bits Index base)) ->
  parent (tid_wbase (csi_base ids))=Some (ScalarBinding (Bits Index wbase)) ->
  parent (tid_obase (csi_base ids))=Some (ScalarBinding (Bits Index obase)) ->
  parent (wf_column syntax)=Some (ScalarBinding (Bits Index j)) ->
  (forall init,wf_initial syntax=[init] -> parent init=Some (FloatingBinding (FloatBits Binary32 0))) ->
  parent (tid_input (csi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  parent (tid_weight (csi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  parent (wf_view syntax)=Some (FloatingMemrefBinding Binary32 oview) ->
  view_element oview=Store32 -> view_offset oview=0 -> view_strides oview=[1] ->
  0<=base -> 0<=wbase -> 0<=obase -> 0<=j<lout ->
  base+Z.of_nat (oc_in_channels s*oc_plane s)<scalar_half Index64 Index -> wbase+terms<scalar_half Index64 Index ->
  obase+j<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (wf_column_region syntax) parent memory=Returned ([],after) ->
  exists allocation,memory (view_allocation oview)=Some allocation /\
  after=subgroup_output_memory memory (view_allocation oview) allocation
    (write_bytes (allocation_cells allocation) (4*(obase+j))
      (encode_integer (config_byte_order cfg) Store32 (cs_event_word memory xview wview base wbase j))).
Proof.
  intros parent fuel memory after base wbase obase j xview wview oview Window Hzero Hone Hterms Hbase Hwbase
    Hobase Hj Hinit Hx Hw Hout Element Offset Strides B0 W0 O0 J0 AddressBound WeightBound OutputBound Run.
  unfold wf_column_region in Run;rewrite (csf_column _ _ _ Facts) in Run;cbn [fold_right] in Run.
  destruct (cs_event_fold_prefix parent fuel memory after base wbase j xview wview (wf_after_fold syntax)
    Window Hzero Hone Hterms Hbase Hwbase Hj Hinit Hx Hw B0 W0 J0 ltac:(lia) AddressBound WeightBound Run)
    as [f1 [bound [K1 [Hsum After]]]].
  unfold wf_after_fold in After.
  pose proof (csf_tail _ _ _ Facts) as Tail.
  destruct (wf_tail syntax) as [|tail0 [|]];cbn [map] in Tail;try discriminate.
  injection Tail as Tail0.
  cbn [fold_right] in After.
  eapply cs_store_after_index;[exact Tail0|exact (csf_index _ _ _ Facts)|exact (K1 _ _ Hobase)|exact (K1 _ _ Hj)|
    exact (K1 _ _ Hout)|exact Hsum|exact Element|exact Offset|exact Strides|exact O0|lia|exact OutputBound|exact After].
Qed.
End Event.
