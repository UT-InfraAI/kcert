(** One output event of the generalized TF32 convolution source with a general epilogue: the
    column region computes the declared TF32 chain of the inside terms, runs the checked epilogue
    ([ep_tail_agree]) and stores the epilogue's word ([ep_word]) at [obase + j]. The fold uses
    the facts of the bias-free projection (Tf32ConvEpilogueTemplate.v). This follows
    analyses/tf32phase/Tf32PhaseEpilogueEvent.v. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldFoldRun.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourceEvent.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvFacts Tf32ConvIteration Tf32ConvShape Tf32ConvWindow
 Tf32ConvBody Tf32ConvEvent Tf32ConvTermFold Tf32ConvEpilogueTemplate.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord ScalarEpilogueSource.
Import ListNotations.
Open Scope Z_scope.

Record tge_source_facts syntax ids s epilogue : Prop := {
  tgef_conv:tg_source_facts (tge_projection syntax ids) ids s;
  tgef_no_bias:tg_bias s=false;
  tgef_tail:exists last,wf_tail syntax=epilogue++[last] /\
    tc_erase last=ep_output_index (tge_base ids) (wf_column syntax) (tge_out_index ids);
  tgef_scope:exists scope',
    ep_tail_scope (wf_root syntax) (tge_base ids) (wf_column syntax) (tge_fixed syntax ids) (tge_initial_scope syntax) epilogue=
    Some scope';
  tgef_value:ep_tail_value epilogue=Some (wf_value syntax);
  tgef_literals:forall id,ep_literalb (wf_root syntax) id=true -> ~In id (tge_dot syntax::tge_fixed syntax ids)}.

Theorem tge_source_checkb_sound : forall syntax ids s epilogue,
  tge_epilogue syntax ids=Some epilogue -> tge_source_checkb syntax ids s epilogue=true ->
  tge_source_facts syntax ids s epilogue.
Proof.
  intros syntax ids s epilogue Epilogue Checked;unfold tge_source_checkb in Checked.
  repeat rewrite Bool.andb_true_iff in Checked.
  destruct Checked as [[[[[[Conv NoBias] Nonempty] Scope] Value] Literals] Distinct].
  constructor.
  - exact (tg_source_checkb_sound _ _ _ Conv).
  - apply Bool.negb_true_iff;exact NoBias.
  - exact (ep_split_tail_decomposition _ _ _ _ _ Epilogue).
  - destruct (ep_tail_scope _ _ _ _ _ _) as [scope'|];[exists scope';reflexivity|discriminate].
  - destruct (ep_tail_value epilogue) as [value|];[apply Nat.eqb_eq in Value;rewrite Value;reflexivity|discriminate].
  - intros id Literal Member;rewrite forallb_forall in Literals.
    specialize (Literals id Member);rewrite Literal in Literals;discriminate.
Qed.

Section Event.
Variable syntax:warp_fold_syntax.
Variable ids:tg_ids.
Variable s:tg_shape.
Variable epilogue:list structured_instruction.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Facts:tge_source_facts syntax ids s epilogue.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Let terms:=Z.of_nat (tg_terms s).
Let lout:=Z.of_nat (tg_out_plane s).
Let P:=tge_projection syntax ids.

(** The fold: the column region binds the declared chain to the fold result and continues with the tail. *)
Lemma tge_event_fold : forall parent fuel memory after base wbase j xview wview,
  (forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<9223372036854775808 ->
    parent id=Some (ScalarBinding (Bits Index v))) ->
  tc_word_constants (tgi_base ids) parent ->
  parent (wf_zero syntax)=Some (ScalarBinding (Bits Index 0)) -> parent (wf_one syntax)=Some (ScalarBinding (Bits Index 1)) ->
  parent (tid_terms (tgi_base ids))=Some (ScalarBinding (Bits Index terms)) ->
  parent (tid_base (tgi_base ids))=Some (ScalarBinding (Bits Index base)) ->
  parent (tid_wbase (tgi_base ids))=Some (ScalarBinding (Bits Index wbase)) ->
  parent (wf_column syntax)=Some (ScalarBinding (Bits Index j)) ->
  (forall init,wf_initial syntax=[init] -> parent init=Some (FloatingBinding (FloatBits Binary32 0))) ->
  parent (tid_input (tgi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  parent (tid_weight (tgi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  0<=base -> 0<=wbase -> 0<=j<lout ->
  base+Z.of_nat (tg_in_channels s*tg_plane s)<scalar_half Index64 Index ->
  wbase+Z.of_nat (tg_out_channels s*tg_terms s)<scalar_half Index64 Index ->
  4*Z.of_nat (tg_plane s)<scalar_half Index64 Index -> lout<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (wf_column_region syntax) parent memory=Returned ([],after) ->
  exists rest local,tc_keeps parent local /\ parent (tge_dot syntax)=None /\
    local (tge_dot syntax)=Some (tc_word_binding (tg_event_chain ids s cfg context memory xview wview base wbase j)) /\
    eval_region_in_context rest Index64 cfg context YieldExit [] (wf_after_fold syntax) local memory=Returned ([],after).
Proof.
  intros parent fuel memory after base wbase j xview wview Constant Constants Hzero Hone Hterms
    Hbase Hwbase Hj Hinit Hx Hw B0 W0 J0 AddressBound WeightBound PlaneBound LoutBound Run.
  pose proof (tgef_conv _ _ _ _ Facts) as FP.
  assert (Column:wf_column_prefix syntax=[]) by exact (tgf_column _ _ _ FP).
  unfold wf_column_region in Run; rewrite Column in Run; cbn [fold_right] in Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [local [state [_ [Fold After]]]]].
  destruct (tg_term_loop P ids s cfg context FP Context parent f1 memory local state base wbase j xview wview
    Constant Constants Hzero Hone Hterms Hbase Hwbase Hj Hinit Hx Hw B0 W0 J0 AddressBound WeightBound
    PlaneBound LoutBound Fold) as [Keeps [Fresh [Dot ->]]].
  exists f1,local; auto.
Qed.

(** The epilogue's loads read the parent's views. *)
Definition tge_event_load (parent:runtime_environment) memory : nat->nat->option Z :=
  fun view n=>match parent view with
    | Some (FloatingMemrefBinding Binary32 descriptor)=>Some (tc_load_word cfg context memory descriptor (Z.of_nat n))
    | _=>None end.
(** The fixed indices of output [(r, j)] with channel [ch]. *)
Definition tge_fixed_values r j ch : list (nat*nat) :=
  [(wf_column syntax,Z.to_nat j);(wf_row syntax,Z.to_nat r);(tid_channel (tgi_base ids),Z.to_nat ch)].

Theorem tge_event_store : forall parent fuel memory after base wbase obase r j ch xview wview oview,
  (forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<9223372036854775808 ->
    parent id=Some (ScalarBinding (Bits Index v))) ->
  tc_word_constants (tgi_base ids) parent ->
  parent (wf_zero syntax)=Some (ScalarBinding (Bits Index 0)) -> parent (wf_one syntax)=Some (ScalarBinding (Bits Index 1)) ->
  parent (tid_terms (tgi_base ids))=Some (ScalarBinding (Bits Index terms)) ->
  parent (tid_base (tgi_base ids))=Some (ScalarBinding (Bits Index base)) ->
  parent (tid_wbase (tgi_base ids))=Some (ScalarBinding (Bits Index wbase)) ->
  parent (tid_obase (tgi_base ids))=Some (ScalarBinding (Bits Index obase)) ->
  parent (wf_column syntax)=Some (ScalarBinding (Bits Index j)) ->
  parent (wf_row syntax)=Some (ScalarBinding (Bits Index r)) ->
  parent (tid_channel (tgi_base ids))=Some (ScalarBinding (Bits Index ch)) ->
  (forall init,wf_initial syntax=[init] -> parent init=Some (FloatingBinding (FloatBits Binary32 0))) ->
  parent (tid_input (tgi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  parent (tid_weight (tgi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  parent (wf_view syntax)=Some (FloatingMemrefBinding Binary32 oview) ->
  view_element oview=Store32 -> view_offset oview=0 -> view_strides oview=[1] ->
  ep_root_literals_bound (wf_root syntax) parent ->
  (forall view,In view (ep_tail_views epilogue) -> exists descriptor,parent view=Some (FloatingMemrefBinding Binary32 descriptor)) ->
  0<=base -> 0<=wbase -> 0<=obase -> 0<=j<lout -> 0<=r<scalar_half Index64 Index -> 0<=ch<scalar_half Index64 Index ->
  base+Z.of_nat (tg_in_channels s*tg_plane s)<scalar_half Index64 Index ->
  wbase+Z.of_nat (tg_out_channels s*tg_terms s)<scalar_half Index64 Index ->
  obase+j<scalar_half Index64 Index -> 4*Z.of_nat (tg_plane s)<scalar_half Index64 Index -> lout<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (wf_column_region syntax) parent memory=Returned ([],after) ->
  exists allocation,memory (view_allocation oview)=Some allocation /\
  after=subgroup_output_memory memory (view_allocation oview) allocation
    (write_bytes (allocation_cells allocation) (4*(obase+j))
      (encode_integer (config_byte_order cfg) Store32
        (ep_word (config_hardware cfg) (wf_root syntax) epilogue (tge_dot syntax) (tge_fixed_values r j ch) (Z.to_nat (obase+j))
          (tge_event_load parent memory) (tg_event_chain ids s cfg context memory xview wview base wbase j)))).
Proof.
  intros parent fuel memory after base wbase obase r j ch xview wview oview Constant Constants Hzero Hone Hterms
    Hbase Hwbase Hobase Hj Hr Hch Hinit Hx Hw Hout Element Offset Strides Literals Views B0 W0 O0 J0 R0 CH0
    AddressBound WeightBound OutputBound PlaneBound LoutBound Run.
  pose proof (tgef_conv _ _ _ _ Facts) as FP.
  assert (IndexIs:wf_index syntax=tid_outidx (tgi_base ids)) by exact (tgf_index _ _ _ FP).
  destruct (tge_event_fold parent fuel memory after base wbase j xview wview Constant Constants Hzero Hone Hterms
    Hbase Hwbase Hj Hinit Hx Hw B0 W0 J0 AddressBound WeightBound PlaneBound LoutBound Run)
    as [f1 [e1 [K1 [Fresh [Dot After]]]]].
  set (word:=tg_event_chain ids s cfg context memory xview wview base wbase j) in *.
  destruct (tgef_tail _ _ _ _ Facts) as [last [Tail Erased]].
  unfold wf_after_fold in After;rewrite Tail,fold_right_app in After;cbn [fold_right] in After.
  destruct (tgef_scope _ _ _ _ Facts) as [scope' Scope].
  set (root:=wf_root syntax) in *.
  set (fixed:=tge_fixed_values r j ch).
  set (output:=Z.to_nat (obase+j)).
  set (genv0:=ep_initial root (tge_dot syntax) fixed word).
  (* every fixed index is bound in the parent to the value [fixed] gives it *)
  assert (FixedParent:forall id v,In (id,v) fixed -> parent id=Some (ScalarBinding (Bits Index (Z.of_nat v))) /\
    Z.of_nat v<scalar_half Index64 Index).
  { intros id v M;unfold fixed,tge_fixed_values in M;cbn [In] in M.
    destruct M as [E|[E|[E|[]]]];injection E as <- <-;rewrite Z2Nat.id by lia;split;
      first [assumption|lia]. }
  assert (FixedIds:map fst fixed=tge_fixed syntax ids) by reflexivity.
  assert (Agree0:ep_agree root (tge_fixed syntax ids) (tge_initial_scope syntax) e1 genv0).
  { intros id S;unfold ep_in_scope,tge_initial_scope in S;cbn [eps_floats eps_conditions eps_indices In] in S.
    unfold genv0,ep_initial,ep_update.
    destruct S as [[E|[]]|[[]|[[]|[F|L]]]].
    - subst id;rewrite Nat.eqb_refl;exists (tc_word_binding word);split;[exact Dot|reflexivity].
    - (* a fixed index *)
      destruct (Nat.eqb_spec id (tge_dot syntax)) as [->|_].
      { exfalso;rewrite <-FixedIds in F;apply in_map_iff in F as [[x v] [E M]];cbn in E;subst x.
        destruct (FixedParent _ _ M) as [B _];rewrite B in Fresh;discriminate. }
      destruct (ep_bind_fixed_spec fixed (ep_root_environment root) id) as [[v [M B]]|[N _]];
        [|rewrite FixedIds in N;contradiction].
      rewrite B;destruct (FixedParent _ _ M) as [P' Bound'].
      exists (ScalarBinding (Bits Index (Z.of_nat v)));split;[apply K1,P'|].
      unfold ep_index_binding;rewrite tc_index_value by lia;reflexivity.
    - (* a root literal *)
      pose proof (tgef_literals _ _ _ _ Facts id L) as NotFixed.
      destruct (Nat.eqb_spec id (tge_dot syntax)) as [E|_];[exfalso;apply NotFixed;left;symmetry;exact E|].
      destruct (ep_bind_fixed_spec fixed (ep_root_environment root) id) as [[v [M B]]|[N B]].
      { exfalso;apply NotFixed;right;rewrite <-FixedIds;apply in_map_iff;exists (id,v);split;[reflexivity|exact M]. }
      rewrite B;destruct (Literals id L) as [b [P' G]];exists b;split;[apply K1,P'|exact G]. }
  assert (Indices0:ep_indices_valid (tge_fixed syntax ids) (tge_initial_scope syntax) e1).
  { intros id [[]|F];rewrite <-FixedIds in F;apply in_map_iff in F as [[x v] [E M]];cbn in E;subst x.
    destruct (FixedParent _ _ M) as [B _];exists (Z.of_nat v);split;[apply K1,B|lia]. }
  assert (Loads0:ep_loads_valid cfg context memory e1 (tge_event_load parent memory) (ep_tail_views epilogue)).
  { intros view Member;destruct (Views view Member) as [descriptor Known];exists descriptor;split;[apply K1,Known|].
    intros m;unfold tge_event_load;rewrite Known;reflexivity. }
  assert (Output0:ep_output_valid (tge_base ids) (wf_column syntax) e1 output).
  { exists obase,j;repeat split;try (apply K1;assumption);change (scalar_half Index64 Index) with 9223372036854775808 in *;try lia. }
  destruct (ep_tail_agree cfg context root (tge_base ids) (wf_column syntax) (tge_fixed syntax ids) (tge_event_load parent memory)
    output epilogue (tge_initial_scope syntax) scope' e1 genv0 f1 memory _ [] after Context Scope Agree0 Indices0 Loads0 Output0 After)
    as [f2 [e2 [genv' [GeRun [K2 [AgreeEnd Remaining]]]]]].
  destruct (AgreeEnd (wf_value syntax)) as [b [Value GValue]].
  { left;exact (ep_value_in_scope _ _ _ _ _ _ _ _ Scope (tgef_value _ _ _ _ Facts)). }
  destruct (tc_erase_scalar_inv _ _ _ _ Erased) as [o [-> [O Rs]]];cbn in O,Rs.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Remaining) as [f3 [e3 [m3 [_ [I Store]]]]].
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]].
  cbn [lookup_scalars] in L;unfold tge_base in L;rewrite (K2 _ _ (K1 _ _ Hobase)),(K2 _ _ (K1 _ _ Hj)) in L;cbn [bind_execution] in L;
    injection L as <-.
  apply (tc_eval_binary _ _ Add) in V;[|exact O|cbn;tauto].
  rewrite Rs,tc_index_value in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808 in *;lia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hidx;pose proof (tc_keeps_fresh _ _ _ _ B) as K3;unfold tge_out_index in Hidx.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Store) as [f4 [e4 [m4 [_ [I4 End]]]]].
  destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [_ ->].
  unfold wf_store,eval_instruction_in_context in I4;rewrite Context in I4;cbn [bind_execution] in I4.
  unfold lookup_runtime_view in I4;rewrite (K3 _ _ (K2 _ _ (K1 _ _ Hout))) in I4;cbn [bind_execution] in I4.
  unfold lookup_binding in I4;rewrite (K3 _ _ Value) in I4;cbn [bind_execution] in I4.
  rewrite IndexIs in I4;cbn [lookup_scalars] in I4;rewrite Hidx in I4;cbn [bind_execution] in I4.
  destruct b as [sv|mv|fv|fmt mv];cbn [bind_execution] in I4;try discriminate;
  match type of I4 with context[eval_runtime_memref_store ?a ?b ?c ?d ?e ?f ?g]=>
    destruct (eval_runtime_memref_store a b c d e f g) as [written|x| |x|x] eqn:Written end;
    cbn [bind_execution] in I4;try discriminate;
  injection I4 as _ <-;
  destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Element Offset Strides Written)
    as [raw [allocation [Binding [Range [Present Final]]]]];try discriminate.
  injection Binding as ->.
  exists allocation;split;[exact Present|rewrite Final].
  unfold ep_word;rewrite (tgef_value _ _ _ _ Facts).
  fold genv0;rewrite GeRun,GValue;reflexivity.
Qed.

End Event.
