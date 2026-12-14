(** The scalar guarded store at the end of one phase convolution event. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
  RuntimeStructured StructuredIR FloatingBits FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref Tf32ConvContraction.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldFoldRun.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceEvent.
From Kcert.Analyses.transpose Require Import PhaseGatherIndex PhaseGatherSource PhaseGatherExecution.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord ScalarEpilogueSource.
From Kcert.Analyses.tf32mma Require Import Tf32SourceIteration.
From Kcert.Spec.ir Require Import Structured FloatingCompute.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Analyses.integer Require Import I32SubgroupEpilogue.
From Kcert.Analyses.tf32conv Require Import Tf32ConvIteration Tf32ConvShape Tf32ConvWindow Tf32ConvBody Tf32ConvInterleaveTemplate Tf32ConvInterleaveCropIndex Tf32ConvTemplate Tf32ConvFacts Tf32ConvEvent Tf32ConvEpilogueTemplate
  Tf32ConvEpilogueEvent Tf32ConvInterleaveIndex Tf32ConvInterleaveEvent Tf32ConvInterleaveCrop
  Tf32ConvInterleaveKernel WgmmaPhaseStoreRecipe.
From Kcert.Analyses.wgmma Require Import WgmmaConvPhaseLayout.
Import ListNotations.
Local Open Scope Z_scope.

Lemma wci_finish_run syntax sink m s cfg ctx fuel env mem after rows r j :
  wci_sink_checkb syntax sink m=true -> wci_map_validb s m=true -> wci_room s m rows ->
  0<=r<rows -> 0<=j<Z.of_nat (tg_out_plane s) ->
  check_execution_context Index64 ctx=Returned tt ->
  let i:=r*Z.of_nat (tg_out_plane s)+j in
  env (wf_index syntax)=Some (ScalarBinding (Bits Index i)) ->
  (forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<9223372036854775808 ->
    env id=Some (ScalarBinding (Bits Index v))) ->
  eval_region_in_context fuel Index64 cfg ctx YieldExit [] (wci_finish syntax sink) env mem=Returned ([],after) ->
  match wci_store m r j with
  | None => after=mem
  | Some addr => exists f local, tc_keeps env local /\ local (wci_address_id sink)=Some (ScalarBinding (Bits Index addr)) /\
      eval_region_in_context f Index64 cfg ctx YieldExit []
        (RegionDo (StoreInstruction (wf_view syntax) (wf_value syntax) [wci_address_id sink]) (RegionEnd YieldExit []))
        local mem=Returned ([],after) end.
Proof.
  intros Check V Room R J Context i Id Constants Run. unfold wci_sink_checkb in Check.
  destruct (pg_indices _ _ _) as [t|] eqn:Indices;[|discriminate].
  repeat rewrite andb_true_iff in Check. destruct Check as [[[[[Hy H] Wx] W] Ai] Guards].
  apply wci_exprb_sound in Hy,H,Wx,W,Ai. apply tc_instructions_equalb_spec in Guards.
  assert (Bound:0<=i<wci_capacity m).
  { destruct Room as [D _]. unfold i. split;[nia|].
    apply Z.lt_le_trans with (rows*Z.of_nat (tg_out_plane s));[apply tgi_step_lt;lia|exact D]. }
  assert (Models:pg_models (wci_capacity m-1) i (pg_initial (wf_root syntax) (wf_index syntax)) env).
  { intros id e; unfold pg_initial,pg_set. destruct (Nat.eqb_spec id (wf_index syntax)) as [->|N].
    - intros [= <-];cbn [pg_eval pg_bound];auto with zarith.
    - destruct (tc_root_constant _ _ _) as [v|] eqn:E;[|discriminate].
      destruct ((_ <=? _) && (_ <? _)) eqn:B;[|discriminate]. intros [= <-].
      apply andb_true_iff in B as [L U];apply Z.leb_le in L;apply Z.ltb_lt in U.
      cbn [pg_eval pg_bound]. split;[apply Constants;[unfold tc_constant_is;rewrite E;apply Z.eqb_refl|exact (conj L U)]|lia]. }
  unfold wci_finish in Run.
  destruct (pg_indices_run cfg ctx Context _ _ _ _ _ _ _ _ _ _ _ Indices Models Run) as [f [local [Keep [Eval G]]]].
  pose proof (proj1 (Eval _ _ Hy)) as OH. pose proof (proj1 (Eval _ _ H)) as HH.
  pose proof (proj1 (Eval _ _ Wx)) as OW. pose proof (proj1 (Eval _ _ W)) as WW.
  pose proof (proj1 (Eval _ _ Ai)) as Address. cbn [pg_eval] in HH,WW.
  destruct (wci_guards sink) as [|g0 [|g1 [|g2 [|extra rest]]]];try discriminate.
  cbn [wci_guards_pattern map crop_op crop_id crop_arg nth] in Guards,OH,HH,OW,WW,G.
  injection Guards as E0 E1 E2. cbn [fold_right] in G. clear Run;rename G into Run.
  crop_bool E0 crop_lt_value; crop_bool E1 crop_lt_value; crop_bool E2 crop_and_value.
  pose proof (wci_expr_address _ _ _ _ _ V Room R J) as Map. fold i in Map. rewrite <-Map.
  match type of Run with eval_region_in_context ?f _ _ _ _ _ (RegionDo (IfInstruction ?cond _ _ ?yes _) _) ?e _=_ =>
    pose proof (crop_branch_run cfg ctx f e mem after cond yes
      ((pg_eval i (wci_h m) <? wci_height m) && (pg_eval i (wci_w m) <? wci_width m))
      Context ltac:(tgi_lookup) Run) as Branch end.
  destruct (_ && _);[|exact Branch]. destruct Branch as [f' Body].
  match type of Body with eval_region_in_context _ _ _ _ _ _ _ ?last _ = _ => exists f',last end.
  split;[intros id v Known;tgi_lookup|split;[tgi_lookup|exact Body]].
Qed.

Theorem tg_source_store_with_sink syntax ids s cfg context epilogue finish address (room : Z -> Prop) destination :
  tge_source_facts syntax ids s epilogue ->
  (forall fuel env mem after rows r j,
    room rows -> 0<=r<rows -> 0<=j<Z.of_nat (tg_out_plane s) ->
    check_execution_context Index64 context=Returned tt ->
    env (wf_index syntax)=Some (ScalarBinding (Bits Index (r*Z.of_nat (tg_out_plane s)+j))) ->
    (forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<9223372036854775808 ->
      env id=Some (ScalarBinding (Bits Index v))) ->
    eval_region_in_context fuel Index64 cfg context YieldExit [] (finish syntax) env mem=Returned ([],after) ->
    match address r j with
    | None=>after=mem
    | Some addr=>exists f local,tc_keeps env local /\
      local destination=Some (ScalarBinding (Bits Index addr)) /\
      eval_region_in_context f Index64 cfg context YieldExit []
        (RegionDo (StoreInstruction (wf_view syntax) (wf_value syntax) [destination]) (RegionEnd YieldExit []))
        local mem=Returned ([],after) end) ->
  tg_scatter_event syntax ids s cfg context epilogue
    address (fun t => wf_column_with t (wf_after_fold_with t (finish t))) room.
Proof.
  intros Facts FinishRun rows parent fuel memory after base wbase obase r j xview wview oview
    Room Row Obase Context Constant Constants Hzero Hone Hterms Hbase Hwbase Hobase Hj Hr Hch Hinit Hx Hw Hout
    Element Offset Strides Literals Views B0 W0 O0 J0 R0 AddressBound WeightBound OutputBound PlaneBound LoutBound OcBound Run.
  set (ch:=r mod Z.of_nat (tg_out_channels s)) in *.
  assert (CH0:0<=ch<scalar_half Index64 Index).
  { unfold ch. pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ (tgef_conv _ _ _ _ Facts))) as Shape.
    pose proof (tgs_oc _ Shape) as Oc. pose proof (Z.mod_pos_bound r (Z.of_nat (tg_out_channels s)) ltac:(lia));lia. }
  pose proof (tgef_conv _ _ _ _ Facts) as FP.
  assert (IndexIs:wf_index syntax=tid_outidx (tgi_base ids)) by exact (tgf_index _ _ _ FP).
  destruct (tgi_event_fold syntax ids s cfg context FP Context (finish syntax) parent fuel memory after base wbase j xview wview Constant Constants Hzero Hone Hterms
    Hbase Hwbase Hj Hinit Hx Hw B0 W0 J0 AddressBound WeightBound PlaneBound LoutBound Run)
    as [f1 [e1 [K1 [Fresh [Dot After]]]]].
  set (word:=tg_event_chain ids s cfg context memory xview wview base wbase j) in *.
  destruct (tgef_tail _ _ _ _ Facts) as [last [Tail Erased]].
  unfold wf_after_fold_with in After;rewrite Tail,fold_right_app in After;cbn [fold_right] in After.
  destruct (tgef_scope _ _ _ _ Facts) as [scope' Scope].
  set (root:=wf_root syntax) in *.
  set (fixed:=tge_fixed_values syntax ids r j ch).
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
  assert (Loads0:ep_loads_valid cfg context memory e1 (tge_event_load cfg context parent memory) (ep_tail_views epilogue)).
  { intros view Member;destruct (Views view Member) as [descriptor Known];exists descriptor;split;[apply K1,Known|].
    intros k;unfold tge_event_load;rewrite Known;reflexivity. }
  assert (Output0:ep_output_valid (tge_base ids) (wf_column syntax) e1 output).
  { exists obase,j;repeat split;try (apply K1;assumption);change (scalar_half Index64 Index) with 9223372036854775808 in *;try lia. }
  destruct (ep_tail_agree cfg context root (tge_base ids) (wf_column syntax) (tge_fixed syntax ids) (tge_event_load cfg context parent memory)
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

  assert (Known:e3 (wf_index syntax)=Some (ScalarBinding (Bits Index (r*Z.of_nat (tg_out_plane s)+j)))).
  { rewrite IndexIs,<-Obase;exact Hidx. }
  pose proof (FinishRun _ e3 memory after rows r j Room Row J0 Context Known
    (fun id z C Range=>K3 _ _ (K2 _ _ (K1 _ _ (Constant id z C Range)))) Store) as Finish.
  destruct (address r j) as [addr|];[|exact Finish].
  destruct Finish as [f4 [local [Keep [Addr FinalStore]]]].
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ FinalStore) as [f5 [e4 [m4 [_ [I4 End]]]]].
  destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [_ ->].
  unfold eval_instruction_in_context in I4;rewrite Context in I4;cbn [bind_execution] in I4.
  unfold lookup_runtime_view in I4;rewrite (Keep _ _ (K3 _ _ (K2 _ _ (K1 _ _ Hout)))) in I4;cbn [bind_execution] in I4.
  unfold lookup_binding in I4;rewrite (Keep _ _ (K3 _ _ Value)) in I4;cbn [bind_execution] in I4.
  cbn [lookup_scalars] in I4;rewrite Addr in I4;cbn [bind_execution] in I4.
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

Theorem wci_source_store syntax ids s cfg context epilogue sink m :
  tge_source_facts syntax ids s epilogue ->
  wci_sink_checkb syntax sink m=true -> wci_map_validb s m=true ->
  tg_scatter_event syntax ids s cfg context epilogue
    (wci_store m) (wci_column sink) (wci_room s m).
Proof.
  intros Facts Checked Valid. unfold wci_column.
  apply (tg_source_store_with_sink _ _ _ _ _ _ _ _ _ (wci_address_id sink));[exact Facts|].
  intros. eapply wci_finish_run; eassumption.
Qed.
