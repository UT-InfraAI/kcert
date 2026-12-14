(** One output event of the TF32 phase-convolution source with a general
    epilogue: the column region computes the declared TF32 chain of the
    present terms, runs the checked epilogue ([ep_tail_agree]) and stores the
    epilogue's word ([ep_word]) at [obase + j]. The fold uses the facts of the
    projection (Tf32PhaseEpilogueTemplate.v). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldFoldRun.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourceEvent
  Tf32SourcePrefix.
From Kcert.Analyses.prefix Require Import PurePrefix.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvEvent.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate Tf32PhaseFacts Tf32PhaseIteration Tf32PhaseShape Tf32PhaseWindow
 Tf32PhaseBody Tf32PhaseEvent Tf32PhaseEpilogueTemplate.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord ScalarEpilogueSource.
Import ListNotations.
Open Scope Z_scope.

Record tqe_source_facts syntax ids s epilogue : Prop := {
  tqef_phase:tq_source_facts (tqe_projection syntax ids) ids s;
  tqef_tail:exists last,wf_tail syntax=epilogue++[last] /\
    tc_erase last=ep_output_index (tqe_base ids) (wf_column syntax) (tqe_out_index ids);
  tqef_scope:exists scope',
    ep_tail_scope (wf_root syntax) (tqe_base ids) (wf_column syntax) (tqe_fixed syntax ids) (tqe_initial_scope syntax) epilogue=
    Some scope';
  tqef_value:ep_tail_value epilogue=Some (wf_value syntax);
  tqef_literals:forall id,ep_literalb (wf_root syntax) id=true -> ~In id (tqe_dot syntax::tqe_fixed syntax ids)}.

Theorem tqe_source_checkb_sound : forall syntax ids s epilogue,
  tqe_epilogue syntax ids=Some epilogue -> tqe_source_checkb syntax ids s epilogue=true ->
  tqe_source_facts syntax ids s epilogue.
Proof.
  intros syntax ids s epilogue Epilogue Checked;unfold tqe_source_checkb in Checked.
  repeat rewrite Bool.andb_true_iff in Checked.
  destruct Checked as [[[[[Phase Nonempty] Scope] Value] Literals] Distinct].
  constructor.
  - exact (tq_source_checkb_sound _ _ _ Phase).
  - exact (ep_split_tail_decomposition _ _ _ _ _ Epilogue).
  - destruct (ep_tail_scope _ _ _ _ _ _) as [scope'|];[exists scope';reflexivity|discriminate].
  - destruct (ep_tail_value epilogue) as [value|];[apply Nat.eqb_eq in Value;rewrite Value;reflexivity|discriminate].
  - intros id Literal Member;rewrite forallb_forall in Literals.
    specialize (Literals id Member);rewrite Literal in Literals;discriminate.
Qed.

(** The row prefix also binds the channel [r mod OC]. *)
Theorem tc_row_prefix_channel : forall syntax ids context entered rowenv r oc bstride terms lout,
  check_execution_context Index64 context=Returned tt ->
  map tc_erase (wf_row_prefix syntax)=tc_row_template syntax ids ->
  entered (wf_row syntax)=Some (ScalarBinding (Bits Index r)) ->
  entered (tid_oc ids)=Some (ScalarBinding (Bits Index oc)) -> entered (tid_bstride ids)=Some (ScalarBinding (Bits Index bstride)) ->
  entered (tid_terms ids)=Some (ScalarBinding (Bits Index terms)) -> entered (tid_lout ids)=Some (ScalarBinding (Bits Index lout)) ->
  0<=r -> 0<oc -> 0<=bstride -> 0<=terms -> 0<lout ->
  r*bstride+oc*terms+r*lout<scalar_half Index64 Index ->
  eval_pure_prefix Index64 context (wf_row_prefix syntax) entered=Returned rowenv ->
  tc_keeps entered rowenv /\
  rowenv (tid_base ids)=Some (ScalarBinding (Bits Index (r/oc*bstride))) /\
  rowenv (tid_wbase ids)=Some (ScalarBinding (Bits Index (r mod oc*terms))) /\
  rowenv (tid_obase ids)=Some (ScalarBinding (Bits Index (r*lout))) /\
  rowenv (tid_channel ids)=Some (ScalarBinding (Bits Index (r mod oc))).
Proof.
  intros syntax ids context entered rowenv r oc bstride terms lout Context Row Hr Hoc Hbs Hterms Hlout R0 O0 B0 T0 L0 Bound Run.
  split;[exact (tc_pure_keeps _ _ _ _ Run)|].
  assert (Q:0<=r/oc<=r) by (split;[apply Z.div_pos;lia|apply Z.div_le_upper_bound;nia]).
  assert (M:0<=r mod oc<oc) by (apply Z.mod_pos_bound;lia).
  assert (MR:r mod oc<=r) by (apply Z.mod_le;lia).
  assert (RL:r<=r*lout) by nia.
  change (scalar_half Index64 Index) with 9223372036854775808 in Bound.
  assert (QB:r/oc*bstride<=r*bstride) by (apply Z.mul_le_mono_nonneg_r;lia).
  assert (MT:r mod oc*terms<=oc*terms) by (apply Z.mul_le_mono_nonneg_r;lia).
  unfold tc_row_template in Row.
  destruct (wf_row_prefix syntax) as [|i0 [|i1 [|i2 [|i3 [|i4 [|i5 rest]]]]]];cbn [map] in Row;try discriminate.
  injection Row as E0 E1 E2 E3 E4.
  destruct (tc_erase_scalar_inv _ _ _ _ E0) as [o0 [-> [O0' R0']]];destruct (tc_erase_scalar_inv _ _ _ _ E1) as [o1 [-> [O1 R1]]].
  destruct (tc_erase_scalar_inv _ _ _ _ E2) as [o2 [-> [O2 R2]]];destruct (tc_erase_scalar_inv _ _ _ _ E3) as [o3 [-> [O3 R3]]].
  destruct (tc_erase_scalar_inv _ _ _ _ E4) as [o4 [-> [O4 R4]]].
  cbn in O0',R0',O1,R1,O2,R2,O3,R3,O4,R4.
  cbn [eval_pure_prefix] in Run.
  destruct (eval_pure_instruction Index64 context (ScalarInstruction _ o0 _) entered) as [e1|x| |x|x] eqn:I0;
    cbn [bind_execution] in Run;try discriminate.
  destruct (tc_pure_scalar _ _ _ _ _ _ Context I0) as [vs [v [L [V B]]]].
  cbn [lookup_scalars] in L;rewrite Hr,Hoc in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ DivU) in V;[|exact O0'|cbn;tauto].
  rewrite R0',tc_make_index_small in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;nia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hbatch;pose proof (tc_keeps_fresh _ _ _ _ B) as K1;clear B.
  destruct (eval_pure_instruction Index64 context (ScalarInstruction _ o1 _) e1) as [e2|x| |x|x] eqn:I1;
    cbn [bind_execution] in Run;try discriminate.
  destruct (tc_pure_scalar _ _ _ _ _ _ Context I1) as [vs [v [L [V B]]]].
  cbn [lookup_scalars] in L;rewrite (K1 _ _ Hr),(K1 _ _ Hoc) in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ RemU) in V;[|exact O1|cbn;tauto].
  rewrite R1,tc_make_index_small in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;nia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hchannel;pose proof (tc_keeps_fresh _ _ _ _ B) as K2;clear B.
  destruct (eval_pure_instruction Index64 context (ScalarInstruction _ o2 _) e2) as [e3|x| |x|x] eqn:I2;
    cbn [bind_execution] in Run;try discriminate.
  destruct (tc_pure_scalar _ _ _ _ _ _ Context I2) as [vs [v [L [V B]]]].
  cbn [lookup_scalars] in L;rewrite (K2 _ _ Hbatch),(K2 _ _ (K1 _ _ Hbs)) in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ Mul) in V;[|exact O2|cbn;tauto].
  rewrite R2,tc_make_index_small in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;nia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hbase;pose proof (tc_keeps_fresh _ _ _ _ B) as K3;clear B.
  destruct (eval_pure_instruction Index64 context (ScalarInstruction _ o3 _) e3) as [e4|x| |x|x] eqn:I3;
    cbn [bind_execution] in Run;try discriminate.
  destruct (tc_pure_scalar _ _ _ _ _ _ Context I3) as [vs [v [L [V B]]]].
  cbn [lookup_scalars] in L;rewrite (K3 _ _ Hchannel),(K3 _ _ (K2 _ _ (K1 _ _ Hterms))) in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ Mul) in V;[|exact O3|cbn;tauto].
  rewrite R3,tc_make_index_small in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;nia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hwbase;pose proof (tc_keeps_fresh _ _ _ _ B) as K4;clear B.
  destruct (eval_pure_instruction Index64 context (ScalarInstruction _ o4 _) e4) as [e5|x| |x|x] eqn:I4;
    cbn [bind_execution] in Run;try discriminate.
  destruct (tc_pure_scalar _ _ _ _ _ _ Context I4) as [vs [v [L [V B]]]].
  cbn [lookup_scalars] in L;rewrite (K4 _ _ (K3 _ _ (K2 _ _ (K1 _ _ Hr)))),(K4 _ _ (K3 _ _ (K2 _ _ (K1 _ _ Hlout)))) in L;
    cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ Mul) in V;[|exact O4|cbn;tauto].
  rewrite R4,tc_make_index_small in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;nia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hobase;pose proof (tc_keeps_fresh _ _ _ _ B) as K5;clear B.
  cbn [eval_pure_prefix] in Run;injection Run as <-.
  split;[exact (K5 _ _ (K4 _ _ Hbase))|split;[exact (K5 _ _ Hwbase)|split;[exact Hobase|exact (K5 _ _ (K4 _ _ (K3 _ _ Hchannel)))]]].
Qed.

Section Event.
Variable syntax:warp_fold_syntax.
Variable ids:tq_ids.
Variable s:tq_shape.
Variable epilogue:list structured_instruction.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Facts:tqe_source_facts syntax ids s epilogue.
Hypothesis Small:tq_axes_small s.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Let terms:=Z.of_nat (tq_terms s).
Let lout:=Z.of_nat (tq_out_plane s).
Let P:=tqe_projection syntax ids.

(** The fold: the column region binds the declared chain to the fold result and continues with the tail. *)
Lemma tqe_event_fold : forall parent fuel memory after base wbase j xview wview,
  (forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<9223372036854775808 ->
    parent id=Some (ScalarBinding (Bits Index v))) ->
  tc_word_constants (tqi_base ids) parent ->
  parent (wf_zero syntax)=Some (ScalarBinding (Bits Index 0)) -> parent (wf_one syntax)=Some (ScalarBinding (Bits Index 1)) ->
  parent (tid_terms (tqi_base ids))=Some (ScalarBinding (Bits Index terms)) ->
  parent (tid_base (tqi_base ids))=Some (ScalarBinding (Bits Index base)) ->
  parent (tid_wbase (tqi_base ids))=Some (ScalarBinding (Bits Index wbase)) ->
  parent (wf_column syntax)=Some (ScalarBinding (Bits Index j)) ->
  (forall init,wf_initial syntax=[init] -> parent init=Some (FloatingBinding (FloatBits Binary32 0))) ->
  parent (tid_input (tqi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  parent (tid_weight (tqi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  0<=base -> 0<=wbase -> 0<=j<lout ->
  base+Z.of_nat (tq_in_channels s*tq_plane s)<scalar_half Index64 Index ->
  wbase+Z.of_nat (tq_out_channels s*tq_terms s)<scalar_half Index64 Index ->
  4*Z.of_nat (tq_plane s)<scalar_half Index64 Index -> lout<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (wf_column_region syntax) parent memory=Returned ([],after) ->
  exists rest local,tc_keeps parent local /\ parent (tqe_dot syntax)=None /\
    local (tqe_dot syntax)=Some (tc_word_binding (tq_event_word P ids s cfg context memory xview wview base wbase j)) /\
    eval_region_in_context rest Index64 cfg context YieldExit [] (wf_after_fold syntax) local memory=Returned ([],after).
Proof.
  intros parent fuel memory after base wbase j xview wview Constant Constants Hzero Hone Hterms
    Hbase Hwbase Hj Hinit Hx Hw B0 W0 J0 AddressBound WeightBound PlaneBound LoutBound Run.
  pose proof (tqef_phase _ _ _ _ Facts) as FP.
  pose proof (tq_shape_validb_facts _ (tqf_shape _ _ _ FP)) as Shape.
  pose proof (tq_terms_positive s Shape) as Terms0.
  assert (T0:0<=terms) by (unfold terms;lia).
  assert (Column:wf_column_prefix syntax=[]) by exact (tqf_column _ _ _ FP).
  assert (Count:wf_count syntax=tid_terms (tqi_base ids)) by exact (tqf_count _ _ _ FP).
  assert (Arguments:wf_arguments syntax=[nth 0 (wf_arguments syntax) 0%nat]) by exact (tqf_arguments _ _ _ FP).
  assert (Results:wf_results syntax=[tqe_dot syntax]) by exact (tqf_results _ _ _ FP).
  destruct (tqf_initial _ _ _ FP) as [init [Init _]];change (wf_initial syntax=[init]) in Init.
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  unfold wf_column_region in Run;rewrite Column in Run;cbn [fold_right] in Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [local [state [_ [Fold After]]]]];clear Run.
  unfold wf_fold_instruction in Fold;rewrite Count in Fold.
  assert (TermsRange:0<=terms<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;
    unfold terms;pose proof (tqs_terms _ Shape);lia).
  destruct (warp_fold_unit_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ terms _ _ Hzero Hterms Hone TermsRange Fold)
    as [values [out [Initial [Typed [Loop Bound]]]]];clear Fold.
  rewrite Init in Initial;cbn [lookup_bindings] in Initial;rewrite (Hinit init Init) in Initial;cbn [bind_execution] in Initial.
  injection Initial as <-.
  rewrite Arguments in Loop.
  set (acc_id:=nth 0 (wf_arguments syntax) 0%nat) in Loop.
  match type of Loop with run_runtime_for _ _ _ ?body _ _ _ _ _=Returned _=>
    assert (BodyHyp:forall index acc returned next,0<=index<terms -> floating_raw_valid Binary32 acc ->
      body index [tc_word_binding acc] memory=Returned (returned,next) ->
      returned=[tc_word_binding (tq_event_step P ids s cfg context memory xview wview base wbase j index acc)] /\
      next=memory) end.
  { intros index acc returned next IndexRange Valid Body.
    destruct (bind_runtime_values parent [wf_induction syntax;acc_id] [ScalarBinding (make_bits Index64 Index index);
      tc_word_binding acc]) as [env|r| |r|r] eqn:Bind;cbn [bind_execution] in Body;try discriminate.
    destruct (tc_bind_two _ _ _ _ _ _ Bind) as [Ht [Hacc Keep]].
    rewrite tc_index_value in Ht by (change (scalar_half Index64 Index) with 9223372036854775808 in *;lia).
    destruct (tq_iteration cfg context Context P ids s _ env memory _ returned next index acc base wbase j xview wview FP Small
      (fun id v C V=>Keep _ _ (Constant id v C V)) (tc_word_constants_keep _ _ _ Constants Keep) Ht Hacc Valid
      (Keep _ _ Hbase) (Keep _ _ Hwbase) (Keep _ _ Hj) (Keep _ _ Hx) (Keep _ _ Hw)
      ltac:(unfold terms in IndexRange;lia) ltac:(unfold lout in J0;lia) B0 W0 AddressBound WeightBound
      PlaneBound ltac:(unfold lout in LoutBound;lia) Body) as [Returned Same].
    split;[rewrite Returned;reflexivity|exact Same]. }
  assert (SeedValid:floating_raw_valid Binary32 0) by (unfold floating_raw_valid;cbn;lia).
  assert (StepValid:forall index acc,floating_raw_valid Binary32 acc ->
    floating_raw_valid Binary32 (tq_event_step P ids s cfg context memory xview wview base wbase j index acc)).
  { intros index acc V;unfold tq_event_step;destruct (tq_zinside _ _ _ _ _);[apply tg_fp32_fma_word_valid|exact V]. }
  destruct (tc_unit_fold (floating_raw_valid Binary32) _ _ _ _ terms
    (tq_event_step P ids s cfg context memory xview wview base wbase j)
    memory 0 0 out state StepValid BodyHyp SeedValid Loop) as [Out State].
  subst state;rewrite Z.sub_0_r in Out.
  rewrite Results in Bound;subst out.
  cbn [bind_runtime_values] in Bound.
  destruct (bind_fresh parent (tqe_dot syntax) _) as [bound|r| |r|r] eqn:BindDot;cbn [bind_execution] in Bound;try discriminate.
  injection Bound as <-.
  exists f1,bound;split;[exact (tc_keeps_fresh _ _ _ _ BindDot)|].
  split;[exact (ep_bind_fresh_unbound _ _ _ _ BindDot)|split;[exact (tc_fresh _ _ _ _ BindDot)|exact After]].
Qed.

(** The epilogue's loads read the parent's views. *)
Definition tqe_event_load (parent:runtime_environment) memory : nat->nat->option Z :=
  fun view n=>match parent view with
    | Some (FloatingMemrefBinding Binary32 descriptor)=>Some (tc_load_word cfg context memory descriptor (Z.of_nat n))
    | _=>None end.
(** The fixed indices of output [(r, j)] with channel [ch]. *)
Definition tqe_fixed_values r j ch : list (nat*nat) :=
  [(wf_column syntax,Z.to_nat j);(wf_row syntax,Z.to_nat r);(tid_channel (tqi_base ids),Z.to_nat ch)].

Theorem tqe_event_store : forall parent fuel memory after base wbase obase r j ch xview wview oview,
  (forall id v,tc_constant_is (wf_root syntax) id Index v=true -> 0<=v<9223372036854775808 ->
    parent id=Some (ScalarBinding (Bits Index v))) ->
  tc_word_constants (tqi_base ids) parent ->
  parent (wf_zero syntax)=Some (ScalarBinding (Bits Index 0)) -> parent (wf_one syntax)=Some (ScalarBinding (Bits Index 1)) ->
  parent (tid_terms (tqi_base ids))=Some (ScalarBinding (Bits Index terms)) ->
  parent (tid_base (tqi_base ids))=Some (ScalarBinding (Bits Index base)) ->
  parent (tid_wbase (tqi_base ids))=Some (ScalarBinding (Bits Index wbase)) ->
  parent (tid_obase (tqi_base ids))=Some (ScalarBinding (Bits Index obase)) ->
  parent (wf_column syntax)=Some (ScalarBinding (Bits Index j)) ->
  parent (wf_row syntax)=Some (ScalarBinding (Bits Index r)) ->
  parent (tid_channel (tqi_base ids))=Some (ScalarBinding (Bits Index ch)) ->
  (forall init,wf_initial syntax=[init] -> parent init=Some (FloatingBinding (FloatBits Binary32 0))) ->
  parent (tid_input (tqi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  parent (tid_weight (tqi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  parent (wf_view syntax)=Some (FloatingMemrefBinding Binary32 oview) ->
  view_element oview=Store32 -> view_offset oview=0 -> view_strides oview=[1] ->
  ep_root_literals_bound (wf_root syntax) parent ->
  (forall view,In view (ep_tail_views epilogue) -> exists descriptor,parent view=Some (FloatingMemrefBinding Binary32 descriptor)) ->
  0<=base -> 0<=wbase -> 0<=obase -> 0<=j<lout -> 0<=r<scalar_half Index64 Index -> 0<=ch<scalar_half Index64 Index ->
  base+Z.of_nat (tq_in_channels s*tq_plane s)<scalar_half Index64 Index ->
  wbase+Z.of_nat (tq_out_channels s*tq_terms s)<scalar_half Index64 Index ->
  obase+j<scalar_half Index64 Index -> 4*Z.of_nat (tq_plane s)<scalar_half Index64 Index -> lout<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (wf_column_region syntax) parent memory=Returned ([],after) ->
  exists allocation,memory (view_allocation oview)=Some allocation /\
  after=subgroup_output_memory memory (view_allocation oview) allocation
    (write_bytes (allocation_cells allocation) (4*(obase+j))
      (encode_integer (config_byte_order cfg) Store32
        (ep_word (config_hardware cfg) (wf_root syntax) epilogue (tqe_dot syntax) (tqe_fixed_values r j ch) (Z.to_nat (obase+j))
          (tqe_event_load parent memory) (tq_event_word P ids s cfg context memory xview wview base wbase j)))).
Proof.
  intros parent fuel memory after base wbase obase r j ch xview wview oview Constant Constants Hzero Hone Hterms
    Hbase Hwbase Hobase Hj Hr Hch Hinit Hx Hw Hout Element Offset Strides Literals Views B0 W0 O0 J0 R0 CH0
    AddressBound WeightBound OutputBound PlaneBound LoutBound Run.
  pose proof (tqef_phase _ _ _ _ Facts) as FP.
  assert (IndexIs:wf_index syntax=tid_outidx (tqi_base ids)) by exact (tqf_index _ _ _ FP).
  destruct (tqe_event_fold parent fuel memory after base wbase j xview wview Constant Constants Hzero Hone Hterms
    Hbase Hwbase Hj Hinit Hx Hw B0 W0 J0 AddressBound WeightBound PlaneBound LoutBound Run)
    as [f1 [e1 [K1 [Fresh [Dot After]]]]].
  set (word:=tq_event_word P ids s cfg context memory xview wview base wbase j) in *.
  destruct (tqef_tail _ _ _ _ Facts) as [last [Tail Erased]].
  unfold wf_after_fold in After;rewrite Tail,fold_right_app in After;cbn [fold_right] in After.
  destruct (tqef_scope _ _ _ _ Facts) as [scope' Scope].
  set (root:=wf_root syntax) in *.
  set (fixed:=tqe_fixed_values r j ch).
  set (output:=Z.to_nat (obase+j)).
  set (genv0:=ep_initial root (tqe_dot syntax) fixed word).
  (* every fixed index is bound in the parent to the value [fixed] gives it *)
  assert (FixedParent:forall id v,In (id,v) fixed -> parent id=Some (ScalarBinding (Bits Index (Z.of_nat v))) /\
    Z.of_nat v<scalar_half Index64 Index).
  { intros id v M;unfold fixed,tqe_fixed_values in M;cbn [In] in M.
    destruct M as [E|[E|[E|[]]]];injection E as <- <-;rewrite Z2Nat.id by lia;split;
      first [assumption|lia]. }
  assert (FixedIds:map fst fixed=tqe_fixed syntax ids) by reflexivity.
  assert (Agree0:ep_agree root (tqe_fixed syntax ids) (tqe_initial_scope syntax) e1 genv0).
  { intros id S;unfold ep_in_scope,tqe_initial_scope in S;cbn [eps_floats eps_conditions eps_indices In] in S.
    unfold genv0,ep_initial,ep_update.
    destruct S as [[E|[]]|[[]|[[]|[F|L]]]].
    - subst id;rewrite Nat.eqb_refl;exists (tc_word_binding word);split;[exact Dot|reflexivity].
    - (* a fixed index *)
      destruct (Nat.eqb_spec id (tqe_dot syntax)) as [->|_].
      { exfalso;rewrite <-FixedIds in F;apply in_map_iff in F as [[x v] [E M]];cbn in E;subst x.
        destruct (FixedParent _ _ M) as [B _];rewrite B in Fresh;discriminate. }
      destruct (ep_bind_fixed_spec fixed (ep_root_environment root) id) as [[v [M B]]|[N _]];
        [|rewrite FixedIds in N;contradiction].
      rewrite B;destruct (FixedParent _ _ M) as [P' Bound'].
      exists (ScalarBinding (Bits Index (Z.of_nat v)));split;[apply K1,P'|].
      unfold ep_index_binding;rewrite tc_index_value by lia;reflexivity.
    - (* a root literal *)
      pose proof (tqef_literals _ _ _ _ Facts id L) as NotFixed.
      destruct (Nat.eqb_spec id (tqe_dot syntax)) as [E|_];[exfalso;apply NotFixed;left;symmetry;exact E|].
      destruct (ep_bind_fixed_spec fixed (ep_root_environment root) id) as [[v [M B]]|[N B]].
      { exfalso;apply NotFixed;right;rewrite <-FixedIds;apply in_map_iff;exists (id,v);split;[reflexivity|exact M]. }
      rewrite B;destruct (Literals id L) as [b [P' G]];exists b;split;[apply K1,P'|exact G]. }
  assert (Indices0:ep_indices_valid (tqe_fixed syntax ids) (tqe_initial_scope syntax) e1).
  { intros id [[]|F];rewrite <-FixedIds in F;apply in_map_iff in F as [[x v] [E M]];cbn in E;subst x.
    destruct (FixedParent _ _ M) as [B _];exists (Z.of_nat v);split;[apply K1,B|lia]. }
  assert (Loads0:ep_loads_valid cfg context memory e1 (tqe_event_load parent memory) (ep_tail_views epilogue)).
  { intros view Member;destruct (Views view Member) as [descriptor Known];exists descriptor;split;[apply K1,Known|].
    intros m;unfold tqe_event_load;rewrite Known;reflexivity. }
  assert (Output0:ep_output_valid (tqe_base ids) (wf_column syntax) e1 output).
  { exists obase,j;repeat split;try (apply K1;assumption);change (scalar_half Index64 Index) with 9223372036854775808 in *;try lia. }
  destruct (ep_tail_agree cfg context root (tqe_base ids) (wf_column syntax) (tqe_fixed syntax ids) (tqe_event_load parent memory)
    output epilogue (tqe_initial_scope syntax) scope' e1 genv0 f1 memory _ [] after Context Scope Agree0 Indices0 Loads0 Output0 After)
    as [f2 [e2 [genv' [GeRun [K2 [AgreeEnd Remaining]]]]]].
  destruct (AgreeEnd (wf_value syntax)) as [b [Value GValue]].
  { left;exact (ep_value_in_scope _ _ _ _ _ _ _ _ Scope (tqef_value _ _ _ _ Facts)). }
  destruct (tc_erase_scalar_inv _ _ _ _ Erased) as [o [-> [O Rs]]];cbn in O,Rs.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Remaining) as [f3 [e3 [m3 [_ [I Store]]]]].
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]].
  cbn [lookup_scalars] in L;unfold tqe_base in L;rewrite (K2 _ _ (K1 _ _ Hobase)),(K2 _ _ (K1 _ _ Hj)) in L;cbn [bind_execution] in L;
    injection L as <-.
  apply (tc_eval_binary _ _ Add) in V;[|exact O|cbn;tauto].
  rewrite Rs,tc_index_value in V by (cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808 in *;lia).
  cbn [tc_binary_value] in V;subst v.
  pose proof (tc_fresh _ _ _ _ B) as Hidx;pose proof (tc_keeps_fresh _ _ _ _ B) as K3;unfold tqe_out_index in Hidx.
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
  unfold ep_word;rewrite (tqef_value _ _ _ _ Facts).
  fold genv0;rewrite GeRun,GValue;reflexivity.
Qed.

End Event.
