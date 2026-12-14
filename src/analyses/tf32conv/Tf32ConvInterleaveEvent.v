(** One output event of the phase-interleaved TF32 convolution source (Tf32ConvInterleaveTemplate.v): the column
    region computes the declared TF32 chain of the inside terms, runs the checked epilogue ([ep_tail_agree]),
    computes the interleaved index [tgi_address] of its row and position and stores the epilogue's word
    ([ep_word]) there. The fold and the epilogue are those of Tf32ConvEpilogueEvent.v, over the facts of the
    bias-free projection. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 Structured StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref.
From Kcert.Spec.target Require Import Tf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldFoldRun.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourceEvent.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvFacts Tf32ConvIteration Tf32ConvShape Tf32ConvWindow
 Tf32ConvBody Tf32ConvEvent Tf32ConvEpilogueTemplate Tf32ConvEpilogueEvent Tf32ConvInterleaveTemplate Tf32ConvInterleaveIndex Tf32ConvInterleaveCrop Tf32ConvInterleaveCropIndex.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord ScalarEpilogueSource.
Import ListNotations.
Open Scope Z_scope.

Record tgi_source_facts syntax ids s epilogue index x l : Prop := {
  tgif_conv:tg_source_facts (tge_projection syntax ids) ids s;
  tgif_no_bias:tg_bias s=false;
  tgif_tail:wf_tail syntax=epilogue++index;
  tgif_index:map tc_erase index=tgi_pattern syntax ids x;
  tgif_out:tgx_out x=tge_out_index ids;
  tgif_scope:exists scope',
    ep_tail_scope (wf_root syntax) (tge_base ids) (wf_column syntax) (tge_fixed syntax ids) (tge_initial_scope syntax) epilogue=
    Some scope';
  tgif_value:ep_tail_value epilogue=Some (wf_value syntax);
  tgif_literals:forall id,ep_literalb (wf_root syntax) id=true -> ~In id (tge_dot syntax::tge_fixed syntax ids);
  tgif_oct:tc_constant_is (wf_root syntax) (tgx_oct x) Index (tgl_oct l)=true;
  tgif_wq:tc_constant_is (wf_root syntax) (tgx_wq x) Index (tgl_wq l)=true;
  tgif_hq:tc_constant_is (wf_root syntax) (tgx_hq x) Index (tgl_hq l)=true;
  tgif_sh:tc_constant_is (wf_root syntax) (tgx_sh x) Index (tgl_sh l)=true;
  tgif_hp:tc_constant_is (wf_root syntax) (tgx_hp x) Index (tgl_hp l)=true;
  tgif_sw:tc_constant_is (wf_root syntax) (tgx_sw x) Index (tgl_sw l)=true;
  tgif_layout:tgi_layout_validb s l=true}.

Lemma tgi_root_constant_is : forall root id v,tg_root_index root id=Some v -> tc_constant_is root id Index v=true.
Proof. intros root id v Root;unfold tc_constant_is;unfold tg_root_index in Root;rewrite Root;apply Z.eqb_refl. Qed.

Theorem tgi_source_checkb_sound : forall syntax ids s epilogue index x l,
  wf_tail syntax=epilogue++index -> tgi_layout_of (wf_root syntax) x=Some l ->
  tgi_source_checkb syntax ids s epilogue index x l=true -> tgi_source_facts syntax ids s epilogue index x l.
Proof.
  intros syntax ids s epilogue index x l Tail Layout Checked;unfold tgi_source_checkb in Checked.
  repeat rewrite Bool.andb_true_iff in Checked.
  destruct Checked as [[[[[[[[[Conv NoBias] Nonempty] Scope] Value] Literals] Distinct] Index] Out] Valid].
  unfold tgi_layout_of in Layout.
  destruct (tg_root_index _ (tgx_oct x)) as [oct|] eqn:Oct;[|discriminate].
  destruct (tg_root_index _ (tgx_wq x)) as [wq|] eqn:Wq;[|discriminate].
  destruct (tg_root_index _ (tgx_hq x)) as [hq|] eqn:Hq;[|discriminate].
  destruct (tg_root_index _ (tgx_sh x)) as [sh|] eqn:Sh;[|discriminate].
  destruct (tg_root_index _ (tgx_hp x)) as [hp|] eqn:Hp;[|discriminate].
  destruct (tg_root_index _ (tgx_sw x)) as [sw|] eqn:Sw;[|discriminate].
  injection Layout as <-.
  constructor;cbn [tgl_oct tgl_wq tgl_hq tgl_sh tgl_hp tgl_sw];try (apply tgi_root_constant_is;assumption).
  - exact (tg_source_checkb_sound _ _ _ Conv).
  - apply Bool.negb_true_iff;exact NoBias.
  - exact Tail.
  - apply tc_instructions_equalb_spec;exact Index.
  - apply Nat.eqb_eq;exact Out.
  - destruct (ep_tail_scope _ _ _ _ _ _) as [scope'|];[exists scope';reflexivity|discriminate].
  - destruct (ep_tail_value epilogue) as [value|];[apply Nat.eqb_eq in Value;rewrite Value;reflexivity|discriminate].
  - intros id Literal Member;rewrite forallb_forall in Literals.
    specialize (Literals id Member);rewrite Literal in Literals;discriminate.
  - exact Valid.
Qed.

(** One index instruction of the interleave. *)
Lemma tgi_index_step : forall cfg context fuel env memory values final instruction rest id opcode a b x y,
  check_execution_context Index64 context=Returned tt ->
  tc_erase instruction=tgi_ix id opcode a b -> In opcode [Add;Mul;DivU;RemU] ->
  env a=Some (ScalarBinding (Bits Index x)) -> env b=Some (ScalarBinding (Bits Index y)) ->
  0<=tc_binary_value opcode x y<scalar_half Index64 Index ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (RegionDo instruction rest) env memory=Returned (values,final) ->
  exists fuel' next,tc_keeps env next /\ next id=Some (ScalarBinding (Bits Index (tc_binary_value opcode x y))) /\
    eval_region_in_context fuel' Index64 cfg context YieldExit [] rest next memory=Returned (values,final).
Proof.
  intros cfg context fuel env memory values final instruction rest id opcode a b x y Context Erased Allowed Ha Hb Bound Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [fuel' [local [state [_ [I Following]]]]].
  unfold tgi_ix in Erased.
  destruct (tc_erase_scalar_inv _ _ _ _ Erased) as [o [-> [O Rs]]];cbn in O,Rs.
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]].
  cbn [lookup_scalars] in L;rewrite Ha,Hb in L;cbn [bind_execution] in L;injection L as <-.
  apply (tc_eval_binary _ _ opcode) in V;[|exact O|cbn in Allowed;cbn;tauto].
  rewrite Rs,tc_index_value in V by exact Bound;subst v.
  exists fuel',local;split;[exact (tc_keeps_fresh _ _ _ _ B)|split;[exact (tc_fresh _ _ _ _ B)|exact Following]].
Qed.

Ltac tgi_lookup :=
  first [eassumption|match goal with K:tc_keeps ?a ?b |- ?b _=_=>apply K;tgi_lookup end].

Ltac tgi_run E :=
  match goal with Run:eval_region_in_context _ _ _ _ _ _ (RegionDo ?i _) ?env _=_ |- _=>
    let f:=fresh "f" in let e:=fresh "e" in let K:=fresh "K" in let B:=fresh "B" in let R:=fresh "R" in
    destruct (tgi_index_step _ _ _ env _ _ _ i _ _ _ _ _ _ _ ltac:(eassumption) E ltac:(cbn;tauto)
      ltac:(tgi_lookup) ltac:(tgi_lookup) ltac:(cbn [tc_binary_value];change (scalar_half Index64 Index) with 9223372036854775808;lia)
      Run) as [f [e [K [B R]]]];clear Run;rename R into Run end.

Definition crop_bit p := Bits (Integer W1) (if p : bool then 1 else 0).

Lemma crop_bool_step : forall cfg context fuel env memory values final i rest id op a b x y result,
  check_execution_context Index64 context=Returned tt ->
  tc_erase i=ScalarInstruction id op [a;b] ->
  (forall actual v, scalar_instruction actual=scalar_instruction op -> scalar_result actual=scalar_result op ->
    eval_scalar Index64 actual [x;y]=Returned v -> v=crop_bit result) ->
  env a=Some (ScalarBinding x) -> env b=Some (ScalarBinding y) ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (RegionDo i rest) env memory=Returned (values,final) ->
  exists f next, tc_keeps env next /\ next id=Some (ScalarBinding (crop_bit result)) /\
    eval_region_in_context f Index64 cfg context YieldExit [] rest next memory=Returned (values,final).
Proof.
  intros cfg context fuel env memory values final i rest id op a b x y result C E Op A B Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f [next [m [_ [I R]]]]].
  destruct i; try discriminate. cbn [tc_erase] in E. injection E as Id EO Args; subst.
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ C I) as [vs [v [L [V [Bind ->]]]]].
  cbn [lookup_scalars] in L; rewrite A,B in L; cbn [bind_execution] in L; injection L as <-.
  specialize (Op operation v eq_refl eq_refl V). subst v.
  exists f,next; split; [exact (tc_keeps_fresh _ _ _ _ Bind) | split; [exact (tc_fresh _ _ _ _ Bind) | exact R]].
Qed.

Lemma crop_lt_value : forall actual x y v,
  scalar_instruction actual=Compare ULt -> scalar_result actual=Integer W1 ->
  eval_scalar Index64 actual [Bits Index x;Bits Index y]=Returned v -> v=crop_bit (x <? y).
Proof.
  intros actual x y v Op Ty V. apply (tc_eval_compare _ _ ULt) in V; [|exact Op].
  rewrite Ty in V; cbn [compare_bits] in V. destruct (x <? y); exact V.
Qed.

Lemma crop_and_value : forall actual x y v,
  scalar_instruction actual=Binary And -> scalar_result actual=Integer W1 ->
  eval_scalar Index64 actual [crop_bit x;crop_bit y]=Returned v -> v=crop_bit (x && y).
Proof.
  intros actual [] [] v Op Ty V; apply (tc_eval_binary _ _ And) in V; try exact Op; try (cbn;tauto);
    rewrite Ty in V; exact V.
Qed.

Lemma crop_branch_run : forall cfg context fuel env memory after id yes live,
  check_execution_context Index64 context=Returned tt ->
  env id=Some (ScalarBinding (crop_bit live)) ->
  eval_region_in_context fuel Index64 cfg context YieldExit []
    (RegionDo (IfInstruction id [] [] yes (RegionEnd YieldExit [])) (RegionEnd YieldExit [])) env memory=Returned ([],after) ->
  if live then exists f,eval_region_in_context f Index64 cfg context YieldExit [] yes env memory=Returned ([],after)
  else after=memory.
Proof.
  intros cfg context fuel env memory after id yes live Context Guard Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f [local [state [_ [I E]]]]].
  destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ E) as [_ ->].
  unfold eval_instruction_in_context in I; rewrite Context in I; cbn [bind_execution] in I.
  unfold lookup_scalar in I; rewrite Guard in I; cbn [bind_execution] in I.
  unfold bind_instruction_results, eval_runtime_if, eval_typed_if, check_typed_region_result in I.
  destruct live; cbn [crop_bit] in I.
  all: change (scalar_arguments_check Index64 [Integer W1] _) with true in I;
    cbn [bind_execution] in I.
  - destruct (eval_region_in_context f Index64 cfg context YieldExit [] yes env memory)
      as [[vs m]| | | |] eqn:Body; cbn [bind_execution] in I; try discriminate.
    destruct vs; [|discriminate]. injection I as _ <-. exists f; exact Body.
  - destruct (eval_region_in_context f Index64 cfg context YieldExit [] (RegionEnd YieldExit []) env memory)
      as [[vs m]| | | |] eqn:Body; cbn [bind_execution] in I; try discriminate.
    destruct vs; [|discriminate]. injection I as _ <-.
    exact (proj2 (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ Body)).
Qed.

Ltac crop_bool E law :=
  match goal with Run:eval_region_in_context _ _ _ _ _ _ (RegionDo ?i _) ?env _=_ |- _ =>
    let f:=fresh "f" in let e:=fresh "e" in let K:=fresh "K" in let B:=fresh "B" in let R:=fresh "R" in
    destruct (crop_bool_step _ _ _ env _ _ _ i _ _ _ _ _ _ _ _ ltac:(eassumption) E
      (fun actual v => law actual _ _ v) ltac:(tgi_lookup) ltac:(tgi_lookup) Run)
      as [f [e [K [B R]]]]; clear Run; rename R into Run end.

(* Recover the selected scalar store, or the unchanged memory of a dead
   slot.  Scalar admission checks the remainder by the output extent;
   the live address bound discharges that remainder here. *)
Lemma tgi_finish_run : forall syntax crop cfg context fuel env memory after a,
  check_execution_context Index64 context=Returned tt ->
  env (wf_index syntax)=Some (ScalarBinding (Bits Index a)) ->
  0<=a<4611686018427387904 ->
  (forall id v, tg_root_index (wf_root syntax) id=Some v -> 0<=v<9223372036854775808 ->
    env id=Some (ScalarBinding (Bits Index v))) ->
  (match crop with None=>True | Some c=>
    crop_of syntax (crop_ops c)=Some c /\ map tc_erase (crop_ops c)=crop_pattern syntax (crop_ops c) /\
    0<crop_h c<=crop_full_h c+1 /\ 0<crop_full_h c<4611686018427387904 /\
    0<crop_w c<=crop_full_w c /\ crop_full_w c<9223372036854775808 /\
    0<crop_capacity c<4611686018427387904 /\
    (forall addr,crop_address c a=Some addr -> addr<crop_capacity c) end) ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (tgi_finish syntax crop) env memory=Returned ([],after) ->
  match tgi_store_address crop a with
  | None => after=memory
  | Some addr => exists f local idx, tc_keeps env local /\ local idx=Some (ScalarBinding (Bits Index addr)) /\
      eval_region_in_context f Index64 cfg context YieldExit []
        (RegionDo (StoreInstruction (wf_view syntax) (wf_value syntax) [idx]) (RegionEnd YieldExit []))
        local memory=Returned ([],after) end.
Proof.
  intros syntax [c|] cfg context fuel env memory after a Context A Range Constant Facts Run.
  2:{ exists fuel,env,(wf_index syntax);split;[intros id v H;exact H|exact (conj A Run)]. }
  destruct Facts as [Of [Pattern [H [PH [W [PW [Cap Bound]]]]]]].
  unfold crop_of in Of. cbv zeta in Of.
  repeat match type of Of with context [tg_root_index ?root ?id] =>
    let E := fresh "Root" in destruct (tg_root_index root id) eqn:E;try discriminate end.
  destruct c as [ops ph pw h w cap]; cbn [crop_ops crop_h crop_w crop_full_h crop_full_w crop_capacity] in *.
  injection Of as -> -> -> -> ->.
  match goal with
  | C1: tg_root_index _ _=Some ph,C2: tg_root_index _ _=Some pw,C3: tg_root_index _ _=Some h,
    C4: tg_root_index _ _=Some w,C5: tg_root_index _ _=Some cap |- _ =>
    pose proof (Constant _ _ C1 ltac:(lia)) as Bph;pose proof (Constant _ _ C2 ltac:(lia)) as Bpw;
    pose proof (Constant _ _ C3 ltac:(lia)) as Bh;pose proof (Constant _ _ C4 ltac:(lia)) as Bw;
    pose proof (Constant _ _ C5 ltac:(lia)) as Bcap end.
  unfold tgi_store_address, crop_address in *; cbn [crop_h crop_w crop_full_h crop_full_w crop_capacity] in *.
  assert (P0:0<=a/pw<=a) by (split;[apply Z.div_pos|apply Z.div_le_upper_bound];nia).
  assert (N:0<=a/pw/ph<=a/pw) by (split;[apply Z.div_pos|apply Z.div_le_upper_bound];nia).
  pose proof (Z.mod_pos_bound a pw ltac:(lia)) as X.
  pose proof (Z.mod_pos_bound (a/pw) ph ltac:(lia)) as Y.
  pose proof (Z.div_mod a pw ltac:(lia)) as DA.
  pose proof (Z.div_mod (a/pw) ph ltac:(lia)) as DR.
  assert (NR:0<=a/pw/ph*h<=2*(a/pw/ph*ph)) by nia.
  assert (RR:0<=a/pw/ph*h+a/pw mod ph<=2*(a/pw)) by nia.
  assert (BR:0<=(a/pw/ph*h+a/pw mod ph)*w<=2*((a/pw)*pw)) by nia.
  pose proof (Z.mod_pos_bound ((a/pw/ph*h+a/pw mod ph)*w+a mod pw) cap ltac:(lia)) as AR.
  destruct ops as [|i0 [|i1 [|i2 [|i3 [|i4 [|i5 [|i6 [|i7 [|i8 [|i9 [|i10 [|i11 [|? ?]]]]]]]]]]]]]; try discriminate.
  cbn [crop_pattern crop_index crop_cmp crop_op crop_id crop_arg nth map] in Pattern.
  injection Pattern as E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11.
  cbn [tgi_finish crop_finish crop_ops crop_id crop_arg crop_op nth fold_right] in Run.
  cbn [crop_arg crop_op nth] in Bph,Bpw,Bh,Bw,Bcap.
  tgi_run E0;tgi_run E1;tgi_run E2;tgi_run E3.
  crop_bool E4 crop_lt_value;crop_bool E5 crop_lt_value;crop_bool E6 crop_and_value.
  tgi_run E7;tgi_run E8;tgi_run E9;tgi_run E10;tgi_run E11.
  cbn [tc_binary_value] in *.
  match type of Run with eval_region_in_context ?f _ _ _ _ _ (RegionDo (IfInstruction ?cond _ _ ?yes _) _) ?local _=_ =>
    pose proof (crop_branch_run cfg context f local memory after cond yes
      ((a/pw mod ph <? h) && (a mod pw <? w)) Context ltac:(tgi_lookup) Run) as Branch end.
  destruct ((_ <? h) && (_ <? w)) eqn:Live; [|exact Branch].
  destruct Branch as [remaining Body].
  match type of Body with eval_region_in_context _ _ _ _ _ _ (RegionDo (StoreInstruction _ _ [?idx]) _) ?local _ = _ =>
    exists remaining,local,idx end; split;[intros id v Known;tgi_lookup|split;[|exact Body]].
  rewrite <- (Z.mod_small ((a/pw/ph*h+a/pw mod ph)*w+a mod pw) cap) at 1.
  - tgi_lookup.
  - split;[lia|apply Bound;reflexivity].
Qed.

Section Event.
Variable syntax:warp_fold_syntax.
Variable ids:tg_ids.
Variable s:tg_shape.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis FP:tg_source_facts (tge_projection syntax ids) ids s.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Let terms:=Z.of_nat (tg_terms s).
Let lout:=Z.of_nat (tg_out_plane s).
Let P:=tge_projection syntax ids.

(** The fold (as [tge_event_fold], over the projection's facts only). *)
Lemma tgi_event_fold : forall finish parent fuel memory after base wbase j xview wview,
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
  eval_region_in_context fuel Index64 cfg context YieldExit [] (wf_column_with syntax (wf_after_fold_with syntax finish)) parent memory=Returned ([],after) ->
  exists rest local,tc_keeps parent local /\ parent (tge_dot syntax)=None /\
    local (tge_dot syntax)=Some (tc_word_binding (tg_event_chain ids s cfg context memory xview wview base wbase j)) /\
    eval_region_in_context rest Index64 cfg context YieldExit [] (wf_after_fold_with syntax finish) local memory=Returned ([],after).
Proof.
  intros finish parent fuel memory after base wbase j xview wview Constant Constants Hzero Hone Hterms
    Hbase Hwbase Hj Hinit Hx Hw B0 W0 J0 AddressBound WeightBound PlaneBound LoutBound Run.
  pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ FP)) as Shape.
  pose proof (tg_terms_positive s Shape) as Terms0.
  assert (T0:0<=terms) by (unfold terms;lia).
  assert (Column:wf_column_prefix syntax=[]) by exact (tgf_column _ _ _ FP).
  assert (Count:wf_count syntax=tid_terms (tgi_base ids)) by exact (tgf_count _ _ _ FP).
  assert (Arguments:wf_arguments syntax=[nth 0 (wf_arguments syntax) 0%nat]) by exact (tgf_arguments _ _ _ FP).
  assert (Results:wf_results syntax=[tge_dot syntax]) by exact (tgf_results _ _ _ FP).
  destruct (tgf_initial _ _ _ FP) as [init [Init _]];change (wf_initial syntax=[init]) in Init.
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  unfold wf_column_with in Run;rewrite Column in Run;cbn [fold_right] in Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [local [state [_ [Fold After]]]]];clear Run.
  unfold wf_fold_instruction in Fold;rewrite Count in Fold.
  assert (TermsRange:0<=terms<scalar_half Index64 Index) by (change (scalar_half Index64 Index) with 9223372036854775808;
    unfold terms;pose proof (tgs_terms _ Shape) as Bound;unfold tg_term_limit in Bound;lia).
  destruct (warp_fold_unit_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ terms _ _ Hzero Hterms Hone TermsRange Fold)
    as [values [out [Initial [Typed [Loop Bound]]]]];clear Fold.
  rewrite Init in Initial;cbn [lookup_bindings] in Initial;rewrite (Hinit init Init) in Initial;cbn [bind_execution] in Initial.
  injection Initial as <-.
  rewrite Arguments in Loop.
  set (acc_id:=nth 0 (wf_arguments syntax) 0%nat) in Loop.
  match type of Loop with run_runtime_for _ _ _ ?body _ _ _ _ _=Returned _=>
    assert (BodyHyp:forall index acc returned next,0<=index<terms -> floating_raw_valid Binary32 acc ->
      body index [tc_word_binding acc] memory=Returned (returned,next) ->
      returned=[tc_word_binding (tg_event_step ids s cfg context memory xview wview base wbase j index acc)] /\
      next=memory) end.
  { intros index acc returned next IndexRange Valid Body.
    destruct (bind_runtime_values parent [wf_induction syntax;acc_id] [ScalarBinding (make_bits Index64 Index index);
      tc_word_binding acc]) as [env|r| |r|r] eqn:Bind;cbn [bind_execution] in Body;try discriminate.
    destruct (tc_bind_two _ _ _ _ _ _ Bind) as [Ht [Hacc Keep]].
    rewrite tc_index_value in Ht by (change (scalar_half Index64 Index) with 9223372036854775808 in *;lia).
    destruct (tg_iteration cfg context Context P ids s _ env memory _ returned next index acc base wbase j xview wview FP
      (fun id v C V=>Keep _ _ (Constant id v C V)) (tc_word_constants_keep _ _ _ Constants Keep) Ht Hacc Valid
      (Keep _ _ Hbase) (Keep _ _ Hwbase) (Keep _ _ Hj) (Keep _ _ Hx) (Keep _ _ Hw)
      ltac:(unfold terms in IndexRange;lia) ltac:(unfold lout in J0;lia) B0 W0 AddressBound WeightBound
      PlaneBound ltac:(unfold lout in LoutBound;lia) Body) as [Returned Same].
    split;[rewrite Returned;reflexivity|exact Same]. }
  assert (SeedValid:floating_raw_valid Binary32 0) by (unfold floating_raw_valid;cbn;lia).
  assert (StepValid:forall index acc,floating_raw_valid Binary32 acc ->
    floating_raw_valid Binary32 (tg_event_step ids s cfg context memory xview wview base wbase j index acc)).
  { intros index acc V;unfold tg_event_step;destruct (tg_zinside _ _ _ _);[apply tg_fp32_fma_word_valid|exact V]. }
  destruct (tc_unit_fold (floating_raw_valid Binary32) _ _ _ _ terms
    (tg_event_step ids s cfg context memory xview wview base wbase j)
    memory 0 0 out state StepValid BodyHyp SeedValid Loop) as [Out State].
  subst state;rewrite Z.sub_0_r in Out.
  rewrite Results in Bound;subst out.
  cbn [bind_runtime_values] in Bound.
  destruct (bind_fresh parent (tge_dot syntax) _) as [bound|r| |r|r] eqn:BindDot;cbn [bind_execution] in Bound;try discriminate.
  injection Bound as <-.
  exists f1,bound;split;[exact (tc_keeps_fresh _ _ _ _ BindDot)|].
  split;[exact (ep_bind_fresh_unbound _ _ _ _ BindDot)|split;[exact (tc_fresh _ _ _ _ BindDot)|exact After]].
Qed.

Variable epilogue index:list structured_instruction.
Variable x:tgi_ids.
Variable l:tgi_layout.
Hypothesis Facts:tgi_source_facts syntax ids s epilogue index x l.
Let oc:=Z.of_nat (tg_out_channels s).

Theorem tgi_event_store : forall crop parent fuel memory after base wbase obase r j xview wview oview,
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
  parent (tid_channel (tgi_base ids))=Some (ScalarBinding (Bits Index (r mod oc))) ->
  (forall init,wf_initial syntax=[init] -> parent init=Some (FloatingBinding (FloatBits Binary32 0))) ->
  parent (tid_input (tgi_base ids))=Some (FloatingMemrefBinding Binary32 xview) ->
  parent (tid_weight (tgi_base ids))=Some (FloatingMemrefBinding Binary32 wview) ->
  parent (wf_view syntax)=Some (FloatingMemrefBinding Binary32 oview) ->
  view_element oview=Store32 -> view_offset oview=0 -> view_strides oview=[1] ->
  ep_root_literals_bound (wf_root syntax) parent ->
  (forall view,In view (ep_tail_views epilogue) -> exists descriptor,parent view=Some (FloatingMemrefBinding Binary32 descriptor)) ->
  0<=base -> 0<=wbase -> 0<=obase -> 0<=j<lout -> 0<=r<scalar_half Index64 Index ->
  base+Z.of_nat (tg_in_channels s*tg_plane s)<scalar_half Index64 Index ->
  wbase+Z.of_nat (tg_out_channels s*tg_terms s)<scalar_half Index64 Index ->
  obase+j<scalar_half Index64 Index -> 4*Z.of_nat (tg_plane s)<scalar_half Index64 Index -> lout<scalar_half Index64 Index ->
  oc<scalar_half Index64 Index -> tgi_address oc l r j<4611686018427387904 ->
  (match crop with None=> True | Some c=>
    crop_of syntax (crop_ops c)=Some c /\ map tc_erase (crop_ops c)=crop_pattern syntax (crop_ops c) /\
    0<crop_h c<=crop_full_h c+1 /\ 0<crop_full_h c<4611686018427387904 /\
    0<crop_w c<=crop_full_w c /\ crop_full_w c<9223372036854775808 /\
    0<crop_capacity c<4611686018427387904 /\
    (forall addr,crop_address c (tgi_address oc l r j)=Some addr -> addr<crop_capacity c) end) ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (tgi_column crop syntax) parent memory=Returned ([],after) ->
  match tgi_store_address crop (tgi_address oc l r j) with
  | None => after=memory
  | Some addr => exists allocation,memory (view_allocation oview)=Some allocation /\
  after=subgroup_output_memory memory (view_allocation oview) allocation
    (write_bytes (allocation_cells allocation) (4*addr)
      (encode_integer (config_byte_order cfg) Store32
        (ep_word (config_hardware cfg) (wf_root syntax) epilogue (tge_dot syntax) (tge_fixed_values syntax ids r j (r mod oc)) (Z.to_nat (obase+j))
          (tge_event_load cfg context parent memory) (tg_event_chain ids s cfg context memory xview wview base wbase j)))) end.
Proof.
  intros crop parent fuel memory after base wbase obase r j xview wview oview Constant Constants Hzero Hone Hterms
    Hbase Hwbase Hobase Hj Hr Hch Hinit Hx Hw Hout Element Offset Strides Literals Views B0 W0 O0 J0 R0
    AddressBound WeightBound OutputBound PlaneBound LoutBound OcBound IndexBound Crop Run.
  assert (IndexIs:wf_index syntax=tid_outidx (tgi_base ids)) by exact (tgf_index _ _ _ FP).
  destruct (tgi_event_fold (tgi_finish syntax crop) parent fuel memory after base wbase j xview wview Constant Constants Hzero Hone Hterms
    Hbase Hwbase Hj Hinit Hx Hw B0 W0 J0 AddressBound WeightBound PlaneBound LoutBound Run)
    as [f1 [e1 [K1 [Fresh [Dot After]]]]].
  set (word:=tg_event_chain ids s cfg context memory xview wview base wbase j) in *.
  unfold wf_after_fold_with in After;rewrite (tgif_tail _ _ _ _ _ _ _ Facts),fold_right_app in After.
  destruct (tgif_scope _ _ _ _ _ _ _ Facts) as [scope' Scope].
  set (root:=wf_root syntax) in *.
  set (fixed:=tge_fixed_values syntax ids r j (r mod oc)).
  set (output:=Z.to_nat (obase+j)).
  set (genv0:=ep_initial root (tge_dot syntax) fixed word).
  pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ FP)) as Shape.
  pose proof (tgs_oc _ Shape) as OcRange.
  assert (Oc0:0<oc) by (unfold oc;lia).
  assert (RM:0<=r mod oc<oc) by (apply Z.mod_pos_bound;exact Oc0).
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
    - destruct (Nat.eqb_spec id (tge_dot syntax)) as [->|_].
      { exfalso;rewrite <-FixedIds in F;apply in_map_iff in F as [[x' v] [E M]];cbn in E;subst x'.
        destruct (FixedParent _ _ M) as [B _];rewrite B in Fresh;discriminate. }
      destruct (ep_bind_fixed_spec fixed (ep_root_environment root) id) as [[v [M B]]|[N _]];
        [|rewrite FixedIds in N;contradiction].
      rewrite B;destruct (FixedParent _ _ M) as [P' Bound'].
      exists (ScalarBinding (Bits Index (Z.of_nat v)));split;[apply K1,P'|].
      unfold ep_index_binding;rewrite tc_index_value by lia;reflexivity.
    - pose proof (tgif_literals _ _ _ _ _ _ _ Facts id L) as NotFixed.
      destruct (Nat.eqb_spec id (tge_dot syntax)) as [E|_];[exfalso;apply NotFixed;left;symmetry;exact E|].
      destruct (ep_bind_fixed_spec fixed (ep_root_environment root) id) as [[v [M B]]|[N B]].
      { exfalso;apply NotFixed;right;rewrite <-FixedIds;apply in_map_iff;exists (id,v);split;[reflexivity|exact M]. }
      rewrite B;destruct (Literals id L) as [b [P' G]];exists b;split;[apply K1,P'|exact G]. }
  assert (Indices0:ep_indices_valid (tge_fixed syntax ids) (tge_initial_scope syntax) e1).
  { intros id [[]|F];rewrite <-FixedIds in F;apply in_map_iff in F as [[x' v] [E M]];cbn in E;subst x'.
    destruct (FixedParent _ _ M) as [B _];exists (Z.of_nat v);split;[apply K1,B|lia]. }
  assert (Loads0:ep_loads_valid cfg context memory e1 (tge_event_load cfg context parent memory) (ep_tail_views epilogue)).
  { intros view Member;destruct (Views view Member) as [descriptor Known];exists descriptor;split;[apply K1,Known|].
    intros m;unfold tge_event_load;rewrite Known;reflexivity. }
  assert (Output0:ep_output_valid (tge_base ids) (wf_column syntax) e1 output).
  { exists obase,j;repeat split;try (apply K1;assumption);change (scalar_half Index64 Index) with 9223372036854775808 in *;try lia. }
  destruct (ep_tail_agree cfg context root (tge_base ids) (wf_column syntax) (tge_fixed syntax ids)
    (tge_event_load cfg context parent memory) output epilogue (tge_initial_scope syntax) scope' e1 genv0 f1 memory _ [] after
    Context Scope Agree0 Indices0 Loads0 Output0 After)
    as [f2 [e2 [genv' [GeRun [K2 [AgreeEnd Remaining]]]]]].
  destruct (AgreeEnd (wf_value syntax)) as [b [Value GValue]].
  { left;exact (ep_value_in_scope _ _ _ _ _ _ _ _ Scope (tgif_value _ _ _ _ _ _ _ Facts)). }
  (* the interleaved index *)
  pose proof (tgi_layout_validb_facts _ _ (tgif_layout _ _ _ _ _ _ _ Facts)) as LF;fold oc lout in LF.
  pose proof (tgi_layout_validb_sh _ _ (tgif_layout _ _ _ _ _ _ _ Facts)) as ShMax.
  pose proof (tgi_address_steps oc lout l LF r j ltac:(lia) J0) as Steps.
  unfold tgi_steps in Steps;cbv zeta in Steps.
  repeat (match type of Steps with Forall _ (_::_)=>let H:=fresh "S" in apply Forall_cons_iff in Steps as [H Steps] end).
  destruct LF as [Oct Wq Hq Sh Hp Sw OcIs LoutIs].
  assert (LoutPos:0<lout) by (unfold lout;pose proof (tg_out_plane_positive s Shape);lia).
  assert (OctLe:tgl_oct l<=oc) by (rewrite OcIs;apply tgi_mono;lia).
  assert (SwLe:tgl_sw l<=oc) by (rewrite OcIs,Z.mul_comm;apply tgi_mono;lia).
  assert (WqLe:tgl_wq l<=lout) by (rewrite LoutIs,Z.mul_comm;apply tgi_mono;lia).
  assert (HqLe:tgl_hq l<=lout) by (rewrite LoutIs;apply tgi_mono;lia).
  change (scalar_half Index64 Index) with 9223372036854775808 in *.
  assert (Hoc:parent (tid_oc (tgi_base ids))=Some (ScalarBinding (Bits Index oc)))
    by (apply Constant;[exact (tgf_oc _ _ _ FP)|lia]).
  assert (Hoct:parent (tgx_oct x)=Some (ScalarBinding (Bits Index (tgl_oct l))))
    by (apply Constant;[exact (tgif_oct _ _ _ _ _ _ _ Facts)|lia]).
  assert (Hwq:parent (tgx_wq x)=Some (ScalarBinding (Bits Index (tgl_wq l))))
    by (apply Constant;[exact (tgif_wq _ _ _ _ _ _ _ Facts)|lia]).
  assert (Hhq:parent (tgx_hq x)=Some (ScalarBinding (Bits Index (tgl_hq l))))
    by (apply Constant;[exact (tgif_hq _ _ _ _ _ _ _ Facts)|lia]).
  assert (Hsh:parent (tgx_sh x)=Some (ScalarBinding (Bits Index (tgl_sh l))))
    by (apply Constant;[exact (tgif_sh _ _ _ _ _ _ _ Facts)|lia]).
  assert (Hhp:parent (tgx_hp x)=Some (ScalarBinding (Bits Index (tgl_hp l))))
    by (apply Constant;[exact (tgif_hp _ _ _ _ _ _ _ Facts)|lia]).
  assert (Hsw:parent (tgx_sw x)=Some (ScalarBinding (Bits Index (tgl_sw l))))
    by (apply Constant;[exact (tgif_sw _ _ _ _ _ _ _ Facts)|lia]).
  assert (K12:tc_keeps parent e2) by (intros id v' Known;apply K2,K1,Known).
  clear K1 K2.
  pose proof (tgif_index _ _ _ _ _ _ _ Facts) as Pattern.
  destruct index as [|i0 [|i1 [|i2 [|i3 [|i4 [|i5 [|i6 [|i7 [|i8 [|i9 [|i10 [|i11 [|i12 [|i13 [|i14 [|? ?]]]]]]]]]]]]]]]];
    try discriminate.
  unfold tgi_pattern in Pattern;cbn [map] in Pattern.
  injection Pattern as E0 E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14.
  cbn [fold_right] in Remaining.
  clear Run;rename Remaining into Run.
  tgi_run E0;tgi_run E1;tgi_run E2;tgi_run E3;tgi_run E4;tgi_run E5;tgi_run E6;tgi_run E7;tgi_run E8;tgi_run E9;
  tgi_run E10;tgi_run E11;tgi_run E12;tgi_run E13;tgi_run E14.
  cbn [tc_binary_value] in *.
  (* the store *)
  match goal with Run:eval_region_in_context _ _ _ _ _ _ _ ?env _=_ |- _=>rename env into eN end.
  assert (Hov:eN (wf_view syntax)=Some (FloatingMemrefBinding Binary32 oview)) by tgi_lookup.
  assert (Hval:eN (wf_value syntax)=Some b) by tgi_lookup.
  assert (Hidx:eN (wf_index syntax)=Some (ScalarBinding (Bits Index (tgi_address oc l r j)))).
  { rewrite IndexIs;change (tid_outidx (tgi_base ids)) with (tge_out_index ids);rewrite <-(tgif_out _ _ _ _ _ _ _ Facts).
    rewrite tgi_address_is;tgi_lookup. }
  assert (BoundsA:0<=tgi_address oc l r j<4611686018427387904) by
    (split;[rewrite tgi_address_is;lia|exact IndexBound]).
  pose proof (tgi_finish_run syntax crop cfg context _ eN memory after _ Context Hidx BoundsA
    (fun id v E R => ltac:((repeat match goal with
      | K:tc_keeps ?x ?y |- ?y _=_ => apply K end;apply Constant;[apply tgi_root_constant_is;exact E|exact R])))
    Crop Run) as Finish.
  destruct (tgi_store_address crop (tgi_address oc l r j)) as [addr|];[|exact Finish].
  destruct Finish as [fs [es [idx [Keep [Addr FinalStore]]]]].
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ FinalStore) as [fS [eS [mS [_ [I4 End]]]]].
  destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [_ ->].
  unfold eval_instruction_in_context in I4;rewrite Context in I4;cbn [bind_execution] in I4.
  unfold lookup_runtime_view in I4;rewrite (Keep _ _ Hov) in I4;cbn [bind_execution] in I4.
  unfold lookup_binding in I4;rewrite (Keep _ _ Hval) in I4;cbn [bind_execution] in I4.
  cbn [lookup_scalars] in I4;rewrite Addr in I4;cbn [bind_execution] in I4.
  destruct b as [sv|mv|fv|fmt mv];cbn [bind_execution] in I4;try discriminate;
  match type of I4 with context[eval_runtime_memref_store ?a ?b ?c ?d ?e ?f ?g]=>
    destruct (eval_runtime_memref_store a b c d e f g) as [written|x'| |x'|x'] eqn:Written end;
    cbn [bind_execution] in I4;try discriminate;
  injection I4 as _ <-;
  destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Element Offset Strides Written)
    as [raw [allocation [Binding [Range [Present Final]]]]];try discriminate.
  injection Binding as ->.
  exists allocation;split;[exact Present|rewrite Final].
  unfold ep_word;rewrite (tgif_value _ _ _ _ _ _ _ Facts).
  fold genv0;rewrite GeRun,GValue;reflexivity.
Qed.

End Event.
