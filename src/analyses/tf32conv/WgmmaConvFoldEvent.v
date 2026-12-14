(** Evaluate one channel of the fused scalar source against the memory
    of its owner. Both comparisons and both selects operate on words. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes
  RuntimeStructured StructuredIR FloatingBits FloatingCompute FloatingConversions FloatingValue FloatingOps RuntimeMemory
  FloatingHardware.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref Tf32ConvContraction.
From Kcert.Spec.numerics Require Import PolicyOperations PolicySelection.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldFoldRun.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourceEvent.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvFacts Tf32ConvEvent Tf32ConvTermFold WgmmaConvFoldRecipe.
From Kcert.Analyses.numerics Require Import WgmmaFoldOrders.
Import ListNotations.
Open Scope Z_scope.

Definition wcm_flag (b:bool) := ScalarBinding (Bits (Integer W1) (if b then 1 else 0)).

Local Ltac checked_payload H :=
  unfold eval_floating in H;
  destruct (floating_operation_check _ && runtime_arguments_check _ _ _) eqn:?; [|discriminate];
  cbn [eval_floating_payload] in H.
Local Ltac finish_payload H :=
  cbn [bind_execution] in H;
  destruct (runtime_binding_check _ _ _); [injection H as <-; reflexivity|discriminate].

Lemma wcm_binary_eval op a b result :
  eval_floating Index64 (FloatBinary Binary32 NearestEven op) [tc_word_binding a;tc_word_binding b]=Returned result ->
  result=tc_word_binding (policy_binary op a b).
Proof.
  intros H. unfold tc_word_binding in *. checked_payload H.
  unfold policy_binary,floating_raw_outcome in *.
  destruct (floating_compute_binary Binary32 NearestEven op a b); [finish_payload H|discriminate].
Qed.

Lemma wcm_ole_eval a b result :
  eval_floating Index64 (FloatCompare Binary32 FloatOrderedLessEqual) [tc_word_binding a;tc_word_binding b]=Returned result ->
  result=wcm_flag (policy_compare FloatOrderedLessEqual a b).
Proof.
  intros H. unfold tc_word_binding in *. checked_payload H.
  unfold policy_compare. destruct (floating_compute_compare Binary32 FloatOrderedLessEqual a b) as [[]|];
    [finish_payload H|finish_payload H|discriminate].
Qed.

(** [fp32-exp-hw/v1] of a word with the hardware model [hw] (the configuration's): the strict product by log2 e
    and the model's [ex2.approx]. *)
Definition wcm_hw_exp hw x := match fp32_exp_hw_compute hw x with Some r=>r | None=>0 end.
Lemma wcm_exp_eval hw a result :
  eval_floating_in hw Index64 (FloatHardwareUnary HardwareFP32ExpV1) [tc_word_binding a]=Returned result ->
  result=tc_word_binding (wcm_hw_exp hw a).
Proof.
  intros H. unfold eval_floating_in,eval_floating_hardware,tc_word_binding in *.
  destruct (floating_operation_check _ && runtime_arguments_check _ _ _) eqn:?; [|discriminate].
  cbn [eval_floating_hardware_payload floating_hardware_compute] in H.
  unfold wcm_hw_exp,floating_raw_outcome in *.
  destruct (fp32_exp_hw_compute hw a); [finish_payload H|discriminate].
Qed.

Lemma wcm_select_eval flag a b result :
  eval_floating Index64 (FloatSelect Binary32) [wcm_flag flag;tc_word_binding a;tc_word_binding b]=Returned result ->
  result=tc_word_binding (if flag then a else b).
Proof.
  intros H. destruct flag; unfold wcm_flag,tc_word_binding in *; checked_payload H; finish_payload H.
Qed.

Local Ltac carry_bindings B :=
  match type of B with bind_fresh ?env _ _=Returned _ =>
    repeat match goal with H:env _=Some _ |- _ => apply (tc_fresh_keep _ _ _ _ _ _ B) in H end
  end.

Local Ltac lane_float Context Run Result :=
  let rest:=fresh "rest" in let local:=fresh "local" in let state:=fresh "state" in
  let I:=fresh "Instruction" in let Tail:=fresh "Tail" in
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [rest [local [state [_ [I Tail]]]]];
  clear Run; rename Tail into Run;
  let vs:=fresh "args" in let v:=fresh "val" in let L:=fresh "Args" in let V:=fresh "Eval" in let B:=fresh "Bound" in
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]];
  clear I; floating_in_reduce_in V;
  cbn [lookup_bindings] in L;
  repeat match goal with H:?env ?id=Some _ |- _=>match type of L with context[env id]=>rewrite H in L end end;
  cbn [bind_execution] in L; injection L as <-;
  first [apply wcm_binary_eval in V|apply wcm_ole_eval in V|apply wcm_select_eval in V|apply wcm_exp_eval in V];
  subst v; pose proof (tc_fresh _ _ _ _ B) as Result; carry_bindings B; clear B.

(** The lane of a fold kind, from the carry [acc], the term fold's word [v] and the bias word [b]: the minimum's select
    of [(v + b) * scale], or the carry plus [exp_hw((v + b) - shift)]. *)
Definition wcm_lane_step (sum:bool) hw scale acc v b :=
  if sum then policy_add acc (wcm_hw_exp hw (policy_subtract (policy_add v b) scale))
  else wfold_min acc (policy_multiply (policy_add v b) scale).

Theorem wcm_lane_eval_min l k dot acc fuel cfg context env memory types vals final kword sum carry scale biasview :
  check_execution_context Index64 context=Returned tt ->
  env k=Some (ScalarBinding (Bits Index kword)) ->
  env dot=Some (tc_word_binding sum) -> env acc=Some (tc_word_binding carry) ->
  env (wcml_scale l)=Some (tc_word_binding scale) ->
  env (wcml_bias l)=Some (FloatingMemrefBinding Binary32 biasview) ->
  eval_region_in_context fuel Index64 cfg context YieldExit types
    (fold_right RegionDo (RegionEnd YieldExit [wcml_next l]) (wcm_min_template l k dot acc))
    env memory=Returned (vals,final) ->
  vals=[tc_word_binding (wfold_min carry (policy_multiply
    (policy_add sum (tc_load_word cfg context memory biasview kword)) scale))] /\ final=memory.
Proof.
  intros Context K Sum Carry Scale Bias Run. cbn [wcm_min_template fold_right] in Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f [e [m [_ [I R]]]]]; clear Run.
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [d [vs [v [Lv [Li [Ld [B ->]]]]]]]; clear I.
  unfold lookup_runtime_view in Lv; rewrite Bias in Lv; injection Lv as <-.
  cbn [lookup_scalars] in Li; rewrite K in Li; cbn [bind_execution] in Li; injection Li as <-.
  destruct (tc_floating_load_word _ _ _ _ _ _ Ld) as [-> Valid].
  pose proof (tc_fresh _ _ _ _ B) as Loaded; carry_bindings B; clear B.
  lane_float Context R Biased. lane_float Context R Scaled. lane_float Context R Ordered.
  lane_float Context R LessEqual. lane_float Context R Picked. lane_float Context R Next.
  match type of R with eval_region_in_context ?n _ _ _ _ _ _ _ _=_ => destruct n end;
    cbn [eval_region_in_context] in R; rewrite Context in R; cbn [bind_execution exit_eqb] in R; [discriminate|].
  cbn [lookup_bindings] in R. rewrite Next in R. cbn [bind_execution] in R.
  unfold check_runtime_region_result,check_typed_region_result in R; cbn [bind_execution] in R.
  destruct (runtime_arguments_check _ _ _); [|discriminate]. injection R as <- <-. split; reflexivity.
Qed.

(** The sum lane (#1093): the bias load, the add, the subtraction of the shift, the hardware exponential with the
    configuration's model and the add to the carry, all on words. *)
Theorem wcm_lane_eval_sum l k dot acc fuel cfg context env memory types vals final kword sum carry scale biasview :
  check_execution_context Index64 context=Returned tt ->
  env k=Some (ScalarBinding (Bits Index kword)) ->
  env dot=Some (tc_word_binding sum) -> env acc=Some (tc_word_binding carry) ->
  env (wcml_scale l)=Some (tc_word_binding scale) ->
  env (wcml_bias l)=Some (FloatingMemrefBinding Binary32 biasview) ->
  eval_region_in_context fuel Index64 cfg context YieldExit types
    (fold_right RegionDo (RegionEnd YieldExit [wcml_next l]) (wcm_sum_template l k dot acc))
    env memory=Returned (vals,final) ->
  vals=[tc_word_binding (policy_add carry (wcm_hw_exp (config_hardware cfg) (policy_subtract
    (policy_add sum (tc_load_word cfg context memory biasview kword)) scale)))] /\ final=memory.
Proof.
  intros Context K Sum Carry Scale Bias Run. cbn [wcm_sum_template fold_right] in Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f [e [m [_ [I R]]]]]; clear Run.
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [d [vs [v [Lv [Li [Ld [B ->]]]]]]]; clear I.
  unfold lookup_runtime_view in Lv; rewrite Bias in Lv; injection Lv as <-.
  cbn [lookup_scalars] in Li; rewrite K in Li; cbn [bind_execution] in Li; injection Li as <-.
  destruct (tc_floating_load_word _ _ _ _ _ _ Ld) as [-> Valid].
  pose proof (tc_fresh _ _ _ _ B) as Loaded; carry_bindings B; clear B.
  lane_float Context R Biased. lane_float Context R Shifted. lane_float Context R Exponential.
  lane_float Context R Next.
  match type of R with eval_region_in_context ?n _ _ _ _ _ _ _ _=_ => destruct n end;
    cbn [eval_region_in_context] in R; rewrite Context in R; cbn [bind_execution exit_eqb] in R; [discriminate|].
  cbn [lookup_bindings] in R. rewrite Next in R. cbn [bind_execution] in R.
  unfold check_runtime_region_result,check_typed_region_result in R; cbn [bind_execution] in R.
  destruct (runtime_arguments_check _ _ _); [|discriminate]. injection R as <- <-. split; reflexivity.
Qed.

Theorem wcm_lane_eval l k dot acc fuel cfg context env memory types vals final kword sum carry scale biasview :
  check_execution_context Index64 context=Returned tt ->
  env k=Some (ScalarBinding (Bits Index kword)) ->
  env dot=Some (tc_word_binding sum) -> env acc=Some (tc_word_binding carry) ->
  env (wcml_scale l)=Some (tc_word_binding scale) ->
  env (wcml_bias l)=Some (FloatingMemrefBinding Binary32 biasview) ->
  eval_region_in_context fuel Index64 cfg context YieldExit types
    (fold_right RegionDo (RegionEnd YieldExit [wcml_next l]) (wcm_lane_template l k dot acc))
    env memory=Returned (vals,final) ->
  vals=[tc_word_binding (wcm_lane_step (wcml_sum l) (config_hardware cfg) scale carry sum
    (tc_load_word cfg context memory biasview kword))] /\ final=memory.
Proof.
  unfold wcm_lane_template,wcm_lane_step. destruct (wcml_sum l).
  - apply wcm_lane_eval_sum.
  - apply wcm_lane_eval_min.
Qed.

From Kcert.Analyses.tf32conv Require Import Tf32ConvShape.
From Kcert.Analyses.tf32mma Require Import Tf32SourcePrefix.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord.

Definition wcm_root_bound root (env:runtime_environment) :=
  forall instruction id binding, In instruction root -> tc_root_binding instruction=Some (id,binding) -> env id=Some binding.
Lemma wcm_root_integer root env :
  tc_root_constantsb root=true -> wcm_root_bound root env ->
  forall id ty z,tc_constant_is root id ty z=true -> env id=Some (ScalarBinding (make_bits Index64 ty z)).
Proof.
  intros Constants Bound id ty z Is. unfold tc_constant_is in Is.
  destruct (tc_root_constant root id ty) as [v|] eqn:Found; [|discriminate]. apply Z.eqb_eq in Is; subst v.
  destruct (tc_root_constant_member _ _ _ _ Constants Found) as [i [Member Binding]]; eapply Bound; eassumption.
Qed.
Lemma wcm_root_float root env id word :
  wcm_root_bound root env -> ep_root_literal root id=Some word -> env id=Some (tc_word_binding word).
Proof. intros Bound Found. apply (Bound _ _ _ (ep_root_literal_found _ _ _ Found)); reflexivity. Qed.
Lemma wcm_root_keep root env env' : wcm_root_bound root env -> tc_keeps env env' -> wcm_root_bound root env'.
Proof. intros Bound Keep i id v M B. apply Keep. eapply Bound; eassumption. Qed.

(** One index instruction of a setup list, evaluated in a region. *)
Lemma wcm_index_step (context:thread_execution_context) (cfg:byte_memory_config) fuel run instr result opcode a b (x y:Z) env (memory:byte_memory) local (state:byte_memory) :
  check_execution_context Index64 context=Returned tt ->
  tc_erase instr=ScalarInstruction result (tc_index_op opcode) [a;b] -> In opcode [Add;Mul;DivU;RemU] ->
  env a=Some (ScalarBinding (Bits Index x)) -> env b=Some (ScalarBinding (Bits Index y)) ->
  (0<=tc_binary_value opcode x y<scalar_half Index64 Index)%Z ->
  eval_instruction_in_context Index64 cfg context fuel run instr env memory=Returned (local,state) ->
  local result=Some (ScalarBinding (Bits Index (tc_binary_value opcode x y))) /\ tc_keeps env local /\ state=memory.
Proof.
  intros Context Erase Allowed X Y Range Run.
  destruct (tc_erase_scalar_inv _ _ _ _ Erase) as [op [-> [Op Ty]]].
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context Run) as [vs [v [Args [Val [Bound ->]]]]].
  cbn [lookup_scalars] in Args. rewrite X,Y in Args. cbn [bind_execution] in Args. injection Args as <-.
  apply (tc_eval_binary _ _ opcode) in Val; [|exact Op|cbn in Allowed |- *;tauto].
  rewrite Ty in Val. cbn [tc_index_op tc_op scalar_result] in Val. rewrite tc_index_value in Val by exact Range.
  subst v. split;[eapply tc_fresh;exact Bound|split;[eapply tc_keeps_fresh;exact Bound|reflexivity]].
Qed.

Open Scope Z_scope.
Section Channel.
Variable loops:wcm_loops.
Let t:=wcm_terms loops.
Let o:=wcm_owners loops.
Let ids:=tg_propose t.
Let base:=tgi_base ids.
Variable s:tg_shape.
Variable lane:wcm_lane_ids.
Variable kind:wcm_kind.
Variable body:structured_region.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Hypothesis Check:wcm_source_checkb body loops ids s lane=true.
Hypothesis Kind:wcm_kind_of (wf_root t) lane=Some kind.
Hypothesis Facts:tg_source_facts t ids s.
Let terms:=Z.of_nat (tg_terms s).
Let plane:=Z.of_nat (tg_out_plane s).
Let oc:=Z.of_nat (tg_out_channels s).
Let stride:=Z.of_nat (tg_in_channels s*tg_plane s).
Let groups:=Z.of_nat (wcm_groups loops).
Let size:=Z.of_nat (tg_out_channels s/wcm_groups loops).
Let index_limit:=scalar_half Index64 Index.

(** The sizes the fold needs, for [n] groups and [images] images. *)
Definition wcm_sizes (n:nat) images := let groups:=Z.of_nat n in
  0<=images<index_limit /\ 0<=stride<index_limit /\
  0<plane<index_limit /\ 0<oc<index_limit /\ 4*Z.of_nat (tg_plane s)<index_limit /\
  2*(oc*terms)<index_limit /\ images*stride<index_limit /\
  0<groups*plane<index_limit /\ images*(groups*plane)<index_limit.

(** Channel [c] of conv position [p] in image [b], with the bias word [k]: the lane of the fold kind. *)
Definition wcm_channel_step memory xview wview biasview b p c k acc :=
  wcm_lane_step (wcm_sum kind) (config_hardware cfg) (wcm_scale kind) acc
    (tg_event_chain ids s cfg context memory xview wview (b*stride) (c*terms) p)
    (tc_load_word cfg context memory biasview k).

Lemma wcm_groups_split : (wcm_groups loops*(tg_out_channels s/wcm_groups loops)=tg_out_channels s /\
  1<=wcm_groups loops)%nat.
Proof.
  destruct (wcm_source_fields body loops s lane kind Check Kind) as [_ [_ [Forms _]]].
  destruct Forms as [[G _]|[pos [par [gb [_ [N [D _]]]]]]];[rewrite G,Nat.div_1_r;lia|split;[exact D|lia]].
Qed.

Lemma wcm_count_value env : wcm_root_bound (wf_root t) env ->
  env (wcm_count loops)=Some (ScalarBinding (Bits Index size)).
Proof.
  intros Root. pose proof (wcm_root_integer _ _ (tgf_root _ _ _ Facts) Root) as Integer.
  pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts)) as Shape.
  assert (Small:0<=size<=oc) by (unfold size,oc;
    pose proof (Nat.Div0.div_le_upper_bound (tg_out_channels s) (wcm_groups loops) (tg_out_channels s)
      ltac:(destruct wcm_groups_split;nia));lia).
  assert (OCr:0<oc<index_limit) by (unfold oc,index_limit;change (scalar_half Index64 Index) with 9223372036854775808;
    pose proof (tgs_oc _ Shape);unfold tg_channel_limit in *;lia).
  destruct (wcm_source_fields body loops s lane kind Check Kind) as [_ [_ [Forms _]]].
  destruct Forms as [[G [_ [_ [_ [_ [_ [Count _]]]]]]]|[pos [par [gb [_ [_ [_ [_ [Count _]]]]]]]]].
  - rewrite Count. unfold size. rewrite G,Nat.div_1_r.
    pose proof (Integer _ _ _ (tgf_oc _ _ _ Facts)) as H. rewrite tc_index_value in H by (change (0<=oc<index_limit);lia).
    exact H.
  - rewrite (Integer _ _ _ Count),tc_index_value by (change (0<=size<index_limit);lia);reflexivity.
Qed.

Definition wcm_channel_region :=
  fold_right RegionDo (RegionEnd YieldExit [wcm_yield loops])
    (wcm_weight_base loops::wf_fold_instruction t::wcm_lane_tail loops).

Lemma wcm_channel_eval : forall fuel env memory types vals final b p c k acc xview wview biasview,
  wcm_root_bound (wf_root t) env ->
  env (tid_base base)=Some (ScalarBinding (Bits Index (b*stride))) ->
  env (wf_column t)=Some (ScalarBinding (Bits Index p)) ->
  env (tid_channel base)=Some (ScalarBinding (Bits Index c)) ->
  env (wcm_induction loops)=Some (ScalarBinding (Bits Index k)) ->
  env (wcm_carry loops)=Some (tc_word_binding acc) ->
  env (tid_input base)=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight base)=Some (FloatingMemrefBinding Binary32 wview) ->
  env (wcml_bias lane)=Some (FloatingMemrefBinding Binary32 biasview) ->
  0<=b -> 0<=p<plane -> 0<=c<oc ->
  b*stride+stride<index_limit -> c*terms+oc*terms<index_limit ->
  4*Z.of_nat (tg_plane s)<index_limit -> plane<index_limit ->
  eval_region_in_context fuel Index64 cfg context YieldExit types wcm_channel_region env memory=Returned (vals,final) ->
  vals=[tc_word_binding (wcm_channel_step memory xview wview biasview b p c k acc)] /\ final=memory.
Proof.
  intros fuel env memory types vals final b p c k acc xview wview biasview Root Base Pos Channel Induction Carry X W Bias
    B P K Addr Weight Plane Lout Run.
  destruct (wcm_source_fields body loops s lane kind Check Kind) as [NB [_ [_ [WB [Tail [Yield [_ [_ [Scale [SumKind _]]]]]]]]]].
  pose proof (tgf_root _ _ _ Facts) as Constants.
  pose proof (wcm_root_integer _ _ Constants Root) as Integer.
  assert (IndexBound:forall id z, tc_constant_is (wf_root t) id Index z=true -> 0<=z<index_limit ->
    env id=Some (ScalarBinding (Bits Index z))).
  { intros id z Is R. rewrite (Integer _ _ _ Is),tc_index_value by exact R. reflexivity. }
  assert (Words:tc_word_constants base env).
  { constructor; unfold base; first
      [rewrite (Integer _ _ _ (tgf_mag _ _ _ Facts))|rewrite (Integer _ _ _ (tgf_inf _ _ _ Facts))
      |rewrite (Integer _ _ _ (tgf_half _ _ _ Facts))|rewrite (Integer _ _ _ (tgf_keep _ _ _ Facts))
      |rewrite (Integer _ _ _ (tgf_nan _ _ _ Facts))]; reflexivity. }
  pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts)) as Shape.
  assert (TR:0<=terms<index_limit) by (pose proof (tgs_terms _ Shape); unfold tg_term_limit in *;
    unfold terms,index_limit; change (scalar_half Index64 Index) with 9223372036854775808; lia).
  pose proof (IndexBound _ _ (tgf_terms _ _ _ Facts) TR) as Terms.
  change (env (tid_terms base)=Some (ScalarBinding (Bits Index terms))) in Terms.
  assert (Zero:env (wf_zero t)=Some (ScalarBinding (Bits Index 0))) by (rewrite (Integer _ _ _ (tgf_zero _ _ _ Facts)); reflexivity).
  assert (One:env (wf_one t)=Some (ScalarBinding (Bits Index 1))) by (rewrite (Integer _ _ _ (tgf_one _ _ _ Facts)); reflexivity).
  assert (Init:forall init,wf_initial t=[init] -> env init=Some (tc_word_binding 0)).
  { intros init E. destruct (tgf_initial _ _ _ Facts) as [z [Zid Found]]. rewrite E in Zid; injection Zid as <-.
    apply (Root _ _ _ (tc_root_float_zero_member _ _ Found)); reflexivity. }
  pose proof (wcm_root_float _ _ _ _ Root Scale) as Sc.
  change (eval_region_in_context fuel Index64 cfg context YieldExit types
    (RegionDo (wcm_weight_base loops) (RegionDo (wf_fold_instruction t)
       (fold_right RegionDo (RegionEnd YieldExit [wcm_yield loops]) (wcm_lane_tail loops))))
    env memory=Returned (vals,final)) in Run.
  destruct (tc_erase_scalar_inv _ _ _ _ WB) as [op [WIs [Op Ty]]]. rewrite WIs in Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f [e [m [_ [Instr Rest]]]]].
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context Instr) as [vs [v [Args [Val [Bound ->]]]]].
  change (lookup_scalars env [tid_channel base;tid_terms base]=Returned vs) in Args. cbn [lookup_scalars] in Args. rewrite Channel,Terms in Args.
  cbn [bind_execution] in Args. injection Args as <-.
  apply (tc_eval_binary _ _ Mul) in Val; [|exact Op|cbn; tauto].
  rewrite Ty in Val. cbn [tc_binary_value tc_index_op tc_op scalar_result] in Val.
  rewrite tc_index_value in Val by (change (scalar_half Index64 Index) with index_limit; nia). subst v.
  pose proof (tc_fresh _ _ _ _ Bound) as Wbase. pose proof (tc_keeps_fresh _ _ _ _ Bound) as Kept.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Rest) as [f' [e' [m [_ [Dot After]]]]].
  destruct (tg_term_loop t ids s cfg context Facts Context e f' memory e' m (b*stride) (c*terms) p xview wview
    (fun id z Is R=>Kept _ _ (IndexBound id z Is R)) (tc_word_constants_keep _ _ _ Words Kept)
    (Kept _ _ Zero) (Kept _ _ One) (Kept _ _ Terms) (Kept _ _ Base) Wbase (Kept _ _ Pos)
    (fun init E=>Kept _ _ (Init init E)) (Kept _ _ X) (Kept _ _ W)
    ltac:(unfold stride; nia) ltac:(nia) P Addr ltac:(rewrite Nat2Z.inj_mul; exact Weight) Plane Lout Dot) as [Keeps [_ [Sum ->]]].
  rewrite Tail,Yield in After. pose proof (tgf_value _ _ _ Facts) as Value.
  rewrite (tgf_bias _ _ _ Facts),NB in Value.
  unfold wcm_channel_step. rewrite <-SumKind.
  apply (wcm_lane_eval lane (wcm_induction loops) (wf_value t) (wcm_carry loops) f' cfg context e' memory types vals final k _ acc _ biasview Context (Keeps _ _ (Kept _ _ Induction))
    ltac:(rewrite Value; exact Sum) (Keeps _ _ (Kept _ _ Carry)) (Keeps _ _ (Kept _ _ Sc))
    (Keeps _ _ (Kept _ _ Bias)) After).
Qed.

(** The channel setup: none in the plain form (the conv channel is the loop's [k]), [base + k] in the grouped
    form. [g0] is the group's first conv channel. *)
Definition wcm_group_ready (env:runtime_environment) g0 :=
  (wcm_channel_setup loops=[] /\ g0=0) \/
  exists gb,map tc_erase (wcm_channel_setup loops)=wcm_grouped_channel loops ids gb /\
    env gb=Some (ScalarBinding (Bits Index g0)).

Lemma wcm_group_ready_keep env env' g0 : wcm_group_ready env g0 -> tc_keeps env env' -> wcm_group_ready env' g0.
Proof. intros [R|[gb [E G]]] Keep;[left;exact R|right;exists gb;split;[exact E|apply Keep,G]]. Qed.

Lemma wcm_group_eval : forall fuel env memory types vals final b p g0 k acc xview wview biasview,
  wcm_root_bound (wf_root t) env ->
  env (tid_base base)=Some (ScalarBinding (Bits Index (b*stride))) ->
  env (wf_column t)=Some (ScalarBinding (Bits Index p)) ->
  wcm_group_ready env g0 ->
  env (wcm_induction loops)=Some (ScalarBinding (Bits Index k)) ->
  env (wcm_carry loops)=Some (tc_word_binding acc) ->
  env (tid_input base)=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight base)=Some (FloatingMemrefBinding Binary32 wview) ->
  env (wcml_bias lane)=Some (FloatingMemrefBinding Binary32 biasview) ->
  0<=b -> 0<=p<plane -> 0<=g0 -> 0<=k -> g0+k<oc -> oc<index_limit ->
  b*stride+stride<index_limit -> 2*(oc*terms)<index_limit ->
  4*Z.of_nat (tg_plane s)<index_limit -> plane<index_limit ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (wf_fold_region o) env memory=Returned (vals,final) ->
  vals=[tc_word_binding (wcm_channel_step memory xview wview biasview b p (g0+k) k acc)] /\ final=memory.
Proof.
  intros fuel env memory types vals final b p g0 k acc xview wview biasview Root Base Pos Ready Induction Carry X W Bias
    B P G0 K C OcL Addr Weight Plane Lout Run.
  assert (T0:0<=terms) by (unfold terms;lia).
  assert (WeightC:(g0+k)*terms+oc*terms<index_limit) by nia.
  change (eval_region_in_context fuel Index64 cfg context YieldExit types
    (fold_right RegionDo (RegionEnd YieldExit [wcm_yield loops])
      (wcm_channel_setup loops++wcm_weight_base loops::wf_fold_instruction t::wcm_lane_tail loops))
    env memory=Returned (vals,final)) in Run.
  rewrite fold_right_app in Run. fold wcm_channel_region in Run.
  destruct Ready as [[Empty ->]|[gb [Erase Gb]]].
  - destruct (wcm_source_fields body loops s lane kind Check Kind) as [_ [_ [Forms _]]].
    destruct Forms as [[_ [_ [_ [_ [_ [_ [_ Same]]]]]]]|[pos [par [gb [_ [_ [_ [_ [_ [_ [_ [_ Chan]]]]]]]]]]]].
    + rewrite Empty in Run. cbn [fold_right] in Run.
      exact (wcm_channel_eval fuel env memory types vals final b p (0+k) k acc xview wview biasview Root Base Pos
        ltac:(rewrite Z.add_0_l;unfold base,ids,t;rewrite <-Same;exact Induction) Induction Carry X W Bias B P ltac:(lia) Addr ltac:(lia) Plane Lout Run).
    + rewrite Empty in Chan. discriminate.
  - destruct (wcm_channel_setup loops) as [|chan [|]];try discriminate. injection Erase as Erase.
    cbn [fold_right] in Run.
    destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f [e [m [_ [Instr Rest]]]]].
    destruct (wcm_index_step _ _ _ _ _ _ Add _ _ g0 k _ _ _ _ Context Erase ltac:(cbn;tauto) Gb Induction
      ltac:(cbn [tc_binary_value];change (scalar_half Index64 Index) with index_limit;nia) Instr) as [Chan [Keep ->]].
    cbn [tc_binary_value] in Chan.
    exact (wcm_channel_eval f e memory types vals final b p (g0+k) k acc xview wview biasview
      (wcm_root_keep _ _ _ Root Keep) (Keep _ _ Base) (Keep _ _ Pos) Chan (Keep _ _ Induction) (Keep _ _ Carry)
      (Keep _ _ X) (Keep _ _ W) (Keep _ _ Bias) B P ltac:(lia) Addr WeightC Plane Lout Rest).
Qed.

(** The output word [j] of image [b]: the fold over the [OC/n] channels [k] of group [j mod n] at conv position
    [j / n], channel [(j mod n)*(OC/n) + k], bias word [k]. For [n = 1] it is the fold of every channel at [j]. *)
Definition wcm_pixel_word memory xv wv bv b j :=
  tc_zfold (fun k acc=>wcm_channel_step memory xv wv bv b (j/groups) ((j mod groups)*size+k) k acc)
    0 (tg_out_channels s/wcm_groups loops) (wcm_seed_word kind).

Theorem wcm_pixel_store : forall env memory fuel after images b j xview wview bview oview,
  wcm_root_bound (wf_root t) env ->
  env (tid_base base)=Some (ScalarBinding (Bits Index (b*stride))) ->
  env (wcm_obase loops)=Some (ScalarBinding (Bits Index (b*(groups*plane)))) ->
  env (wcm_column loops)=Some (ScalarBinding (Bits Index j)) ->
  env (tid_input base)=Some (FloatingMemrefBinding Binary32 xview) ->
  env (tid_weight base)=Some (FloatingMemrefBinding Binary32 wview) ->
  env (wcml_bias lane)=Some (FloatingMemrefBinding Binary32 bview) ->
  env (wf_view t)=Some (FloatingMemrefBinding Binary32 oview) ->
  view_element oview=Store32 -> view_offset oview=0 -> view_strides oview=[1] ->
  wcm_sizes (wcm_groups loops) images -> 0<=b<images -> 0<=j<groups*plane ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (wf_column_region o) env memory=Returned ([],after) ->
  exists allocation,memory (view_allocation oview)=Some allocation /\
    after=subgroup_output_memory memory (view_allocation oview) allocation
      (write_bytes (allocation_cells allocation) (4*(b*(groups*plane)+j)) (encode_integer (config_byte_order cfg) Store32
        (wcm_pixel_word memory xview wview bview b j))).
Proof.
  intros env memory fuel after images b j xview wview bview oview Root Base Obase Col X W Bias Out
    Element Offset Strides [Im [Stride [Plane [Oc [Pl [Wt [InCap [GP OutCap]]]]]]]] Image J Run.
  destruct (wcm_source_fields body loops s lane kind Check Kind) as [NB [_ [Forms [_ [_ [_ [OTail [Seed _]]]]]]]].
  destruct wcm_groups_split as [Split G1].
  assert (Gpos:0<groups) by (unfold groups;lia).
  assert (SizeOc:groups*size=oc) by (unfold groups,size,oc;rewrite <-Nat2Z.inj_mul,Split;reflexivity).
  assert (Size0:0<=size) by (unfold size;lia).
  pose proof (wcm_root_integer _ _ (tgf_root _ _ _ Facts) Root) as Integer.
  assert (Zero:env (wf_zero t)=Some (ScalarBinding (Bits Index 0))) by (rewrite (Integer _ _ _ (tgf_zero _ _ _ Facts));reflexivity).
  assert (One:env (wf_one t)=Some (ScalarBinding (Bits Index 1))) by (rewrite (Integer _ _ _ (tgf_one _ _ _ Facts));reflexivity).
  pose proof (wcm_root_float _ _ _ _ Root Seed) as Init.
  assert (Pdiv:0<=j/groups<plane) by (split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
  assert (Gmod:0<=j mod groups<groups) by (apply Z.mod_pos_bound;lia).
  (* the column setup: the conv position, and the group's first channel *)
  assert (Column:exists fuel' env',
    tc_keeps env env' /\ env' (wf_column t)=Some (ScalarBinding (Bits Index (j/groups))) /\
    wcm_group_ready env' ((j mod groups)*size) /\
    eval_region_in_context fuel' Index64 cfg context YieldExit [] (RegionDo (wf_fold_instruction o) (wf_after_fold o))
      env' memory=Returned ([],after)).
  { change (eval_region_in_context fuel Index64 cfg context YieldExit []
      (fold_right RegionDo (RegionDo (wf_fold_instruction o) (wf_after_fold o)) (wcm_column_setup loops))
      env memory=Returned ([],after)) in Run.
    destruct Forms as [[Gr [_ [_ [Same [Empty [Chan _]]]]]]|[pos [par [gb [Setup [_ [_ [Gid [_ [_ [_ [Cols _]]]]]]]]]]]].
    - assert (G:groups=1) by (unfold groups;rewrite Gr;reflexivity). rewrite G,Z.div_1_r,Z.mod_1_r.
      rewrite Empty in Run. exists fuel,env. split;[intros ? ? H;exact H|]. split;[unfold t;rewrite <-Same;exact Col|].
      split;[left;split;[exact Chan|reflexivity]|exact Run].
    - rewrite Setup in Run. cbn [fold_right] in Run. cbn [map] in Cols. injection Cols as E0 E1 E2.
      assert (Groups:env (tc_operand pos 1)=Some (ScalarBinding (Bits Index groups)))
        by (rewrite (Integer _ _ _ Gid),tc_index_value by (change (0<=groups<index_limit);nia);reflexivity).
      destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f0 [e0 [m0 [_ [I0 R0]]]]].
      destruct (wcm_index_step _ _ _ _ _ _ DivU _ _ j groups _ _ _ _ Context E0 ltac:(cbn;tauto) Col Groups
        ltac:(cbn [tc_binary_value];change (scalar_half Index64 Index) with index_limit;nia) I0) as [Pos [K0 ->]].
      destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ R0) as [f1 [e1 [m1 [_ [I1 R1]]]]].
      destruct (wcm_index_step _ _ _ _ _ _ RemU _ _ j groups _ _ _ _ Context E1 ltac:(cbn;tauto) (K0 _ _ Col)
        (K0 _ _ Groups) ltac:(cbn [tc_binary_value];change (scalar_half Index64 Index) with index_limit;nia) I1) as [Par [K1 ->]].
      destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ R1) as [f2 [e2 [m2 [_ [I2 R2]]]]].
      destruct (wcm_index_step _ _ _ _ _ _ Mul _ _ (j mod groups) size _ _ _ _ Context E2 ltac:(cbn;tauto) Par
        (K1 _ _ (K0 _ _ (wcm_count_value env Root))) ltac:(cbn [tc_binary_value];change (scalar_half Index64 Index) with index_limit;nia) I2)
        as [Gb [K2 ->]].
      exists f2,e2. split;[intros ? ? H;apply K2,K1,K0,H|]. split;[exact (K2 _ _ (K1 _ _ Pos))|].
      split;[right;exists (tc_result gb);split;[|exact Gb]|exact R2].
      destruct (wcm_source_fields body loops s lane kind Check Kind) as [_ [_ [Forms' _]]].
      destruct Forms' as [[_ [_ [_ [_ [Empty _]]]]]|[pos' [par' [gb' [Setup' [_ [_ [_ [_ [_ [_ [_ Chan]]]]]]]]]]]];
        [rewrite Setup in Empty;discriminate|].
      rewrite Setup in Setup'. injection Setup' as -> -> ->. exact Chan. }
  destruct Column as [fuel' [env' [Keep [Pos [Ready Run']]]]]. clear Run.
  assert (HCount:env' (wf_count o)=Some (ScalarBinding (Bits Index size)))
    by (apply Keep,wcm_count_value,Root).
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run') as [f [e [m [_ [Fold After]]]]].
  assert (SizeR:0<=size<index_limit) by nia.
  destruct (warp_fold_unit_loop Index64 cfg _ _ _ _ _ _ _ _ _ _ _ _ _ size _ _ (Keep _ _ Zero) HCount (Keep _ _ One) SizeR Fold)
    as [values [out [Initial [_ [Loop Bound]]]]].
  change (lookup_bindings env' [wcm_seed loops]=Returned values) in Initial. cbn [lookup_bindings] in Initial.
  rewrite (Keep _ _ Init) in Initial; injection Initial as <-.
  match type of Loop with run_runtime_for _ _ _ ?iteration _ _ _ _ _=Returned _ =>
    assert (Each:forall k acc vals next,0<=k<size -> True ->
      iteration k [tc_word_binding acc] memory=Returned (vals,next) ->
      vals=[tc_word_binding (wcm_channel_step memory xview wview bview b (j/groups) ((j mod groups)*size+k) k acc)] /\
      next=memory) end.
  { intros k acc vals next K _ Iter.
    cbv beta in Iter.
    match type of Iter with context[bind_runtime_values ?parent ?names ?args] =>
      destruct (bind_runtime_values parent names args) as [local| | | |] eqn:Bind end;
      cbn [bind_execution] in Iter; try discriminate.
    change (bind_runtime_values env' [wcm_induction loops;wcm_carry loops]
      [ScalarBinding (make_bits Index64 Index k);tc_word_binding acc]=Returned local) in Bind.
    destruct (tc_bind_two _ _ _ _ _ _ Bind) as [Ind [Carry Keep2]].
    rewrite tc_index_value in Ind by (change (0<=k<index_limit); lia).
    assert (Below:(j mod groups)*size+k<oc) by nia.
    exact (wcm_group_eval _ local memory _ vals next b (j/groups) ((j mod groups)*size) k acc xview wview bview
      (wcm_root_keep _ _ _ Root (fun i v H=>Keep2 _ _ (Keep _ _ H))) (Keep2 _ _ (Keep _ _ Base)) (Keep2 _ _ Pos)
      (wcm_group_ready_keep _ _ _ Ready Keep2) Ind Carry
      (Keep2 _ _ (Keep _ _ X)) (Keep2 _ _ (Keep _ _ W)) (Keep2 _ _ (Keep _ _ Bias))
      ltac:(lia) Pdiv ltac:(nia) ltac:(lia) Below ltac:(lia) ltac:(unfold stride in *;nia) Wt Pl ltac:(lia) Iter). }
  destruct (tc_unit_fold (fun _=>True) _ _ _ _ size
    (fun k acc=>wcm_channel_step memory xview wview bview b (j/groups) ((j mod groups)*size+k) k acc)
    memory 0 (wcm_seed_word kind) out m (fun _ _ _=>I) Each I Loop) as [Words ->].
  rewrite Z.sub_0_r in Words. unfold size in Words. rewrite Nat2Z.id in Words. subst out.
  change (bind_runtime_values env' [wf_row t] [tc_word_binding (wcm_pixel_word memory xview wview bview b j)]=Returned e) in Bound.
  cbn [bind_runtime_values] in Bound.
  destruct (bind_fresh env' (wf_row t) _) as [local| | | |] eqn:Bind; cbn [bind_execution] in Bound; try discriminate.
  injection Bound as <-. pose proof (tc_fresh _ _ _ _ Bind) as Stored. pose proof (tc_keeps_fresh _ _ _ _ Bind) as Keep3.
  unfold wf_after_fold in After. change (wf_tail o) with (wcm_tail loops) in After.
  destruct (wcm_tail loops) as [|instr [|]]; cbn [map] in OTail; try discriminate. injection OTail as Tail.
  cbn [fold_right] in After.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ After) as [f2 [e2 [m2 [_ [Instr Store]]]]].
  destruct (wcm_index_step _ _ _ _ _ _ Add _ _ (b*(groups*plane)) j _ _ _ _ Context Tail ltac:(cbn;tauto)
    (Keep3 _ _ (Keep _ _ Obase)) (Keep3 _ _ (Keep _ _ Col)) ltac:(cbn [tc_binary_value];nia) Instr) as [Hidx [Last ->]].
  cbn [tc_binary_value] in Hidx.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Store) as [f3 [e3 [m3 [_ [Instr' End]]]]].
  destruct (subgroup_source_empty_end _ _ _ _ _ _ _ _ _ End) as [_ ->].
  change (wf_store o) with (StoreInstruction (wf_view t) (wf_row t) [wcm_index loops]) in Instr'.
  unfold eval_instruction_in_context in Instr';rewrite Context in Instr';cbn [bind_execution] in Instr'.
  unfold lookup_runtime_view in Instr';rewrite (Last _ _ (Keep3 _ _ (Keep _ _ Out))) in Instr';cbn [bind_execution] in Instr'.
  unfold lookup_binding in Instr';rewrite (Last _ _ Stored) in Instr';cbn [bind_execution] in Instr'.
  cbn [lookup_scalars] in Instr';rewrite Hidx in Instr';cbn [bind_execution] in Instr'.
  cbn [tc_word_binding bind_execution] in Instr'.
  match type of Instr' with context[eval_runtime_memref_store ?a ?c ?d ?m ?v ?x ?is] =>
    destruct (eval_runtime_memref_store a c d m v x is) as [written| | | |] eqn:Written end;
    cbn [bind_execution] in Instr';try discriminate.
  injection Instr' as _ <-.
  destruct (subgroup_fp32_store_effect _ _ _ _ _ _ _ Element Offset Strides Written)
    as [raw [allocation [Binding [_ [Present Final]]]]].
  injection Binding as <-. exists allocation; auto.
Qed.
End Channel.
