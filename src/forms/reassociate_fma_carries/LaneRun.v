(** * A complete candidate lane.
    The capture prefix binds the block index and activity flag; an active lane
    then runs a renamed copy of the original block body, whose result is the
    observed FMA chain of that block; an inactive lane yields its carry. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingMode FloatingValue FloatingOps RuntimeBinding RuntimeTypes RuntimeStructured Structured ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming StructuredFuelMonotonicity IterationFootprints StructuredBindingFrame ParallelCoordinateExecution.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.readonly Require Import ReadonlyRegion.
From Kcert.Forms.distribute_carries Require Import CarryComponentExecution.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax CandidateSyntax ScopedPrefix Chains LaneSemantics LaneIndex Observer.
Import ListNotations.

Lemma scalar_instruction_step : forall iw cfg context fuel run result operation operands env memory local final,
  check_execution_context iw context=Returned tt ->
  eval_instruction_in_context iw cfg context fuel run (ScalarInstruction result operation operands) env memory=Returned (local,final) ->
  final=memory /\ exists arguments value,lookup_scalars env operands=Returned arguments /\
    eval_scalar iw operation arguments=Returned value /\ bind_fresh env result (ScalarBinding value)=Returned local.
Proof.
  intros iw cfg context fuel run result operation operands env memory local final Context Run.
  unfold eval_instruction_in_context in Run;rewrite Context in Run;cbn [bind_execution] in Run.
  destruct (lookup_scalars env operands) as [arguments| | | |] eqn:Arguments;cbn [bind_execution] in Run;try discriminate.
  destruct (eval_scalar iw operation arguments) as [value| | | |] eqn:Value;cbn [bind_execution] in Run;try discriminate.
  destruct (bind_fresh env result (ScalarBinding value)) as [bound| | | |] eqn:Bound;cbn [bind_execution] in Run;try discriminate.
  inversion Run;subst;split;[reflexivity|];exists arguments,value;auto.
Qed.
Lemma bind_fresh_lookup : forall env id value next,bind_fresh env id value=Returned next -> next id=Some value.
Proof. intros env id value next H;unfold bind_fresh in H;destruct (env id);[discriminate|];inversion H;subst;cbn;rewrite Nat.eqb_refl;reflexivity. Qed.
Lemma lookup_two_scalars : forall env first second arguments,
  lookup_scalars env [first;second]=Returned arguments ->
  exists x y,env first=Some (ScalarBinding x) /\ env second=Some (ScalarBinding y) /\ arguments=[x;y].
Proof.
  intros env first second arguments H;cbn [lookup_scalars] in H.
  destruct (env first) as [[x| | |]|];try discriminate;cbn [bind_execution] in H.
  destruct (env second) as [[y| | |]|];try discriminate;cbn [bind_execution] in H.
  inversion H;subst;exists x,y;auto.
Qed.

Section Index.
Variable iw:index_width.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context iw context=Returned tt.
Variable shape:fma_source_shape.
Variable candidate:fma_candidate_shape.
Variable lane:fma_lane_shape.
Record lane_index_facts := {
  index_mul:index_binaryb Mul (lane_mul lane)=true /\ scalar_result (lane_mul lane)=Index;
  index_add:index_binaryb Add (lane_add lane)=true /\ scalar_result (lane_add lane)=Index;
  index_div:index_binaryb DivU (lane_div lane)=true /\ scalar_result (lane_div lane)=Index;
  index_rem:index_binaryb RemU (lane_rem lane)=true /\ scalar_result (lane_rem lane)=Index;
  index_less:index_lessb (lane_less lane)=true /\ scalar_result (lane_less lane)=Integer W1;
  index_captures:forallb (fun instruction=>match instruction with ScalarInstruction _ _ _=>true | _=>false end) (lane_captures lane)=true
}.
Lemma normalize_small : forall z,0<=z<scalar_modulus iw Index -> normalize_bits iw Index z=z.
Proof. intros z Range;unfold normalize_bits;apply Z.mod_small;exact Range. Qed.
Lemma scalar_prefix_memory : forall instructions fuel env memory rest local final,
  forallb (fun instruction=>match instruction with ScalarInstruction _ _ _=>true | _=>false end) instructions=true ->
  eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (rest,(local,final)) ->
  final=memory /\ forall id value,env id=Some value -> local id=Some value.
Proof.
  induction instructions as [|instruction following IH];intros fuel env memory rest local final Scalars Run;cbn [eval_instruction_prefix] in Run.
  - inversion Run;subst;auto.
  - apply Bool.andb_true_iff in Scalars as [Head Tail].
    rewrite Context in Run;cbn [bind_execution] in Run.
    destruct fuel as [|fuel];[discriminate|].
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env memory)
      as [[next state]| | | |] eqn:Step;cbn [bind_execution] in Run;try discriminate.
    destruct instruction;try discriminate.
    destruct (scalar_instruction_step _ _ _ _ _ _ _ _ _ _ _ _ Context Step) as [-> [arguments [value [_ [_ Bound]]]]].
    destruct (IH _ _ _ _ _ _ Tail Run) as [Same Preserved];split;[exact Same|].
    intros id held Held;apply Preserved;eapply bind_fresh_preserves_existing;eassumption.
Qed.
Lemma scalar_prefix_peel : forall fuel result operation operands following env memory out,
  eval_instruction_prefix fuel iw cfg context (ScalarInstruction result operation operands::following) env memory=Returned out ->
  exists fuel' arguments value next,lookup_scalars env operands=Returned arguments /\
    eval_scalar iw operation arguments=Returned value /\ bind_fresh env result (ScalarBinding value)=Returned next /\
    eval_instruction_prefix fuel' iw cfg context following next memory=Returned out.
Proof.
  intros fuel result operation operands following env memory out Run;cbn [eval_instruction_prefix] in Run.
  rewrite Context in Run;cbn [bind_execution] in Run.
  destruct fuel as [|fuel];[discriminate|].
  destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
    (ScalarInstruction result operation operands) env memory) as [[next state]| | | |] eqn:Step;cbn [bind_execution] in Run;try discriminate.
  destruct (scalar_instruction_step _ _ _ _ _ _ _ _ _ _ _ _ Context Step) as [-> [arguments [value [A [V B]]]]].
  exists fuel,arguments,value,next;auto.
Qed.
Theorem lane_index_run : forall (facts:lane_index_facts) fuel env memory rest local final (t lanes blocks lane_index:Z),
  env (candidate_tile candidate)=Some (ScalarBinding (Bits Index t)) ->
  env (candidate_width candidate)=Some (ScalarBinding (Bits Index (32*lanes))) ->
  env (lane_offset lane)=Some (ScalarBinding (Bits Index (32*lane_index))) ->
  env (candidate_thirty_two candidate)=Some (ScalarBinding (Bits Index 32)) ->
  env (loop_upper (shape_fold shape))=Some (ScalarBinding (Bits Index blocks)) ->
  0<=t -> 0<=lane_index -> 0<blocks -> blocks<scalar_modulus iw Index ->
  t*(32*lanes)+32*lane_index<scalar_modulus iw Index -> 0<=lanes ->
  eval_instruction_prefix fuel iw cfg context (render_lane_index shape candidate lane) env memory=Returned (rest,(local,final)) ->
  final=memory /\
  local (lane_block lane)=Some (ScalarBinding (Bits Index ((t*lanes+lane_index) mod blocks))) /\
  local (lane_active lane)=Some (ScalarBinding (make_bits iw (Integer W1) (if t*lanes+lane_index<?blocks then 1 else 0))) /\
  (forall id value,env id=Some value -> local id=Some value).
Proof.
  intros facts fuel env memory rest local final t lanes blocks lane_index Tile Width Offset ThirtyTwo Upper
    Nonnegative LaneNonnegative Blocks BlocksRange Range LanesNonnegative Run.
  destruct (index_mul facts) as [Mul MulType];destruct (index_add facts) as [Add AddType].
  destruct (index_div facts) as [Div DivType];destruct (index_rem facts) as [Rem RemType].
  destruct (index_less facts) as [Less LessType].
  assert (Modulus:0<scalar_modulus iw Index) by apply scalar_modulus_positive.
  assert (Raw:normalize_bits iw Index (normalize_bits iw Index (normalize_bits iw Index (t*(32*lanes))+32*lane_index)/32)=t*lanes+lane_index).
  { assert (P:0<=t*(32*lanes)) by nia.
    rewrite (normalize_small (t*(32*lanes))) by lia.
    rewrite (normalize_small (t*(32*lanes)+32*lane_index)) by lia.
    replace (t*(32*lanes)+32*lane_index) with ((t*lanes+lane_index)*32) by ring.
    rewrite Z.div_mul by lia.
    apply normalize_small;nia. }
  remember (32*lanes) as width eqn:EWidth;remember (32*lane_index) as offset eqn:EOffset.
  unfold render_lane_index in Run;rewrite instruction_prefix_append in Run.
  set (five:=[ScalarInstruction (lane_tile_base lane) (lane_mul lane) [candidate_tile candidate;candidate_width candidate];
    ScalarInstruction (lane_virtual lane) (lane_add lane) [lane_tile_base lane;lane_offset lane];
    ScalarInstruction (lane_raw lane) (lane_div lane) [lane_virtual lane;candidate_thirty_two candidate];
    ScalarInstruction (lane_block lane) (lane_rem lane) [lane_raw lane;loop_upper (shape_fold shape)];
    ScalarInstruction (lane_active lane) (lane_less lane) [lane_raw lane;loop_upper (shape_fold shape)]]) in Run.
  destruct (eval_instruction_prefix fuel iw cfg context five env memory) as [[r1 [e5 m5]]| | | |] eqn:Five;
    cbn [bind_execution] in Run;try discriminate.
  destruct (scalar_prefix_memory _ _ _ _ _ _ _ (index_captures facts) Run) as [Same Preserved];subst final.
  unfold five in Five.
  destruct (scalar_prefix_peel _ _ _ _ _ _ _ _ Five) as [f1 [a1 [v1 [e1 [Args1 [Eval [Bind1 Five1]]]]]]].
  destruct (lookup_two_scalars _ _ _ _ Args1) as [x1 [y1 [X1 [Y1 ->]]]].
  rewrite Tile in X1;rewrite Width in Y1;injection X1 as <-;injection Y1 as <-.
  pose proof (eval_index_binary _ _ _ _ _ _ Mul ltac:(intros [E|E];discriminate) Eval) as V1;rewrite MulType in V1.
  destruct (scalar_prefix_peel _ _ _ _ _ _ _ _ Five1) as [f2 [a2 [v2 [e2 [Args2 [Eval0 [Bind2 Five2]]]]]]].
  destruct (lookup_two_scalars _ _ _ _ Args2) as [x2 [y2 [X2 [Y2 ->]]]].
  rewrite (bind_fresh_lookup _ _ _ _ Bind1),V1 in X2.
  rewrite (bind_fresh_preserves_existing _ _ _ _ Bind1 _ _ Offset) in Y2.
  injection X2 as <-;injection Y2 as <-.
  pose proof (eval_index_binary _ _ _ _ _ _ Add ltac:(intros [E|E];discriminate) Eval0) as V2;rewrite AddType in V2.
  destruct (scalar_prefix_peel _ _ _ _ _ _ _ _ Five2) as [f3 [a3 [v3 [e3 [Args3 [Eval1 [Bind3 Five3]]]]]]].
  destruct (lookup_two_scalars _ _ _ _ Args3) as [x3 [y3 [X3 [Y3 ->]]]].
  rewrite (bind_fresh_lookup _ _ _ _ Bind2),V2 in X3.
  rewrite (bind_fresh_preserves_existing _ _ _ _ Bind2 _ _ (bind_fresh_preserves_existing _ _ _ _ Bind1 _ _ ThirtyTwo)) in Y3.
  injection X3 as <-;injection Y3 as <-.
  pose proof (eval_index_binary iw DivU (lane_div lane) _ 32 _ Div ltac:(intros _;lia) Eval1) as V3;rewrite DivType in V3.
  destruct (scalar_prefix_peel _ _ _ _ _ _ _ _ Five3) as [f4 [a4 [v4 [e4 [Args4 [Eval2 [Bind4 Five4]]]]]]].
  destruct (lookup_two_scalars _ _ _ _ Args4) as [x4 [y4 [X4 [Y4 ->]]]].
  rewrite (bind_fresh_lookup _ _ _ _ Bind3),V3 in X4.
  rewrite (bind_fresh_preserves_existing _ _ _ _ Bind3 _ _ (bind_fresh_preserves_existing _ _ _ _ Bind2 _ _
    (bind_fresh_preserves_existing _ _ _ _ Bind1 _ _ Upper))) in Y4.
  injection X4 as <-;injection Y4 as <-.
  pose proof (eval_index_binary iw RemU (lane_rem lane) _ blocks _ Rem ltac:(intros _;lia) Eval2) as V4;rewrite RemType in V4.
  destruct (scalar_prefix_peel _ _ _ _ _ _ _ _ Five4) as [f5 [a5 [v5 [e5' [Args5 [Eval3 [Bind5 Five5]]]]]]].
  destruct (lookup_two_scalars _ _ _ _ Args5) as [x5 [y5 [X5 [Y5 ->]]]].
  rewrite (bind_fresh_preserves_existing _ _ _ _ Bind4 _ _ (bind_fresh_lookup _ _ _ _ Bind3)),V3 in X5.
  rewrite (bind_fresh_preserves_existing _ _ _ _ Bind4 _ _ (bind_fresh_preserves_existing _ _ _ _ Bind3 _ _
    (bind_fresh_preserves_existing _ _ _ _ Bind2 _ _ (bind_fresh_preserves_existing _ _ _ _ Bind1 _ _ Upper)))) in Y5.
  injection X5 as <-;injection Y5 as <-.
  pose proof (eval_index_less _ _ _ _ _ Less Eval3) as V5;rewrite LessType in V5.
  cbn [eval_instruction_prefix] in Five5;injection Five5 as <- <- <-.
  split;[reflexivity|].
  split;[|split].
  - apply Preserved.
    rewrite (bind_fresh_preserves_existing _ _ _ _ Bind5 _ _ (bind_fresh_lookup _ _ _ _ Bind4)),V4.
    f_equal;f_equal;unfold make_bits;rewrite Raw.
    f_equal;apply normalize_small;pose proof (Z.mod_pos_bound (t*lanes+lane_index) blocks Blocks);lia.
  - apply Preserved;rewrite (bind_fresh_lookup _ _ _ _ Bind5),V5;unfold make_bits;rewrite Raw;reflexivity.
  - intros id held Held;apply Preserved.
    repeat (eapply bind_fresh_preserves_existing;[eassumption|]);exact Held.
Qed.
End Index.

Section Active.
Variable iw:index_width.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context iw context=Returned tt.
Variable shape:fma_source_shape.
Variable lane:fma_lane_shape.
Variable scope:nat->Prop.
Variable rename:nat->nat.
(** Static renaming facts of one lane, checked by the pass. *)
Record lane_renaming_facts := {
  lane_injective:scoped_renaming_injective scope rename;
  lane_prefix_renamed:scoped_prefix scope rename (lane_prefix lane) (shape_block_prefix shape);
  lane_prefix_readonly:forallb readonly_instructionb (lane_prefix lane)=true;
  lane_term_renamed:scoped_structured_region scope rename (lane_term lane) (render_fma_term_region shape);
  lane_sub_names:rename (loop_lower (lane_sub lane))=loop_lower (shape_sub shape) /\
    rename (loop_upper (lane_sub lane))=loop_upper (shape_sub shape) /\ rename (loop_step (lane_sub lane))=loop_step (shape_sub shape) /\
    rename (loop_induction (lane_sub lane))=loop_induction (shape_sub shape) /\ rename (lane_sub_carry lane)=shape_sub_carry shape /\
    rename (lane_carry lane)=shape_fold_carry shape /\ rename (lane_sum lane)=shape_sub_result shape;
  lane_sub_scope:scope (loop_lower (lane_sub lane)) /\ scope (loop_upper (lane_sub lane)) /\ scope (loop_step (lane_sub lane)) /\
    scope (loop_induction (lane_sub lane)) /\ scope (lane_sub_carry lane) /\ scope (lane_carry lane) /\ scope (lane_sum lane)
}.
Theorem active_lane_body : forall (facts:lane_renaming_facts) block_support (block:fma_block_facts shape block_support)
  term_support (term:fma_term_facts shape term_support)
  fuel ofuel env row memory rest local final index c start flag,
  bind_runtime_values row [loop_induction (shape_fold shape);shape_fold_carry shape] [ScalarBinding (make_bits iw Index index);c]=Returned start ->
  scoped_renamed_environment scope rename env start ->
  env (lane_active lane)=Some (ScalarBinding (Bits (Integer W1) flag)) -> flag<>0%Z ->
  eval_instruction_prefix fuel iw cfg context (lane_prefix lane++[render_lane_sub lane]) env memory=Returned (rest,(local,final)) ->
  (fuel<=ofuel)%nat ->
  final=memory /\ exists terms,fma_observe_block iw cfg context ofuel shape row memory index=Returned terms /\
    local (lane_sum lane)=Some (fma_bind_chain c terms).
Proof.
  intros facts block_support block term_support term fuel ofuel env row memory rest local final index c start flag
    Bind Agree Active Nonzero Run Fuel.
  rewrite instruction_prefix_append in Run.
  destruct (eval_instruction_prefix fuel iw cfg context (lane_prefix lane) env memory) as [[r1 [e1 m1]]| | | |] eqn:Prefix;
    cbn [bind_execution] in Run;try discriminate.
  pose proof (readonly_structured_prefix_memory _ _ _ _ _ _ _ _ _ _ (lane_prefix_readonly facts) Prefix) as Same;subst m1.
  destruct (scoped_prefix_execution (lane_prefix lane) (shape_block_prefix shape) fuel scope rename iw cfg context env start memory r1 e1 memory
    Context (lane_injective facts) Agree (lane_prefix_renamed facts) Prefix) as [o1 [Original Updated]].
  cbn [eval_instruction_prefix] in Run;rewrite Context in Run;cbn [bind_execution] in Run.
  destruct r1 as [|r1];[discriminate|].
  destruct (eval_instruction_in_context iw cfg context r1 (eval_region_in_context r1 iw cfg context) (render_lane_sub lane) e1 memory)
    as [[after state]| | | |] eqn:Sub;cbn [bind_execution eval_instruction_prefix] in Run;try discriminate.
  injection Run as <- <- <-.
  assert (E1Active:e1 (lane_active lane)=Some (ScalarBinding (Bits (Integer W1) flag))).
  { eapply instruction_prefix_preserves_existing;[exact Prefix|exact Active]. }
  destruct (active_lane_sub_loop iw cfg context Context shape lane scope rename (lane_injective facts) (lane_term_renamed facts)
    (lane_sub_names facts) (lane_sub_scope facts) r1 e1 o1 memory after state Updated
    (ex_intro _ flag (conj E1Active Nonzero)) Sub) as [other [OriginalSub Mapped]].
  pose proof (instruction_prefix_fuel_bound _ _ _ _ _ _ _ _ _ _ Prefix) as Remaining.
  destruct (original_block_parts iw cfg context Context shape block_support block term_support term fuel r1 ofuel row memory index c start
    (S r1) o1 memory other state Bind Original OriginalSub Fuel ltac:(lia)) as [_ [-> [terms [Observed Value]]]].
  split;[reflexivity|];exists terms;split;[exact Observed|].
  destruct (lane_sub_scope facts) as [_ [_ [_ [_ [_ [_ SumScope]]]]]].
  destruct (lane_sub_names facts) as [_ [_ [_ [_ [_ [_ SumName]]]]]].
  rewrite (Mapped (lane_sum lane) SumScope),SumName;exact Value.
Qed.
End Active.

From Kcert.Analyses.execution Require Import RuntimeResultReadFrames.
From Kcert.Spec.ir Require Import StaticStructured.
Section Step.
Variable iw:index_width.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context iw context=Returned tt.
Variable shape:fma_source_shape.
Variable candidate:fma_candidate_shape.
Variable lane:fma_lane_shape.
Variable support:list nat.
Variable rename:nat->nat.
(** Identities of the lane besides its block, activity flag and carry. *)
Variable inner:list nat.
(** Identities defined inside the original block body. *)
Variable original_inner:list nat.
Definition lane_index_results := runtime_prefix_result_ids (render_lane_index shape candidate lane).
(** Every renamed identity is the block, the carry, an unchanged outer identity or a lane identity. *)
Definition lane_support_class (bound:list nat) id :=
  (id=lane_block lane /\ rename id=loop_induction (shape_fold shape)) \/
  (id=lane_carry lane /\ rename id=shape_fold_carry shape) \/
  (rename id=id /\ ~In id bound /\ ~In id lane_index_results /\ id<>loop_induction (shape_fold shape) /\ id<>shape_fold_carry shape) \/
  (In id inner /\ ~In id bound /\ ~In id lane_index_results /\ In (rename id) original_inner).
Theorem lane_step : forall (index_facts:lane_index_facts lane) (facts:lane_renaming_facts shape lane (fun id=>In id support) rename)
  block_support (block:fma_block_facts shape block_support) term_support (term:fma_term_facts shape term_support)
  bound row env memory fuel ofuel rest local final c (t lanes blocks lane_index:Z),
  (forall id,~In id bound -> env id=row id) ->
  (forall id,In id support -> lane_support_class bound id) ->
  (forall id,In id inner -> row id=None) ->
  (forall id,In id original_inner -> row id=None /\ id<>loop_induction (shape_fold shape) /\ id<>shape_fold_carry shape) ->
  row (loop_induction (shape_fold shape))=None -> row (shape_fold_carry shape)=None ->
  loop_induction (shape_fold shape)<>shape_fold_carry shape ->
  ~In (lane_carry lane) lane_index_results ->
  env (lane_carry lane)=Some c ->
  env (candidate_tile candidate)=Some (ScalarBinding (Bits Index t)) ->
  env (candidate_width candidate)=Some (ScalarBinding (Bits Index (32*lanes))) ->
  env (lane_offset lane)=Some (ScalarBinding (Bits Index (32*lane_index))) ->
  env (candidate_thirty_two candidate)=Some (ScalarBinding (Bits Index 32)) ->
  env (loop_upper (shape_fold shape))=Some (ScalarBinding (Bits Index blocks)) ->
  0<=t -> 0<=lane_index -> 0<blocks -> blocks<scalar_modulus iw Index ->
  t*(32*lanes)+32*lane_index<scalar_modulus iw Index -> 0<=lanes -> t*lanes+lane_index<scalar_modulus iw Index ->
  eval_instruction_prefix fuel iw cfg context (render_lane shape candidate lane) env memory=Returned (rest,(local,final)) ->
  (fuel<=ofuel)%nat ->
  loop_induction (lane_sub lane)<>lane_active lane /\ lane_sub_carry lane<>lane_active lane /\ lane_guard lane<>lane_sub_carry lane ->
  final=memory /\
  (if t*lanes+lane_index<?blocks
   then exists terms,fma_observe_block iw cfg context ofuel shape row memory (t*lanes+lane_index)=Returned terms /\
     local (lane_sum lane)=Some (fma_bind_chain c terms)
   else local (lane_sum lane)=Some c) /\
  (forall id,~In id (runtime_prefix_result_ids (render_lane shape candidate lane)) -> local id=env id).
Proof.
  intros index_facts facts block_support block term_support term bound row env memory fuel ofuel rest local final c t lanes blocks lane_index
    Outer Class Inner OriginalInner RowIndex RowCarry IndexCarry CarryIndex Carry Tile Width Offset ThirtyTwo Upper
    Nonnegative LaneNonnegative Blocks BlocksRange Range LanesNonnegative BlockRange Run Fuel Distinct.
  pose proof (actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ Run) as Outside.
  unfold render_lane in Run;rewrite instruction_prefix_append in Run.
  destruct (eval_instruction_prefix fuel iw cfg context (render_lane_index shape candidate lane) env memory) as [[r1 [e1 m1]]| | | |] eqn:IndexRun;
    cbn [bind_execution] in Run;try discriminate.
  pose proof (instruction_prefix_fuel_bound _ _ _ _ _ _ _ _ _ _ IndexRun) as R1.
  pose proof (actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ IndexRun) as IndexOutside.
  destruct (lane_index_run iw cfg context Context shape candidate lane index_facts fuel env memory r1 e1 m1 t lanes blocks lane_index
    Tile Width Offset ThirtyTwo Upper Nonnegative LaneNonnegative Blocks BlocksRange Range LanesNonnegative IndexRun)
    as [-> [BlockValue [ActiveValue _]]].
  assert (E1Carry:e1 (lane_carry lane)=Some c) by (rewrite IndexOutside by exact CarryIndex;exact Carry).
  destruct (t*lanes+lane_index<?blocks) eqn:Active.
  - apply Z.ltb_lt in Active.
    assert (Small:(t*lanes+lane_index) mod blocks=t*lanes+lane_index) by (apply Z.mod_small;lia).
    set (start:=fun other=>if Nat.eqb other (shape_fold_carry shape) then Some c else
      if Nat.eqb other (loop_induction (shape_fold shape)) then Some (ScalarBinding (make_bits iw Index (t*lanes+lane_index))) else row other).
    assert (Bind:bind_runtime_values row [loop_induction (shape_fold shape);shape_fold_carry shape]
      [ScalarBinding (make_bits iw Index (t*lanes+lane_index));c]=Returned start).
    { cbn [bind_runtime_values];unfold bind_fresh;rewrite RowIndex;cbn [bind_execution].
      destruct (Nat.eqb (shape_fold_carry shape) (loop_induction (shape_fold shape))) eqn:Same;
        [apply Nat.eqb_eq in Same;exfalso;apply IndexCarry;symmetry;exact Same|].
      rewrite RowCarry;cbn [bind_execution];reflexivity. }
    assert (Agree:scoped_renamed_environment (fun id=>In id support) rename e1 start).
    { intros id Inside;unfold start.
      destruct (Class id Inside) as [[-> Name]|[[-> Name]|[[Name [Unbound [NotIndex [NotFold NotCarry]]]]|[InInner [Unbound [NotIndex Mapped]]]]]].
      - rewrite Name,BlockValue,Small.
        destruct (Nat.eqb (loop_induction (shape_fold shape)) (shape_fold_carry shape)) eqn:Same;
          [apply Nat.eqb_eq in Same;contradiction|];rewrite Nat.eqb_refl.
        unfold make_bits;rewrite normalize_small by lia;reflexivity.
      - rewrite Name,Nat.eqb_refl;exact E1Carry.
      - rewrite Name.
        destruct (Nat.eqb id (shape_fold_carry shape)) eqn:C;[apply Nat.eqb_eq in C;contradiction|].
        destruct (Nat.eqb id (loop_induction (shape_fold shape))) eqn:I;[apply Nat.eqb_eq in I;contradiction|].
        rewrite IndexOutside by exact NotIndex;apply Outer;exact Unbound.
      - destruct (OriginalInner _ Mapped) as [Free [OtherIndex OtherCarry]].
        destruct (Nat.eqb (rename id) (shape_fold_carry shape)) eqn:C;[apply Nat.eqb_eq in C;contradiction|].
        destruct (Nat.eqb (rename id) (loop_induction (shape_fold shape))) eqn:I;[apply Nat.eqb_eq in I;contradiction|].
        rewrite Free,IndexOutside by exact NotIndex;rewrite Outer by exact Unbound;apply Inner;exact InInner. }
    assert (Flag:e1 (lane_active lane)=Some (ScalarBinding (Bits (Integer W1) 1))).
    { rewrite ActiveValue;reflexivity. }
    destruct (active_lane_body iw cfg context Context shape lane (fun id=>In id support) rename facts block_support block term_support term
      r1 ofuel e1 row memory rest local final (t*lanes+lane_index) c start 1 Bind Agree Flag ltac:(discriminate) Run ltac:(lia))
      as [-> [terms [Observed Sum]]].
    split;[reflexivity|split;[exists terms;split;[exact Observed|exact Sum]|exact Outside]].
  - rewrite instruction_prefix_append in Run.
    destruct (eval_instruction_prefix r1 iw cfg context (lane_prefix lane) e1 memory) as [[r2 [e2 m2]]| | | |] eqn:PrefixRun;
      cbn [bind_execution] in Run;try discriminate.
    pose proof (readonly_structured_prefix_memory _ _ _ _ _ _ _ _ _ _ (lane_prefix_readonly _ _ _ _ facts) PrefixRun);subst m2.
    cbn [eval_instruction_prefix] in Run;rewrite Context in Run;cbn [bind_execution] in Run.
    destruct r2 as [|r2];[discriminate|].
    destruct (eval_instruction_in_context iw cfg context r2 (eval_region_in_context r2 iw cfg context) (render_lane_sub lane) e2 memory)
      as [[after state]| | | |] eqn:Sub;cbn [bind_execution eval_instruction_prefix] in Run;try discriminate.
    injection Run as <- <- <-.
    assert (E2Active:e2 (lane_active lane)=Some (ScalarBinding (Bits (Integer W1) 0))).
    { eapply instruction_prefix_preserves_existing;[exact PrefixRun|rewrite ActiveValue;reflexivity]. }
    assert (E2Carry:e2 (lane_carry lane)=Some c) by (eapply instruction_prefix_preserves_existing;[exact PrefixRun|exact E1Carry]).
    destruct (inactive_lane_sub_loop iw cfg context Context lane Distinct r2 e2 memory after state c E2Active E2Carry Sub) as [-> SumBind].
    split;[reflexivity|split;[exact (bind_singleton_lookup _ _ _ _ SumBind)|exact Outside]].
Qed.
End Step.

Section Lanes.
Variable iw:index_width.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context iw context=Returned tt.
Variable shape:fma_source_shape.
Variable candidate:fma_candidate_shape.
Variable block_support term_support:list nat.
Hypothesis Block:fma_block_facts shape block_support.
Hypothesis Term:fma_term_facts shape term_support.
Variable original_inner:list nat.
(** The static facts of one lane at its position: [bound] lists the identities bound before it in the tile body. *)
Record lane_static (bound:list nat) (lane:fma_lane_shape) := {
  static_support:list nat;
  static_rename:nat->nat;
  static_inner:list nat;
  static_index:lane_index_facts lane;
  static_renaming:lane_renaming_facts shape lane (fun id=>In id static_support) static_rename;
  static_class:forall id,In id static_support ->
    lane_support_class shape candidate lane static_rename static_inner original_inner bound id;
  static_distinct:loop_induction (lane_sub lane)<>lane_active lane /\ lane_sub_carry lane<>lane_active lane /\
    lane_guard lane<>lane_sub_carry lane;
  static_carry:~In (lane_carry lane) (lane_index_results shape candidate lane)
}.
Definition lane_value (row:runtime_environment) memory ofuel (t lanes blocks:Z) (carry:runtime_binding) (lane_index:Z) :=
  if t*lanes+lane_index<?blocks then
    match fma_observe_block iw cfg context ofuel shape row memory (t*lanes+lane_index) with
    | Returned terms=>fma_bind_chain carry terms | _=>carry end
  else carry.

Lemma results_app : forall first second,
  runtime_prefix_result_ids (first++second)=runtime_prefix_result_ids first++runtime_prefix_result_ids second.
Proof. intros;unfold runtime_prefix_result_ids;apply flat_map_app. Qed.
(** [bound_at prior] lists the identities bound before the lane that follows [prior]. *)
Theorem lanes_run : forall (bound_at:list (Z*fma_lane_shape)->list nat) (all:list nat) (lanes_list:list (Z*fma_lane_shape))
  (static:forall prior j lane rest,lanes_list=prior++(j,lane)::rest -> lane_static (bound_at prior) lane)
  row tile_env env memory fuel ofuel rest local final (t lanes blocks:Z) (carry:Z->runtime_binding),
  (forall id,~In id (bound_at []) -> env id=row id) ->
  (forall prior j lane rest,lanes_list=prior++(j,lane)::rest -> forall id,
    In id (bound_at prior) \/ In id (runtime_prefix_result_ids (render_lane shape candidate lane)) -> In id (bound_at (prior++[(j,lane)]))) ->
  (forall id,In id (runtime_prefix_result_ids (flat_map (render_lane shape candidate) (map snd lanes_list))) -> In id all) ->
  (forall id,~In id all -> env id=tile_env id) ->
  (forall prior j lane rest (Split:lanes_list=prior++(j,lane)::rest),forall id,
    In id (static_inner _ _ (static prior j lane rest Split)) -> row id=None) ->
  (forall id,In id original_inner -> row id=None /\ id<>loop_induction (shape_fold shape) /\ id<>shape_fold_carry shape) ->
  row (loop_induction (shape_fold shape))=None -> row (shape_fold_carry shape)=None ->
  loop_induction (shape_fold shape)<>shape_fold_carry shape ->
  (forall j lane,In (j,lane) lanes_list ->
    tile_env (lane_carry lane)=Some (carry j) /\ ~In (lane_carry lane) all /\
    tile_env (lane_offset lane)=Some (ScalarBinding (Bits Index (32*j))) /\ ~In (lane_offset lane) all /\ 0<=j /\
    t*(32*lanes)+32*j<scalar_modulus iw Index /\ t*lanes+j<scalar_modulus iw Index) ->
  tile_env (candidate_tile candidate)=Some (ScalarBinding (Bits Index t)) -> ~In (candidate_tile candidate) all ->
  tile_env (candidate_width candidate)=Some (ScalarBinding (Bits Index (32*lanes))) -> ~In (candidate_width candidate) all ->
  tile_env (candidate_thirty_two candidate)=Some (ScalarBinding (Bits Index 32)) -> ~In (candidate_thirty_two candidate) all ->
  tile_env (loop_upper (shape_fold shape))=Some (ScalarBinding (Bits Index blocks)) -> ~In (loop_upper (shape_fold shape)) all ->
  0<=t -> 0<blocks -> blocks<scalar_modulus iw Index -> 0<=lanes ->
  eval_instruction_prefix fuel iw cfg context (flat_map (render_lane shape candidate) (map snd lanes_list)) env memory=Returned (rest,(local,final)) ->
  (fuel<=ofuel)%nat ->
  final=memory /\ forall j lane,In (j,lane) lanes_list ->
    local (lane_sum lane)=Some (lane_value row memory ofuel t lanes blocks (carry j) j).
Proof.
  intros bound_at all lanes_list;revert bound_at;induction lanes_list as [|[j lane] following IH];
    intros bound_at static row tile_env env memory fuel ofuel rest local final t lanes blocks carry
    Start Growth Results EnvTile Inner OriginalInner RowIndex RowCarry IndexCarry Lanes
    Tile TileFree Width WidthFree ThirtyTwo ThirtyTwoFree Upper UpperFree Nonnegative Blocks BlocksRange LanesNonnegative Run Fuel.
  - cbn in Run;inversion Run;subst;split;[reflexivity|intros ? ? []].
  - cbn [map flat_map snd] in Run|-*;rewrite instruction_prefix_append in Run.
    destruct (eval_instruction_prefix fuel iw cfg context (render_lane shape candidate lane) env memory) as [[r1 [e1 m1]]| | | |] eqn:Lane;
      cbn [bind_execution] in Run;try discriminate.
    pose proof (instruction_prefix_fuel_bound _ _ _ _ _ _ _ _ _ _ Lane) as R1.
    assert (Here:In (j,lane) ((j,lane)::following)) by (left;reflexivity).
    set (facts:=static [] j lane following eq_refl).
    destruct (Lanes j lane Here) as [Carry [CarryFree [Offset [OffsetFree [JNonnegative [Range RangeBlock]]]]]].
    assert (LaneResults:forall id,In id (runtime_prefix_result_ids (render_lane shape candidate lane)) -> In id all).
    { intros id Inside;apply Results;cbn [map flat_map];rewrite results_app;apply in_or_app;left;exact Inside. }
    destruct (lane_step iw cfg context Context shape candidate lane (static_support _ _ facts) (static_rename _ _ facts) (static_inner _ _ facts)
      original_inner (static_index _ _ facts) (static_renaming _ _ facts) block_support Block term_support Term (bound_at []) row env memory fuel ofuel
      r1 e1 m1 (carry j) t lanes blocks j
      Start (static_class _ _ facts) (Inner [] j lane following eq_refl) OriginalInner RowIndex RowCarry IndexCarry (static_carry _ _ facts)
      ltac:(rewrite EnvTile by exact CarryFree;exact Carry) ltac:(rewrite EnvTile by exact TileFree;exact Tile)
      ltac:(rewrite EnvTile by exact WidthFree;exact Width) ltac:(rewrite EnvTile by exact OffsetFree;exact Offset)
      ltac:(rewrite EnvTile by exact ThirtyTwoFree;exact ThirtyTwo) ltac:(rewrite EnvTile by exact UpperFree;exact Upper)
      Nonnegative JNonnegative Blocks BlocksRange Range LanesNonnegative RangeBlock Lane Fuel (static_distinct _ _ facts))
      as [-> [Value Outside]].
    destruct (IH (fun prior=>bound_at ((j,lane)::prior))
      (fun prior j' lane' rest' Split=>static ((j,lane)::prior) j' lane' rest' (f_equal (cons (j,lane)) Split))
      row tile_env e1 memory r1 ofuel rest local final t lanes blocks carry
      ltac:(intros id Unbound;rewrite Outside by (intro A;apply Unbound,(Growth [] j lane following eq_refl);right;exact A);
        apply Start;intro A;apply Unbound,(Growth [] j lane following eq_refl);left;exact A)
      (fun prior j' lane' rest' Split=>Growth ((j,lane)::prior) j' lane' rest' (f_equal (cons (j,lane)) Split))
      ltac:(intros id Inside;apply Results;cbn [map flat_map];rewrite results_app;apply in_or_app;right;exact Inside)
      ltac:(intros id Free;rewrite Outside by (intro A;apply Free,LaneResults,A);apply EnvTile;exact Free)
      (fun prior j' lane' rest' Split=>Inner ((j,lane)::prior) j' lane' rest' (f_equal (cons (j,lane)) Split))
      OriginalInner RowIndex RowCarry IndexCarry
      ltac:(intros j' lane' Inside;exact (Lanes j' lane' (or_intror Inside)))
      Tile TileFree Width WidthFree ThirtyTwo ThirtyTwoFree Upper UpperFree Nonnegative Blocks BlocksRange LanesNonnegative Run ltac:(lia))
      as [-> Rest].
    split;[reflexivity|].
    intros j' lane' [Same|Inside];[injection Same as <- <-|exact (Rest j' lane' Inside)].
    eapply instruction_prefix_preserves_existing;[exact Run|].
    unfold lane_value;destruct (t*lanes+j<?blocks).
    + destruct Value as [terms [Observed Sum]];rewrite Observed;exact Sum.
    + exact Value.
Qed.
End Lanes.

(** A loop whose iteration [t] maps the carried values [G t] to [G (t+1)]. *)
Theorem indexed_carry_loop : forall fuel iw types (body:runtime_loop_body) (G:Z->list runtime_binding) lower upper memory out final,
  (forall t final',(lower<=t<upper)%Z -> forall values,body t (G t) memory=Returned (values,final') -> values=G (t+1)%Z /\ final'=memory) ->
  run_runtime_for fuel iw types body lower upper 1 (G lower) memory=Returned (out,final) ->
  out=G (Z.max lower upper) /\ final=memory.
Proof.
  induction fuel as [|fuel IH];intros iw types body G lower upper memory out final Body Run;
    unfold run_runtime_for in Run;cbn [run_typed_for] in Run.
  - destruct (lower<?upper)%Z eqn:Active;[discriminate|].
    apply Z.ltb_ge in Active;inversion Run;subst;rewrite Z.max_l by lia;auto.
  - destruct (lower<?upper)%Z eqn:Active.
    + apply Z.ltb_lt in Active.
      destruct (signed_index_rangeb iw (lower+1));[|discriminate].
      unfold check_typed_region_result in Run.
      destruct (body lower (G lower) memory) as [[values state]| | | |] eqn:Step;cbn [bind_execution] in Run;try discriminate.
      destruct (Body lower state ltac:(lia) values Step) as [-> ->].
      destruct (runtime_arguments_check iw types (G (lower+1)%Z));[|discriminate].
      destruct (IH iw types body G (lower+1)%Z upper memory out final ltac:(intros t f Range;apply Body;lia) Run) as [-> ->].
      split;[f_equal;lia|reflexivity].
    + apply Z.ltb_ge in Active;inversion Run;subst;rewrite Z.max_l by lia;auto.
Qed.


Lemma bind_values_lookup : forall ids env values next,
  NoDup ids -> bind_runtime_values env ids values=Returned next ->
  forall k,(k<length ids)%nat -> next (nth k ids 0%nat)=Some (nth k values fma_zero_binding).
Proof.
  induction ids as [|id ids IH];intros env [|value values] next Distinct Bind k Range;cbn in Bind;try discriminate;cbn in Range;[lia|].
  destruct (bind_fresh env id value) as [middle| | | |] eqn:Fresh;cbn [bind_execution] in Bind;try discriminate.
  inversion Distinct as [|? ? Absent Rest];subst.
  destruct k as [|k];cbn [nth].
  - rewrite (bind_runtime_values_preserves_existing _ _ _ _ Bind id value (bind_fresh_lookup _ _ _ _ Fresh));reflexivity.
  - eapply IH;[exact Rest|exact Bind|lia].
Qed.
Lemma bind_values_outside : forall ids env values next,
  bind_runtime_values env ids values=Returned next -> forall id,~In id ids -> next id=env id.
Proof.
  induction ids as [|head ids IH];intros env [|value values] next Bind id Outside;cbn in Bind;try discriminate;[inversion Bind;reflexivity|].
  destruct (bind_fresh env head value) as [middle| | | |] eqn:Fresh;cbn [bind_execution] in Bind;try discriminate.
  rewrite (IH _ _ _ Bind id ltac:(intro A;apply Outside;right;exact A)).
  unfold bind_fresh in Fresh;destruct (env head);[discriminate|];inversion Fresh;subst;cbn.
  destruct (Nat.eqb id head) eqn:Same;[apply Nat.eqb_eq in Same;subst;exfalso;apply Outside;left;reflexivity|reflexivity].
Qed.
Section Tile.
Variable iw:index_width.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context iw context=Returned tt.
Variable shape:fma_source_shape.
Variable candidate:fma_candidate_shape.
Variable block_support term_support:list nat.
Hypothesis Block:fma_block_facts shape block_support.
Hypothesis Term:fma_term_facts shape term_support.
Variable original_inner:list nat.
Definition tile_indices (count:Z) := map Z.of_nat (seq 0 (Z.to_nat count)).
Definition lane_block_terms row memory ofuel (lanes blocks t j:Z) :=
  if t*lanes+j<?blocks then
    match fma_observe_block iw cfg context ofuel shape row memory (t*lanes+j) with Returned terms=>terms | _=>[] end
  else [].
Definition lane_terms row memory ofuel (lanes blocks count j:Z) :=
  concat (map (fun t=>lane_block_terms row memory ofuel lanes blocks t j) (tile_indices count)).
Lemma lane_value_chain : forall row memory ofuel t lanes blocks carry j,
  lane_value iw cfg context shape row memory ofuel t lanes blocks carry j=
  fma_bind_chain carry (lane_block_terms row memory ofuel lanes blocks t j).
Proof.
  intros;unfold lane_value,lane_block_terms;destruct (t*lanes+j<?blocks);[|reflexivity].
  destruct (fma_observe_block _ _ _ _ _ _ _ _);reflexivity.
Qed.
Lemma tile_indices_succ : forall count,(0<=count)%Z -> tile_indices (count+1)=tile_indices count++[count].
Proof.
  intros count Nonnegative;unfold tile_indices.
  rewrite Z2Nat.inj_add by lia;cbn [Z.to_nat Pos.to_nat];rewrite Nat.add_1_r,seq_S,map_app;cbn.
  rewrite Z2Nat.id by lia;reflexivity.
Qed.

Lemma map_snd_combine_same : forall {A B} (first:list A) (second:list B),length first=length second -> map snd (combine first second)=second.
Proof. intros A B first;induction first as [|x xs IH];intros [|y ys] Same;cbn in *;try discriminate;[reflexivity|f_equal;apply IH;lia]. Qed.

Lemma half_positive : forall iw t,0<scalar_half iw t.
Proof. intros;unfold scalar_half;apply Z.pow_pos_nonneg;lia. Qed.
Lemma lookup_repeat : forall env id value count,env id=Some value -> lookup_bindings env (repeat id count)=Returned (repeat value count).
Proof. intros env id value count Bound;induction count as [|count IH];cbn;[reflexivity|rewrite Bound;cbn [bind_execution];rewrite IH;reflexivity]. Qed.
Lemma lookup_mapped : forall {A} (f:A->nat) (g:A->runtime_binding) env items,
  (forall item,In item items -> env (f item)=Some (g item)) -> lookup_bindings env (map f items)=Returned (map g items).
Proof.
  intros A f g env items Bound;induction items as [|item items IH];cbn;[reflexivity|].
  rewrite (Bound item (or_introl eq_refl));cbn [bind_execution];rewrite IH by (intros;apply Bound;right;assumption);reflexivity.
Qed.
Lemma combine_indices_member : forall {A} (items:list A) start j item,
  In (j,item) (combine (map Z.of_nat (seq start (length items))) items) ->
  exists k,(k<length items)%nat /\ j=Z.of_nat (start+k) /\ nth_error items k=Some item.
Proof.
  intros A items;induction items as [|head items IH];intros start j item Inside;cbn in Inside;[contradiction|].
  destruct Inside as [Same|Inside].
  - injection Same as <- <-;exists 0%nat;cbn;split;[lia|split;[f_equal;lia|reflexivity]].
  - destruct (IH (S start) j item Inside) as [k [Range [-> Found]]].
    exists (S k);cbn;split;[lia|split;[f_equal;lia|exact Found]].
Qed.
Lemma combine_indices_nth_error : forall {A} (items:list A) start k item,
  nth_error items k=Some item ->
  nth_error (combine (map Z.of_nat (seq start (length items))) items) k=Some (Z.of_nat (start+k),item).
Proof.
  intros A items;induction items as [|head items IH];intros start k item Found;[destruct k;discriminate|].
  destruct k as [|k];cbn in Found|-*.
  - injection Found as <-;f_equal;f_equal;lia.
  - rewrite (IH (S start) k item Found);f_equal;f_equal;lia.
Qed.
Definition candidate_lane_list := combine (tile_indices (Z.of_nat (length (candidate_lanes candidate)))) (candidate_lanes candidate).
Lemma candidate_lane_list_lanes : map snd candidate_lane_list=candidate_lanes candidate.
Proof.
  unfold candidate_lane_list,tile_indices;rewrite Nat2Z.id.
  generalize (candidate_lanes candidate);intros lanes.
  apply map_snd_combine_same;rewrite length_map,length_seq;reflexivity.
Qed.
(** The identities bound in the tile body before the lane that follows [prior]. *)
Definition tile_bound_at (prior:list (Z*fma_lane_shape)) :=
  candidate_tile candidate::map lane_carry (candidate_lanes candidate)++
    runtime_prefix_result_ids (flat_map (render_lane shape candidate) (map snd prior)).
Lemma tile_bound_at_growth : forall prior j lane id,
  In id (tile_bound_at prior) \/ In id (runtime_prefix_result_ids (render_lane shape candidate lane)) ->
  In id (tile_bound_at (prior++[(j,lane)])).
Proof.
  intros prior j lane id Inside;unfold tile_bound_at in *;rewrite map_app,flat_map_app,results_app;cbn [map snd flat_map].
  rewrite app_nil_r.
  destruct Inside as [[Same|Inside]|Inside];[left;exact Same| |];right;rewrite app_assoc;apply in_or_app;[left;exact Inside|right;exact Inside].
Qed.
Theorem tile_loop_run : forall bound all
  (static:forall prior j lane rest,candidate_lane_list=prior++(j,lane)::rest ->
    lane_static shape candidate original_inner (tile_bound_at prior) lane)
  row memory fuel ofuel local final init (blocks tiles:Z),
  let lanes:=Z.of_nat (length (candidate_lanes candidate)) in
  In (candidate_tile candidate) bound -> (forall lane,In lane (candidate_lanes candidate) -> In (lane_carry lane) bound) ->
  (forall id,In id all -> In id bound) ->
  (forall id,In id (runtime_prefix_result_ids (flat_map (render_lane shape candidate) (candidate_lanes candidate))) -> In id all) ->
  ~In (candidate_tile candidate) all -> (forall lane,In lane (candidate_lanes candidate) -> ~In (lane_carry lane) all) ->
  NoDup (candidate_tile candidate::map lane_carry (candidate_lanes candidate)) ->
  (forall prior j lane rest (Split:candidate_lane_list=prior++(j,lane)::rest),forall id,
    In id (static_inner _ _ _ _ _ (static prior j lane rest Split)) -> row id=None) ->
  (forall id,In id original_inner -> row id=None /\ id<>loop_induction (shape_fold shape) /\ id<>shape_fold_carry shape) ->
  row (loop_induction (shape_fold shape))=None -> row (shape_fold_carry shape)=None ->
  loop_induction (shape_fold shape)<>shape_fold_carry shape ->
  (forall j lane,In (j,lane) candidate_lane_list ->
    row (lane_offset lane)=Some (ScalarBinding (Bits Index (32*j))) /\ ~In (lane_offset lane) bound) ->
  row (loop_lower (shape_fold shape))=Some (ScalarBinding (Bits Index 0)) ->
  row (candidate_tiles candidate)=Some (ScalarBinding (Bits Index tiles)) ->
  row (loop_step (shape_fold shape))=Some (ScalarBinding (Bits Index 1)) ->
  row (shape_fold_initial shape)=Some init ->
  row (candidate_width candidate)=Some (ScalarBinding (Bits Index (32*lanes))) -> ~In (candidate_width candidate) bound ->
  row (candidate_thirty_two candidate)=Some (ScalarBinding (Bits Index 32)) -> ~In (candidate_thirty_two candidate) bound ->
  row (loop_upper (shape_fold shape))=Some (ScalarBinding (Bits Index blocks)) -> ~In (loop_upper (shape_fold shape)) bound ->
  0<blocks -> 0<=tiles -> tiles*(32*lanes)+32*lanes<scalar_modulus iw Index -> blocks<scalar_modulus iw Index ->
  (tiles<scalar_half iw Index)%Z ->
  eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) (render_candidate_tile shape candidate) row memory=
    Returned (local,final) ->
  (fuel<=ofuel)%nat ->
  final=memory /\ exists finals,bind_runtime_values row (candidate_fulls candidate) finals=Returned local /\
    finals=map (fun pair=>fma_bind_chain init (lane_terms row memory ofuel lanes blocks tiles (fst pair))) candidate_lane_list.
Proof.
  intros bound all static row memory fuel ofuel local final init blocks tiles lanes
    TileBound CarryBound AllBound Results TileFree CarryFree Distinct Inner OriginalInner RowIndex RowCarry IndexCarry Offsets
    RowLower RowTiles RowStep RowInitial Width WidthOut ThirtyTwo ThirtyTwoOut Upper UpperOut Blocks Tiles Range BlocksRange TilesHalf Run Fuel.
  set (lane_list:=candidate_lane_list) in *.
  set (G:=fun t=>map (fun pair=>fma_bind_chain init (lane_terms row memory ofuel lanes blocks t (fst pair))) lane_list).
  assert (Modulus:0<scalar_modulus iw Index) by apply scalar_modulus_positive.
  assert (Half:scalar_half iw Index<=scalar_modulus iw Index).
  { unfold scalar_half,scalar_modulus;apply Z.pow_le_mono_r;lia. }
  unfold render_candidate_tile,eval_instruction_in_context in Run;rewrite Context in Run;cbn [bind_execution] in Run.
  unfold lookup_scalar at 1 2 3 in Run;rewrite RowLower,RowTiles,RowStep in Run;cbn [bind_execution] in Run.
  rewrite (lookup_repeat row _ init _ RowInitial) in Run;cbn [bind_execution] in Run.
  match type of Run with context [if ?condition then _ else _]=>destruct condition;[|discriminate] end.
  unfold bind_instruction_results in Run.
  match type of Run with context [eval_runtime_for ?f ?i ?t ?b ?l ?h ?st ?vs ?m]=>
    destruct (eval_runtime_for f i t b l h st vs m) as [[out state]| | | |] eqn:Loop end;cbn [bind_execution] in Run;try discriminate.
  unfold eval_runtime_for,eval_typed_for in Loop.
  match type of Loop with context [if ?condition then _ else _]=>destruct condition;[|discriminate] end.
  assert (S0:signed_bits iw Index 0=0) by (unfold signed_bits,normalize_bits;rewrite Z.mod_0_l by lia;
    destruct (0>=?scalar_half iw Index) eqn:H;[apply Z.geb_le in H;pose proof (half_positive iw Index);lia|reflexivity]).
  assert (SignedSmall:forall z,0<=z<scalar_half iw Index -> signed_bits iw Index z=z).
  { intros z Rz;unfold signed_bits,normalize_bits;rewrite Z.mod_small by lia;
    destruct (z>=?scalar_half iw Index) eqn:H;[apply Z.geb_le in H;lia|reflexivity]. }
  assert (OneHalf:1<scalar_half iw Index) by (destruct iw;cbn;lia).
  rewrite (SignedSmall tiles) in Loop by lia.
  rewrite S0,(SignedSmall 1) in Loop by lia;cbn [Z.ltb Z.compare] in Loop.
  assert (G0:G 0=repeat init (length (candidate_lanes candidate))).
  { unfold G,lane_terms,tile_indices;cbn [Z.to_nat seq map concat].
    unfold lane_list,candidate_lane_list,tile_indices;rewrite Nat2Z.id.
    generalize (candidate_lanes candidate);intros items;generalize 0%nat as start.
    induction items as [|item items IH];intros start;[reflexivity|cbn;f_equal;apply IH]. }
  rewrite <-G0 in Loop.
  match type of Loop with context [run_typed_for _ _ _ ?b _ _ _ _ _]=>set (body:=b) in Loop end.
  assert (Iterations:forall t final',(0<=t<tiles)%Z -> forall values,body t (G t) memory=Returned (values,final') ->
    values=G (t+1)%Z /\ final'=memory).
  { intros t final' TRange values Body;unfold body in Body;cbn beta in Body.
    destruct (bind_runtime_values row (candidate_tile candidate::map lane_carry (candidate_lanes candidate))
      (ScalarBinding (make_bits iw Index t)::G t)) as [tile_env| | | |] eqn:TileBind;cbn [bind_execution] in Body;try discriminate.
    unfold fma_region_of in Body;rewrite region_prefix_execution in Body.
    destruct (eval_instruction_prefix fuel iw cfg context (flat_map (render_lane shape candidate) (candidate_lanes candidate)) tile_env memory)
      as [[r [l st]]| | | |] eqn:LaneRun;cbn [bind_execution] in Body;try discriminate.
    assert (Length:length (tile_indices (Z.of_nat (length (candidate_lanes candidate))))=length (candidate_lanes candidate))
      by (unfold tile_indices;rewrite Nat2Z.id,length_map,length_seq;reflexivity).
    assert (TileValue:tile_env (candidate_tile candidate)=Some (ScalarBinding (Bits Index t))).
    { pose proof (bind_values_lookup _ _ _ _ Distinct TileBind 0 ltac:(cbn;lia)) as V;cbn [nth] in V;rewrite V.
      unfold make_bits;rewrite normalize_small by lia;reflexivity. }
    assert (CarryValue:forall j lane,In (j,lane) lane_list ->
      tile_env (lane_carry lane)=Some (fma_bind_chain init (lane_terms row memory ofuel lanes blocks t j))).
    { intros j lane Inside;unfold lane_list,candidate_lane_list,tile_indices in Inside;rewrite Nat2Z.id in Inside.
      destruct (combine_indices_member _ 0 j lane Inside) as [k [KRange [Index Found]]];cbn in Index;subst j.
      pose proof (bind_values_lookup _ _ _ _ Distinct TileBind (S k) ltac:(cbn;rewrite length_map;lia)) as V;cbn [nth] in V.
      assert (Ids:nth k (map lane_carry (candidate_lanes candidate)) 0%nat=lane_carry lane).
      { apply nth_error_nth;rewrite nth_error_map,Found;reflexivity. }
      assert (Values:nth k (G t) fma_zero_binding=fma_bind_chain init (lane_terms row memory ofuel lanes blocks t (Z.of_nat k))).
      { apply nth_error_nth;unfold G;rewrite nth_error_map.
        unfold lane_list,candidate_lane_list,tile_indices;rewrite Nat2Z.id.
        rewrite (combine_indices_nth_error _ 0 k lane Found);reflexivity. }
      rewrite Ids,Values in V;exact V. }
    assert (TileRow:forall id,~In id bound -> tile_env id=row id).
    { intros id Outside;apply (bind_values_outside _ _ _ _ TileBind id).
      intros [Same|Member];[subst;contradiction|].
      apply in_map_iff in Member as [lane [Same Lane]];subst id;exact (Outside (CarryBound lane Lane)). }
    rewrite <-candidate_lane_list_lanes in LaneRun.
    destruct (lanes_run iw cfg context Context shape candidate block_support term_support Block Term original_inner tile_bound_at all lane_list static
      row tile_env tile_env memory fuel ofuel r l st t lanes blocks (fun j=>fma_bind_chain init (lane_terms row memory ofuel lanes blocks t j))
      ltac:(intros id Unbound;apply (bind_values_outside _ _ _ _ TileBind id);intros Member;apply Unbound;
        unfold tile_bound_at;cbn [map flat_map];rewrite app_nil_r;exact Member)
      ltac:(intros prior j lane rest _;apply tile_bound_at_growth) ltac:(intros id Inside;apply Results;rewrite <-candidate_lane_list_lanes;exact Inside)
      ltac:(intros;reflexivity) Inner OriginalInner RowIndex RowCarry IndexCarry
      ltac:(intros j lane Inside;destruct (Offsets j lane Inside) as [Offset OffsetOut];
        pose proof Inside as Member;unfold lane_list,candidate_lane_list,tile_indices in Member;rewrite Nat2Z.id in Member;
        destruct (combine_indices_member _ 0 j lane Member) as [k [KRange [Index Found]]];cbn in Index;
        repeat split;[exact (CarryValue j lane Inside)|apply CarryFree;eapply nth_error_In;exact Found|
          rewrite TileRow by exact OffsetOut;exact Offset|intro A;apply OffsetOut,AllBound,A|lia|unfold lanes in *;nia|unfold lanes in *;nia])
      TileValue TileFree ltac:(rewrite TileRow by exact WidthOut;exact Width) ltac:(intro A;apply WidthOut,AllBound,A)
      ltac:(rewrite TileRow by exact ThirtyTwoOut;exact ThirtyTwo) ltac:(intro A;apply ThirtyTwoOut,AllBound,A)
      ltac:(rewrite TileRow by exact UpperOut;exact Upper) ltac:(intro A;apply UpperOut,AllBound,A)
      ltac:(lia) Blocks BlocksRange ltac:(unfold lanes;lia) LaneRun Fuel) as [-> Sums].
    destruct r as [|r];cbn [eval_region_in_context] in Body;rewrite Context in Body;cbn [bind_execution exit_eqb] in Body;[discriminate|].
    unfold check_runtime_region_result,check_typed_region_result in Body.
    rewrite <-candidate_lane_list_lanes,map_map in Body;fold lane_list in Body.
    rewrite (lookup_mapped (fun pair=>lane_sum (snd pair))
      (fun pair=>lane_value iw cfg context shape row memory ofuel t lanes blocks
        ((fun j=>fma_bind_chain init (lane_terms row memory ofuel lanes blocks t j)) (fst pair)) (fst pair)) l lane_list
      ltac:(intros [j lane] Inside;exact (Sums j lane Inside))) in Body.
    cbn [bind_execution] in Body.
    match type of Body with context [if ?c then _ else _]=>destruct c;[|discriminate] end.
    injection Body as <- <-;split;[|reflexivity].
    unfold G;apply map_ext_in;intros [j lane] Inside;cbn [fst].
    rewrite lane_value_chain,<-fma_bind_chain_app;unfold lane_terms;rewrite tile_indices_succ by lia.
    rewrite map_app,concat_app;cbn [map concat];rewrite app_nil_r;reflexivity. }
  destruct (indexed_carry_loop fuel iw _ body G 0 tiles memory out state Iterations Loop) as [Out ->].
  rewrite Z.max_r in Out by lia;subst out.
  destruct (bind_runtime_values row (candidate_fulls candidate) (G tiles)) as [bound_env| | | |] eqn:Bind;cbn [bind_execution] in Run;try discriminate.
  inversion Run;subst;split;[reflexivity|];exists (G tiles);split;[exact Bind|reflexivity].
Qed.
End Tile.
