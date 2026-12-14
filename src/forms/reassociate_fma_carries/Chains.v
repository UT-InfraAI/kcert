(** * The block body of a serial FMA fold, executed under a scoped renaming.
    A sub-block body runs its carry-independent operand prefix and one FMA.
    Under a scoped renaming into the original body, its completed run
    determines a completed observer run of the original prefix, and the
    result is the FMA of the observed operand bindings and the carry. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingBits FloatingMode FloatingValue FloatingOps RuntimeBinding RuntimeTypes RuntimeStructured Structured ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Tf32MmaContraction.
From Kcert.Analyses.execution Require Import ScopedStructuredRenaming StructuredFuelMonotonicity.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.readonly Require Import ReadonlyRegion.
From Kcert.Forms.distribute_carries Require Import CarryComponentExecution.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax ScopedPrefix FoldSteps Observer.
Import ListNotations.

Definition fma_bind (x y c:runtime_binding) : runtime_binding :=
  match fp32_word_of x,fp32_word_of y,fp32_word_of c with
  | Some a,Some b,Some w=>fp32_binding (fp32_fma_word a b w)
  | _,_,_=>FloatingBinding (FloatPoison Binary32) end.
Definition fma_bind_chain (start:runtime_binding) (terms:list (runtime_binding*runtime_binding)) :=
  fold_left (fun acc term=>fma_bind (fst term) (snd term) acc) terms start.
Lemma fp32_word_of_sound : forall binding word,fp32_word_of binding=Some word -> binding=fp32_binding word.
Proof. intros [| |[[] ?|]|] word H;cbn in H;try discriminate;inversion H;reflexivity. Qed.
Theorem fma_instruction_bind : forall hw iw a b c value,
  eval_floating_in hw iw (FloatFMA Binary32 NearestEven) [a;b;c]=Returned value -> value=fma_bind a b c.
Proof.
  intros hw iw a b c value H;unfold fma_bind.
  destruct (fp32_word_of a) as [x|] eqn:A;[|destruct (fma_instruction_cases _ _ _ _ _ _ H) as [[x' [y' [z' [-> _]]]]| ->];
    [cbn in A;discriminate|reflexivity]].
  destruct (fp32_word_of b) as [y|] eqn:B;[|destruct (fma_instruction_cases _ _ _ _ _ _ H) as [[x' [y' [z' [_ [-> _]]]]]| ->];
    [cbn in B;discriminate|reflexivity]].
  destruct (fp32_word_of c) as [z|] eqn:C;[|destruct (fma_instruction_cases _ _ _ _ _ _ H) as [[x' [y' [z' [_ [_ [-> _]]]]]]| ->];
    [cbn in C;discriminate|reflexivity]].
  apply fp32_word_of_sound in A,B,C;subst;eapply fma_instruction_words;exact H.
Qed.

Section Steps.
Variable iw:index_width.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context iw context=Returned tt.
Definition fma_term_region prefix carry fmas :=
  fma_region_of (prefix++render_fma_chain carry fmas) YieldExit [fma_chain_last carry fmas].

Lemma bind_fresh_outside_scope : forall scope local after next value bound,
  scoped_renamed_environment scope (fun id=>id) local after ->
  ~scope next ->
  bind_fresh local next value=Returned bound ->
  scoped_renamed_environment scope (fun id=>id) bound after.
Proof.
  intros scope local after next value bound Agree Outside Bind id Inside.
  unfold bind_fresh in Bind;destruct (local next);[discriminate|];inversion Bind;subst;cbn.
  destruct (Nat.eqb id next) eqn:E;[apply Nat.eqb_eq in E;subst;contradiction|apply Agree;exact Inside].
Qed.

Lemma eval_fma_chain_region : forall fmas scope fuel carry local after memory values final c,
  Forall (fun '(next,l,r)=>scope l /\ scope r /\ ~scope next) fmas ->
  scoped_renamed_environment scope (fun id=>id) local after ->
  local carry=Some c ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32]
    (fma_region_of (render_fma_chain carry fmas) YieldExit [fma_chain_last carry fmas]) local memory=Returned (values,final) ->
  exists terms,
    fma_chain_bindings after fmas=Returned terms /\
    final=memory /\ values=[fma_bind_chain c terms].
Proof.
  induction fmas as [|[[next left] right] rest IH];intros scope fuel carry local after memory values final c Fmas Agree Carry Run.
  - destruct fuel as [|fuel];cbn [eval_region_in_context render_fma_chain fma_chain_last fma_region_of fold_right] in Run;
      rewrite Context in Run;cbn [bind_execution exit_eqb] in Run;[discriminate|].
    unfold check_runtime_region_result,check_typed_region_result in Run;cbn [lookup_bindings] in Run.
    rewrite Carry in Run;cbn [bind_execution] in Run.
    destruct (runtime_arguments_check iw [FloatingType Binary32] [c]);[|discriminate].
    inversion Run;subst;exists [];repeat split.
  - inversion Fmas as [|? ? Hhead Rest];subst;cbn in Hhead;destruct Hhead as [SLeft [SRight SNext]].
    destruct fuel as [|fuel];cbn [eval_region_in_context render_fma_chain fma_chain_last fma_region_of fold_right] in Run;
      rewrite Context in Run;cbn [bind_execution] in Run;[discriminate|].
    unfold eval_instruction_in_context at 1 in Run;rewrite Context in Run;cbn [bind_execution lookup_bindings] in Run.
    destruct (local left) as [x|] eqn:X;cbn [bind_execution] in Run;[|discriminate].
    destruct (local right) as [y|] eqn:Y;cbn [bind_execution] in Run;[|discriminate].
    rewrite Carry in Run;cbn [bind_execution] in Run.
    destruct (eval_floating_in (config_hardware cfg) iw fma_fma [x;y;c]) as [value| | | |] eqn:Value;
      cbn [bind_execution] in Run;try discriminate.
    destruct (bind_fresh local next value) as [bound| | | |] eqn:Bound;cbn [bind_execution] in Run;try discriminate.
    assert (BoundNext:bound next=Some value).
    { unfold bind_fresh in Bound;destruct (local next);[discriminate|];inversion Bound;subst;cbn;rewrite Nat.eqb_refl;reflexivity. }
    pose proof (bind_fresh_outside_scope scope local after next value bound Agree SNext Bound) as BoundAgree.
    destruct (IH scope fuel next bound after memory values final value Rest BoundAgree BoundNext Run)
      as [more [More [-> ->]]].
    exists ((x,y)::more);repeat split.
    + cbn [fma_chain_bindings];unfold fma_term_bindings.
      rewrite <-(Agree left SLeft),<-(Agree right SRight),X,Y;cbn [bind_execution];rewrite More;reflexivity.
    + cbn [fma_bind_chain fold_left fst snd];rewrite (fma_instruction_bind _ _ _ _ _ _ Value);reflexivity.
Qed.

(** One sub-block body. [scope] covers the operand prefix and all FMA
    operands, but not the carries or FMA results. *)
Theorem renamed_term_step : forall scope prefix observed carry fmas fuel first second memory values final ofuel c,
  scoped_prefix scope (fun id=>id) prefix observed ->
  forallb readonly_instructionb prefix=true ->
  Forall (fun '(next,l,r)=>scope l /\ scope r /\ ~scope next) fmas ->
  scoped_renamed_environment scope (fun id=>id) first second ->
  first carry=Some c ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32]
    (fma_term_region prefix carry fmas) first memory=Returned (values,final) ->
  (fuel<=ofuel)%nat ->
  exists rest after terms,
    eval_instruction_prefix ofuel iw cfg context observed second memory=Returned (rest,(after,memory)) /\
    fma_chain_bindings after fmas=Returned terms /\
    final=memory /\ values=[fma_bind_chain c terms].
Proof.
  intros scope prefix observed carry fmas fuel first second memory values final ofuel c
    Related Readonly Fmas Agree Carry Run Fuel.
  unfold fma_term_region,fma_region_of in Run;rewrite fold_right_app in Run.
  rewrite region_prefix_execution in Run.
  destruct (eval_instruction_prefix fuel iw cfg context prefix first memory) as [[remaining [local state]]| | | |] eqn:Prefix;
    cbn [bind_execution] in Run;try discriminate.
  pose proof (readonly_structured_prefix_memory _ _ _ _ _ _ _ _ _ _ Readonly Prefix) as Same;subst state.
  destruct (scoped_prefix_execution prefix observed fuel scope (fun id=>id) iw cfg context first second memory remaining local memory
    Context (fun _ _ _ _ E=>E) Agree Related Prefix) as [after [Observed Updated]].
  pose proof (prefix_complete_more_fuel observed fuel ofuel iw cfg context second memory remaining after memory Fuel Observed) as Large.
  pose proof (instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ Prefix carry c Carry) as LocalCarry.
  destruct (eval_fma_chain_region fmas scope remaining carry local after memory values final c Fmas Updated LocalCarry Run)
    as [terms [Terms [-> ->]]].
  exists (remaining+(ofuel-fuel))%nat,after,terms;repeat split;assumption.
Qed.
End Steps.

Lemma fma_bind_chain_app : forall start first second,
  fma_bind_chain start (first++second)=fma_bind_chain (fma_bind_chain start first) second.
Proof. intros;unfold fma_bind_chain;rewrite fold_left_app;reflexivity. Qed.
(** A carried FP32 loop whose iteration [iv] extends the chain by the observed
    terms [observe iv] computes the chain of all observed terms. *)
Theorem observed_chain_loop : forall fuel ofuel iw (body:runtime_loop_body) observe iv upper step c memory out final,
  (0<step)%Z -> (fuel<=ofuel)%nat ->
  (forall index carried values state,(iv<=index<upper)%Z ->
    body index [carried] memory=Returned (values,state) ->
    state=memory /\ exists terms,observe index=Returned terms /\ values=[fma_bind_chain carried terms]) ->
  run_runtime_for fuel iw [FloatingType Binary32] body iv upper step [c] memory=Returned (out,final) ->
  final=memory /\ exists terms,fma_collect ofuel observe iv upper step=Returned terms /\ out=[fma_bind_chain c terms].
Proof.
  induction fuel as [|fuel IH];intros ofuel iw body observe iv upper step c memory out final Step Fuel Body Run;
    unfold run_runtime_for in Run;cbn [run_typed_for] in Run.
  - destruct (iv<?upper)%Z eqn:Active;[discriminate|].
    inversion Run;subst;split;[reflexivity|];exists [];split;[|reflexivity].
    destruct ofuel;cbn;rewrite Active;reflexivity.
  - destruct (iv<?upper)%Z eqn:Active.
    + destruct (signed_index_rangeb iw (iv+step));[|discriminate].
      unfold check_typed_region_result in Run.
      destruct (body iv [c] memory) as [[values state]| | | |] eqn:Iteration;cbn [bind_execution] in Run;try discriminate.
      destruct (runtime_arguments_check iw [FloatingType Binary32] values);[|discriminate].
      apply Z.ltb_lt in Active.
      destruct (Body iv c values state ltac:(lia) Iteration) as [-> [terms [Observed ->]]].
      destruct ofuel as [|ofuel];[lia|].
      destruct (IH ofuel iw body observe (iv+step)%Z upper step (fma_bind_chain c terms) memory out final Step ltac:(lia)
        ltac:(intros index carried v s Range;apply Body;lia) Run) as [-> [rest [Rest ->]]].
      split;[reflexivity|];exists (terms++rest);split.
      * cbn [fma_collect];rewrite (proj2 (Z.ltb_lt _ _) Active),Observed;cbn [bind_execution];rewrite Rest;reflexivity.
      * rewrite fma_bind_chain_app;reflexivity.
    + inversion Run;subst;split;[reflexivity|];exists [];split;[|reflexivity].
      destruct ofuel;cbn;rewrite Active;reflexivity.
Qed.

(** Environments equal outside a finite set of identities. *)
Definition agree_except (excluded:list nat) (first second:runtime_environment) :=
  forall id,~In id excluded -> first id=second id.
Lemma agree_except_scoped : forall excluded support first second,
  agree_except excluded first second -> (forall id,In id support -> ~In id excluded) ->
  scoped_renamed_environment (fun id=>In id support) (fun id=>id) first second.
Proof. intros excluded support first second Agree Disjoint id Inside;apply Agree,Disjoint,Inside. Qed.
Lemma agree_except_weaken : forall small large first second,
  (forall id,In id small -> In id large) -> agree_except small first second -> agree_except large first second.
Proof. intros small large first second Included Agree id Outside;apply Agree;intro Inside;apply Outside,Included,Inside. Qed.
Lemma identity_injective : forall scope,scoped_renaming_injective scope (fun id=>id).
Proof. intros scope first second _ _ Same;exact Same. Qed.
(** Binding an index and a carry in both environments; the carries may differ. *)
Lemma bind_index_carry_agree : forall excluded first second index carry value first_carry second_carry first_next,
  agree_except excluded first second -> ~In index excluded -> ~In carry excluded ->
  bind_runtime_values first [index;carry] [value;first_carry]=Returned first_next ->
  exists second_next,bind_runtime_values second [index;carry] [value;second_carry]=Returned second_next /\
    agree_except (carry::excluded) first_next second_next /\ first_next carry=Some first_carry /\
    second_next carry=Some second_carry /\ first_next index=Some value.
Proof.
  intros excluded first second index carry value first_carry second_carry first_next Agree Index Carry Bind.
  cbn [bind_runtime_values] in Bind|-*;unfold bind_fresh in Bind|-*.
  destruct (first index) as [held|] eqn:First;cbn [bind_execution] in Bind;[discriminate|].
  rewrite <-(Agree index Index),First;cbn [bind_execution].
  destruct (Nat.eqb carry index) eqn:Same;cbn [bind_execution] in Bind|-*;[discriminate|].
  destruct (first carry) as [held|] eqn:FirstCarry;cbn [bind_execution] in Bind;[discriminate|].
  rewrite <-(Agree carry Carry),FirstCarry;cbn [bind_execution];inversion Bind;subst;clear Bind.
  eexists;split;[reflexivity|].
  split.
  - intros id Outside;cbn [In] in Outside.
    destruct (Nat.eqb id carry) eqn:IsCarry;[apply Nat.eqb_eq in IsCarry;subst;tauto|].
    destruct (Nat.eqb id index);[reflexivity|apply Agree;tauto].
  - rewrite Nat.eqb_refl;split;[reflexivity|];split;[reflexivity|].
    destruct (Nat.eqb index carry) eqn:Other;[apply Nat.eqb_eq in Other;subst;rewrite Nat.eqb_refl in Same;discriminate|].
    rewrite Nat.eqb_refl;reflexivity.
Qed.

Section Original.
Variable iw:index_width.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context iw context=Returned tt.
Variable shape:fma_source_shape.
(** Static facts of the sub-block body, checked by the pass. [term_support]
    lists the identities of the operand prefix and both operands. *)
Record fma_term_facts (term_support:list nat) := {
  term_scoped:scoped_prefix (fun id=>In id term_support) (fun id=>id) (shape_term_prefix shape) (shape_term_prefix shape);
  term_readonly:forallb readonly_instructionb (shape_term_prefix shape)=true;
  term_fmas:Forall (fun '(next,l,r)=>In l term_support /\ In r term_support /\ ~In next term_support) (shape_term_fmas shape);
  term_avoids_carries:forall id,In id term_support -> id<>shape_sub_carry shape /\ id<>shape_fold_carry shape;
  term_index_distinct:loop_induction (shape_sub shape)<>shape_fold_carry shape;
  term_carries_distinct:shape_sub_carry shape<>shape_fold_carry shape;
  term_bounds_distinct:loop_lower (shape_sub shape)<>shape_fold_carry shape /\
    loop_upper (shape_sub shape)<>shape_fold_carry shape /\ loop_step (shape_sub shape)<>shape_fold_carry shape
}.
Theorem original_sub_loop : forall term_support (facts:fma_term_facts term_support) fuel ofuel actual observed memory local final c,
  agree_except [shape_fold_carry shape] actual observed ->
  actual (shape_fold_carry shape)=Some c ->
  (fuel<=ofuel)%nat ->
  eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) (render_fma_sub shape) actual memory=
    Returned (local,final) ->
  final=memory /\ exists lower upper step terms,
    fma_loop_bounds iw observed (shape_sub shape)=Returned (lower,upper,step) /\
    fma_collect ofuel (fma_observe_sub iw cfg context ofuel shape observed memory) lower upper step=Returned terms /\
    bind_runtime_values actual [shape_sub_result shape] [fma_bind_chain c terms]=Returned local.
Proof.
  intros term_support facts fuel ofuel actual observed memory local final c Agree Carry Fuel Run.
  destruct (term_bounds_distinct _ facts) as [Lower [Upper Step]].
  unfold render_fma_sub,eval_instruction_in_context in Run;rewrite Context in Run;cbn [bind_execution] in Run.
  unfold fma_loop_bounds.
  assert (Same:forall id,id<>shape_fold_carry shape -> lookup_scalar observed id=lookup_scalar actual id).
  { intros id Different;unfold lookup_scalar;rewrite (Agree id);[reflexivity|cbn;intuition]. }
  rewrite (Same _ Lower),(Same _ Upper),(Same _ Step).
  destruct (lookup_scalar actual (loop_lower (shape_sub shape))) as [lo| | | |] eqn:Lo;cbn [bind_execution] in Run|-*;try discriminate.
  destruct (lookup_scalar actual (loop_upper (shape_sub shape))) as [hi| | | |] eqn:Hi;cbn [bind_execution] in Run|-*;try discriminate.
  destruct (lookup_scalar actual (loop_step (shape_sub shape))) as [st| | | |] eqn:St;cbn [bind_execution] in Run|-*;try discriminate.
  cbn [lookup_bindings] in Run;rewrite Carry in Run;cbn [bind_execution] in Run.
  cbn [length Nat.eqb andb] in Run.
  unfold bind_instruction_results in Run.
  match type of Run with context [eval_runtime_for ?f ?i ?t ?b ?l ?h ?s ?vs ?m]=>
    destruct (eval_runtime_for f i t b l h s vs m) as [[out state]| | | |] eqn:Loop end;
    cbn [bind_execution] in Run;try discriminate.
  unfold eval_runtime_for,eval_typed_for in Loop.
  match type of Loop with context [if ?condition then _ else _]=>destruct condition;[|discriminate] end.
  destruct lo as [? l|?],hi as [? h|?],st as [? d|?];try discriminate.
  destruct (0<?signed_bits iw Index d)%Z eqn:Positive;[|discriminate].
  apply Z.ltb_lt in Positive.
  match type of Loop with context [run_typed_for _ _ _ ?b _ _ _ _ _]=>set (body:=b) in Loop end.
  assert (Iterations:forall index carried values iteration,
    (signed_bits iw Index l<=index<signed_bits iw Index h)%Z ->
    body index [carried] memory=Returned (values,iteration) ->
    iteration=memory /\ exists terms,fma_observe_sub iw cfg context ofuel shape observed memory index=Returned terms /\
      values=[fma_bind_chain carried terms]).
  { intros index carried values iteration Range Body;unfold body in Body.
    destruct (bind_runtime_values actual [loop_induction (shape_sub shape);shape_sub_carry shape]
      [ScalarBinding (make_bits iw Index index);carried]) as [inner| | | |] eqn:Bind;cbn [bind_execution] in Body;try discriminate.
    destruct (bind_index_carry_agree [shape_fold_carry shape] actual observed (loop_induction (shape_sub shape)) (shape_sub_carry shape)
      (ScalarBinding (make_bits iw Index index)) carried fma_zero_binding inner Agree
      ltac:(cbn;intros [Equal|[]];apply (term_index_distinct _ facts);symmetry;exact Equal)
      ltac:(cbn;intros [Equal|[]];apply (term_carries_distinct _ facts);symmetry;exact Equal) Bind)
      as [peer [PeerBind [PeerAgree [InnerCarry [PeerCarry _]]]]].
    destruct (renamed_term_step iw cfg context Context (fun id=>In id term_support)
      (shape_term_prefix shape) (shape_term_prefix shape) (shape_sub_carry shape) (shape_term_fmas shape)
      fuel inner peer memory values iteration ofuel carried
      (term_scoped _ facts) (term_readonly _ facts) (term_fmas _ facts)
      ltac:(eapply agree_except_scoped;[exact PeerAgree|intros id Inside [Equal|[Equal|[]]];
        destruct (term_avoids_carries _ facts id Inside);subst;tauto])
      InnerCarry Body Fuel) as [rest [after [terms [Prefix [Terms [-> ->]]]]]].
    split;[reflexivity|];exists terms;split;[|reflexivity].
    unfold fma_observe_sub;rewrite PeerBind;cbn [bind_execution];rewrite Prefix;cbn [bind_execution];exact Terms. }
  destruct (observed_chain_loop fuel ofuel iw body (fma_observe_sub iw cfg context ofuel shape observed memory)
    (signed_bits iw Index l) (signed_bits iw Index h) (signed_bits iw Index d) c memory out state Positive Fuel Iterations Loop)
    as [-> [terms [Collected ->]]].
  destruct (bind_runtime_values actual [shape_sub_result shape] [fma_bind_chain c terms]) as [bound| | | |] eqn:Bind;
    cbn [bind_execution] in Run;try discriminate;inversion Run;subst.
  split;[reflexivity|];exists (signed_bits iw Index l),(signed_bits iw Index h),(signed_bits iw Index d),terms.
  split;[cbn [bind_execution];replace (0<?signed_bits iw Index d)%Z with true by (symmetry;apply Z.ltb_lt;exact Positive);reflexivity|];split;[exact Collected|exact Bind].
Qed.

From Kcert.Analyses.execution Require Import RuntimeResultReadFrames.
Record fma_block_facts (block_support:list nat) := {
  block_scoped:scoped_prefix (fun id=>In id block_support) (fun id=>id) (shape_block_prefix shape) (shape_block_prefix shape);
  block_readonly:forallb readonly_instructionb (shape_block_prefix shape)=true;
  block_results:forall id,In id (runtime_prefix_result_ids (shape_block_prefix shape)) -> In id block_support;
  block_avoids_carry:forall id,In id block_support -> id<>shape_fold_carry shape;
  block_index_carry:loop_induction (shape_fold shape)<>shape_fold_carry shape
}.
Lemma bind_singleton_lookup : forall env id value next,
  bind_runtime_values env [id] [value]=Returned next -> next id=Some value.
Proof.
  intros env id value next Bind;cbn [bind_runtime_values] in Bind;unfold bind_fresh in Bind.
  destruct (env id);cbn [bind_execution] in Bind;[discriminate|];inversion Bind;subst;cbn;rewrite Nat.eqb_refl;reflexivity.
Qed.
Theorem original_block : forall block_support (block:fma_block_facts block_support) term_support (term:fma_term_facts term_support)
  fuel ofuel env memory index c start values final,
  bind_runtime_values env [loop_induction (shape_fold shape);shape_fold_carry shape] [ScalarBinding (make_bits iw Index index);c]=Returned start ->
  eval_region_in_context fuel iw cfg context YieldExit [FloatingType Binary32] (render_fma_block shape) start memory=Returned (values,final) ->
  (fuel<=ofuel)%nat ->
  final=memory /\ exists terms,fma_observe_block iw cfg context ofuel shape env memory index=Returned terms /\
    values=[fma_bind_chain c terms].
Proof.
  intros block_support block term_support term fuel ofuel env memory index c start values final Bind Run Fuel.
  destruct (bind_index_carry_agree [] env env (loop_induction (shape_fold shape)) (shape_fold_carry shape)
    (ScalarBinding (make_bits iw Index index)) c fma_zero_binding start ltac:(intros ? ?;reflexivity) (fun H=>H) (fun H=>H) Bind)
    as [observed [ObservedBind [Agree [StartCarry _]]]].
  unfold render_fma_block,fma_region_of in Run;rewrite fold_right_app in Run;cbn [fold_right] in Run.
  rewrite region_prefix_execution in Run.
  destruct (eval_instruction_prefix fuel iw cfg context (shape_block_prefix shape) start memory)
    as [[remaining [local state]]| | | |] eqn:Prefix;cbn [bind_execution] in Run;try discriminate.
  pose proof (readonly_structured_prefix_memory _ _ _ _ _ _ _ _ _ _ (block_readonly _ block) Prefix) as Same;subst state.
  pose proof (instruction_prefix_fuel_bound _ _ _ _ _ _ _ _ _ _ Prefix) as Remaining.
  destruct (scoped_prefix_execution (shape_block_prefix shape) (shape_block_prefix shape) fuel (fun id=>In id block_support) (fun id=>id)
    iw cfg context start observed memory remaining local memory Context (identity_injective _)
    ltac:(eapply agree_except_scoped;[exact Agree|intros id Inside [Equal|[]];apply (block_avoids_carry _ block id Inside);symmetry;exact Equal])
    (block_scoped _ block) Prefix) as [after [Observed Updated]].
  assert (After:agree_except [shape_fold_carry shape] local after).
  { intros id Outside.
    destruct (in_dec Nat.eq_dec id block_support) as [Inside|Outer];[exact (Updated id Inside)|].
    rewrite (actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ Prefix id ltac:(intro R;apply Outer,(block_results _ block),R)).
    rewrite (actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ Observed id ltac:(intro R;apply Outer,(block_results _ block),R)).
    apply Agree;exact Outside. }
  assert (LocalCarry:local (shape_fold_carry shape)=Some c).
  { rewrite (actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ Prefix _
      ltac:(intro R;apply (block_avoids_carry _ block _ (block_results _ block _ R));reflexivity));exact StartCarry. }
  destruct remaining as [|remaining];cbn [eval_region_in_context] in Run;rewrite Context in Run;cbn [bind_execution] in Run;[discriminate|].
  destruct (eval_instruction_in_context iw cfg context remaining (eval_region_in_context remaining iw cfg context) (render_fma_sub shape) local memory)
    as [[bound state]| | | |] eqn:Sub;cbn [bind_execution] in Run;try discriminate.
  destruct (original_sub_loop term_support term remaining ofuel local after memory bound state c After LocalCarry ltac:(lia) Sub)
    as [-> [lower [upper [step [terms [Bounds [Collected SubBind]]]]]]].
  destruct remaining as [|remaining];cbn [eval_region_in_context] in Run;rewrite Context in Run;cbn [bind_execution exit_eqb] in Run;[discriminate|].
  unfold check_runtime_region_result,check_typed_region_result in Run;cbn [lookup_bindings] in Run.
  rewrite (bind_singleton_lookup _ _ _ _ SubBind) in Run;cbn [bind_execution] in Run.
  destruct (runtime_arguments_check iw [FloatingType Binary32] [fma_bind_chain c terms]);[|discriminate].
  inversion Run;subst.
  split;[reflexivity|];exists terms;split;[|reflexivity].
  unfold fma_observe_block;rewrite ObservedBind;cbn [bind_execution].
  rewrite (prefix_complete_more_fuel _ fuel ofuel _ _ _ _ _ _ _ _ Fuel Observed);cbn [bind_execution].
  rewrite Bounds;cbn [bind_execution];exact Collected.
Qed.

(** The original fold: its result is the chain of all observed terms from the initial carry. *)
Theorem original_fold : forall block_support (block:fma_block_facts block_support) term_support (term:fma_term_facts term_support)
  fuel ofuel env memory local final,
  (fuel<=ofuel)%nat ->
  eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) (render_fma_fold shape) env memory=
    Returned (local,final) ->
  final=memory /\ exists initial terms,env (shape_fold_initial shape)=Some initial /\
    fma_observe_fold iw cfg context ofuel shape env memory=Returned terms /\
    bind_runtime_values env [shape_fold_result shape] [fma_bind_chain initial terms]=Returned local.
Proof.
  intros block_support block term_support term fuel ofuel env memory local final Fuel Run.
  unfold render_fma_fold,eval_instruction_in_context in Run;rewrite Context in Run;cbn [bind_execution] in Run.
  unfold fma_observe_fold,fma_loop_bounds.
  destruct (lookup_scalar env (loop_lower (shape_fold shape))) as [lo| | | |] eqn:Lo;cbn [bind_execution] in Run|-*;try discriminate.
  destruct (lookup_scalar env (loop_upper (shape_fold shape))) as [hi| | | |] eqn:Hi;cbn [bind_execution] in Run|-*;try discriminate.
  destruct (lookup_scalar env (loop_step (shape_fold shape))) as [st| | | |] eqn:St;cbn [bind_execution] in Run|-*;try discriminate.
  cbn [lookup_bindings] in Run.
  destruct (env (shape_fold_initial shape)) as [initial|] eqn:Initial;cbn [bind_execution] in Run;[|discriminate].
  cbn [length Nat.eqb andb] in Run.
  unfold bind_instruction_results in Run.
  match type of Run with context [eval_runtime_for ?f ?i ?t ?b ?l ?h ?s ?vs ?m]=>
    destruct (eval_runtime_for f i t b l h s vs m) as [[out state]| | | |] eqn:Loop end;
    cbn [bind_execution] in Run;try discriminate.
  unfold eval_runtime_for,eval_typed_for in Loop.
  match type of Loop with context [if ?condition then _ else _]=>destruct condition;[|discriminate] end.
  destruct lo as [? l|?],hi as [? h|?],st as [? d|?];try discriminate.
  destruct (0<?signed_bits iw Index d)%Z eqn:Positive;[|discriminate].
  apply Z.ltb_lt in Positive.
  match type of Loop with context [run_typed_for _ _ _ ?b _ _ _ _ _]=>set (body:=b) in Loop end.
  assert (Iterations:forall index carried values iteration,
    (signed_bits iw Index l<=index<signed_bits iw Index h)%Z ->
    body index [carried] memory=Returned (values,iteration) ->
    iteration=memory /\ exists terms,fma_observe_block iw cfg context ofuel shape env memory index=Returned terms /\
      values=[fma_bind_chain carried terms]).
  { intros index carried values iteration Range Body;unfold body in Body.
    destruct (bind_runtime_values env [loop_induction (shape_fold shape);shape_fold_carry shape]
      [ScalarBinding (make_bits iw Index index);carried]) as [start| | | |] eqn:Bind;cbn [bind_execution] in Body;try discriminate.
    exact (original_block block_support block term_support term fuel ofuel env memory index carried start values iteration Bind Body Fuel). }
  destruct (observed_chain_loop fuel ofuel iw body (fma_observe_block iw cfg context ofuel shape env memory)
    (signed_bits iw Index l) (signed_bits iw Index h) (signed_bits iw Index d) initial memory out state Positive Fuel Iterations Loop)
    as [-> [terms [Collected ->]]].
  destruct (bind_runtime_values env [shape_fold_result shape] [fma_bind_chain initial terms]) as [bound| | | |] eqn:Bind;
    cbn [bind_execution] in Run;try discriminate;inversion Run;subst.
  split;[reflexivity|];exists initial,terms;split;[reflexivity|];split;[|exact Bind].
  replace (0<?signed_bits iw Index d)%Z with true by (symmetry;apply Z.ltb_lt;exact Positive);exact Collected.
Qed.

(** The block body split into its prefix run and its sub-block loop run. *)
Theorem original_block_parts : forall block_support (block:fma_block_facts block_support) term_support (term:fma_term_facts term_support)
  fuel sub_fuel ofuel env memory index c start remaining middle state local final,
  bind_runtime_values env [loop_induction (shape_fold shape);shape_fold_carry shape] [ScalarBinding (make_bits iw Index index);c]=Returned start ->
  eval_instruction_prefix fuel iw cfg context (shape_block_prefix shape) start memory=Returned (remaining,(middle,state)) ->
  eval_instruction_in_context iw cfg context sub_fuel (eval_region_in_context sub_fuel iw cfg context) (render_fma_sub shape) middle state=
    Returned (local,final) ->
  (fuel<=ofuel)%nat -> (sub_fuel<=ofuel)%nat ->
  state=memory /\ final=memory /\ exists terms,fma_observe_block iw cfg context ofuel shape env memory index=Returned terms /\
    local (shape_sub_result shape)=Some (fma_bind_chain c terms).
Proof.
  intros block_support block term_support term fuel sub_fuel ofuel env memory index c start remaining middle state local final
    Bind Prefix Sub Fuel SubFuel.
  destruct (bind_index_carry_agree [] env env (loop_induction (shape_fold shape)) (shape_fold_carry shape)
    (ScalarBinding (make_bits iw Index index)) c fma_zero_binding start ltac:(intros ? ?;reflexivity) (fun H=>H) (fun H=>H) Bind)
    as [observed [ObservedBind [Agree [StartCarry _]]]].
  pose proof (readonly_structured_prefix_memory _ _ _ _ _ _ _ _ _ _ (block_readonly _ block) Prefix) as Same;subst state.
  destruct (scoped_prefix_execution (shape_block_prefix shape) (shape_block_prefix shape) fuel (fun id=>In id block_support) (fun id=>id)
    iw cfg context start observed memory remaining middle memory Context (identity_injective _)
    ltac:(eapply agree_except_scoped;[exact Agree|intros id Inside [Equal|[]];apply (block_avoids_carry _ block id Inside);symmetry;exact Equal])
    (block_scoped _ block) Prefix) as [after [Observed Updated]].
  assert (After:agree_except [shape_fold_carry shape] middle after).
  { intros id Outside.
    destruct (in_dec Nat.eq_dec id block_support) as [Inside|Outer];[exact (Updated id Inside)|].
    rewrite (actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ Prefix id ltac:(intro R;apply Outer,(block_results _ block),R)).
    rewrite (actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ Observed id ltac:(intro R;apply Outer,(block_results _ block),R)).
    apply Agree;exact Outside. }
  assert (LocalCarry:middle (shape_fold_carry shape)=Some c).
  { rewrite (actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ Prefix _
      ltac:(intro R;apply (block_avoids_carry _ block _ (block_results _ block _ R));reflexivity));exact StartCarry. }
  destruct (original_sub_loop term_support term sub_fuel ofuel middle after memory local final c After LocalCarry SubFuel Sub)
    as [-> [lower [upper [step [terms [Bounds [Collected SubBind]]]]]]].
  split;[reflexivity|];split;[reflexivity|];exists terms;split;[|exact (bind_singleton_lookup _ _ _ _ SubBind)].
  unfold fma_observe_block;rewrite ObservedBind;cbn [bind_execution].
  rewrite (prefix_complete_more_fuel _ fuel ofuel _ _ _ _ _ _ _ _ Fuel Observed);cbn [bind_execution].
  rewrite Bounds;cbn [bind_execution];exact Collected.
Qed.
End Original.
