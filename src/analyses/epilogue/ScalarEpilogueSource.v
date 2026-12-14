(** The checked scalar epilogue in the source: its runtime bindings agree
    with [ep_run]'s at every step ([ep_tail_agree]). Shared by the
    contraction families. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourceEvent.
From Kcert.Analyses.ordered_conv Require Import ConvEpilogueSource.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord.
Import ListNotations.
Open Scope Z_scope.

(** ** Agreement *)

Definition ep_in_scope root (fixed:list nat) scope id :=
  In id (eps_floats scope) \/ In id (eps_conditions scope) \/ In id (eps_indices scope) \/
  In id fixed \/ ep_literalb root id=true.
Definition ep_agree root fixed scope (env genv:runtime_environment) :=
  forall id,ep_in_scope root fixed scope id -> exists b,env id=Some b /\ genv id=Some b.
(** Index values the epilogue reads are bound, nonnegative indices. *)
Definition ep_indices_valid (fixed:list nat) scope (env:runtime_environment) :=
  forall id,In id (eps_indices scope) \/ In id fixed ->
    exists n,env id=Some (ScalarBinding (Bits Index n)) /\ 0<=n.

Lemma ep_lookup_agree : forall env genv operands,
  (forall o,In o operands -> exists b,env o=Some b /\ genv o=Some b) ->
  exists args,lookup_bindings env operands=Returned args /\ lookup_bindings genv operands=Returned args.
Proof.
  intros env genv operands;induction operands as [|o rest IH];intros Agree;cbn [lookup_bindings].
  - exists [];split;reflexivity.
  - destruct (Agree o (or_introl eq_refl)) as [b [E G]];rewrite E,G;cbn [bind_execution].
    destruct (IH (fun x M=>Agree x (or_intror M))) as [args [L1 L2]];rewrite L1,L2;cbn [bind_execution].
    exists (b::args);split;reflexivity.
Qed.

Lemma ep_floatb_scope : forall root fixed scope id,ep_floatb root scope id=true -> ep_in_scope root fixed scope id.
Proof.
  intros root fixed scope id F;unfold ep_floatb in F;apply Bool.orb_true_iff in F as [F|F].
  - left;unfold tc_wf_inb in F;apply existsb_exists in F as [x [M E]];apply Nat.eqb_eq in E;subst;exact M.
  - right;right;right;right;exact F.
Qed.
Lemma ep_condition_scope : forall root fixed scope id,tc_wf_inb id (eps_conditions scope)=true -> ep_in_scope root fixed scope id.
Proof.
  intros root fixed scope id F;right;left;unfold tc_wf_inb in F.
  apply existsb_exists in F as [x [M E]];apply Nat.eqb_eq in E;subst;exact M.
Qed.
Lemma ep_operands_scope : forall root fixed scope kind operands,ep_operandsb root scope kind operands=true ->
  forall o,In o operands -> ep_in_scope root fixed scope o.
Proof.
  intros root fixed scope kind operands Checked o Member.
  destruct kind as [[|[|[|[|arity]]]]| |];cbn in Checked;
    repeat (destruct operands as [|? operands];try discriminate);cbn in Checked;
    repeat rewrite Bool.andb_true_iff in Checked;
    cbn in Member;repeat destruct Member as [<-|Member];try contradiction;
    first [apply ep_floatb_scope;tauto|apply ep_condition_scope;tauto].
Qed.
(** The source evaluates a floating instruction with the hardware model of its configuration; [ep_eval] with that
    model returns the same binding (a declared hardware word through its model, any other through the payload). *)
Lemma ep_eval_of_in : forall hw operation args value,
  eval_floating_in hw Index64 operation args=Returned value -> ep_eval hw operation args=Returned value.
Proof.
  intros hw operation args value E;unfold ep_eval.
  destruct (floating_operation_hardware operation) eqn:Hardware.
  - destruct operation;try discriminate Hardware;cbn [eval_floating_in] in E;unfold eval_floating_hardware in E;
      (destruct (_ && _);[|discriminate]);
      (destruct (eval_floating_hardware_payload _ _ _);cbn [bind_execution] in E;try discriminate);
      (destruct (runtime_binding_check _ _ _);[exact E|discriminate]).
  - rewrite eval_floating_in_non_hardware in E by exact Hardware.
    unfold eval_floating in E.
    destruct (_ && _);[|discriminate].
    destruct (eval_floating_payload Index64 operation args);cbn [bind_execution] in E;try discriminate.
    destruct (runtime_binding_check _ _ _);[exact E|discriminate].
Qed.
Lemma ep_float_head : forall cfg context fuel env memory remaining values final id operation operands arguments,
  check_execution_context Index64 context=Returned tt ->
  lookup_bindings env operands=Returned arguments ->
  eval_region_in_context fuel Index64 cfg context YieldExit []
    (RegionDo (FloatingInstruction id operation operands) remaining) env memory=Returned (values,final) ->
  exists rest local value,tc_keeps env local /\ local id=Some value /\
    ep_eval (config_hardware cfg) operation arguments=Returned value /\
    eval_region_in_context rest Index64 cfg context YieldExit [] remaining local memory=Returned (values,final).
Proof.
  intros cfg context fuel env memory remaining values final id operation operands arguments Context Args Run.
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [rest [local [state [_ [Head Tail]]]]].
  destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context Head) as [actual [value [Lookup [Eval [Bind ->]]]]].
  rewrite Args in Lookup;injection Lookup as <-.
  exists rest,local,value;repeat split;
    first [assumption|exact (tc_keeps_fresh _ _ _ _ Bind)|exact (tc_fresh _ _ _ _ Bind)|exact (ep_eval_of_in _ _ _ _ Eval)].
Qed.

Lemma ep_bind_scope : forall root fixed kind id scope other,
  ep_in_scope root fixed (ep_bind kind id scope) other -> other=id \/ ep_in_scope root fixed scope other.
Proof.
  intros root fixed kind id scope other S;unfold ep_in_scope in *.
  destruct kind;cbn [ep_bind eps_floats eps_conditions eps_indices In] in S;
    (destruct S as [[E|S]|S];[left;symmetry;exact E|right;tauto|right;tauto]) ||
    (destruct S as [S|[[E|S]|S]];[right;tauto|left;symmetry;exact E|right;tauto|right;tauto]).
Qed.
Lemma ep_bind_indices : forall kind id scope,eps_indices (ep_bind kind id scope)=eps_indices scope.
Proof. intros [] id scope;reflexivity. Qed.

(** Every view the epilogue loads is a bound FP32 view, and [load] reads its word. *)
Definition ep_loads_valid cfg context memory (env:runtime_environment) (load:nat->nat->option Z) views :=
  forall view,In view views -> exists descriptor,env view=Some (FloatingMemrefBinding Binary32 descriptor) /\
    forall n:nat,load view n=Some (tc_load_word cfg context memory descriptor (Z.of_nat n)).
(** The output index [cbase + c] of the stored word. *)
Definition ep_output_valid base column (env:runtime_environment) (output:nat) :=
  exists cbase c,env base=Some (ScalarBinding (Bits Index cbase)) /\
    env column=Some (ScalarBinding (Bits Index c)) /\
    0<=cbase /\ 0<=c /\ cbase+c<scalar_half Index64 Index /\ Z.of_nat output=cbase+c.

Lemma ep_loads_keep : forall cfg context memory env local load views,
  tc_keeps env local -> ep_loads_valid cfg context memory env load views -> ep_loads_valid cfg context memory local load views.
Proof. intros cfg context memory env local load views K V view M;destruct (V view M) as [d [E L]];exists d;split;[apply K,E|exact L]. Qed.
Lemma ep_loads_tail : forall cfg context memory env load instruction rest,
  ep_loads_valid cfg context memory env load (ep_tail_views (instruction::rest)) ->
  ep_loads_valid cfg context memory env load (ep_tail_views rest).
Proof.
  intros cfg context memory env load instruction rest V view M;apply V;unfold ep_tail_views in *;cbn [flat_map].
  apply in_or_app;right;exact M.
Qed.
Lemma ep_output_keep : forall base column env local output,
  tc_keeps env local -> ep_output_valid base column env output -> ep_output_valid base column local output.
Proof.
  intros base column env local output K [cbase [c [B [C R]]]];exists cbase,c;repeat split;try apply K;tauto.
Qed.

(** ** The epilogue run *)

Theorem ep_tail_agree : forall cfg context root base column fixed load output epilogue scope scope' env genv fuel memory
  remaining values final,
  check_execution_context Index64 context=Returned tt ->
  ep_tail_scope root base column fixed scope epilogue=Some scope' ->
  ep_agree root fixed scope env genv ->
  ep_indices_valid fixed scope env ->
  ep_loads_valid cfg context memory env load (ep_tail_views epilogue) ->
  ep_output_valid base column env output ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (fold_right RegionDo remaining epilogue) env memory=
    Returned (values,final) ->
  exists rest local genv',ep_run (config_hardware cfg) load output genv epilogue=Some genv' /\ tc_keeps env local /\
    ep_agree root fixed scope' local genv' /\
    eval_region_in_context rest Index64 cfg context YieldExit [] remaining local memory=Returned (values,final).
Proof.
  intros cfg context root base column fixed load output epilogue.
  induction epilogue as [|instruction epilogue IH];
    intros scope scope' env genv fuel memory remaining values final Context Scope Agree Indices Loads Output Run.
  - cbn in Scope;injection Scope as <-.
    exists fuel,env,genv;repeat split;[intros id b E;exact E|exact Agree|exact Run].
  - cbn [fold_right] in Run.
    destruct instruction as [id operation operands|id view indices| | | | | | | | |id operation operands|];
      cbn [ep_tail_scope] in Scope;try discriminate.
    + (* the output index [cbase + c] *)
      destruct (tc_instructions_equalb _ _) eqn:Equal;[|discriminate].
      apply tc_instructions_equalb_spec in Equal;cbn [tc_erase ep_output_index tc_index_op tc_op] in Equal.
      injection Equal as Opcode Types Result Operands;subst operands.
      destruct Output as [cbase [c [Cbase [Column [C0 [Cc [Bound Out]]]]]]].
      destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [e1 [m1 [_ [I Next]]]]].
      destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]].
      cbn [lookup_scalars] in L;rewrite Cbase,Column in L;cbn [bind_execution] in L;injection L as <-.
      apply (tc_eval_binary _ _ Add) in V;[|exact Opcode|cbn;tauto].
      rewrite Result,tc_index_value in V by (cbn [tc_binary_value];lia);cbn [tc_binary_value] in V;subst v.
      pose proof (tc_fresh _ _ _ _ B) as Bound';pose proof (tc_keeps_fresh _ _ _ _ B) as K1.
      set (scope1:={|eps_floats:=eps_floats scope;eps_conditions:=eps_conditions scope;eps_indices:=id::eps_indices scope|}).
      assert (Agree1:ep_agree root fixed scope1 e1 (ep_update genv id (ep_index_binding output))).
      { intros other S;unfold ep_update.
        destruct (Nat.eqb_spec other id) as [->|Other].
        - exists (ScalarBinding (Bits Index (cbase+c)));split;[exact Bound'|].
          unfold ep_index_binding;rewrite Out,tc_index_value by lia;reflexivity.
        - assert (Old:ep_in_scope root fixed scope other).
          { unfold ep_in_scope,scope1 in *;cbn [eps_floats eps_conditions eps_indices In] in S.
            destruct S as [F|[Cd|[[E|Ix]|R]]];[tauto|tauto|congruence|tauto|tauto]. }
          destruct (Agree other Old) as [b [E G]];exists b;split;[apply K1,E|exact G]. }
      assert (Indices1:ep_indices_valid fixed scope1 e1).
      { intros other S;unfold scope1 in S;cbn [eps_indices In] in S.
        destruct S as [[->|S]|S].
        - exists (cbase+c);split;[exact Bound'|lia].
        - destruct (Indices other (or_introl S)) as [n [E N]];exists n;split;[apply K1,E|exact N].
        - destruct (Indices other (or_intror S)) as [n [E N]];exists n;split;[apply K1,E|exact N]. }
      destruct (IH scope1 scope' e1 (ep_update genv id (ep_index_binding output)) f1 memory remaining values final
        Context Scope Agree1 Indices1 (ep_loads_keep _ _ _ _ _ _ _ K1 (ep_loads_tail _ _ _ _ _ _ _ Loads))
        (ep_output_keep _ _ _ _ _ K1 (ex_intro _ cbase (ex_intro _ c (conj Cbase (conj Column (conj C0 (conj Cc (conj Bound Out))))))))
        Next) as [rest [local [genv' [GeRun [K [AgreeEnd Tail]]]]]].
      exists rest,local,genv';repeat split;[cbn [ep_run ep_step];exact GeRun|intros x b E;apply K,K1,E|exact AgreeEnd|exact Tail].
    + (* a load at the column, the row or an output index *)
      destruct indices as [|index [|]];try discriminate.
      destruct (ep_load_indexb fixed scope index) eqn:IndexOk;[|discriminate].
      assert (IndexScope:In index (eps_indices scope) \/ In index fixed).
      { unfold ep_load_indexb in IndexOk;apply Bool.orb_true_iff in IndexOk.
        unfold tc_wf_inb in IndexOk;destruct IndexOk as [M|M];apply existsb_exists in M as [x [M E]];
          apply Nat.eqb_eq in E;subst;tauto. }
      destruct (Indices index IndexScope) as [n [IndexBinding N]].
      destruct (Loads view (or_introl eq_refl)) as [descriptor [ViewBinding Load]].
      destruct (ce_bias_load_head _ _ _ _ _ _ _ _ _ _ _ _ _ Context ViewBinding IndexBinding Run)
        as [f1 [e1 [K1 [Loaded Next]]]].
      assert (GenvIndex:genv index=Some (ScalarBinding (Bits Index n))).
      { assert (S:ep_in_scope root fixed scope index) by (unfold ep_in_scope;tauto).
        destruct (Agree index S) as [b [E G]];rewrite IndexBinding in E;injection E as <-;exact G. }
      set (scope1:={|eps_floats:=id::eps_floats scope;eps_conditions:=eps_conditions scope;eps_indices:=eps_indices scope|}).
      set (word:=tc_load_word cfg context memory descriptor n).
      assert (Agree1:ep_agree root fixed scope1 e1 (ep_update genv id (ep_word_binding word))).
      { intros other S;unfold ep_update.
        destruct (Nat.eqb_spec other id) as [->|Other].
        - exists (tc_word_binding word);split;[exact Loaded|reflexivity].
        - assert (Old:ep_in_scope root fixed scope other).
          { unfold ep_in_scope,scope1 in *;cbn [eps_floats eps_conditions eps_indices In] in S.
            destruct S as [[E|F]|R];[congruence|tauto|tauto]. }
          destruct (Agree other Old) as [b [E G]];exists b;split;[apply K1,E|exact G]. }
      assert (Indices1:ep_indices_valid fixed scope1 e1).
      { intros other S;destruct (Indices other S) as [m [E M]];exists m;split;[apply K1,E|exact M]. }
      destruct (IH scope1 scope' e1 (ep_update genv id (ep_word_binding word)) f1 memory remaining values final
        Context Scope Agree1 Indices1 (ep_loads_keep _ _ _ _ _ _ _ K1 (ep_loads_tail _ _ _ _ _ _ _ Loads))
        (ep_output_keep _ _ _ _ _ K1 Output) Next) as [rest [local [genv' [GeRun [K [AgreeEnd Tail]]]]]].
      exists rest,local,genv';repeat split;[|intros x b E;apply K,K1,E|exact AgreeEnd|exact Tail].
      cbn [ep_run ep_step];rewrite GenvIndex,Load,Z2Nat.id by exact N;exact GeRun.
    + (* a strict floating operation *)
      destruct (ep_float_kind operation) as [kind|] eqn:Kind;[|discriminate].
      destruct (ep_operandsb root scope kind operands) eqn:Operands;[|discriminate].
      destruct (ep_lookup_agree env genv operands (fun o M=>Agree o (ep_operands_scope _ _ _ _ _ Operands o M)))
        as [args [LookupEnv LookupGenv]].
      destruct (ep_float_head _ _ _ _ _ _ _ _ _ _ _ _ Context LookupEnv Run)
        as [f1 [e1 [value [K1 [Bound' [Payload Next]]]]]].
      assert (Agree1:ep_agree root fixed (ep_bind kind id scope) e1 (ep_update genv id value)).
      { intros other S;unfold ep_update.
        destruct (Nat.eqb_spec other id) as [->|Other].
        - exists value;split;[exact Bound'|reflexivity].
        - destruct (ep_bind_scope _ _ _ _ _ _ S) as [E|Old];[contradiction|].
          destruct (Agree other Old) as [b [E G]];exists b;split;[apply K1,E|exact G]. }
      assert (Indices1:ep_indices_valid fixed (ep_bind kind id scope) e1).
      { intros other S;rewrite ep_bind_indices in S;destruct (Indices other S) as [m [E M]];exists m;split;[apply K1,E|exact M]. }
      destruct (IH (ep_bind kind id scope) scope' e1 (ep_update genv id value) f1 memory remaining values final
        Context Scope Agree1 Indices1 (ep_loads_keep _ _ _ _ _ _ _ K1 (ep_loads_tail _ _ _ _ _ _ _ Loads))
        (ep_output_keep _ _ _ _ _ K1 Output) Next) as [rest [local [genv' [GeRun [K [AgreeEnd Tail]]]]]].
      exists rest,local,genv';repeat split;[|intros x b E;apply K,K1,E|exact AgreeEnd|exact Tail].
      cbn [ep_run ep_step];rewrite LookupGenv,Payload;exact GeRun.
Qed.

(** The stored value is a floating result of the epilogue. *)
Lemma ep_tail_scope_floats_mono : forall root base column fixed epilogue scope scope',
  ep_tail_scope root base column fixed scope epilogue=Some scope' -> incl (eps_floats scope) (eps_floats scope').
Proof.
  intros root base column fixed epilogue;induction epilogue as [|instruction rest IH];intros scope scope' Scope.
  - cbn in Scope;injection Scope as <-;apply incl_refl.
  - destruct instruction as [id operation operands|id view indices| | | | | | | | |id operation operands|];
      cbn [ep_tail_scope] in Scope;try discriminate.
    + destruct (tc_instructions_equalb _ _);[|discriminate].
      exact (IH _ _ Scope).
    + destruct indices as [|index [|]];try discriminate;destruct (ep_load_indexb _ _ _);[|discriminate].
      intros x M;apply (IH _ _ Scope);right;exact M.
    + destruct (ep_float_kind operation) as [kind|];[|discriminate].
      destruct (ep_operandsb _ _ _ _);[|discriminate].
      intros x M;apply (IH _ _ Scope);destruct kind;cbn [ep_bind eps_floats];try (right;exact M);exact M.
Qed.
Lemma ep_tail_scope_app : forall root base column fixed pre post scope scope',
  ep_tail_scope root base column fixed scope (pre++post)=Some scope' ->
  exists middle,ep_tail_scope root base column fixed scope pre=Some middle /\ ep_tail_scope root base column fixed middle post=Some scope'.
Proof.
  intros root base column fixed pre;induction pre as [|instruction rest IH];intros post scope scope' Scope.
  - exists scope;split;[reflexivity|exact Scope].
  - destruct instruction as [id operation operands|id view indices| | | | | | | | |id operation operands|];
      cbn [app ep_tail_scope] in Scope|-*;try discriminate.
    + destruct (tc_instructions_equalb _ _);[|discriminate];exact (IH _ _ _ Scope).
    + destruct indices as [|index [|]];try discriminate;destruct (ep_load_indexb _ _ _);[|discriminate].
      exact (IH _ _ _ Scope).
    + destruct (ep_float_kind operation) as [kind|];[|discriminate].
      destruct (ep_operandsb _ _ _ _);[|discriminate];exact (IH _ _ _ Scope).
Qed.
Lemma ep_value_in_scope : forall root base column fixed epilogue scope scope' value,
  ep_tail_scope root base column fixed scope epilogue=Some scope' -> ep_tail_value epilogue=Some value -> In value (eps_floats scope').
Proof.
  intros root base column fixed epilogue scope scope' value Scope Value;unfold ep_tail_value in Value.
  destruct (rev epilogue) as [|last pre] eqn:Rev;[discriminate|].
  assert (Split:epilogue=rev pre++[last]) by (rewrite <-(rev_involutive epilogue),Rev;reflexivity).
  rewrite Split in Scope;destruct (ep_tail_scope_app _ _ _ _ _ _ _ _ Scope) as [middle [_ Last]].
  destruct last as [id operation operands|id view indices| | | | | | | | |id operation operands|];try discriminate.
  - injection Value as <-;cbn [ep_tail_scope] in Last.
    destruct indices as [|index [|]];try discriminate;destruct (ep_load_indexb _ _ _);[|discriminate].
    injection Last as <-;left;reflexivity.
  - cbn [ep_tail_scope] in Last.
    destruct (ep_float_kind operation) as [kind|] eqn:Kind;[|discriminate].
    destruct (ep_operandsb _ _ _ _);[|discriminate].
    destruct kind;try discriminate;injection Value as <-;injection Last as <-;left;reflexivity.
Qed.

Lemma ep_bind_fresh_unbound : forall env id value next,bind_fresh env id value=Returned next -> env id=None.
Proof. intros env id value next B;unfold bind_fresh in B;destruct (env id);[discriminate|reflexivity]. Qed.

(** The bindings of the root literals at the epilogue's start. *)
Definition ep_root_literals_bound root (env:runtime_environment) :=
  forall id,ep_literalb root id=true -> exists b,env id=Some b /\ ep_root_environment root id=Some b.

Lemma ep_split_tail_decomposition : forall base column out_index tail epilogue,
  ep_split_tail base column out_index tail=Some epilogue ->
  exists last,tail=epilogue++[last] /\ tc_erase last=ep_output_index base column out_index.
Proof.
  intros base column out_index tail epilogue E;unfold ep_split_tail in E.
  destruct (rev tail) as [|last rest] eqn:Rev;[discriminate|].
  destruct (tc_instructions_equalb _ _) eqn:Equal;[|discriminate].
  apply tc_instructions_equalb_spec in Equal;injection Equal as Erased;injection E as <-.
  exists last;split;[|exact Erased].
  rewrite <-(rev_involutive tail),Rev;reflexivity.
Qed.

(** ** Strictly additive affine epilogue source agreement *)

Definition ep_in_scope_affine (root : list structured_instruction) (fixed : list nat)
    (scope : ep_scope) (id : nat) : Prop :=
  ep_in_scope root fixed scope id \/ ep_index_constb root id = true.

Definition ep_agree_affine (root : list structured_instruction) (fixed : list nat)
    (scope : ep_scope) (env genv : runtime_environment) : Prop :=
  forall id, ep_in_scope_affine root fixed scope id -> exists b, env id = Some b /\ genv id = Some b.

Definition ep_indices_valid_affine (root : list structured_instruction) (fixed : list nat)
    (scope : ep_scope) (env : runtime_environment) : Prop :=
  forall id, In id (eps_indices scope) \/ In id fixed \/ ep_index_constb root id = true ->
    exists n, env id = Some (ScalarBinding (Bits Index n)) /\ 0 <= n.

Definition ep_root_index_constants_bound (root : list structured_instruction)
    (env : runtime_environment) : Prop :=
  forall id, ep_index_constb root id = true ->
    exists b, env id = Some b /\ ep_root_environment root id = Some b.

Lemma ep_lookup_scalars_agree : forall env genv operands,
  (forall o, In o operands -> exists b, env o = Some b /\ genv o = Some b) ->
  forall args, lookup_scalars env operands = Returned args ->
    lookup_scalars genv operands = Returned args.
Proof.
  intros env genv operands; induction operands as [|o rest IH]; intros Agree args H;
    cbn [lookup_scalars] in H |- *; [exact H|].
  destruct (Agree o (or_introl eq_refl)) as [b [Ee Eg]].
  rewrite Ee in H; rewrite Eg.
  destruct b; cbn [bind_execution] in H |- *; try discriminate.
  destruct (lookup_scalars env rest) as [tail|r| |r|r] eqn:Et; cbn [bind_execution] in H; try discriminate.
  rewrite (IH (fun x M => Agree x (or_intror M)) tail eq_refl); exact H.
Qed.

Lemma ep_index_operandb_spec : forall root fixed scope id,
  ep_index_operandb root fixed scope id = true ->
  In id (eps_indices scope) \/ In id fixed \/ ep_index_constb root id = true.
Proof.
  intros root fixed scope id H; unfold ep_index_operandb in H.
  repeat rewrite Bool.orb_true_iff in H; destruct H as [[Hf|Hi]|Hc].
  - right; left; unfold tc_wf_inb in Hf; apply existsb_exists in Hf as [x [M E]]; apply Nat.eqb_eq in E; subst; exact M.
  - left; unfold tc_wf_inb in Hi; apply existsb_exists in Hi as [x [M E]]; apply Nat.eqb_eq in E; subst; exact M.
  - right; right; exact Hc.
Qed.

Lemma ep_eval_affine_index_nonneg : forall op x y v,
  ep_index_op_okb op = true ->
  eval_scalar Index64 op [Bits Index x; Bits Index y] = Returned v ->
  exists n, v = Bits Index n /\ 0 <= n.
Proof.
  intros op x y v Hok Heval.
  unfold ep_index_op_okb in Hok.
  destruct (scalar_result op) eqn:Eres; [discriminate|].
  destruct (scalar_operands op) as [|[|] [|[|] [|? ?]]] eqn:Eops; try discriminate.
  destruct (scalar_instruction op) as [|bop| | | |] eqn:Einst; try discriminate.
  destruct bop; try discriminate;
    unfold eval_scalar in Heval;
    destruct (validate_scalar_operation Index64 op); try discriminate;
    destruct (scalar_arguments_check Index64 (scalar_operands op) [Bits Index x; Bits Index y]); try discriminate;
    unfold eval_scalar_payload in Heval; rewrite Einst, Eres in Heval;
    cbn [payload_of eval_binary_payload] in Heval;
    try (destruct (y =? 0); cbn [bind_execution] in Heval; try discriminate);
    cbn [bind_execution pack_scalar] in Heval;
    injection Heval as <-;
    unfold make_bits; eexists; split; try reflexivity;
    apply (proj1 (normalize_bits_range Index64 Index _)).
Qed.

Theorem ep_tail_agree_affine :
  forall cfg context root base column fixed load output epilogue scope scope' env genv fuel memory
         remaining values final,
    check_execution_context Index64 context = Returned tt ->
    ep_tail_scope_affine root base column fixed scope epilogue = Some scope' ->
    ep_agree_affine root fixed scope env genv ->
    ep_indices_valid_affine root fixed scope env ->
    ep_loads_valid cfg context memory env load (ep_tail_views epilogue) ->
    ep_output_valid base column env output ->
    eval_region_in_context fuel Index64 cfg context YieldExit [] (fold_right RegionDo remaining epilogue) env memory
      = Returned (values, final) ->
    exists rest local genv',
      ep_run_affine base column (config_hardware cfg) load output genv epilogue = Some genv' /\
      tc_keeps env local /\
      ep_agree_affine root fixed scope' local genv' /\
      eval_region_in_context rest Index64 cfg context YieldExit [] remaining local memory = Returned (values, final).
Proof.
  intros cfg context root base column fixed load output epilogue.
  induction epilogue as [|instruction epilogue IH];
    intros scope scope' env genv fuel memory remaining values final Context Scope Agree Indices Loads Output Run.
  - cbn in Scope; injection Scope as <-.
    exists fuel, env, genv; repeat split; [intros id b E; exact E|exact Agree|exact Run].
  - cbn [fold_right] in Run.
    destruct instruction as [id operation operands|id view indices| | | | | | | | |id operation operands|];
      cbn [ep_tail_scope_affine] in Scope; try discriminate.
    + (* ScalarInstruction: either output index [base + column] or affine index op *)
      destruct (tc_instructions_equalb [tc_erase (ScalarInstruction id operation operands)] [ep_output_index base column id]) eqn:Equal.
      * (* Output index [base + column] *)
        cbn [orb] in Scope.
        pose proof Equal as Equal'.
        apply tc_instructions_equalb_spec in Equal'; cbn [tc_erase ep_output_index tc_index_op tc_op] in Equal'.
        injection Equal' as Opcode Types Result Operands; subst operands.
        destruct Output as [cbase [c [Cbase [Column [C0 [Cc [Bound Out]]]]]]].
        destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [e1 [m1 [_ [I Next]]]]].
        destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]].
        cbn [lookup_scalars] in L; rewrite Cbase, Column in L; cbn [bind_execution] in L; injection L as <-.
        apply (tc_eval_binary _ _ Add) in V; [|exact Opcode|cbn; tauto].
        rewrite Result, tc_index_value in V by (cbn [tc_binary_value]; lia); cbn [tc_binary_value] in V; subst v.
        pose proof (tc_fresh _ _ _ _ B) as Bound'; pose proof (tc_keeps_fresh _ _ _ _ B) as K1.
        set (scope1 := {| eps_floats := eps_floats scope; eps_conditions := eps_conditions scope; eps_indices := id :: eps_indices scope |}).
        assert (Agree1 : ep_agree_affine root fixed scope1 e1 (ep_update genv id (ep_index_binding output))).
        { intros other S; unfold ep_update.
          destruct (Nat.eqb_spec other id) as [->|Other].
          - exists (ScalarBinding (Bits Index (cbase + c))); split; [exact Bound'|].
            unfold ep_index_binding; rewrite Out, tc_index_value by lia; reflexivity.
          - assert (Old : ep_in_scope_affine root fixed scope other).
            { unfold ep_in_scope_affine, ep_in_scope, scope1 in *; cbn [eps_floats eps_conditions eps_indices In] in S.
              destruct S as [[F|[Cd|[[E|Ix]|R]]]|Hc]; [tauto|tauto|congruence|tauto|tauto|right; exact Hc]. }
            destruct (Agree other Old) as [b [E G]]; exists b; split; [apply K1, E|exact G]. }
        assert (Indices1 : ep_indices_valid_affine root fixed scope1 e1).
        { intros other S; unfold scope1 in S; cbn [eps_indices In] in S.
          destruct S as [[->|S]|S].
          - exists (cbase + c); split; [exact Bound'|lia].
          - destruct (Indices other (or_introl S)) as [n [E N]]; exists n; split; [apply K1, E|exact N].
          - destruct (Indices other (or_intror S)) as [n [E N]]; exists n; split; [apply K1, E|exact N]. }
        destruct (IH scope1 scope' e1 (ep_update genv id (ep_index_binding output)) f1 memory remaining values final
          Context Scope Agree1 Indices1 (ep_loads_keep _ _ _ _ _ _ _ K1 (ep_loads_tail _ _ _ _ _ _ _ Loads))
          (ep_output_keep _ _ _ _ _ K1 (ex_intro _ cbase (ex_intro _ c (conj Cbase (conj Column (conj C0 (conj Cc (conj Bound Out))))))))
          Next) as [rest [local [genv' [GeRun [K [AgreeEnd Tail]]]]]].
        exists rest, local, genv'; repeat split; [|intros x b E; apply K, K1, E|exact AgreeEnd|exact Tail].
        cbn [ep_run_affine ep_step_affine]; rewrite Equal; exact GeRun.
      * (* Affine index op: [addi], [muli], [divui], [remui] *)
        cbn [orb] in Scope.
        destruct (ep_affine_index_okb root fixed scope operation operands) eqn:Haff; [|discriminate].
        destruct operands as [|a [|b [|? ?]]]; cbn [ep_affine_index_okb] in Haff; try discriminate.
        repeat rewrite Bool.andb_true_iff in Haff; destruct Haff as [[[Hop Ha] Hb] _].
        pose proof (ep_index_operandb_spec _ _ _ _ Ha) as Sa.
        pose proof (ep_index_operandb_spec _ _ _ _ Hb) as Sb.
        destruct (Indices a Sa) as [na [Ea Hna]].
        destruct (Indices b Sb) as [nb [Eb Hnb]].
        destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [e1 [m1 [_ [I Next]]]]].
        destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]].
        cbn [lookup_scalars] in L; rewrite Ea, Eb in L; cbn [bind_execution] in L; injection L as <-.
        destruct (ep_eval_affine_index_nonneg _ _ _ _ Hop V) as [nv [Hv Hnv]]; subst v.
        assert (HlookupG : lookup_scalars genv [a; b] = Returned [Bits Index na; Bits Index nb]).
        { eapply ep_lookup_scalars_agree; [|cbn [lookup_scalars]; rewrite Ea, Eb; reflexivity].
          intros o [<-|[<-|[]]]; apply Agree; unfold ep_in_scope_affine, ep_in_scope; tauto. }
        pose proof (tc_fresh _ _ _ _ B) as Bound'; pose proof (tc_keeps_fresh _ _ _ _ B) as K1.
        set (scope1 := {| eps_floats := eps_floats scope; eps_conditions := eps_conditions scope; eps_indices := id :: eps_indices scope |}).
        assert (Agree1 : ep_agree_affine root fixed scope1 e1 (ep_update genv id (ScalarBinding (Bits Index nv)))).
        { intros other S; unfold ep_update.
          destruct (Nat.eqb_spec other id) as [->|Other].
          - exists (ScalarBinding (Bits Index nv)); split; [exact Bound'|reflexivity].
          - assert (Old : ep_in_scope_affine root fixed scope other).
            { unfold ep_in_scope_affine, ep_in_scope, scope1 in *; cbn [eps_floats eps_conditions eps_indices In] in S.
              destruct S as [[F|[Cd|[[E|Ix]|R]]]|Hc]; [tauto|tauto|congruence|tauto|tauto|right; exact Hc]. }
            destruct (Agree other Old) as [bv [E G]]; exists bv; split; [apply K1, E|exact G]. }
        assert (Indices1 : ep_indices_valid_affine root fixed scope1 e1).
        { intros other S; unfold scope1 in S; cbn [eps_indices In] in S.
          destruct S as [[->|S]|S].
          - exists nv; split; [exact Bound'|exact Hnv].
          - destruct (Indices other (or_introl S)) as [n [E N]]; exists n; split; [apply K1, E|exact N].
          - destruct (Indices other (or_intror S)) as [n [E N]]; exists n; split; [apply K1, E|exact N]. }
        destruct (IH scope1 scope' e1 (ep_update genv id (ScalarBinding (Bits Index nv))) f1 memory remaining values final
          Context Scope Agree1 Indices1 (ep_loads_keep _ _ _ _ _ _ _ K1 (ep_loads_tail _ _ _ _ _ _ _ Loads))
          (ep_output_keep _ _ _ _ _ K1 Output) Next) as [rest [local [genv' [GeRun [K [AgreeEnd Tail]]]]]].
        exists rest, local, genv'; repeat split; [|intros x bx E; apply K, K1, E|exact AgreeEnd|exact Tail].
        cbn [ep_run_affine ep_step_affine]; rewrite Equal, HlookupG, V; exact GeRun.
    + (* LoadInstruction *)
      destruct indices as [|index [|]]; try discriminate.
      destruct (ep_load_indexb fixed scope index) eqn:IndexOk; [|discriminate].
      assert (IndexScope : In index (eps_indices scope) \/ In index fixed \/ ep_index_constb root index = true).
      { unfold ep_load_indexb in IndexOk; apply Bool.orb_true_iff in IndexOk.
        unfold tc_wf_inb in IndexOk; destruct IndexOk as [M|M]; apply existsb_exists in M as [x [M E]];
          apply Nat.eqb_eq in E; subst; tauto. }
      destruct (Indices index IndexScope) as [n [IndexBinding N]].
      destruct (Loads view (or_introl eq_refl)) as [descriptor [ViewBinding Load]].
      destruct (ce_bias_load_head _ _ _ _ _ _ _ _ _ _ _ _ _ Context ViewBinding IndexBinding Run)
        as [f1 [e1 [K1 [Loaded Next]]]].
      assert (GenvIndex : genv index = Some (ScalarBinding (Bits Index n))).
      { assert (S : ep_in_scope_affine root fixed scope index) by (unfold ep_in_scope_affine, ep_in_scope; tauto).
        destruct (Agree index S) as [b [E G]]; rewrite IndexBinding in E; injection E as <-; exact G. }
      set (scope1 := {| eps_floats := id :: eps_floats scope; eps_conditions := eps_conditions scope; eps_indices := eps_indices scope |}).
      set (word := tc_load_word cfg context memory descriptor n).
      assert (Agree1 : ep_agree_affine root fixed scope1 e1 (ep_update genv id (ep_word_binding word))).
      { intros other S; unfold ep_update.
        destruct (Nat.eqb_spec other id) as [->|Other].
        - exists (tc_word_binding word); split; [exact Loaded|reflexivity].
        - assert (Old : ep_in_scope_affine root fixed scope other).
          { unfold ep_in_scope_affine, ep_in_scope, scope1 in *; cbn [eps_floats eps_conditions eps_indices In] in S.
            destruct S as [[[E|F]|R]|Hc]; [congruence|tauto|tauto|right; exact Hc]. }
          destruct (Agree other Old) as [b [E G]]; exists b; split; [apply K1, E|exact G]. }
      assert (Indices1 : ep_indices_valid_affine root fixed scope1 e1).
      { intros other S; destruct (Indices other S) as [m [E M]]; exists m; split; [apply K1, E|exact M]. }
      destruct (IH scope1 scope' e1 (ep_update genv id (ep_word_binding word)) f1 memory remaining values final
        Context Scope Agree1 Indices1 (ep_loads_keep _ _ _ _ _ _ _ K1 (ep_loads_tail _ _ _ _ _ _ _ Loads))
        (ep_output_keep _ _ _ _ _ K1 Output) Next) as [rest [local [genv' [GeRun [K [AgreeEnd Tail]]]]]].
      exists rest, local, genv'; repeat split; [|intros x b E; apply K, K1, E|exact AgreeEnd|exact Tail].
      cbn [ep_run_affine ep_step_affine ep_step]; rewrite GenvIndex, Load, Z2Nat.id by exact N; exact GeRun.
    + (* FloatingInstruction *)
      destruct (ep_float_kind operation) as [kind|] eqn:Kind; [|discriminate].
      destruct (ep_operandsb root scope kind operands) eqn:Operands; [|discriminate].
      destruct (ep_lookup_agree env genv operands (fun o M => Agree o (or_introl (ep_operands_scope _ _ _ _ _ Operands o M))))
        as [args [LookupEnv LookupGenv]].
      destruct (ep_float_head _ _ _ _ _ _ _ _ _ _ _ _ Context LookupEnv Run)
        as [f1 [e1 [value [K1 [Bound' [Payload Next]]]]]].
      assert (Agree1 : ep_agree_affine root fixed (ep_bind kind id scope) e1 (ep_update genv id value)).
      { intros other S; unfold ep_update.
        destruct (Nat.eqb_spec other id) as [->|Other].
        - exists value; split; [exact Bound'|reflexivity].
        - destruct S as [S|Hc].
          + destruct (ep_bind_scope _ _ _ _ _ _ S) as [E|Old]; [contradiction|].
            destruct (Agree other (or_introl Old)) as [b [E G]]; exists b; split; [apply K1, E|exact G].
          + destruct (Agree other (or_intror Hc)) as [b [E G]]; exists b; split; [apply K1, E|exact G]. }
      assert (Indices1 : ep_indices_valid_affine root fixed (ep_bind kind id scope) e1).
      { intros other S; rewrite ep_bind_indices in S; destruct (Indices other S) as [m [E M]]; exists m; split; [apply K1, E|exact M]. }
      destruct (IH (ep_bind kind id scope) scope' e1 (ep_update genv id value) f1 memory remaining values final
        Context Scope Agree1 Indices1 (ep_loads_keep _ _ _ _ _ _ _ K1 (ep_loads_tail _ _ _ _ _ _ _ Loads))
        (ep_output_keep _ _ _ _ _ K1 Output) Next) as [rest [local [genv' [GeRun [K [AgreeEnd Tail]]]]]].
      exists rest, local, genv'; repeat split; [|intros x b E; apply K, K1, E|exact AgreeEnd|exact Tail].
      cbn [ep_run_affine ep_step_affine ep_step]; rewrite LookupGenv, Payload; exact GeRun.
Qed.

Lemma ep_tail_scope_affine_app : forall root base column fixed pre post scope scope',
  ep_tail_scope_affine root base column fixed scope (pre ++ post) = Some scope' ->
  exists middle,
    ep_tail_scope_affine root base column fixed scope pre = Some middle /\
    ep_tail_scope_affine root base column fixed middle post = Some scope'.
Proof.
  intros root base column fixed pre; induction pre as [|instruction rest IH]; intros post scope scope' Scope.
  - exists scope; split; [reflexivity|exact Scope].
  - destruct instruction as [id operation operands|id view indices| | | | | | | | |id operation operands|];
      cbn [app ep_tail_scope_affine] in Scope |- *; try discriminate.
    + destruct (_ || _); [|discriminate]; exact (IH _ _ _ Scope).
    + destruct indices as [|index [|]]; try discriminate; destruct (ep_load_indexb _ _ _); [|discriminate].
      exact (IH _ _ _ Scope).
    + destruct (ep_float_kind operation) as [kind|]; [|discriminate].
      destruct (ep_operandsb _ _ _ _); [|discriminate]; exact (IH _ _ _ Scope).
Qed.

Lemma ep_value_in_scope_affine : forall root base column fixed epilogue scope scope' value,
  ep_tail_scope_affine root base column fixed scope epilogue = Some scope' ->
  ep_tail_value epilogue = Some value ->
  In value (eps_floats scope').
Proof.
  intros root base column fixed epilogue scope scope' value Scope Value; unfold ep_tail_value in Value.
  destruct (rev epilogue) as [|last pre] eqn:Rev; [discriminate|].
  assert (Split : epilogue = rev pre ++ [last]) by (rewrite <- (rev_involutive epilogue), Rev; reflexivity).
  rewrite Split in Scope; destruct (ep_tail_scope_affine_app _ _ _ _ _ _ _ _ Scope) as [middle [_ Last]].
  destruct last as [id operation operands|id view indices| | | | | | | | |id operation operands|]; try discriminate.
  - injection Value as <-; cbn [ep_tail_scope_affine] in Last.
    destruct indices as [|index [|]]; try discriminate; destruct (ep_load_indexb _ _ _); [|discriminate].
    injection Last as <-; left; reflexivity.
  - cbn [ep_tail_scope_affine] in Last.
    destruct (ep_float_kind operation) as [kind|] eqn:Kind; [|discriminate].
    destruct (ep_operandsb _ _ _ _); [|discriminate].
    destruct kind; try discriminate; injection Value as <-; injection Last as <-; left; reflexivity.
Qed.

Lemma ep_split_tail_flex_sound : forall base column out_index tail epilogue trailing,
  ep_split_tail_flex base column out_index tail = Some (epilogue, trailing) ->
  if trailing then
    exists last, tail = epilogue ++ [last] /\ tc_erase last = ep_output_index base column out_index
  else
    tail = epilogue /\ exists instr, In instr tail /\ tc_erase instr = ep_output_index base column out_index.
Proof.
  intros base column out_index tail epilogue trailing H; unfold ep_split_tail_flex in H.
  destruct (ep_split_tail base column out_index tail) as [ep|] eqn:Esplit.
  - injection H as <- <-; exact (ep_split_tail_decomposition _ _ _ _ _ Esplit).
  - destruct (existsb _ tail) eqn:Eex; [|discriminate].
    injection H as <- <-; split; [reflexivity|].
    apply existsb_exists in Eex as [instr [Hin Heq]].
    apply tc_instructions_equalb_spec in Heq; injection Heq as Heq.
    exists instr; split; assumption.
Qed.
