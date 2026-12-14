(** One output event of the ordered GEMM source with a general epilogue: the
    column region computes the ordered chain, evaluates the checked epilogue
    on it with the IR's own instruction semantics, and stores the epilogue's
    word at [cbase + c].

    The epilogue is evaluated by [ge_run] (GemmEpilogueWord.v). The runtime
    environment and [ge_run]'s bindings agree on every value the epilogue may
    read: its earlier results, the row, the column and the root literals. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory ByteEncoding LaunchContext Memref.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution I32SubgroupMemory I32SubgroupEpilogue.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldFoldRun.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceFold Tf32SourceIteration Tf32SourceEvent.
From Kcert.Analyses.ordered_conv Require Import ConvEpilogueSource.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmSourceIteration GemmSourceFacts GemmSourceEvent
  GemmEpilogueTemplate GemmEpilogueWord.
Import ListNotations.
Open Scope Z_scope.

(** ** Agreement *)

Definition ge_in_scope root syntax scope id :=
  In id (ges_floats scope) \/ In id (ges_conditions scope) \/ In id (ges_indices scope) \/
  id=wf_row syntax \/ id=wf_column syntax \/ ge_literalb root id=true.
Definition ge_agree root syntax scope (env genv:runtime_environment) :=
  forall id,ge_in_scope root syntax scope id -> exists b,env id=Some b /\ genv id=Some b.
(** Index values the epilogue reads are bound, nonnegative indices. *)
Definition ge_indices_valid syntax scope (env:runtime_environment) :=
  forall id,In id (ges_indices scope) \/ id=wf_row syntax \/ id=wf_column syntax ->
    exists n,env id=Some (ScalarBinding (Bits Index n)) /\ 0<=n.

Lemma ge_lookup_agree : forall env genv operands,
  (forall o,In o operands -> exists b,env o=Some b /\ genv o=Some b) ->
  exists args,lookup_bindings env operands=Returned args /\ lookup_bindings genv operands=Returned args.
Proof.
  intros env genv operands;induction operands as [|o rest IH];intros Agree;cbn [lookup_bindings].
  - exists [];split;reflexivity.
  - destruct (Agree o (or_introl eq_refl)) as [b [E G]];rewrite E,G;cbn [bind_execution].
    destruct (IH (fun x M=>Agree x (or_intror M))) as [args [L1 L2]];rewrite L1,L2;cbn [bind_execution].
    exists (b::args);split;reflexivity.
Qed.

Lemma ge_floatb_scope : forall root syntax scope id,ge_floatb root scope id=true -> ge_in_scope root syntax scope id.
Proof.
  intros root syntax scope id F;unfold ge_floatb in F;apply Bool.orb_true_iff in F as [F|F].
  - left;unfold tc_wf_inb in F;apply existsb_exists in F as [x [M E]];apply Nat.eqb_eq in E;subst;exact M.
  - right;right;right;right;right;exact F.
Qed.
Lemma ge_condition_scope : forall root syntax scope id,tc_wf_inb id (ges_conditions scope)=true -> ge_in_scope root syntax scope id.
Proof.
  intros root syntax scope id F;right;left;unfold tc_wf_inb in F.
  apply existsb_exists in F as [x [M E]];apply Nat.eqb_eq in E;subst;exact M.
Qed.
Lemma ge_operands_scope : forall root syntax scope kind operands,ge_operandsb root scope kind operands=true ->
  forall o,In o operands -> ge_in_scope root syntax scope o.
Proof.
  intros root syntax scope kind operands Checked o Member.
  destruct kind as [[|[|[|[|arity]]]]| |];cbn in Checked;
    repeat (destruct operands as [|? operands];try discriminate);cbn in Checked;
    repeat rewrite Bool.andb_true_iff in Checked;
    cbn in Member;repeat destruct Member as [<-|Member];try contradiction;
    first [apply ge_floatb_scope;tauto|apply ge_condition_scope;tauto].
Qed.
Lemma ge_float_kind_software : forall op kind,ge_float_kind op=Some kind -> floating_operation_hardware op=false.
Proof. intros [] kind K;cbn in K;try discriminate;reflexivity. Qed.

Lemma ge_bind_scope : forall root syntax kind id scope other,
  ge_in_scope root syntax (ge_bind kind id scope) other -> other=id \/ ge_in_scope root syntax scope other.
Proof.
  intros root syntax kind id scope other S;unfold ge_in_scope in *.
  destruct kind;cbn [ge_bind ges_floats ges_conditions ges_indices In] in S;
    (destruct S as [[E|S]|S];[left;symmetry;exact E|right;tauto|right;tauto]) ||
    (destruct S as [S|[[E|S]|S]];[right;tauto|left;symmetry;exact E|right;tauto|right;tauto]).
Qed.
Lemma ge_bind_indices : forall kind id scope,ges_indices (ge_bind kind id scope)=ges_indices scope.
Proof. intros [] id scope;reflexivity. Qed.

(** Every view the epilogue loads is a bound FP32 view, and [load] reads its word. *)
Definition ge_loads_valid cfg context memory (env:runtime_environment) (load:nat->nat->option Z) views :=
  forall view,In view views -> exists descriptor,env view=Some (FloatingMemrefBinding Binary32 descriptor) /\
    forall n:nat,load view n=Some (tc_load_word cfg context memory descriptor (Z.of_nat n)).
(** The output index [cbase + c] of the stored word. *)
Definition ge_output_valid syntax ids (env:runtime_environment) (output:nat) :=
  exists cbase c,env (gid_cbase ids)=Some (ScalarBinding (Bits Index cbase)) /\
    env (wf_column syntax)=Some (ScalarBinding (Bits Index c)) /\
    0<=cbase /\ 0<=c /\ cbase+c<scalar_half Index64 Index /\ Z.of_nat output=cbase+c.

Lemma ge_loads_keep : forall cfg context memory env local load views,
  tc_keeps env local -> ge_loads_valid cfg context memory env load views -> ge_loads_valid cfg context memory local load views.
Proof. intros cfg context memory env local load views K V view M;destruct (V view M) as [d [E L]];exists d;split;[apply K,E|exact L]. Qed.
Lemma ge_loads_tail : forall cfg context memory env load instruction rest,
  ge_loads_valid cfg context memory env load (ge_tail_views (instruction::rest)) ->
  ge_loads_valid cfg context memory env load (ge_tail_views rest).
Proof.
  intros cfg context memory env load instruction rest V view M;apply V;unfold ge_tail_views in *;cbn [flat_map].
  apply in_or_app;right;exact M.
Qed.
Lemma ge_output_keep : forall syntax ids env local output,
  tc_keeps env local -> ge_output_valid syntax ids env output -> ge_output_valid syntax ids local output.
Proof.
  intros syntax ids env local output K [cbase [c [B [C R]]]];exists cbase,c;repeat split;try apply K;tauto.
Qed.

(** ** The epilogue run *)

Theorem ge_tail_agree : forall cfg context root syntax ids load output epilogue scope scope' env genv fuel memory
  remaining values final,
  check_execution_context Index64 context=Returned tt ->
  ge_tail_scope root syntax ids scope epilogue=Some scope' ->
  ge_agree root syntax scope env genv ->
  ge_indices_valid syntax scope env ->
  ge_loads_valid cfg context memory env load (ge_tail_views epilogue) ->
  ge_output_valid syntax ids env output ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (fold_right RegionDo remaining epilogue) env memory=
    Returned (values,final) ->
  exists rest local genv',ge_run load output genv epilogue=Some genv' /\ tc_keeps env local /\
    ge_agree root syntax scope' local genv' /\
    eval_region_in_context rest Index64 cfg context YieldExit [] remaining local memory=Returned (values,final).
Proof.
  intros cfg context root syntax ids load output epilogue.
  induction epilogue as [|instruction epilogue IH];
    intros scope scope' env genv fuel memory remaining values final Context Scope Agree Indices Loads Output Run.
  - cbn in Scope;injection Scope as <-.
    exists fuel,env,genv;repeat split;[intros id b E;exact E|exact Agree|exact Run].
  - cbn [fold_right] in Run.
    destruct instruction as [id operation operands|id view indices| | | | | | | | |id operation operands|];
      cbn [ge_tail_scope] in Scope;try discriminate.
    + (* the output index [cbase + c] *)
      destruct (tc_instructions_equalb _ _) eqn:Equal;[|discriminate].
      apply tc_instructions_equalb_spec in Equal;cbn [tc_erase ge_output_index tc_index_op tc_op] in Equal.
      injection Equal as Opcode Types Result Operands;subst operands.
      destruct Output as [cbase [c [Cbase [Column [C0 [Cc [Bound Out]]]]]]].
      destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f1 [e1 [m1 [_ [I Next]]]]].
      destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]].
      cbn [lookup_scalars] in L;rewrite Cbase,Column in L;cbn [bind_execution] in L;injection L as <-.
      apply (tc_eval_binary _ _ Add) in V;[|exact Opcode|cbn;tauto].
      rewrite Result,tc_index_value in V by (cbn [tc_binary_value];lia);cbn [tc_binary_value] in V;subst v.
      pose proof (tc_fresh _ _ _ _ B) as Bound';pose proof (tc_keeps_fresh _ _ _ _ B) as K1.
      set (scope1:={|ges_floats:=ges_floats scope;ges_conditions:=ges_conditions scope;ges_indices:=id::ges_indices scope|}).
      assert (Agree1:ge_agree root syntax scope1 e1 (ge_update genv id (ge_index_binding output))).
      { intros other S;unfold ge_update.
        destruct (Nat.eqb_spec other id) as [->|Other].
        - exists (ScalarBinding (Bits Index (cbase+c)));split;[exact Bound'|].
          unfold ge_index_binding;rewrite Out,tc_index_value by lia;reflexivity.
        - assert (Old:ge_in_scope root syntax scope other).
          { unfold ge_in_scope,scope1 in *;cbn [ges_floats ges_conditions ges_indices In] in S.
            destruct S as [F|[Cd|[[E|Ix]|R]]];[tauto|tauto|congruence|tauto|tauto]. }
          destruct (Agree other Old) as [b [E G]];exists b;split;[apply K1,E|exact G]. }
      assert (Indices1:ge_indices_valid syntax scope1 e1).
      { intros other S;unfold scope1 in S;cbn [ges_indices In] in S.
        destruct S as [[->|S]|S].
        - exists (cbase+c);split;[exact Bound'|lia].
        - destruct (Indices other (or_introl S)) as [n [E N]];exists n;split;[apply K1,E|exact N].
        - destruct (Indices other (or_intror S)) as [n [E N]];exists n;split;[apply K1,E|exact N]. }
      destruct (IH scope1 scope' e1 (ge_update genv id (ge_index_binding output)) f1 memory remaining values final
        Context Scope Agree1 Indices1 (ge_loads_keep _ _ _ _ _ _ _ K1 (ge_loads_tail _ _ _ _ _ _ _ Loads))
        (ge_output_keep _ _ _ _ _ K1 (ex_intro _ cbase (ex_intro _ c (conj Cbase (conj Column (conj C0 (conj Cc (conj Bound Out))))))))
        Next) as [rest [local [genv' [GeRun [K [AgreeEnd Tail]]]]]].
      exists rest,local,genv';repeat split;[cbn [ge_run ge_step];exact GeRun|intros x b E;apply K,K1,E|exact AgreeEnd|exact Tail].
    + (* a load at the column, the row or an output index *)
      destruct indices as [|index [|]];try discriminate.
      destruct (ge_load_indexb syntax scope index) eqn:IndexOk;[|discriminate].
      assert (IndexScope:In index (ges_indices scope) \/ index=wf_row syntax \/ index=wf_column syntax).
      { unfold ge_load_indexb in IndexOk;repeat rewrite Bool.orb_true_iff in IndexOk.
        destruct IndexOk as [[C|R]|M];[apply Nat.eqb_eq in C;tauto|apply Nat.eqb_eq in R;tauto|].
        left;unfold tc_wf_inb in M;apply existsb_exists in M as [x [M E]];apply Nat.eqb_eq in E;subst;exact M. }
      destruct (Indices index IndexScope) as [n [IndexBinding N]].
      destruct (Loads view (or_introl eq_refl)) as [descriptor [ViewBinding Load]].
      destruct (ce_bias_load_head _ _ _ _ _ _ _ _ _ _ _ _ _ Context ViewBinding IndexBinding Run)
        as [f1 [e1 [K1 [Loaded Next]]]].
      assert (GenvIndex:genv index=Some (ScalarBinding (Bits Index n))).
      { assert (S:ge_in_scope root syntax scope index) by (unfold ge_in_scope;tauto).
        destruct (Agree index S) as [b [E G]];rewrite IndexBinding in E;injection E as <-;exact G. }
      set (scope1:={|ges_floats:=id::ges_floats scope;ges_conditions:=ges_conditions scope;ges_indices:=ges_indices scope|}).
      set (word:=tc_load_word cfg context memory descriptor n).
      assert (Agree1:ge_agree root syntax scope1 e1 (ge_update genv id (ge_word_binding word))).
      { intros other S;unfold ge_update.
        destruct (Nat.eqb_spec other id) as [->|Other].
        - exists (tc_word_binding word);split;[exact Loaded|reflexivity].
        - assert (Old:ge_in_scope root syntax scope other).
          { unfold ge_in_scope,scope1 in *;cbn [ges_floats ges_conditions ges_indices In] in S.
            destruct S as [[E|F]|R];[congruence|tauto|tauto]. }
          destruct (Agree other Old) as [b [E G]];exists b;split;[apply K1,E|exact G]. }
      assert (Indices1:ge_indices_valid syntax scope1 e1).
      { intros other S;destruct (Indices other S) as [m [E M]];exists m;split;[apply K1,E|exact M]. }
      destruct (IH scope1 scope' e1 (ge_update genv id (ge_word_binding word)) f1 memory remaining values final
        Context Scope Agree1 Indices1 (ge_loads_keep _ _ _ _ _ _ _ K1 (ge_loads_tail _ _ _ _ _ _ _ Loads))
        (ge_output_keep _ _ _ _ _ K1 Output) Next) as [rest [local [genv' [GeRun [K [AgreeEnd Tail]]]]]].
      exists rest,local,genv';repeat split;[|intros x b E;apply K,K1,E|exact AgreeEnd|exact Tail].
      cbn [ge_run ge_step];rewrite GenvIndex,Load,Z2Nat.id by exact N;exact GeRun.
    + (* a strict floating operation *)
      destruct (ge_float_kind operation) as [kind|] eqn:Kind;[|discriminate].
      destruct (ge_operandsb root scope kind operands) eqn:Operands;[|discriminate].
      destruct (ge_lookup_agree env genv operands (fun o M=>Agree o (ge_operands_scope _ _ _ _ _ Operands o M)))
        as [args [LookupEnv LookupGenv]].
      destruct (ce_float_head _ _ _ _ _ _ _ _ _ _ _ _ Context (ge_float_kind_software _ _ Kind) LookupEnv Run)
        as [f1 [e1 [value [K1 [Bound' [Payload Next]]]]]].
      assert (Agree1:ge_agree root syntax (ge_bind kind id scope) e1 (ge_update genv id value)).
      { intros other S;unfold ge_update.
        destruct (Nat.eqb_spec other id) as [->|Other].
        - exists value;split;[exact Bound'|reflexivity].
        - destruct (ge_bind_scope _ _ _ _ _ _ S) as [E|Old];[contradiction|].
          destruct (Agree other Old) as [b [E G]];exists b;split;[apply K1,E|exact G]. }
      assert (Indices1:ge_indices_valid syntax (ge_bind kind id scope) e1).
      { intros other S;rewrite ge_bind_indices in S;destruct (Indices other S) as [m [E M]];exists m;split;[apply K1,E|exact M]. }
      destruct (IH (ge_bind kind id scope) scope' e1 (ge_update genv id value) f1 memory remaining values final
        Context Scope Agree1 Indices1 (ge_loads_keep _ _ _ _ _ _ _ K1 (ge_loads_tail _ _ _ _ _ _ _ Loads))
        (ge_output_keep _ _ _ _ _ K1 Output) Next) as [rest [local [genv' [GeRun [K [AgreeEnd Tail]]]]]].
      exists rest,local,genv';repeat split;[|intros x b E;apply K,K1,E|exact AgreeEnd|exact Tail].
      cbn [ge_run ge_step];rewrite LookupGenv,Payload;exact GeRun.
Qed.
