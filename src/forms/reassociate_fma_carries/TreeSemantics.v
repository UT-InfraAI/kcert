(** * The FP32 addition tree that joins the lane carries.
    [describe_join_tree fulls root instructions] recognizes a list of FP32
    additions over the lane results [fulls] (lane [l] is [nth l fulls 0]) whose
    last instruction binds [root]: every operand is a full or an earlier result,
    and every full and every intermediate result is consumed exactly once. The
    recognized [join_tree] has the lanes [0..length fulls-1] as its leaves, and
    a completed run of the instructions binds [root] to [join_bind] of the lane
    bindings along that tree. On FP32 words, [join_bind] is [join_eval]; a non-word
    (poison) lane gives a poison root.

    The balanced XOR join of [Rewrite.fma_tree_levels] is recognized when the
    lane count is a power of two at least [2]: level [mask] node [i] consumes
    nodes [i] and [i+mask] of the level above, so each node is consumed once,
    and the last level ([mask=1]) binds [root]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia Sorting.Permutation.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingMode FloatingCompute FloatingValue FloatingOps RuntimeBinding RuntimeTypes RuntimeStructured Structured ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.numerics Require Import ReassociatedFmaChains.
From Kcert.Forms.reassociate_fma_carries Require Import FoldSteps.
Import ListNotations.

(** ** Bindings *)
Definition add_bind (x y:runtime_binding) : runtime_binding :=
  match fp32_word_of x,fp32_word_of y with
  | Some a,Some b=>fp32_binding (fp32_add_word a b)
  | _,_=>FloatingBinding (FloatPoison Binary32) end.
Fixpoint join_bind (value:nat->runtime_binding) (t:join_tree) : runtime_binding :=
  match t with JoinLeaf l=>value l | JoinNode l r=>add_bind (join_bind value l) (join_bind value r) end.
Definition fp32_word_of_or_zero (binding:runtime_binding) : Z :=
  match fp32_word_of binding with Some word=>word | None=>0%Z end.

Lemma join_word_of_sound : forall binding word,fp32_word_of binding=Some word -> binding=fp32_binding word.
Proof. intros [| |[[] ?|]|] word H;cbn in H;try discriminate;inversion H;reflexivity. Qed.

Theorem add_instruction_bind : forall hw iw a b value,
  eval_floating_in hw iw (FloatBinary Binary32 NearestEven ComputeAdd) [a;b]=Returned value -> value=add_bind a b.
Proof.
  intros hw iw a b value H;unfold add_bind.
  destruct (fp32_word_of a) as [x|] eqn:A;[|destruct (add_instruction_cases _ _ _ _ _ H) as [[x' [y' [-> _]]]| ->];
    [cbn in A;discriminate|reflexivity]].
  destruct (fp32_word_of b) as [y|] eqn:B;[|destruct (add_instruction_cases _ _ _ _ _ H) as [[x' [y' [_ [-> _]]]]| ->];
    [cbn in B;discriminate|reflexivity]].
  apply join_word_of_sound in A,B;subst;eapply add_instruction_words;exact H.
Qed.

(** ** Recognizer
    [pending] lists the identities not yet consumed, with their trees. *)
Fixpoint join_take (id:nat) (pending:list (nat*join_tree)) : option (join_tree*list (nat*join_tree)) :=
  match pending with
  | []=>None
  | (key,tree)::rest=>if Nat.eqb key id then Some (tree,rest) else
      match join_take id rest with Some (found,others)=>Some (found,(key,tree)::others) | None=>None end end.
Definition join_step (pending:list (nat*join_tree)) (instruction:structured_instruction) : option (list (nat*join_tree)) :=
  match instruction with
  | FloatingInstruction result (FloatBinary Binary32 NearestEven ComputeAdd) [lhs;rhs]=>
      match join_take lhs pending with
      | Some (left_tree,rest)=>match join_take rhs rest with
        | Some (right_tree,others)=>Some ((result,JoinNode left_tree right_tree)::others)
        | None=>None end
      | None=>None end
  | _=>None end.
Fixpoint join_scan (pending:list (nat*join_tree)) (instructions:list structured_instruction) : option (list (nat*join_tree)) :=
  match instructions with
  | []=>Some pending
  | instruction::following=>match join_step pending instruction with Some next=>join_scan next following | None=>None end end.
Definition join_initial (fulls:list nat) : list (nat*join_tree) := combine fulls (map JoinLeaf (seq 0 (length fulls))).
Definition describe_join_tree (fulls:list nat) (root:nat) (instructions:list structured_instruction) : option join_tree :=
  match join_scan (join_initial fulls) instructions with
  | Some [(id,tree)]=>if Nat.eqb id root then Some tree else None
  | _=>None end.

Lemma join_take_permutation : forall id pending tree rest,
  join_take id pending=Some (tree,rest) -> Permutation pending ((id,tree)::rest).
Proof.
  intros id;induction pending as [|[key t] pending IH];intros tree rest H;cbn [join_take] in H;[discriminate|].
  destruct (Nat.eqb key id) eqn:Key.
  - apply Nat.eqb_eq in Key;subst;inversion H;subst;reflexivity.
  - destruct (join_take id pending) as [[found others]|] eqn:Take;[|discriminate].
    inversion H;subst.
    eapply perm_trans;[apply perm_skip,IH,eq_refl|apply perm_swap].
Qed.
Lemma join_step_inversion : forall pending instruction next,
  join_step pending instruction=Some next ->
  exists result lhs rhs left_tree rest right_tree others,
    instruction=FloatingInstruction result (FloatBinary Binary32 NearestEven ComputeAdd) [lhs;rhs] /\
    join_take lhs pending=Some (left_tree,rest) /\ join_take rhs rest=Some (right_tree,others) /\
    next=(result,JoinNode left_tree right_tree)::others.
Proof.
  intros pending instruction next H;unfold join_step in H.
  repeat (match type of H with context[match ?x with _=>_ end]=>destruct x eqn:?;try discriminate end).
  inversion H;subst;do 7 eexists;repeat split;eassumption.
Qed.

(** ** Leaves *)
Definition pending_leaves (pending:list (nat*join_tree)) : list nat := flat_map (fun entry=>join_leaves (snd entry)) pending.
Lemma join_step_leaves : forall pending instruction next,
  join_step pending instruction=Some next -> Permutation (pending_leaves next) (pending_leaves pending).
Proof.
  intros pending instruction next H.
  destruct (join_step_inversion _ _ _ H) as [result [lhs [rhs [lt [rest [rt [others [_ [Left [Right ->]]]]]]]]]].
  apply join_take_permutation in Left,Right.
  apply (Permutation_flat_map (fun entry=>join_leaves (snd entry))) in Left,Right.
  unfold pending_leaves;cbn [flat_map snd join_leaves] in *.
  rewrite Left,Right,app_assoc;reflexivity.
Qed.
Lemma join_scan_leaves : forall instructions pending final,
  join_scan pending instructions=Some final -> Permutation (pending_leaves final) (pending_leaves pending).
Proof.
  induction instructions as [|instruction following IH];intros pending final H;cbn [join_scan] in H.
  - inversion H;reflexivity.
  - destruct (join_step pending instruction) as [next|] eqn:Step;[|discriminate].
    eapply perm_trans;[exact (IH _ _ H)|exact (join_step_leaves _ _ _ Step)].
Qed.
Lemma join_initial_leaves_from : forall fulls start,
  pending_leaves (combine fulls (map JoinLeaf (seq start (length fulls))))=seq start (length fulls).
Proof.
  induction fulls as [|full fulls IH];intros start;[reflexivity|].
  cbn [length seq map combine];unfold pending_leaves in *;cbn [flat_map snd join_leaves app];rewrite IH;reflexivity.
Qed.
Theorem describe_join_tree_leaves : forall fulls root instructions tree,
  describe_join_tree fulls root instructions=Some tree -> Permutation (join_leaves tree) (seq 0 (length fulls)).
Proof.
  intros fulls root instructions tree H;unfold describe_join_tree in H.
  destruct (join_scan (join_initial fulls) instructions) as [final|] eqn:Scan;[|discriminate].
  destruct final as [|[id t] [|]];try discriminate.
  destruct (Nat.eqb id root);[|discriminate];inversion H;subst.
  pose proof (join_scan_leaves _ _ _ Scan) as Leaves.
  unfold join_initial in Leaves;rewrite join_initial_leaves_from in Leaves.
  unfold pending_leaves in Leaves;cbn [flat_map snd] in Leaves;rewrite app_nil_r in Leaves;exact Leaves.
Qed.

(** ** Execution *)
Definition pending_bound (value:nat->runtime_binding) (local:runtime_environment) (pending:list (nat*join_tree)) :=
  Forall (fun entry=>local (fst entry)=Some (join_bind value (snd entry))) pending.
Lemma pending_bound_permutation : forall value local first second,
  Permutation first second -> pending_bound value local first -> pending_bound value local second.
Proof.
  intros value local first second Perm Bound;unfold pending_bound in *;rewrite Forall_forall in *.
  intros entry Inside;apply Bound;eapply Permutation_in;[symmetry;exact Perm|exact Inside].
Qed.
Lemma join_step_execution : forall value iw cfg context rest run pending instruction next local memory local' state,
  join_step pending instruction=Some next -> pending_bound value local pending ->
  eval_instruction_in_context iw cfg context rest run instruction local memory=Returned (local',state) ->
  state=memory /\ pending_bound value local' next.
Proof.
  intros value iw cfg context rest run pending instruction next local memory local' state Step Bound Run.
  destruct (join_step_inversion _ _ _ Step) as [result [lhs [rhs [lt [rest1 [rt [others [-> [Left [Right ->]]]]]]]]]].
  apply join_take_permutation in Left,Right.
  pose proof (pending_bound_permutation _ _ _ _ Left Bound) as B1.
  inversion B1 as [|e1 l1 HL B2];subst;cbn [fst snd] in HL.
  pose proof (pending_bound_permutation _ _ _ _ Right B2) as B3.
  inversion B3 as [|e2 l2 HR B4];subst;cbn [fst snd] in HR.
  unfold eval_instruction_in_context in Run.
  destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in Run;try discriminate.
  cbn [lookup_bindings] in Run;rewrite HL,HR in Run;cbn [bind_execution] in Run.
  destruct (eval_floating_in (config_hardware cfg) iw (FloatBinary Binary32 NearestEven ComputeAdd)
    [join_bind value lt;join_bind value rt]) as [v| | | |] eqn:V;cbn [bind_execution] in Run;try discriminate.
  apply add_instruction_bind in V;subst v.
  unfold bind_fresh in Run;destruct (local result) eqn:Fresh;[discriminate|].
  inversion Run;subst local' state;split;[reflexivity|].
  constructor;cbn [fst snd].
  - rewrite Nat.eqb_refl;reflexivity.
  - unfold pending_bound in B4|-*;rewrite Forall_forall in B4|-*.
    intros [key t] Inside;cbn [fst snd].
    pose proof (B4 _ Inside) as Key;cbn [fst snd] in Key.
    destruct (Nat.eqb key result) eqn:E;[apply Nat.eqb_eq in E;subst;rewrite Fresh in Key;discriminate|exact Key].
Qed.
Lemma join_scan_execution : forall value instructions fuel iw cfg context pending final_pending env memory remaining local final,
  join_scan pending instructions=Some final_pending -> pending_bound value env pending ->
  eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,final)) ->
  final=memory /\ pending_bound value local final_pending.
Proof.
  intros value;induction instructions as [|instruction following IH];
    intros fuel iw cfg context pending final_pending env memory remaining local final Scan Bound Run;
    cbn [join_scan eval_instruction_prefix] in Scan,Run.
  - inversion Scan;inversion Run;subst;split;[reflexivity|exact Bound].
  - destruct (join_step pending instruction) as [next|] eqn:Step;[|discriminate].
    destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in Run;try discriminate.
    destruct fuel as [|rest];[discriminate|].
    destruct (eval_instruction_in_context iw cfg context rest (eval_region_in_context rest iw cfg context) instruction env memory)
      as [[next_env state]|reason| |reason|reason] eqn:E;cbn [bind_execution] in Run;try discriminate.
    destruct (join_step_execution _ _ _ _ _ _ _ _ _ _ _ _ _ Step Bound E) as [-> NextBound].
    eapply IH;eassumption.
Qed.
Lemma join_initial_bound_from : forall value env fulls start,
  (forall l,(l<length fulls)%nat -> env (nth l fulls 0%nat)=Some (value (start+l)%nat)) ->
  pending_bound value env (combine fulls (map JoinLeaf (seq start (length fulls)))).
Proof.
  intros value env;induction fulls as [|full fulls IH];intros start Env;cbn [length seq map combine];constructor.
  - cbn [fst snd join_bind];rewrite <-(Nat.add_0_r start);apply (Env 0%nat);cbn;lia.
  - apply IH;intros l Bound;replace (S start+l)%nat with (start+S l)%nat by lia;apply (Env (S l));cbn;lia.
Qed.
Theorem join_tree_execution : forall fulls root instructions tree value fuel iw cfg context env memory remaining local final,
  describe_join_tree fulls root instructions=Some tree -> NoDup fulls ->
  (forall l,(l<length fulls)%nat -> env (nth l fulls 0%nat)=Some (value l)) ->
  eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,final)) ->
  (final=memory /\ local root=Some (join_bind value tree)) /\ (forall id,env id<>None -> local id=env id).
Proof.
  intros fulls root instructions tree value fuel iw cfg context env memory remaining local final Describe _ Env Run.
  split.
  - unfold describe_join_tree in Describe.
    destruct (join_scan (join_initial fulls) instructions) as [final_pending|] eqn:Scan;[|discriminate].
    destruct final_pending as [|[id t] [|]];try discriminate.
    destruct (Nat.eqb id root) eqn:Root;[|discriminate];apply Nat.eqb_eq in Root;inversion Describe;subst.
    assert (Initial:pending_bound value env (join_initial fulls)) by (apply join_initial_bound_from;exact Env).
    destruct (join_scan_execution _ _ _ _ _ _ _ _ _ _ _ _ _ Scan Initial Run) as [-> Bound].
    split;[reflexivity|].
    inversion Bound as [|e l Head _];subst;exact Head.
  - intros id Known;destruct (env id) as [b|] eqn:B;[|contradiction].
    eapply instruction_prefix_preserves_existing;eassumption.
Qed.

(** ** Words and poison *)
Theorem join_bind_words : forall value tree,
  (forall l,In l (join_leaves tree) -> exists u,value l=fp32_binding u) ->
  join_bind value tree=fp32_binding (join_eval (fun l=>fp32_word_of_or_zero (value l)) tree).
Proof.
  intros value;induction tree as [l|tl IHl tr IHr];intros Words;cbn [join_bind join_eval join_leaves] in *.
  - destruct (Words l (or_introl eq_refl)) as [u ->];reflexivity.
  - rewrite IHl,IHr;[reflexivity| |];intros l Inside;apply Words,in_or_app;auto.
Qed.
(** A non-word lane gives a non-word root; at an addition node, poison. *)
Theorem join_bind_non_word : forall value tree l,
  In l (join_leaves tree) -> fp32_word_of (value l)=None -> fp32_word_of (join_bind value tree)=None.
Proof.
  intros value;induction tree as [k|tl IHl tr IHr];intros l Inside NonWord;cbn [join_bind join_leaves] in *.
  - destruct Inside as [->|[]];exact NonWord.
  - apply in_app_or in Inside as [Inside|Inside];unfold add_bind.
    + rewrite (IHl l Inside NonWord);reflexivity.
    + rewrite (IHr l Inside NonWord);destruct (fp32_word_of (join_bind value tl));reflexivity.
Qed.
Theorem join_bind_poison : forall value lhs rhs l,
  In l (join_leaves (JoinNode lhs rhs)) -> fp32_word_of (value l)=None ->
  join_bind value (JoinNode lhs rhs)=FloatingBinding (FloatPoison Binary32).
Proof.
  intros value lhs rhs l Inside NonWord;cbn [join_bind join_leaves] in *.
  apply in_app_or in Inside as [Inside|Inside];unfold add_bind.
  - rewrite (join_bind_non_word _ _ _ Inside NonWord);reflexivity.
  - rewrite (join_bind_non_word _ _ _ Inside NonWord);destruct (fp32_word_of (join_bind value lhs));reflexivity.
Qed.
Theorem join_bind_words_inversion : forall value tree w,
  join_bind value tree=fp32_binding w ->
  (forall l,In l (join_leaves tree) -> exists u,value l=fp32_binding u) /\
  w=join_eval (fun l=>fp32_word_of_or_zero (value l)) tree.
Proof.
  intros value tree w H.
  assert (Words:forall l,In l (join_leaves tree) -> exists u,value l=fp32_binding u).
  { intros l Inside;destruct (fp32_word_of (value l)) as [u|] eqn:U;[exists u;apply join_word_of_sound,U|].
    pose proof (join_bind_non_word _ _ _ Inside U) as N;rewrite H in N;discriminate. }
  split;[exact Words|].
  rewrite (join_bind_words _ _ Words) in H;unfold fp32_binding in H;inversion H;reflexivity.
Qed.
