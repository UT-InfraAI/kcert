(** * The kernel's gate and cell bodies against M10's cell record (milestone 9, LSTM)

    The kernel ([RnnKernel.rnn_dims]) has two gate bodies ([rd_act true] for the candidate gate 2, [rd_act false]
    for gates 0, 1, 3) over the fixed inputs [id_gh], [id_agx], and one cell body [rd_cell] over
    [id_aval 0..3], [id_cold]. M10's cell record ([RnnStep.rnn_cell]) has one gate record per gate.

    **Correction to the HANDOFF's link.** The HANDOFF ("Next" item 3) asks for [rg_body] of gate g to be
    [rd_act (g =? 2)] with [rg_gh = id_gh], [rg_gx = Some id_agx], [rg_out = rd_act_out _]. M10's check
    ([rt_cellb]) cannot accept such a record: it requires the gh ids of the four gates and their gx ids to be
    distinct ([tc_distinctb]), [rc_acts = map rg_out rc_gates], and the source runs the four gate bodies in one
    SSA scope (their results must be pairwise fresh). So the source's gate g is a *renaming* of the kernel's
    body: [rg_body gate = rename f (rd_act (g =? 2))], [rg_gh = f id_gh], [rg_gx = Some (f id_agx)],
    [rg_out = f (rd_act_out _)], [f] injective on the body's ids ([gate_link]). The cell needs no renaming:
    [rc_body = rd_cell], [rc_acts = map id_aval gates], [rc_c = Some id_cold], [rc_h = None], [rc_gx = []],
    [rc_hout = rd_cell_h], [rc_cout = Some rd_cell_c] ([rnn_link]). [rename_body_word]: renaming does not change
    the words, so [gate_word_link] gives [rn_gate_word] = the kernel's [bd_body_word], and [cell_h_link] /
    [cell_c_link] give [rn_cell_h] / [rn_cell_c] = [seg4]'s words.

    **[body_ok] needs a kernel-side check.** [body_ok] (RnnBody) asks that the body evaluates, with FP32 words at
    its outputs, from *every* tuple of valid input words. M10's check is syntactic (closedness, output
    membership): it does not give totality. [tot_bodyb] is a decidable typing of a body (each id a word or an
    i1 flag) over operations that are total on such operands (FP32 constant, binary, FMA, compare, select, the
    declared hardware unary: everything [lower.unary_body] and the cell family emit); [body_checkb] adds the
    distinctness and tag-127 facts; [body_checkb_ok] proves [body_ok] from it. [rnn_body_checks] is the
    conjunction for the three kernel bodies: the pass (M11) evaluates it on the kernel it builds. *)

From Stdlib Require Import Lists.List ListDec ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits FloatingValue FloatingCompute FloatingConversions FloatingSoftware FloatingOps
  ExecutionOutcome RuntimeTypes RuntimeBinding StructuredIR.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Analyses.grid Require Import RnnStep RnnSourceRun.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnRun2 RnnBody RnnLinkBody.
Import ListNotations.
Open Scope Z_scope.

(** ** A decidable typing of bodies that implies evaluation *)
Definition kind_ok (k : bool) (b : runtime_binding) : Prop :=
  if k then exists w, b = wordb w /\ word_valid w
  else exists c, b = ScalarBinding (Bits (Integer W1) c) /\ 0 <= c < 2.

Definition op_sig (op : floating_operation) : option (list bool * bool) :=
  match op with
  | FloatConstant Binary32 raw => if floating_raw_validb Binary32 raw then Some ([], true) else None
  | FloatBinary Binary32 _ _ => Some ([true; true], true)
  | FloatFMA Binary32 _ => Some ([true; true; true], true)
  | FloatCompare Binary32 _ => Some ([true; true], false)
  | FloatSelect Binary32 => Some ([false; true; true], true)
  | FloatSoftwareUnary _ | FloatHardwareUnary _ => Some ([true], true)
  | _ => None end.

Fixpoint kind_of (scope : list (nat * bool)) (id : nat) : option bool :=
  match scope with [] => None | (x, k) :: rest => if Nat.eqb x id then Some k else kind_of rest id end.
Fixpoint kinds_match (scope : list (nat * bool)) (operands : list nat) (ks : list bool) : bool :=
  match operands, ks with
  | [], [] => true
  | x :: xs, k :: ks' => match kind_of scope x with Some k' => Bool.eqb k k' | None => false end && kinds_match scope xs ks'
  | _, _ => false end.
Definition op_kind (op : floating_operation) : bool := match op_sig op with Some (_, k) => k | None => true end.
Fixpoint tot_bodyb (scope : list (nat * bool)) (body : list structured_instruction) : bool :=
  match body with
  | [] => true
  | FloatingInstruction r op operands :: rest =>
      match op_sig op with Some (ks, k) => kinds_match scope operands ks && tot_bodyb ((r, k) :: scope) rest | None => false end
  | _ :: _ => false end.
Fixpoint tot_scope (scope : list (nat * bool)) (body : list structured_instruction) : list (nat * bool) :=
  match body with
  | FloatingInstruction r op _ :: rest => tot_scope ((r, op_kind op) :: scope) rest
  | _ => scope end.

Definition scope_ok (scope : list (nat * bool)) (env : runtime_environment) : Prop :=
  forall id k, kind_of scope id = Some k -> exists b, env id = Some b /\ kind_ok k b.

Lemma word_validb : forall w, word_valid w -> floating_raw_validb Binary32 w = true.
Proof. intros w V; apply floating_raw_validb_spec; exact V. Qed.

Lemma kinds_args : forall scope env operands ks, kinds_match scope operands ks = true -> scope_ok scope env ->
  exists args, lookup_bindings env operands = Returned args /\ Forall2 kind_ok ks args.
Proof.
  intros scope env operands; induction operands as [|x xs IH]; intros [|k ks] Match Ok; try discriminate.
  - exists []; split; [reflexivity|constructor].
  - cbn [kinds_match] in Match; apply andb_true_iff in Match as [Here Rest].
    destruct (kind_of scope x) as [k'|] eqn:K; [|discriminate]; apply Bool.eqb_prop in Here; subst k'.
    destruct (Ok x k K) as [b [Eb Kb]]; destruct (IH ks Rest Ok) as [args [L F]].
    exists (b :: args); split; [cbn [lookup_bindings]; rewrite Eb, L; reflexivity|constructor; assumption].
Qed.

Lemma f2_nil : forall args, Forall2 kind_ok [] args -> args = [].
Proof. intros args F; inversion F; reflexivity. Qed.
Lemma f2_cons_w : forall ks args, Forall2 kind_ok (true :: ks) args ->
  exists w rest, args = wordb w :: rest /\ word_valid w /\ Forall2 kind_ok ks rest.
Proof. intros ks args F; inversion F as [|? b ? rest K F']; subst; cbn in K; destruct K as [w [-> V]]; exists w, rest; auto. Qed.
Lemma f2_cons_f : forall ks args, Forall2 kind_ok (false :: ks) args ->
  exists c rest, args = ScalarBinding (Bits (Integer W1) c) :: rest /\ 0 <= c < 2 /\ Forall2 kind_ok ks rest.
Proof. intros ks args F; inversion F as [|? b ? rest K F']; subst; cbn in K; destruct K as [c [-> V]]; exists c, rest; auto. Qed.
Ltac kinds_destruct :=
  repeat match goal with
  | F : Forall2 kind_ok [] _ |- _ => apply f2_nil in F; subst
  | F : Forall2 kind_ok (true :: _) _ |- _ =>
      let w := fresh "w" in let r := fresh "rest" in let V := fresh "V" in let F' := fresh "F" in
      destruct (f2_cons_w _ _ F) as [w [r [-> [V F']]]]; clear F
  | F : Forall2 kind_ok (false :: _) _ |- _ =>
      let w := fresh "c" in let r := fresh "rest" in let V := fresh "V" in let F' := fresh "F" in
      destruct (f2_cons_f _ _ F) as [w [r [-> [V F']]]]; clear F
  end.

Lemma op_total : forall hw op ks k args, op_sig op = Some (ks, k) -> Forall2 kind_ok ks args ->
  exists v, eval_floating_in hw Index64 op args = Returned v /\ kind_ok k v.
Proof.
  intros hw op ks k args Sig F.
  destruct op as [fmt raw|fmt m c|fmt m c|fmt m|fmt p| | | | |fmt| |alg| | |alg|alg| ]; try discriminate;
    try (destruct fmt; try discriminate); cbn [op_sig] in Sig.
  - destruct (floating_raw_validb Binary32 raw) eqn:Vr; [|discriminate]; injection Sig as <- <-; kinds_destruct.
    exists (wordb raw); split; [|exists raw; split; [reflexivity|exact (proj1 (floating_raw_validb_spec _ _) Vr)]].
    unfold eval_floating_in, eval_floating; cbn [floating_operation_check floating_operation_operands runtime_arguments_check].
    rewrite Vr; cbn; rewrite Vr; reflexivity.
  - injection Sig as <- <-; kinds_destruct.
    destruct (floating_compute_binary_total Binary32 m c w w0 V V0) as [r Er].
    pose proof (floating_compute_binary_valid _ _ _ _ _ _ Er) as Vr.
    exists (wordb r); split; [|exists r; split; [reflexivity|exact Vr]].
    unfold eval_floating_in, eval_floating, wordb; cbn [floating_operation_check floating_operation_operands runtime_arguments_check
      runtime_binding_check floating_value_format floating_value_validb floating_format_eqb andb].
    rewrite (word_validb _ V), (word_validb _ V0); cbn [andb bind_execution eval_floating_payload].
    unfold floating_raw_outcome; rewrite Er; cbn [bind_execution runtime_binding_check floating_value_format floating_value_validb
      floating_format_eqb andb floating_operation_result].
    rewrite (proj2 (floating_raw_validb_spec _ _) Vr); reflexivity.
  - injection Sig as <- <-; kinds_destruct.
    destruct (floating_compute_fma_total Binary32 m w w0 w1 V V0 V1) as [r Er].
    pose proof (floating_compute_fma_valid _ _ _ _ _ _ Er) as Vr.
    exists (wordb r); split; [|exists r; split; [reflexivity|exact Vr]].
    unfold eval_floating_in, eval_floating, wordb; cbn [floating_operation_check floating_operation_operands runtime_arguments_check
      runtime_binding_check floating_value_format floating_value_validb floating_format_eqb andb repeat].
    rewrite (word_validb _ V), (word_validb _ V0), (word_validb _ V1); cbn [andb bind_execution eval_floating_payload].
    unfold floating_raw_outcome; rewrite Er; cbn [bind_execution runtime_binding_check floating_value_format floating_value_validb
      floating_format_eqb andb floating_operation_result].
    rewrite (proj2 (floating_raw_validb_spec _ _) Vr); reflexivity.
  - injection Sig as <- <-; kinds_destruct.
    destruct (floating_compute_compare_total Binary32 p w w0 V V0) as [r Er].
    exists (ScalarBinding (Bits (Integer W1) (if r then 1 else 0))); split;
      [|exists (if r then 1 else 0); split; [reflexivity|destruct r; lia]].
    unfold eval_floating_in, eval_floating, wordb; cbn [floating_operation_check floating_operation_operands runtime_arguments_check
      runtime_binding_check floating_value_format floating_value_validb floating_format_eqb andb].
    rewrite (word_validb _ V), (word_validb _ V0); cbn [andb bind_execution eval_floating_payload].
    rewrite Er; destruct r; reflexivity.
  - injection Sig as <- <-; kinds_destruct.
    exists (if c =? 0 then wordb w0 else wordb w); split;
      [|destruct (c =? 0); [exists w0|exists w]; split; first [reflexivity|assumption]].
    unfold eval_floating_in, eval_floating, wordb; cbn [floating_operation_check floating_operation_operands runtime_arguments_check
      runtime_binding_check floating_value_format floating_value_validb floating_format_eqb andb scalar_type_eqb value_type
      integer_width_eqb].
    rewrite (word_validb _ V0), (word_validb _ V1).
    assert (Wc : value_wfb Index64 (Bits (Integer W1) c) = true) by (cbn; apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
    rewrite Wc; cbn [andb bind_execution eval_floating_payload].
    destruct (c =? 0); cbn [bind_execution runtime_binding_check floating_operation_result floating_value_format
      floating_value_validb floating_format_eqb andb]; [rewrite (word_validb _ V1)|rewrite (word_validb _ V0)]; reflexivity.
  - injection Sig as <- <-; kinds_destruct.
    destruct (floating_software_defined alg w V) as [r [Er Vr]].
    exists (wordb r); split; [|exists r; split; [reflexivity|exact Vr]].
    unfold eval_floating_in, eval_floating, wordb; cbn [floating_operation_check floating_operation_operands
      runtime_arguments_check runtime_binding_check floating_value_format floating_value_validb floating_format_eqb andb].
    rewrite (word_validb _ V); cbn [andb bind_execution eval_floating_payload].
    unfold floating_raw_outcome; rewrite Er; cbn [bind_execution runtime_binding_check floating_value_format floating_value_validb
      floating_format_eqb andb floating_operation_result].
    rewrite (word_validb _ Vr); reflexivity.
  - injection Sig as <- <-; kinds_destruct.
    destruct (floating_hardware_defined hw alg w V) as [r [Er Vr]].
    exists (wordb r); split; [|exists r; split; [reflexivity|exact Vr]].
    unfold eval_floating_in, eval_floating_hardware, wordb; cbn [floating_operation_check floating_operation_operands
      runtime_arguments_check runtime_binding_check floating_value_format floating_value_validb floating_format_eqb andb].
    rewrite (word_validb _ V); cbn [andb bind_execution eval_floating_hardware_payload].
    unfold floating_raw_outcome; rewrite Er; cbn [bind_execution runtime_binding_check floating_value_format floating_value_validb
      floating_format_eqb andb floating_operation_result].
    rewrite (proj2 (floating_raw_validb_spec _ _) Vr); reflexivity.
Qed.

Theorem tot_eval : forall hw body scope env, tot_bodyb scope body = true -> scope_ok scope env ->
  exists env', bd_eval hw env body = Some env' /\ scope_ok (tot_scope scope body) env'.
Proof.
  intros hw body; induction body as [|i rest IH]; intros scope env Tot Ok; [exists env; split; [reflexivity|exact Ok]|].
  destruct i as [| | | | | | | | | |r op operands|]; try discriminate; cbn [tot_bodyb] in Tot.
  destruct (op_sig op) as [[ks k]|] eqn:Sig; [|discriminate]; apply andb_true_iff in Tot as [Match Tot].
  destruct (kinds_args scope env operands ks Match Ok) as [args [L F]].
  destruct (op_total hw op ks k args Sig F) as [v [Ev Kv]].
  assert (Ok1 : scope_ok ((r, k) :: scope) (bd_update env r v)).
  { intros id k' K; cbn [kind_of] in K; unfold bd_update.
    destruct (Nat.eqb_spec r id) as [<-|Ne].
    - injection K as <-; rewrite Nat.eqb_refl; exists v; split; [reflexivity|exact Kv].
    - rewrite (proj2 (Nat.eqb_neq id r) (fun E => Ne (eq_sym E))); exact (Ok id k' K). }
  destruct (IH ((r, k) :: scope) (bd_update env r v) Tot Ok1) as [env' [E Ok']].
  exists env'; split.
  - cbn [bd_eval]; rewrite L, Ev; exact E.
  - cbn [tot_scope]; unfold op_kind; rewrite Sig; exact Ok'.
Qed.

Lemma kind_of_in : forall scope id k, kind_of scope id = Some k -> In id (map fst scope).
Proof.
  induction scope as [|[x k0] rest IH]; intros id k K; [discriminate|]; cbn [kind_of] in K; cbn [map fst].
  destruct (Nat.eqb_spec x id) as [->|_]; [left; reflexivity|right; exact (IH _ _ K)].
Qed.
Lemma kinds_closed : forall scope operands ks, kinds_match scope operands ks = true ->
  forallb (fun operand => existsb (Nat.eqb operand) (map fst scope)) operands = true.
Proof.
  intros scope operands; induction operands as [|x xs IH]; intros [|k ks] Match; try discriminate; [reflexivity|].
  cbn [kinds_match] in Match; apply andb_true_iff in Match as [Here Rest]; cbn [forallb].
  destruct (kind_of scope x) as [k'|] eqn:K; [|discriminate].
  rewrite (IH ks Rest), andb_true_r; apply existsb_exists; exists x; split; [exact (kind_of_in _ _ _ K)|apply Nat.eqb_refl].
Qed.
Lemma tot_closed : forall body scope, tot_bodyb scope body = true -> bd_closed (map fst scope) body = true.
Proof.
  induction body as [|i rest IH]; intros scope Tot; [reflexivity|].
  destruct i as [| | | | | | | | | |r op operands|]; try discriminate; cbn [tot_bodyb] in Tot; cbn [bd_closed].
  destruct (op_sig op) as [[ks k]|] eqn:Sig; [|discriminate]; apply andb_true_iff in Tot as [Match Tot].
  rewrite (kinds_closed _ _ _ Match); exact (IH ((r, k) :: scope) Tot).
Qed.
Lemma tot_scope_in : forall body scope x, In x (map fst (tot_scope scope body)) -> In x (map fst scope ++ bd_results body).
Proof.
  induction body as [|i rest IH]; intros scope x Inside; [rewrite app_nil_r; exact Inside|].
  destruct i as [| | | | | | | | | |r op operands|];
    [apply in_or_app; left; exact Inside..| |apply in_or_app; left; exact Inside].
  cbn [tot_scope] in Inside; apply IH in Inside; cbn [map fst bd_results bd_result] in Inside |- *; fold (bd_results rest) in *.
  apply in_app_or in Inside as [[<-|M1]|M1]; apply in_or_app; [right; left; reflexivity|left; exact M1|right; right; exact M1].
Qed.

(** ** The kernel-side body check *)
Definition nodupb (l : list nat) : bool := if NoDup_dec Nat.eq_dec l then true else false.
Lemma nodupb_spec : forall l, nodupb l = true -> NoDup l.
Proof. intros l; unfold nodupb; destruct (NoDup_dec Nat.eq_dec l); [auto|discriminate]. Qed.
Definition word_scope (ins : list nat) := map (fun i => (i, true)) ins.
Definition body_checkb (body : list structured_instruction) (ins outs : list nat) : bool :=
  tot_bodyb (word_scope ins) body &&
  forallb (fun o => match kind_of (tot_scope (word_scope ins) body) o with Some true => true | _ => false end) outs &&
  nodupb ins && nodupb (bd_results body) && forallb (fun r => Nat.eqb (id_tag r) body_tag) (bd_results body).

Lemma word_scope_fst : forall ins, map fst (word_scope ins) = ins.
Proof. intros ins; unfold word_scope; rewrite map_map; apply map_id. Qed.
Lemma combine_in_left : forall (ins : list nat) (ws : list Z) id, length ins = length ws -> In id ins ->
  exists w, In (id, w) (combine ins ws) /\ In w ws.
Proof.
  induction ins as [|i ins IH]; intros [|w ws] id Len Inside; try discriminate; [destruct Inside|].
  destruct Inside as [<-|Inside]; [exists w; split; left; reflexivity|].
  destruct (IH ws id ltac:(cbn in Len; lia) Inside) as [w' [A B]]; exists w'; split; right; assumption.
Qed.
Lemma kind_of_word_scope : forall ins id k, kind_of (word_scope ins) id = Some k -> k = true.
Proof.
  induction ins as [|i ins IH]; intros id k K; [discriminate|]; cbn [word_scope map kind_of] in K.
  destruct (Nat.eqb i id); [injection K as <-; reflexivity|exact (IH _ _ K)].
Qed.
Lemma bind_scope_ok : forall ins ws, NoDup ins -> length ws = length ins -> (forall w, In w ws -> word_valid w) ->
  scope_ok (word_scope ins) (bd_bind (combine ins ws)).
Proof.
  intros ins ws Distinct Len Valid id k K.
  pose proof (kind_of_word_scope _ _ _ K) as ->.
  pose proof (kind_of_in _ _ _ K) as Inside; rewrite word_scope_fst in Inside.
  destruct (combine_in_left ins ws id ltac:(lia) Inside) as [w [Member Ww]].
  exists (wordb w); split; [|exists w; split; [reflexivity|exact (Valid w Ww)]].
  apply bd_bind_lookup; [rewrite map_fst_combine by lia; exact Distinct|exact Member].
Qed.

Theorem body_checkb_ok : forall hw body ins outs, body_checkb body ins outs = true -> body_ok hw body ins outs.
Proof.
  intros hw body ins outs Check; unfold body_checkb in Check.
  apply andb_true_iff in Check as [Check Tags]; apply andb_true_iff in Check as [Check Res];
    apply andb_true_iff in Check as [Check Ins]; apply andb_true_iff in Check as [Tot Outs].
  split; [rewrite <- (word_scope_fst ins); exact (tot_closed _ _ Tot)|].
  split; [exact (nodupb_spec _ Ins)|]; split; [exact (nodupb_spec _ Res)|].
  split; [intros r Member; apply Nat.eqb_eq; exact (proj1 (forallb_forall _ _) Tags r Member)|].
  assert (OutK : forall o, In o outs -> kind_of (tot_scope (word_scope ins) body) o = Some true).
  { intros o Member; pose proof (proj1 (forallb_forall _ _) Outs o Member) as K.
    cbv beta in K; destruct (kind_of (tot_scope (word_scope ins) body) o) as [[]|]; first [reflexivity|discriminate]. }
  split.
  - intros o Member; pose proof (tot_scope_in body (word_scope ins) o (kind_of_in _ _ _ (OutK o Member))) as I.
    rewrite word_scope_fst in I; exact I.
  - intros ws Len Valid.
    destruct (tot_eval hw body (word_scope ins) (bd_bind (combine ins ws)) Tot
      (bind_scope_ok ins ws (nodupb_spec _ Ins) Len Valid)) as [penv' [Eval Ok']].
    exists penv'; split; [exact Eval|]; intros o Member.
    destruct (Ok' o true (OutK o Member)) as [b [Eb [w [-> Vw]]]]; exists w; split; assumption.
Qed.

(** ** Renaming *)
Definition rename_instruction (f : nat -> nat) (i : structured_instruction) : structured_instruction :=
  match i with FloatingInstruction r op operands => FloatingInstruction (f r) op (map f operands) | other => other end.
Definition rename (f : nat -> nat) (body : list structured_instruction) := map (rename_instruction f) body.
Definition inj_on (f : nat -> nat) (dom : list nat) := forall x y, In x dom -> In y dom -> f x = f y -> x = y.

Lemma rename_lookup : forall f env env' operands scope,
  forallb (fun operand => existsb (Nat.eqb operand) scope) operands = true -> (forall x, In x scope -> env' (f x) = env x) ->
  lookup_bindings env' (map f operands) = lookup_bindings env operands.
Proof.
  intros f env env' operands; induction operands as [|x xs IH]; intros scope Scoped Agree; [reflexivity|].
  cbn [forallb] in Scoped; apply andb_true_iff in Scoped as [Here Rest].
  apply existsb_exists in Here as [y [Member E]]; apply Nat.eqb_eq in E; subst y.
  cbn [map lookup_bindings]; rewrite (Agree _ Member), (IH _ Rest Agree); reflexivity.
Qed.

Theorem rename_eval : forall hw f body scope env env' penv, bd_closed scope body = true ->
  inj_on f (scope ++ bd_results body) -> (forall x, In x scope -> env' (f x) = env x) ->
  bd_eval hw env body = Some penv ->
  exists penv', bd_eval hw env' (rename f body) = Some penv' /\ forall x, In x (scope ++ bd_results body) -> penv' (f x) = penv x.
Proof.
  intros hw f body; induction body as [|i rest IH]; intros scope env env' penv Closed Inj Agree Eval.
  - injection Eval as <-; exists env'; split; [reflexivity|]; intros x Inside; rewrite app_nil_r in Inside; exact (Agree x Inside).
  - destruct i as [| | | | | | | | | |r op operands|]; try discriminate.
    cbn [bd_closed] in Closed; apply andb_true_iff in Closed as [Scoped Closed]; cbn [bd_eval] in Eval.
    destruct (lookup_bindings env operands) as [args| | | |] eqn:L; try discriminate.
    destruct (eval_floating_in hw Index64 op args) as [v| | | |] eqn:Ev; try discriminate.
    cbn [bd_results map bd_result] in Inj; fold (bd_results rest) in Inj.
    assert (Inj1 : inj_on f ((r :: scope) ++ bd_results rest)).
    { intros x y Hx Hy; apply Inj; apply in_app_or in Hx as [[<-|Hx]|Hx]; apply in_app_or in Hy as [[<-|Hy]|Hy];
        apply in_or_app; first [right; left; reflexivity|left; assumption|right; right; assumption]. }
    assert (Agree1 : forall x, In x (r :: scope) -> bd_update env' (f r) v (f x) = bd_update env r v x).
    { intros x Hx; unfold bd_update.
      destruct (Nat.eqb_spec x r) as [->|Ne]; [rewrite Nat.eqb_refl; reflexivity|].
      destruct Hx as [<-|Hx]; [contradiction|].
      destruct (Nat.eqb_spec (f x) (f r)) as [E|_]; [|exact (Agree x Hx)].
      exfalso; apply Ne; apply Inj; [apply in_or_app; left; exact Hx|apply in_or_app; right; left; reflexivity|exact E]. }
    destruct (IH (r :: scope) (bd_update env r v) (bd_update env' (f r) v) penv Closed Inj1 Agree1 Eval) as [penv' [E Part]].
    exists penv'; split.
    + cbn [rename map rename_instruction bd_eval]; fold (rename f rest).
      rewrite (rename_lookup f env env' operands scope Scoped Agree), L, Ev; exact E.
    + intros x Hx; apply Part; apply in_app_or in Hx as [Hx|[<-|Hx]]; apply in_or_app;
        [left; right; exact Hx|left; left; reflexivity|right; exact Hx].
Qed.

(** Renaming a body and its inputs does not change the word left at a renamed output. *)
Theorem rename_body_word : forall hw f body ins ws o,
  bd_closed ins body = true -> NoDup ins -> length ws = length ins -> inj_on f (ins ++ bd_results body) ->
  In o (ins ++ bd_results body) -> (exists penv, bd_eval hw (bd_bind (combine ins ws)) body = Some penv) ->
  bd_body_word hw (rename f body) (combine (map f ins) ws) (f o) = bd_body_word hw body (combine ins ws) o.
Proof.
  intros hw f body ins ws o Closed Distinct Len Inj Out [penv Eval].
  assert (InjIns : inj_on f ins) by (intros x y Hx Hy; apply Inj; apply in_or_app; left; assumption).
  assert (DistinctF : NoDup (map f ins)).
  { clear -Distinct InjIns; induction ins as [|i ins IH]; [constructor|]; inversion Distinct as [|? ? Out D]; subst.
    cbn [map]; constructor.
    - intros Inside; apply in_map_iff in Inside as [y [E Hy]]; apply Out.
      rewrite (InjIns y i ltac:(right; exact Hy) ltac:(left; reflexivity) E) in Hy; exact Hy.
    - apply IH; [exact D|intros x y Hx Hy; apply InjIns; right; assumption]. }
  assert (Agree : forall x, In x ins -> bd_bind (combine (map f ins) ws) (f x) = bd_bind (combine ins ws) x).
  { intros x Hx; destruct (combine_in_left ins ws x ltac:(lia) Hx) as [w [Member _]].
    rewrite (bd_bind_lookup (combine ins ws) x w) by (first [rewrite map_fst_combine by lia; exact Distinct|exact Member]).
    apply bd_bind_lookup; [rewrite map_fst_combine by (rewrite length_map; lia); exact DistinctF|].
    clear -Member; revert ws Member; induction ins as [|i ins IH]; intros [|w' ws] Member; [destruct Member|destruct Member|destruct Member|].
    cbn [combine In] in Member; destruct Member as [E|Member]; [injection E as -> ->; left; reflexivity|right; exact (IH ws Member)]. }
  destruct (rename_eval hw f body ins _ _ penv Closed Inj Agree Eval) as [penv' [Eval' Part]].
  unfold bd_body_word; rewrite Eval, Eval'; unfold bd_word; rewrite (Part o Out); reflexivity.
Qed.

(** ** The link between the kernel's bodies and M10's cell record *)
Definition gate_link (kd : RnnKernel.rnn_dims) (g : nat) (gate : rnn_gate) : Prop :=
  exists f, rg_body gate = rename f (rd_act kd (Nat.eqb g 2)) /\ rg_gh gate = f id_gh /\ rg_gx gate = Some (f id_agx) /\
    rg_out gate = f (rd_act_out kd (Nat.eqb g 2)) /\ inj_on f ([id_gh; id_agx] ++ bd_results (rd_act kd (Nat.eqb g 2))).

Definition rnn_link (kd : RnnKernel.rnn_dims) (cell : rnn_cell) : Prop :=
  rd_lstm kd = true /\ length (rc_gates cell) = 4%nat /\
  (forall g, (g < 4)%nat -> gate_link kd g (nth g (rc_gates cell) rn_default_gate)) /\
  rc_body cell = rd_cell kd /\ rc_acts cell = map id_aval (seq 0 4) /\ rc_gx cell = [] /\
  rc_c cell = Some id_cold /\ rc_h cell = None /\ rc_hout cell = rd_cell_h kd /\ rc_cout cell = Some (rd_cell_c kd).

(** The kernel-side checks of the three bodies (decidable; the pass evaluates them). *)
Definition rnn_body_checks (kd : RnnKernel.rnn_dims) : bool :=
  body_checkb (rd_act kd true) [id_gh; id_agx] [rd_act_out kd true] &&
  body_checkb (rd_act kd false) [id_gh; id_agx] [rd_act_out kd false] &&
  body_checkb (rd_cell kd) (map id_aval (seq 0 4) ++ [id_cold]) [rd_cell_h kd; rd_cell_c kd].

Section Link.
Variable hw : fp32_hardware_functions.
Variable kd : RnnKernel.rnn_dims.
Hypothesis Checks : rnn_body_checks kd = true.

Lemma checks_parts : body_checkb (rd_act kd true) [id_gh; id_agx] [rd_act_out kd true] = true /\
  body_checkb (rd_act kd false) [id_gh; id_agx] [rd_act_out kd false] = true /\
  body_checkb (rd_cell kd) (map id_aval (seq 0 4) ++ [id_cold]) [rd_cell_h kd; rd_cell_c kd] = true.
Proof.
  unfold rnn_body_checks in Checks; apply andb_true_iff in Checks as [C3 C]; apply andb_true_iff in C3 as [C1 C2]; auto.
Qed.

(** The hypotheses [BodyT] / [BodyF] of [seg3_run] and [BodyC] of [seg4_run]. *)
Theorem body_t_ok : body_ok hw (rd_act kd true) [id_gh; id_agx] [rd_act_out kd true].
Proof. apply body_checkb_ok, checks_parts. Qed.
Theorem body_f_ok : body_ok hw (rd_act kd false) [id_gh; id_agx] [rd_act_out kd false].
Proof. apply body_checkb_ok, checks_parts. Qed.
Theorem body_c_ok : body_ok hw (rd_cell kd) (map id_aval (seq 0 4) ++ [id_cold]) [rd_cell_h kd; rd_cell_c kd].
Proof. apply body_checkb_ok, checks_parts. Qed.
Lemma body_act_ok : forall cand, body_ok hw (rd_act kd cand) [id_gh; id_agx] [rd_act_out kd cand].
Proof. intros []; [exact body_t_ok|exact body_f_ok]. Qed.

Variable cell : rnn_cell.
Hypothesis Link : rnn_link kd cell.

(** M10's gate word of gate [g] is the kernel's: [seg3_act] with [cand = (g =? 2)]. *)
Theorem gate_word_link : forall g gh gx, (g < 4)%nat -> word_valid gh -> word_valid gx ->
  rn_gate_word hw (nth g (rc_gates cell) rn_default_gate) gh gx =
  bd_body_word hw (rd_act kd (Nat.eqb g 2)) (combine [id_gh; id_agx] [gh; gx]) (rd_act_out kd (Nat.eqb g 2)).
Proof.
  intros g gh gx Lg Vh Vx.
  destruct Link as [_ [_ [Gates _]]]; destruct (Gates g Lg) as [f [Eb [Eh [Ex [Eo Inj]]]]].
  destruct (body_act_ok (Nat.eqb g 2)) as [Closed [Distinct [_ [_ [Outs Evals]]]]].
  unfold rn_gate_word, rn_gate_inputs, rs_opt; rewrite Eb, Eh, Ex, Eo, <- bd_body_word_link.
  change [(f id_gh, gh); (f id_agx, gx)] with (combine (map f [id_gh; id_agx]) [gh; gx]).
  apply rename_body_word; [exact Closed|exact Distinct|reflexivity|exact Inj|apply Outs; left; reflexivity|].
  destruct (Evals [gh; gx] eq_refl ltac:(intros w [<-|[<-|[]]]; assumption)) as [penv [E _]]; exists penv; exact E.
Qed.

Lemma cell_inputs_link : forall acts gxs c h, length acts = 4%nat ->
  rn_cell_inputs cell acts gxs c h = combine (map id_aval (seq 0 4) ++ [id_cold]) (acts ++ [c]).
Proof.
  intros acts gxs c h Len; destruct Link as [_ [_ [_ [_ [Ea [Eg [Ec [Eh _]]]]]]]].
  unfold rn_cell_inputs; rewrite Ea, Eg, Ec, Eh; cbn [map app rs_opt].
  destruct acts as [|a0 [|a1 [|a2 [|a3 [|]]]]]; try discriminate; reflexivity.
Qed.

(** M10's cell words are the kernel's [seg4_h] / [seg4_c] form. *)
Theorem cell_h_link : forall acts gxs c h, length acts = 4%nat ->
  rn_cell_h hw cell acts gxs c h = bd_body_word hw (rd_cell kd) (combine (map id_aval (seq 0 4) ++ [id_cold]) (acts ++ [c])) (rd_cell_h kd).
Proof.
  intros acts gxs c h Len; unfold rn_cell_h; rewrite (cell_inputs_link acts gxs c h Len), <- bd_body_word_link.
  destruct Link as [_ [_ [_ [Eb [_ [_ [_ [_ [Eo _]]]]]]]]]; rewrite Eb, Eo; reflexivity.
Qed.
Theorem cell_c_link : forall acts gxs c h, length acts = 4%nat ->
  rn_cell_c hw cell acts gxs c h = bd_body_word hw (rd_cell kd) (combine (map id_aval (seq 0 4) ++ [id_cold]) (acts ++ [c])) (rd_cell_c kd).
Proof.
  intros acts gxs c h Len; unfold rn_cell_c; destruct Link as [_ [_ [_ [Eb [_ [_ [_ [_ [_ Ec]]]]]]]]]; rewrite Ec.
  rewrite (cell_inputs_link acts gxs c h Len), <- bd_body_word_link, Eb; reflexivity.
Qed.
End Link.
