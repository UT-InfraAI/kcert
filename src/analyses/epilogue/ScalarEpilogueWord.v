(** The word a checked scalar epilogue publishes ([ep_word]), evaluated with
    the IR's own instruction semantics on bindings: the fold result, the
    output's fixed indices, root literals, output indices and caller words
    [load view index]. Shared by the contraction families. A declared hardware
    word evaluates with the hardware model [hw] (the source semantics passes
    the model of its memory configuration, [config_hardware cfg]); every other
    operation with [eval_floating_payload]. *)
From Stdlib Require Import Lists.List Bool.Bool ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding StructuredIR ExecutionOutcome FloatingBits FloatingOps.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
Import ListNotations.

Definition ep_update (env:runtime_environment) id value : runtime_environment :=
  fun n=>if Nat.eqb n id then Some value else env n.
Definition ep_index_binding (n:nat) := ScalarBinding (make_bits Index64 Index (Z.of_nat n)).
Definition ep_word_binding (w:Z) := FloatingBinding (FloatBits Binary32 w).

(** One epilogue instruction on bindings. *)
(** One floating operation: a declared hardware word with the model [hw], any other with the IR's payload. *)
Definition ep_eval (hw:fp32_hardware_functions) operation (args:list runtime_binding) : execution_outcome runtime_binding :=
  if floating_operation_hardware operation then eval_floating_hardware_payload hw operation args
  else eval_floating_payload Index64 operation args.
Definition ep_step (hw:fp32_hardware_functions) (load:nat->nat->option Z) (output:nat) (env:runtime_environment) (instruction:structured_instruction)
  : option runtime_environment :=
  match instruction with
  | FloatingInstruction id op operands=>match lookup_bindings env operands with
    | Returned args=>match ep_eval hw op args with
      | Returned value=>Some (ep_update env id value) | _=>None end
    | _=>None end
  | LoadInstruction id view [index]=>match env index with
    | Some (ScalarBinding (Bits Index n))=>match load view (Z.to_nat n) with
      | Some word=>Some (ep_update env id (ep_word_binding word)) | None=>None end
    | _=>None end
  | ScalarInstruction id _ _=>Some (ep_update env id (ep_index_binding output))
  | _=>None end.
Fixpoint ep_run hw load output env (epilogue:list structured_instruction) : option runtime_environment :=
  match epilogue with
  | []=>Some env
  | instruction::rest=>match ep_step hw load output env instruction with
    | Some next=>ep_run hw load output next rest | None=>None end end.

(** The bindings an output's epilogue starts from. *)
Definition ep_root_environment (root:list structured_instruction) : runtime_environment :=
  fun n=>match find (fun instruction=>match tc_root_binding instruction with
      | Some (id,_)=>Nat.eqb id n | None=>false end) root with
    | Some instruction=>match tc_root_binding instruction with Some (_,binding)=>Some binding | None=>None end
    | None=>None end.
(** The fixed indices of the output (its row, column, channel, ...) and the
    fold result [dot] bound to [acc]. *)
Fixpoint ep_bind_fixed (env:runtime_environment) (fixed:list (nat*nat)) : runtime_environment :=
  match fixed with
  | []=>env
  | (id,value)::rest=>ep_bind_fixed (ep_update env id (ep_index_binding value)) rest end.
Definition ep_initial root dot (fixed:list (nat*nat)) acc : runtime_environment :=
  ep_update (ep_bind_fixed (ep_root_environment root) fixed) dot (ep_word_binding acc).

(** The published word of an output: the epilogue's value, or the
    accumulator when the epilogue does not evaluate. *)
Definition ep_word hw root epilogue dot (fixed:list (nat*nat)) output (load:nat->nat->option Z) acc : Z :=
  match ep_tail_value epilogue with
  | Some value=>match ep_run hw load output (ep_initial root dot fixed acc) epilogue with
    | Some env=>match env value with Some (FloatingBinding (FloatBits Binary32 word))=>word | _=>acc end
    | None=>acc end
  | None=>acc end.

(** ** Loads and root literals *)

(** The epilogue reads [load] only at the views it loads. *)
Lemma ep_run_load_ext : forall hw load1 load2 output epilogue env,
  (forall view n,In view (ep_tail_views epilogue) -> load1 view n=load2 view n) ->
  ep_run hw load1 output env epilogue=ep_run hw load2 output env epilogue.
Proof.
  intros hw load1 load2 output epilogue;induction epilogue as [|instruction rest IH];intros env Same;[reflexivity|].
  assert (Rest:forall view n,In view (ep_tail_views rest) -> load1 view n=load2 view n).
  { intros view n M;apply Same;unfold ep_tail_views;cbn [flat_map];apply in_or_app;right;exact M. }
  cbn [ep_run].
  destruct instruction as [id operation operands|id view indices| | | | | | | | |id operation operands|];cbn [ep_step];
    try reflexivity;try (apply IH;exact Rest).
  - destruct indices as [|index [|]];try reflexivity.
    destruct (env index) as [[[t n|t]|mv|fv|fmt mv]|];try reflexivity;destruct t;try reflexivity.
    rewrite (Same view (Z.to_nat n) ltac:(left;reflexivity)).
    destruct (load2 view (Z.to_nat n));[apply IH;exact Rest|reflexivity].
  - destruct (lookup_bindings env operands);try reflexivity.
    destruct (ep_eval _ _ _);try reflexivity;apply IH;exact Rest.
Qed.
Lemma ep_word_load_ext : forall hw root epilogue dot fixed output load1 load2 acc,
  (forall view n,In view (ep_tail_views epilogue) -> load1 view n=load2 view n) ->
  ep_word hw root epilogue dot fixed output load1 acc=ep_word hw root epilogue dot fixed output load2 acc.
Proof.
  intros hw root epilogue dot fixed output load1 load2 acc Same;unfold ep_word.
  rewrite (ep_run_load_ext hw load1 load2 _ epilogue _ Same);reflexivity.
Qed.

Lemma ep_root_literal_found : forall root id word,ep_root_literal root id=Some word ->
  In (FloatingInstruction id (FloatConstant Binary32 word) []) root.
Proof.
  induction root as [|head rest IH];intros id word L;[discriminate|].
  destruct head;cbn [ep_root_literal] in L;try (right;apply IH;exact L).
  match goal with o:floating_operation |- _=>destruct o end;try (right;apply IH;exact L).
  match goal with fm:floating_format |- _=>destruct fm end;try (right;apply IH;exact L).
  match goal with ops:list nat |- _=>destruct ops end;[|right;apply IH;exact L].
  match type of L with (if Nat.eqb ?a ?b then _ else _)=_=>destruct (Nat.eqb_spec a b) as [E|_] end;
    [subst;injection L as <-;left;reflexivity|right;apply IH;exact L].
Qed.
Lemma ep_root_literal_member : forall root id,ep_literalb root id=true ->
  exists word,In (FloatingInstruction id (FloatConstant Binary32 word) []) root.
Proof.
  intros root id L;unfold ep_literalb in L.
  destruct (ep_root_literal root id) as [word|] eqn:Found;[|discriminate].
  exists word;exact (ep_root_literal_found _ _ _ Found).
Qed.
(** A root literal's starting binding is a root instruction's binding. *)
Lemma ep_root_environment_member : forall root id,ep_literalb root id=true ->
  exists instruction b,In instruction root /\ tc_root_binding instruction=Some (id,b) /\ ep_root_environment root id=Some b.
Proof.
  intros root id L;destruct (ep_root_literal_member _ _ L) as [w M].
  unfold ep_root_environment.
  match goal with |- context[find ?p root]=>destruct (find p root) as [instruction|] eqn:Found end.
  - destruct (find_some _ _ Found) as [Member Matches].
    destruct (tc_root_binding instruction) as [[other b]|] eqn:Binding;[|discriminate].
    apply Nat.eqb_eq in Matches;subst other.
    exists instruction,b;repeat split;assumption.
  - pose proof (find_none _ _ Found _ M) as Absent;cbn in Absent;rewrite Nat.eqb_refl in Absent;discriminate.
Qed.

(** A fixed index is bound to one of its values; any other identity keeps its binding. *)
Lemma ep_bind_fixed_spec : forall fixed env id,
  (exists v,In (id,v) fixed /\ ep_bind_fixed env fixed id=Some (ep_index_binding v)) \/
  (~In id (map fst fixed) /\ ep_bind_fixed env fixed id=env id).
Proof.
  induction fixed as [|[x v] rest IH];intros env id;cbn [ep_bind_fixed map fst In].
  - right;split;[tauto|reflexivity].
  - destruct (IH (ep_update env x (ep_index_binding v)) id) as [[w [M B]]|[N B]].
    + left;exists w;split;[right;exact M|exact B].
    + rewrite B;unfold ep_update.
      destruct (Nat.eqb_spec id x) as [->|D].
      * left;exists v;split;[left;reflexivity|reflexivity].
      * right;split;[intros [E|M];[congruence|contradiction]|reflexivity].
Qed.

(** ** Strictly additive affine epilogue evaluator (leaves [ep_step], [ep_run], [ep_word] untouched) *)

Definition ep_step_affine (base column : nat) (hw : fp32_hardware_functions)
    (load : nat -> nat -> option Z) (output : nat) (env : runtime_environment)
    (instruction : structured_instruction) : option runtime_environment :=
  match instruction with
  | ScalarInstruction id op operands =>
      if tc_instructions_equalb [tc_erase instruction] [ep_output_index base column id] then
        Some (ep_update env id (ep_index_binding output))
      else
        match lookup_scalars env operands with
        | Returned args =>
            match eval_scalar Index64 op args with
            | Returned v => Some (ep_update env id (ScalarBinding v))
            | _ => None
            end
        | _ => None
        end
  | _ => ep_step hw load output env instruction
  end.

Fixpoint ep_run_affine (base column : nat) (hw : fp32_hardware_functions)
    (load : nat -> nat -> option Z) (output : nat) (env : runtime_environment)
    (epilogue : list structured_instruction) : option runtime_environment :=
  match epilogue with
  | [] => Some env
  | instruction :: rest =>
      match ep_step_affine base column hw load output env instruction with
      | Some next => ep_run_affine base column hw load output next rest
      | None => None
      end
  end.

Definition ep_word_affine (base column : nat) (hw : fp32_hardware_functions)
    (root epilogue : list structured_instruction) (dot : nat) (fixed : list (nat * nat))
    (output : nat) (load : nat -> nat -> option Z) (acc : Z) : Z :=
  match ep_tail_value epilogue with
  | Some value =>
      match ep_run_affine base column hw load output (ep_initial root dot fixed acc) epilogue with
      | Some env =>
          match env value with
          | Some (FloatingBinding (FloatBits Binary32 word)) => word
          | _ => acc
          end
      | None => acc
      end
  | None => acc
  end.

Lemma ep_run_affine_load_ext : forall base column hw load1 load2 output epilogue env,
  (forall view n, In view (ep_tail_views epilogue) -> load1 view n = load2 view n) ->
  ep_run_affine base column hw load1 output env epilogue =
  ep_run_affine base column hw load2 output env epilogue.
Proof.
  intros base column hw load1 load2 output epilogue;
    induction epilogue as [|instruction rest IH]; intros env Same; [reflexivity|].
  assert (Rest : forall view n, In view (ep_tail_views rest) -> load1 view n = load2 view n).
  { intros view n M; apply Same; unfold ep_tail_views; cbn [flat_map]; apply in_or_app; right; exact M. }
  cbn [ep_run_affine].
  destruct instruction as [id operation operands|id view indices| | | | | | | | |id operation operands|];
    cbn [ep_step_affine ep_step]; try reflexivity.
  - destruct (tc_instructions_equalb _ _); [apply IH; exact Rest|].
    destruct (lookup_scalars env operands); try reflexivity.
    destruct (eval_scalar Index64 operation _); try reflexivity; apply IH; exact Rest.
  - destruct indices as [|index [|]]; try reflexivity.
    destruct (env index) as [[[t n|t]|mv|fv|fmt mv]|]; try reflexivity; destruct t; try reflexivity.
    rewrite (Same view (Z.to_nat n) ltac:(left; reflexivity)).
    destruct (load2 view (Z.to_nat n)); [apply IH; exact Rest|reflexivity].
  - destruct (lookup_bindings env operands); try reflexivity.
    destruct (ep_eval _ _ _); try reflexivity; apply IH; exact Rest.
Qed.

Lemma ep_word_affine_load_ext : forall base column hw root epilogue dot fixed output load1 load2 acc,
  (forall view n, In view (ep_tail_views epilogue) -> load1 view n = load2 view n) ->
  ep_word_affine base column hw root epilogue dot fixed output load1 acc =
  ep_word_affine base column hw root epilogue dot fixed output load2 acc.
Proof.
  intros base column hw root epilogue dot fixed output load1 load2 acc Same; unfold ep_word_affine.
  rewrite (ep_run_affine_load_ext base column hw load1 load2 _ epilogue _ Same); reflexivity.
Qed.

Lemma ep_run_affine_agrees_plain : forall root base column fixed scope s hw load output env epilogue,
  ep_tail_scope root base column fixed scope epilogue = Some s ->
  ep_run_affine base column hw load output env epilogue =
  ep_run hw load output env epilogue.
Proof.
  intros root base column fixed scope s hw load output env epilogue; revert scope env.
  induction epilogue as [|instr rest IH]; intros scope env H; cbn in H |- *; [reflexivity|].
  destruct instr as [id op ops|id view idxs| | | | | | | | |id op ops|]; try discriminate.
  - destruct (tc_instructions_equalb _ _) eqn:Heq; [|discriminate].
    cbn [ep_step_affine ep_step]; rewrite Heq; eapply IH; exact H.
  - destruct idxs as [|idx [|]]; try discriminate.
    destruct (ep_load_indexb _ _ _); [|discriminate].
    cbn [ep_step_affine]; destruct (ep_step hw load output env _); [eapply IH; exact H|reflexivity].
  - destruct (ep_float_kind op) as [k|]; [|discriminate].
    destruct (ep_operandsb _ _ _ _); [|discriminate].
    cbn [ep_step_affine]; destruct (ep_step hw load output env _); [eapply IH; exact H|reflexivity].
Qed.

Lemma ep_word_affine_agrees_plain :
  forall root base column fixed scope s hw epilogue dot fvals output load acc,
    ep_tail_scope root base column fixed scope epilogue = Some s ->
    ep_word_affine base column hw root epilogue dot fvals output load acc =
    ep_word hw root epilogue dot fvals output load acc.
Proof.
  intros root base column fixed scope s hw epilogue dot fvals output load acc H; unfold ep_word_affine, ep_word.
  rewrite (ep_run_affine_agrees_plain root base column fixed scope s hw load output _ epilogue H); reflexivity.
Qed.

Lemma ep_root_index_constant_found : forall root id z,
  ep_root_index_constant root id = Some z ->
  exists op, In (ScalarInstruction id op []) root /\
    scalar_instruction op = Constant z /\ scalar_result op = Index /\
    (0 <= z < scalar_half Index64 Index)%Z.
Proof.
  induction root as [|head rest IH]; intros id z L; [discriminate|].
  destruct head; cbn [ep_root_index_constant] in L;
    try (destruct (IH _ _ L) as [op [Hin Hrest]]; exists op; split; [right; exact Hin|exact Hrest]).
  destruct operands;
    [|destruct (IH _ _ L) as [op [Hin Hrest]]; exists op; split; [right; exact Hin|exact Hrest]].
  destruct (Nat.eqb_spec result id) as [->|Hne].
  - destruct (scalar_instruction operation) eqn:Einst; try discriminate.
    destruct (scalar_result operation) eqn:Eres; try discriminate.
    destruct ((0 <=? bits)%Z && (bits <? scalar_half Index64 Index)%Z) eqn:Hrng; [|discriminate].
    injection L as <-; apply Bool.andb_true_iff in Hrng as [Hlo Hhi];
      apply Z.leb_le in Hlo; apply Z.ltb_lt in Hhi.
    exists operation; repeat split; [left; reflexivity|exact Einst|exact Eres|exact Hlo|exact Hhi].
  - destruct (IH _ _ L) as [op [Hin Hrest]]; exists op; split; [right; exact Hin|exact Hrest].
Qed.

Lemma ep_root_index_environment_member : forall root id,
  ep_index_constb root id = true ->
  exists instruction b,
    In instruction root /\ tc_root_binding instruction = Some (id, b) /\
    ep_root_environment root id = Some b.
Proof.
  intros root id H; unfold ep_index_constb in H.
  destruct (ep_root_index_constant root id) as [z|] eqn:Ez; [|discriminate].
  destruct (ep_root_index_constant_found _ _ _ Ez) as [op [Hin [Einst [Eres Hrng]]]].
  unfold ep_root_environment.
  match goal with |- context [find ?p root] => destruct (find p root) as [instruction|] eqn:Found end.
  - destruct (find_some _ _ Found) as [Member Matches].
    destruct (tc_root_binding instruction) as [[other b]|] eqn:Binding; [|discriminate].
    apply Nat.eqb_eq in Matches; subst other.
    exists instruction, b; repeat split; assumption.
  - pose proof (find_none _ _ Found _ Hin) as Absent.
    cbn [tc_root_binding] in Absent; rewrite Einst in Absent.
    rewrite Nat.eqb_refl in Absent; discriminate.
Qed.
