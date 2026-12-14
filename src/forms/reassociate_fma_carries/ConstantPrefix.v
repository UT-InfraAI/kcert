(** * Constants bound by a completed instruction prefix.
    A top-level index or FP32 constant instruction of a completed prefix binds
    its literal, which later instructions keep. Executable lookups find such
    constants by identity. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingOps RuntimeBinding RuntimeTypes StructuredIR StaticStructured ExecutionOutcome.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext KernelArguments.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import RuntimeResultReadFrames.
Import ListNotations.
Open Scope Z_scope.

(** ** One instruction of a completed prefix *)
Lemma prefix_instruction_binds : forall (Q:Prop) instruction id value instructions fuel iw cfg context env memory rest local final,
  (forall fuel' run env' memory' local' state,
    eval_instruction_in_context iw cfg context fuel' run instruction env' memory'=Returned (local',state) ->
    Q /\ local' id=Some value) ->
  In instruction instructions ->
  eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (rest,(local,final)) ->
  Q /\ local id=Some value.
Proof.
  intros Q instruction id value;induction instructions as [|head following IH];
    intros fuel iw cfg context env memory rest local final Step Inside Run;[destruct Inside|].
  cbn [eval_instruction_prefix] in Run.
  destruct (check_execution_context iw context) as [[]| | | |];cbn [bind_execution] in Run;try discriminate.
  destruct fuel as [|fuel];[discriminate|].
  destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) head env memory)
    as [[next state]| | | |] eqn:E;cbn [bind_execution] in Run;try discriminate.
  destruct Inside as [->|Inside].
  - destruct (Step _ _ _ _ _ _ E) as [HQ Bound];split;[exact HQ|].
    exact (instruction_prefix_preserves_existing _ _ _ _ _ _ _ _ _ _ Run id value Bound).
  - exact (IH _ _ _ _ _ _ _ _ _ Step Inside Run).
Qed.

(** ** Index constants *)
Lemma scalar_constant_step : forall iw cfg context fuel run id op c env memory local state,
  scalar_instruction op=Constant c ->
  eval_instruction_in_context iw cfg context fuel run (ScalarInstruction id op []) env memory=Returned (local,state) ->
  0<=c<scalar_modulus iw (scalar_result op) /\ local id=Some (ScalarBinding (make_bits iw (scalar_result op) c)).
Proof.
  intros iw cfg context fuel run id op c env memory local state Op E.
  unfold eval_instruction_in_context in E.
  destruct (check_execution_context iw context) as [[]| | | |];cbn [bind_execution lookup_scalars] in E;try discriminate.
  unfold eval_scalar in E.
  destruct (validate_scalar_operation iw op) eqn:Valid;[|discriminate].
  destruct (scalar_arguments_check iw (scalar_operands op) []);[|discriminate].
  unfold eval_scalar_payload in E;rewrite Op in E;cbn [bind_execution pack_scalar] in E.
  unfold validate_scalar_operation in Valid;rewrite !andb_true_iff in Valid;destruct Valid as [_ Literal].
  unfold literal_check in Literal;rewrite Op in Literal;cbn [value_wfb] in Literal.
  rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in Literal.
  split;[exact Literal|].
  unfold bind_fresh in E;destruct (env id);[discriminate|].
  inversion E;subst;cbn;rewrite Nat.eqb_refl;reflexivity.
Qed.
Theorem prefix_scalar_constant : forall fuel iw cfg context instructions env memory rest local final id op c,
  eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (rest,(local,final)) ->
  In (ScalarInstruction id op []) instructions -> scalar_instruction op=Constant c -> scalar_result op=Index ->
  local id=Some (ScalarBinding (make_bits iw Index c)).
Proof.
  intros fuel iw cfg context instructions env memory rest local final id op c Run Inside Op Result.
  rewrite <-Result;eapply prefix_instruction_binds;[|exact Inside|exact Run].
  intros;eapply scalar_constant_step;eassumption.
Qed.
(** The literal check makes [make_bits] the identity, so no range hypothesis is needed. *)
Theorem prefix_index_constant : forall fuel iw cfg context instructions env memory rest local final id op c,
  eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (rest,(local,final)) ->
  In (ScalarInstruction id op []) instructions -> scalar_instruction op=Constant c -> scalar_result op=Index ->
  0<=c<scalar_modulus iw Index /\ local id=Some (ScalarBinding (Bits Index c)).
Proof.
  intros fuel iw cfg context instructions env memory rest local final id op c Run Inside Op Result.
  destruct (prefix_instruction_binds _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (fun _ _ _ _ _ _ Step=>scalar_constant_step _ _ _ _ _ _ _ _ _ _ _ _ Op Step) Inside Run) as [Range Bound].
  rewrite Result in Range,Bound;split;[exact Range|].
  rewrite Bound;unfold make_bits,normalize_bits;rewrite Z.mod_small by exact Range;reflexivity.
Qed.
Corollary prefix_index_constant_small : forall fuel iw cfg context instructions env memory rest local final id op c,
  eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (rest,(local,final)) ->
  In (ScalarInstruction id op []) instructions -> scalar_instruction op=Constant c -> scalar_result op=Index ->
  0<=c<scalar_half iw Index -> local id=Some (ScalarBinding (Bits Index c)).
Proof.
  intros fuel iw cfg context instructions env memory rest local final id op c Run Inside Op Result _.
  exact (proj2 (prefix_index_constant _ _ _ _ _ _ _ _ _ _ _ _ _ Run Inside Op Result)).
Qed.

(** ** FP32 constants *)
Lemma float_constant_step : forall iw cfg context fuel run id raw env memory local state,
  eval_instruction_in_context iw cfg context fuel run (FloatingInstruction id (FloatConstant Binary32 raw) []) env memory=
    Returned (local,state) ->
  floating_raw_validb Binary32 raw=true /\ local id=Some (FloatingBinding (FloatBits Binary32 raw)).
Proof.
  intros iw cfg context fuel run id raw env memory local state E.
  unfold eval_instruction_in_context in E.
  destruct (check_execution_context iw context) as [[]| | | |];cbn [bind_execution lookup_bindings] in E;try discriminate.
  cbn [eval_floating_in] in E;unfold eval_floating in E;cbn [floating_operation_check floating_operation_operands] in E.
  destruct (floating_raw_validb Binary32 raw) eqn:Valid;cbn [andb runtime_arguments_check] in E;[|discriminate].
  cbn [eval_floating_payload bind_execution] in E.
  destruct (runtime_binding_check _ _ _);[|discriminate].
  cbn [bind_execution] in E;split;[reflexivity|].
  unfold bind_fresh in E;destruct (env id);[discriminate|].
  inversion E;subst;cbn;rewrite Nat.eqb_refl;reflexivity.
Qed.
Theorem prefix_float_constant : forall fuel iw cfg context instructions env memory rest local final id raw,
  eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (rest,(local,final)) ->
  In (FloatingInstruction id (FloatConstant Binary32 raw) []) instructions ->
  floating_raw_validb Binary32 raw=true /\ local id=Some (FloatingBinding (FloatBits Binary32 raw)).
Proof.
  intros fuel iw cfg context instructions env memory rest local final id raw Run Inside.
  eapply prefix_instruction_binds;[|exact Inside|exact Run].
  intros;eapply float_constant_step;eassumption.
Qed.

(** ** Executable lookups *)
Definition index_constant_of (id:nat) (instruction:structured_instruction) : option Z :=
  match instruction with
  | ScalarInstruction result op []=>if Nat.eqb result id then
      match scalar_instruction op,scalar_result op with Constant c,Index=>Some c | _,_=>None end else None
  | _=>None end.
Definition f32_constant_of (id:nat) (instruction:structured_instruction) : option Z :=
  match instruction with
  | FloatingInstruction result (FloatConstant Binary32 raw) []=>if Nat.eqb result id then Some raw else None
  | _=>None end.
(** The first top-level index constant binding [id]. *)
Fixpoint fma_index_constant (instructions:list structured_instruction) (id:nat) : option Z :=
  match instructions with
  | []=>None
  | instruction::following=>match index_constant_of id instruction with
    | Some c=>Some c | None=>fma_index_constant following id end end.
(** The first top-level FP32 constant binding [id]. *)
Fixpoint fma_f32_constant (instructions:list structured_instruction) (id:nat) : option Z :=
  match instructions with
  | []=>None
  | instruction::following=>match f32_constant_of id instruction with
    | Some raw=>Some raw | None=>fma_f32_constant following id end end.

Lemma index_constant_of_sound : forall id instruction c,index_constant_of id instruction=Some c ->
  exists op,instruction=ScalarInstruction id op [] /\ scalar_instruction op=Constant c /\ scalar_result op=Index.
Proof.
  intros id instruction c H;destruct instruction as [result op [|o os]| | | | | | | | | | |];
    unfold index_constant_of in H;try discriminate.
  destruct (Nat.eqb result id) eqn:E;[|discriminate];apply Nat.eqb_eq in E;subst.
  destruct (scalar_instruction op) eqn:O;try discriminate;destruct (scalar_result op) eqn:R;try discriminate.
  inversion H;subst;exists op;auto.
Qed.
Theorem fma_index_constant_sound : forall instructions id c,fma_index_constant instructions id=Some c ->
  exists op,In (ScalarInstruction id op []) instructions /\ scalar_instruction op=Constant c /\ scalar_result op=Index.
Proof.
  induction instructions as [|instruction following IH];intros id c H;cbn [fma_index_constant] in H;[discriminate|].
  destruct (index_constant_of id instruction) as [c'|] eqn:Of.
  - inversion H;subst;destruct (index_constant_of_sound _ _ _ Of) as [op [-> Facts]];exists op;split;[left|];auto.
  - destruct (IH _ _ H) as [op [Inside Facts]];exists op;split;[right|];auto.
Qed.
Lemma f32_constant_of_sound : forall id instruction raw,f32_constant_of id instruction=Some raw ->
  instruction=FloatingInstruction id (FloatConstant Binary32 raw) [].
Proof.
  intros id instruction raw H;destruct instruction as [| | | | | | | | | |result op [|o os]|];
    unfold f32_constant_of in H;try discriminate.
  all:destruct op;try discriminate;match goal with f:floating_format |- _=>destruct f end;try discriminate.
  destruct (Nat.eqb result id) eqn:E;[|discriminate];apply Nat.eqb_eq in E;inversion H;subst;reflexivity.
Qed.
Theorem fma_f32_constant_sound : forall instructions id raw,fma_f32_constant instructions id=Some raw ->
  In (FloatingInstruction id (FloatConstant Binary32 raw) []) instructions.
Proof.
  induction instructions as [|instruction following IH];intros id raw H;cbn [fma_f32_constant] in H;[discriminate|].
  destruct (f32_constant_of id instruction) as [r|] eqn:Of.
  - inversion H;subst;left;exact (f32_constant_of_sound _ _ _ Of).
  - right;apply IH,H.
Qed.
Corollary prefix_fma_index_constant : forall fuel iw cfg context instructions env memory rest local final id c,
  eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (rest,(local,final)) ->
  fma_index_constant instructions id=Some c ->
  0<=c<scalar_modulus iw Index /\ local id=Some (ScalarBinding (Bits Index c)).
Proof.
  intros fuel iw cfg context instructions env memory rest local final id c Run Find.
  destruct (fma_index_constant_sound _ _ _ Find) as [op [Inside [Op Result]]].
  eapply prefix_index_constant;eassumption.
Qed.
Corollary prefix_fma_f32_constant : forall fuel iw cfg context instructions env memory rest local final id raw,
  eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (rest,(local,final)) ->
  fma_f32_constant instructions id=Some raw ->
  floating_raw_validb Binary32 raw=true /\ local id=Some (FloatingBinding (FloatBits Binary32 raw)).
Proof. intros;eapply prefix_float_constant;[eassumption|apply fma_f32_constant_sound;assumption]. Qed.

(** ** Binding domains *)
Theorem argument_environment_domain : forall arguments id,
  argument_environment arguments id<>None -> In id (argument_ids arguments).
Proof.
  intros arguments id Bound;destruct (in_dec Nat.eq_dec id (argument_ids arguments)) as [I|N];[exact I|].
  exfalso;apply Bound,lookup_argument_absent,N.
Qed.
Theorem prefix_domain : forall fuel iw cfg context instructions env memory rest local final id,
  eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (rest,(local,final)) ->
  local id<>None -> env id<>None \/ In id (runtime_prefix_result_ids instructions).
Proof.
  intros fuel iw cfg context instructions env memory rest local final id Run Bound.
  destruct (in_dec Nat.eq_dec id (runtime_prefix_result_ids instructions)) as [I|N];[right;exact I|left].
  rewrite <-(actual_prefix_outside_results _ _ _ _ _ _ _ _ _ _ Run id N);exact Bound.
Qed.
