(** * Steps of one thread of the subgroup warp program *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeTypes RuntimeBinding Structured StructuredIR.
From Kcert.Spec.target Require Import Launch.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep AccessEvents Trace I32Subgroup.
From Kcert.Analyses Require Import execution.RegionComparison phases.PhaseRun phases.SegmentRun phases.SegmentFold phases.ScalarSteps
  warpexchange.CodeTransport warpexchange.WarpFill.
From Kcert.Forms Require Import row_scan_stage.StagedSteps warp_exchange.SubgroupBody.
Import ListNotations.
Open Scope Z_scope.

Local Notation index value:=(ScalarBinding (Bits Index value)).
Local Notation i32 value:=(ScalarBinding (Bits (Integer W32) value)).
Local Notation flag value:=(ScalarBinding (Bits (Integer W1) (flag_value value))).
Local Notation modulus:=(scalar_modulus Index64 Index).

(** ** Environments that extend a start *)
Definition wst_extends (start:runtime_environment) (known:list (nat*runtime_binding)) (env:runtime_environment) :=
  (forall id,~In id (map fst known) -> env id=start id) /\ (forall id value,In (id,value) known -> env id=Some value) /\
  forall id,In id (map fst known) -> start id=None.
Lemma wst_extends_refl : forall start,wst_extends start [] start.
Proof. intros start;split;[reflexivity|split;[intros id value []|intros id []]]. Qed.
Lemma wst_extends_old : forall start known env id value,wst_extends start known env -> start id=Some value -> env id=Some value.
Proof.
  intros start known env id value [Outside [_ Open]] Found;rewrite Outside;[exact Found|intros Member;rewrite (Open _ Member) in Found;discriminate].
Qed.
Lemma wst_extends_bind : forall start known env id value,wst_extends start known env -> ~In id (map fst known) -> start id=None ->
  exists next,bind_fresh env id value=Returned next /\ wst_extends start ((id,value)::known) next.
Proof.
  intros start known env id value [Outside [Known Fresh]] New Open;unfold bind_fresh;rewrite (Outside _ New),Open.
  eexists;split;[reflexivity|split;[|split]].
  - intros other Apart;cbn [map fst In] in Apart;destruct (Nat.eqb_spec other id) as [->|_];[destruct Apart;auto|apply Outside;tauto].
  - intros other found [Same|Member].
    + injection Same as <- <-;rewrite Nat.eqb_refl;reflexivity.
    + destruct (Nat.eqb_spec other id) as [->|_];[destruct New;apply in_map_iff;exists (id,found);auto|exact (Known _ _ Member)].
  - intros other [<-|Member];[exact Open|exact (Fresh _ Member)].
Qed.

(** ** Scalar values *)
Lemma wst_eval_normal : forall opcode x y z,0<=x<modulus -> 0<=y<modulus ->
  eval_binary_payload Index64 Index opcode (PayloadBits x) (PayloadBits y)=Returned (PayloadBits z) ->
  eval_scalar Index64 (index_binary opcode) [Bits Index x;Bits Index y]=Returned (Bits Index (normalize_bits Index64 Index z)).
Proof.
  intros opcode x y z X Y Eval;unfold eval_scalar.
  replace (validate_scalar_operation Index64 (index_binary opcode)) with true by (destruct opcode;reflexivity).
  replace (scalar_arguments_check Index64 (scalar_operands (index_binary opcode)) [Bits Index x;Bits Index y]) with true
    by (cbn [scalar_operands index_binary scalar_arguments_check];rewrite (value_wfb_index x X),(value_wfb_index y Y);reflexivity).
  change (eval_scalar_payload Index64 (index_binary opcode) [Bits Index x;Bits Index y]) with
    (eval_binary_payload Index64 Index opcode (PayloadBits x) (PayloadBits y));rewrite Eval;reflexivity.
Qed.
Lemma wst_eval_binary : forall opcode x y z,0<=x<modulus -> 0<=y<modulus ->
  eval_binary_payload Index64 Index opcode (PayloadBits x) (PayloadBits y)=Returned (PayloadBits z) -> 0<=z<modulus ->
  eval_scalar Index64 (index_binary opcode) [Bits Index x;Bits Index y]=Returned (Bits Index z).
Proof.
  intros opcode x y z X Y Eval Z;rewrite (wst_eval_normal _ _ _ _ X Y Eval);unfold normalize_bits;rewrite Z.mod_small by exact Z;reflexivity.
Qed.
Lemma wst_eval_divide : forall x y,0<=x<modulus -> 0<y<modulus -> eval_scalar Index64 (index_binary DivU) [Bits Index x;Bits Index y]=Returned (Bits Index (x/y)).
Proof.
  intros x y X Y;apply wst_eval_binary;[exact X|lia| |].
  - cbn [eval_binary_payload];rewrite (proj2 (Z.eqb_neq y 0)) by lia;reflexivity.
  - split;[apply Z.div_pos;lia|apply Z.le_lt_trans with x;[apply Z.div_le_upper_bound;nia|lia]].
Qed.
Lemma wst_eval_remainder : forall x y,0<=x<modulus -> 0<y<modulus -> eval_scalar Index64 (index_binary RemU) [Bits Index x;Bits Index y]=Returned (Bits Index (x mod y)).
Proof.
  intros x y X Y;apply wst_eval_binary;[exact X|lia| |].
  - cbn [eval_binary_payload];rewrite (proj2 (Z.eqb_neq y 0)) by lia;reflexivity.
  - pose proof (Z.mod_pos_bound x y ltac:(lia));lia.
Qed.
Lemma wst_eval_equal : forall x y,0<=x<modulus -> 0<=y<modulus ->
  eval_scalar Index64 wsb_index_equal [Bits Index x;Bits Index y]=Returned (Bits (Integer W1) (flag_value (x=?y))).
Proof.
  intros x y X Y;unfold eval_scalar,wsb_index_equal;cbn [scalar_operands scalar_arguments_check].
  rewrite (value_wfb_index x X),(value_wfb_index y Y);cbn;destruct (x=?y);reflexivity.
Qed.
Lemma wst_word_wf : forall x,0<=x<subgroup_i32_modulus -> value_wfb Index64 (Bits (Integer W32) x)=true.
Proof. intros x Range;apply ct_wf;exact Range. Qed.
Lemma wst_eval_word_add : forall x y,0<=x<subgroup_i32_modulus -> 0<=y<subgroup_i32_modulus ->
  eval_scalar Index64 (wsb_word Add) [Bits (Integer W32) x;Bits (Integer W32) y]=Returned (Bits (Integer W32) (subgroup_i32_add x y)).
Proof.
  intros x y X Y;unfold eval_scalar,wsb_word;cbn [scalar_operands scalar_arguments_check].
  rewrite (wst_word_wf x X),(wst_word_wf y Y);reflexivity.
Qed.
Lemma wst_eval_word : forall x,0<=x<subgroup_i32_modulus -> eval_scalar Index64 (wf_constant x) []=Returned (Bits (Integer W32) x).
Proof.
  intros x Range;unfold eval_scalar,validate_scalar_operation,literal_check,wf_constant;cbn [scalar_instruction scalar_operands scalar_result scalar_properties].
  rewrite (wst_word_wf x Range);cbn;unfold make_bits,normalize_bits;rewrite Z.mod_small by exact Range;reflexivity.
Qed.

Section Steps.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis checked:check_execution_context Index64 context=Returned tt.
Variable memory:byte_memory.
Local Notation run expected types code env steps after:=(code_run Index64 cfg context expected types code env memory steps after memory).

Lemma wst_scalar : forall expected types start known env id operation operands arguments value,
  wst_extends start known env -> ~In id (map fst known) -> start id=None ->
  lookup_scalars env operands=Returned arguments -> eval_scalar Index64 operation arguments=Returned value ->
  exists next,run expected types [ScalarInstruction id operation operands] env [None] next /\ wst_extends start ((id,ScalarBinding value)::known) next.
Proof.
  intros expected types start known env id operation operands arguments value Extends New Open Lookup Eval.
  destruct (wst_extends_bind _ _ _ _ (ScalarBinding value) Extends New Open) as [next [Bind Next]];exists next;split;[|exact Next].
  apply code_run_single;intros rest;eapply segment_scalar;[exact checked|exact Lookup|exact Eval|exact Bind].
Qed.

(** Sums and products of known indices. *)
Lemma wst_chain : forall code expected types known env,wsb_chainb known code=true -> NoDup (flat_map ct_defines code) ->
  (forall id,In id (flat_map ct_defines code) -> env id=None) -> (forall id,In id known -> exists value,env id=Some (index value) /\ 0<=value<modulus) ->
  exists steps after,run expected types code env steps after /\ run_events steps=[] /\ forall id,~In id (flat_map ct_defines code) -> after id=env id.
Proof.
  induction code as [|instruction code IH];intros expected types known env Chain Distinct Open Known.
  { exists [],env;split;[apply code_run_nil|split;reflexivity]. }
  cbn [wsb_chainb] in Chain;destruct instruction as [id operation operands| | | | | | | | | | |];try discriminate.
  destruct operands as [|a [|b [|]]];try discriminate.
  repeat (apply Bool.andb_true_iff in Chain as [Chain ?]);rename H into Rest,H0 into B,H1 into A;apply ct_memb_spec in A,B.
  destruct (Known _ A) as [x [Ax X]],(Known _ B) as [y [By Y]].
  cbn [flat_map ct_defines app] in Distinct,Open;apply NoDup_cons_iff in Distinct as [New Distinct].
  assert (Value:exists z,eval_scalar Index64 operation [Bits Index x;Bits Index y]=Returned (Bits Index z) /\ 0<=z<modulus).
  { apply Bool.orb_true_iff in Chain as [Same|Same];apply scalar_operation_eqb_spec in Same;subst operation;
      (eexists;split;[apply wst_eval_normal;[exact X|exact Y|reflexivity]|apply Z.mod_pos_bound;reflexivity]). }
  destruct Value as [z [Eval Z]].
  destruct (wst_scalar expected types env [] env id operation [a;b] _ _ (wst_extends_refl env) (fun x=>x) (Open _ (or_introl eq_refl))
    (lookup_scalars_two _ _ _ _ _ Ax By) Eval) as [next [Run [Outside [Bound _]]]].
  assert (Frame:forall other,other<>id -> next other=env other) by (intros other Apart;apply Outside;cbn;intuition congruence).
  destruct (IH expected types (id::known) next Rest Distinct) as [steps [after [Code [Silent Frame']]]].
  - intros other Member;rewrite Frame;[exact (Open _ (or_intror Member))|intros ->;exact (New Member)].
  - intros other [<-|Member];[exists z;split;[apply Bound;left;reflexivity|exact Z]|].
    destruct (Known _ Member) as [value [Found Range]];exists value;split;[rewrite Frame;[exact Found|]|exact Range].
    intros ->;rewrite (Open _ (or_introl eq_refl)) in Found;discriminate.
  - exists ([None]++steps),after;split;[eapply code_run_app with (first:=[_]);[exact Run|exact Code]|split;[exact Silent|]].
    intros other Apart;cbn [flat_map ct_defines app In] in Apart;rewrite Frame' by tauto;apply Frame;intros ->;apply Apart;left;reflexivity.
Qed.
End Steps.
