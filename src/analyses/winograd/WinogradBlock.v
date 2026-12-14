(** * Positional straight-line blocks (#466).

    A block is a constant program of scalar, floating and load instructions
    whose operands are either inputs (identities bound before the block) or
    earlier results, named by position. [wb_instructions inputs results prog]
    prints it with the given input and result identities.

    [wb_execution]: a successful execution of a body whose erasure is the
    printed block leaves memory unchanged, keeps every earlier binding, and
    binds the result of position [k] to [wb_eval] at [k], a total evaluation
    of the program on the input bindings: scalar values depend on the opcode
    and the result type only, floating values are the strict payloads, and a
    load is the successful load result (whose success equation
    [wb_execution] also returns). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeStructured
 StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps RuntimeMemory.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceIteration.
Import ListNotations.
Open Scope nat_scope.

Inductive wb_operand := WbIn (position:nat) | WbRes (position:nat).
Inductive wb_instr :=
  | WbScalar (operation:scalar_operation) (operands:list wb_operand)
  | WbFloat (operation:floating_operation) (operands:list wb_operand)
  | WbLoad (view:nat) (index:wb_operand).

Definition wb_name (inputs results:list nat) o := match o with WbIn k=>nth k inputs 0 | WbRes k=>nth k results 0 end.
Definition wb_instruction inputs results (result:nat) i := match i with
  | WbScalar op os=>ScalarInstruction result op (map (wb_name inputs results) os)
  | WbFloat op os=>FloatingInstruction result op (map (wb_name inputs results) os)
  | WbLoad v o=>LoadInstruction result (nth v inputs 0) [wb_name inputs results o] end.
Fixpoint wb_instructions_at inputs results (k:nat) prog := match prog with
  | []=>[]
  | i::rest=>wb_instruction inputs results (nth k results 0) i::wb_instructions_at inputs results (S k) rest end.
Definition wb_instructions inputs results prog := wb_instructions_at inputs results 0 prog.

(** ** Well-formedness: operands name inputs in range or earlier results; the operations are
    strict (no declared hardware arithmetic). *)
Definition wb_operandb (inputs position:nat) o := match o with WbIn k=>Nat.ltb k inputs | WbRes k=>Nat.ltb k position end.
Definition wb_float_strictb (op:floating_operation) := negb (floating_operation_hardware op).
Definition wb_instrb inputs position i := match i with
  | WbScalar op os=>forallb (wb_operandb inputs position) os
  | WbFloat op os=>wb_float_strictb op && forallb (wb_operandb inputs position) os
  | WbLoad v o=>Nat.ltb v inputs && wb_operandb inputs position o end.
Fixpoint wb_wellformed_at inputs (position:nat) prog := match prog with
  | []=>true | i::rest=>wb_instrb inputs position i && wb_wellformed_at inputs (S position) rest end.
Definition wb_wellformed inputs prog := wb_wellformed_at inputs 0 prog.

(** ** Total values *)
Definition wb_default := ScalarBinding (Poison Index).
Definition wb_get (ins vals:list runtime_binding) o :=
  match o with WbIn k=>nth k ins wb_default | WbRes k=>nth k vals wb_default end.
Fixpoint wb_scalars (args:list runtime_binding) : option (list scalar_value) := match args with
  | []=>Some []
  | ScalarBinding v::rest=>match wb_scalars rest with Some vs=>Some (v::vs) | None=>None end
  | _::_=>None end.
Definition wb_binary_supportedb (code:binary_opcode) :=
  match code with Add | Sub | Mul | DivU | RemU | And=>true | _=>false end.
Definition wb_binary code (a b:Z) : Z :=
  match code with Add=>a+b | Sub=>a-b | Mul=>a*b | DivU=>a/b | RemU=>a mod b | And=>Z.land a b | _=>0 end%Z.
Definition wb_scalar_generic iw op vs :=
  match eval_scalar_payload iw op vs with Returned p=>ScalarBinding (pack_scalar iw (scalar_result op) p) | _=>wb_default end.
Definition wb_scalar_total iw (op:scalar_operation) (args:list runtime_binding) : runtime_binding :=
  match wb_scalars args with
  | Some vs=>match scalar_instruction op,vs with
    | Binary code,[Bits _ a;Bits _ b]=>
        if wb_binary_supportedb code then ScalarBinding (make_bits iw (scalar_result op) (wb_binary code a b))
        else wb_scalar_generic iw op vs
    | Compare p,[Bits t a;Bits _ b]=>
        ScalarBinding (make_bits iw (scalar_result op) (if compare_bits iw t p a b then 1 else 0)%Z)
    | _,_=>wb_scalar_generic iw op vs end
  | None=>wb_default end.
Definition wb_float_generic iw op args :=
  match eval_floating_payload iw op args with Returned v=>v | _=>wb_default end.
Definition wb_float_total iw (op:floating_operation) (args:list runtime_binding) : runtime_binding :=
  match op,args with
  | FloatBinary f m code,[FloatingBinding (FloatBits _ x);FloatingBinding (FloatBits _ y)]=>
      FloatingBinding (FloatBits f (match floating_compute_binary f m code x y with Some r=>r | None=>0%Z end))
  | FloatFMA f m,[FloatingBinding (FloatBits _ x);FloatingBinding (FloatBits _ y);FloatingBinding (FloatBits _ z)]=>
      FloatingBinding (FloatBits f (match floating_compute_fma f m x y z with Some r=>r | None=>0%Z end))
  | FloatSelect _,[ScalarBinding (Bits _ c);yes;no]=>if (c=?0)%Z then no else yes
  | _,_=>wb_float_generic iw op args end.
Definition wb_load_total cfg context memory (view index:runtime_binding) : runtime_binding :=
  match view,index with
  | FloatingMemrefBinding Binary32 v,ScalarBinding (Bits Index i)=>
      FloatingBinding (FloatBits Binary32 (tc_load_word cfg context memory v i))
  | _,ScalarBinding s=>match eval_runtime_memref_load Index64 cfg (execution_access_context context) memory view [s] with
      | Returned v=>v | _=>wb_default end
  | _,_=>wb_default end.
Definition wb_total cfg context memory ins vals i := match i with
  | WbScalar op os=>wb_scalar_total Index64 op (map (wb_get ins vals) os)
  | WbFloat op os=>wb_float_total Index64 op (map (wb_get ins vals) os)
  | WbLoad v o=>wb_load_total cfg context memory (nth v ins wb_default) (wb_get ins vals o) end.
Fixpoint wb_eval_from cfg context memory ins vals prog := match prog with
  | []=>vals
  | i::rest=>wb_eval_from cfg context memory ins (vals++[wb_total cfg context memory ins vals i]) rest end.
Definition wb_eval cfg context memory ins prog := wb_eval_from cfg context memory ins [] prog.

(** A successful load at position [k]. *)
Definition wb_load_ok cfg context memory ins vals i value := match i with
  | WbLoad v o=>exists s,wb_get ins vals o=ScalarBinding s /\
      eval_runtime_memref_load Index64 cfg (execution_access_context context) memory (nth v ins wb_default) [s]=Returned value
  | _=>True end.

(** ** Inversion of one successful operation *)
Lemma wb_scalars_map : forall vs,wb_scalars (map ScalarBinding vs)=Some vs.
Proof. induction vs as [|v vs IH];cbn;[reflexivity|rewrite IH;reflexivity]. Qed.

Lemma wb_scalar_inversion : forall iw op actual vs value,
  scalar_instruction actual=scalar_instruction op -> scalar_result actual=scalar_result op ->
  eval_scalar iw actual vs=Returned value ->
  ScalarBinding value=wb_scalar_total iw op (map ScalarBinding vs).
Proof.
  intros iw op actual vs value I R Run.
  destruct (tc_eval_scalar_payload _ _ _ _ Run) as [payload [Payload Value]].
  assert (Generic:wb_scalar_generic iw op vs=ScalarBinding value).
  { unfold wb_scalar_generic,eval_scalar_payload in *;rewrite <-I,<-R,Payload,Value;reflexivity. }
  unfold wb_scalar_total;rewrite wb_scalars_map.
  unfold eval_scalar_payload in Payload;rewrite I in Payload.
  destruct (scalar_instruction op) as [z|code|p|cast| |name];try (symmetry;exact Generic);
  destruct vs as [|[ta a|ta] [|[tb b|tb] [|]]];try (symmetry;exact Generic).
  - destruct (wb_binary_supportedb code) eqn:Supported;[|symmetry;exact Generic].
    cbn [payload_of] in Payload;unfold eval_binary_payload in Payload.
    rewrite Value,R;destruct code;cbn in Supported;try discriminate;
      try (destruct (b=?0)%Z;[discriminate|]);injection Payload as <-;reflexivity.
  - cbn [payload_of value_type eval_compare_payload] in Payload;injection Payload as <-;rewrite Value,R;reflexivity.
Qed.

Lemma wb_float_inversion : forall hw iw op args value,
  floating_operation_hardware op=false ->
  eval_floating_in hw iw op args=Returned value -> value=wb_float_total iw op args.
Proof.
  intros hw iw op args value Strict Run.
  assert (Payload:eval_floating_payload iw op args=Returned value).
  { unfold eval_floating_in in Run;destruct op;try (cbn in Strict;discriminate);unfold eval_floating in Run;
    destruct (_ && _);try discriminate;
    destruct (eval_floating_payload iw _ args) as [v|r| |r|r];cbn [bind_execution] in Run;try discriminate;
    destruct (runtime_binding_check _ _ v);try discriminate;injection Run as <-;reflexivity. }
  assert (Generic:wb_float_generic iw op args=value) by (unfold wb_float_generic;rewrite Payload;reflexivity).
  unfold wb_float_total.
  destruct op;try (symmetry;exact Generic).
  - (* binary *)
    destruct args as [|a [|b [|c rest]]];try (symmetry;exact Generic);
    destruct a as [?|?|[f1 x|f1]|? ?];try (symmetry;exact Generic);
    destruct b as [?|?|[f2 y|f2]|? ?];try (symmetry;exact Generic).
    cbn [eval_floating_payload] in Payload;unfold floating_raw_outcome in Payload.
    destruct (floating_compute_binary _ _ _ x y);[injection Payload as <-;reflexivity|discriminate].
  - (* fma *)
    destruct args as [|a [|b [|c [|e rest]]]];try (symmetry;exact Generic);
    destruct a as [?|?|[f1 x|f1]|? ?];try (symmetry;exact Generic);
    destruct b as [?|?|[f2 y|f2]|? ?];try (symmetry;exact Generic);
    destruct c as [?|?|[f3 z|f3]|? ?];try (symmetry;exact Generic).
    cbn [eval_floating_payload] in Payload;unfold floating_raw_outcome in Payload.
    destruct (floating_compute_fma _ _ x y z);[injection Payload as <-;reflexivity|discriminate].
  - (* select *)
    destruct args as [|a [|b [|c [|e rest]]]];try (symmetry;exact Generic);
    destruct a as [[t cnd|t]|?|?|? ?];try (symmetry;exact Generic).
Qed.

(** ** Execution of a block *)
Lemma wb_lookup_scalars : forall env ids vs,lookup_scalars env ids=Returned vs ->
  map (fun id=>env id) ids=map (fun v=>Some (ScalarBinding v)) vs.
Proof.
  intros env ids;induction ids as [|id rest IH];intros vs L;cbn in L.
  - injection L as <-;reflexivity.
  - destruct (env id) as [[v|v| | ]|] eqn:E;try discriminate.
    destruct (lookup_scalars env rest) as [tail|r| |r|r] eqn:T;cbn [bind_execution] in L;try discriminate.
    injection L as <-;cbn;rewrite E,(IH tail eq_refl);reflexivity.
Qed.
Lemma wb_lookup_bindings : forall env ids vs,lookup_bindings env ids=Returned vs ->
  map (fun id=>env id) ids=map Some vs.
Proof.
  intros env ids;induction ids as [|id rest IH];intros vs L;cbn in L.
  - injection L as <-;reflexivity.
  - destruct (env id) as [v|] eqn:E;try discriminate.
    destruct (lookup_bindings env rest) as [tail|r| |r|r] eqn:T;cbn [bind_execution] in L;try discriminate.
    injection L as <-;cbn;rewrite E,(IH tail eq_refl);reflexivity.
Qed.
Lemma wb_map_some : forall (A:Type) (xs ys:list A),map Some xs=map Some ys -> xs=ys.
Proof.
  intros A xs;induction xs as [|x xs IH];intros [|y ys] E;cbn in E;try discriminate;[reflexivity|].
  injection E as -> E;f_equal;apply IH,E.
Qed.

Lemma wb_eval_from_extends : forall cfg context memory ins prog acc,
  exists suffix,wb_eval_from cfg context memory ins acc prog=acc++suffix.
Proof.
  intros cfg context memory ins prog;induction prog as [|i rest IH];intros acc;cbn [wb_eval_from].
  - exists [];rewrite app_nil_r;reflexivity.
  - destruct (IH (acc++[wb_total cfg context memory ins acc i])) as [suffix E];rewrite E.
    exists (wb_total cfg context memory ins acc i::suffix);rewrite <-app_assoc;reflexivity.
Qed.

Section Block.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Variable inputs:list nat.
Variable ins:list runtime_binding.
Variable results:list nat.

(** The environment at position [k]: the inputs and the first [k] results are bound to their values. *)
Definition wb_state (env:runtime_environment) (vals:list runtime_binding) :=
  (forall k,k<List.length inputs -> env (nth k inputs 0)=Some (nth k ins wb_default)) /\
  (forall k,k<List.length vals -> env (nth k results 0)=Some (nth k vals wb_default)).

Hypothesis Lengths:List.length ins=List.length inputs.
Hypothesis Separate:forall k j,k<List.length inputs -> nth k inputs 0<>nth j results 0 \/ List.length results<=j.

Lemma wb_operand_value : forall env vals o,wb_state env vals -> wb_operandb (List.length inputs) (List.length vals) o=true ->
  env (wb_name inputs results o)=Some (wb_get ins vals o).
Proof.
  intros env vals [|k] [In Res] B;cbn in B|-*;apply Nat.ltb_lt in B;[apply In|apply Res];exact B.
Qed.
Lemma wb_operand_values : forall env vals os,wb_state env vals ->
  forallb (wb_operandb (List.length inputs) (List.length vals)) os=true ->
  map (fun id=>env id) (map (wb_name inputs results) os)=map Some (map (wb_get ins vals) os).
Proof.
  intros env vals os S B;induction os as [|o rest IH];cbn in B|-*;[reflexivity|].
  apply andb_prop in B as [B1 B2];rewrite (wb_operand_value _ _ _ S B1),(IH B2);reflexivity.
Qed.

Lemma wb_state_step : forall env vals value next,List.length vals<List.length results ->
  wb_state env vals -> bind_fresh env (nth (List.length vals) results 0) value=Returned next ->
  wb_state next (vals++[value]) /\ tc_keeps env next.
Proof.
  intros env vals value next Room [In Res] B.
  pose proof (tc_fresh _ _ _ _ B) as Fresh;pose proof (tc_keeps_fresh _ _ _ _ B) as Keep.
  split;[split|exact Keep].
  - intros k K;apply Keep,In,K.
  - intros k K;rewrite length_app in K;cbn in K.
    destruct (Nat.eq_dec k (List.length vals)) as [->|Other].
    + rewrite app_nth2,Nat.sub_diag by lia;exact Fresh.
    + rewrite app_nth1 by lia;apply Keep,Res;lia.
Qed.

Theorem wb_execution_at : forall prog body vals fuel env memory remaining local final,
  wb_wellformed_at (List.length inputs) (List.length vals) prog=true ->
  List.length vals+List.length prog=List.length results ->
  map tc_erase body=wb_instructions_at inputs results (List.length vals) prog ->
  wb_state env vals ->
  eval_instruction_prefix fuel Index64 cfg context body env memory=Returned (remaining,(local,final)) ->
  final=memory /\ tc_keeps env local /\
  wb_state local (wb_eval_from cfg context memory ins vals prog) /\
  List.length (wb_eval_from cfg context memory ins vals prog)=List.length results /\
  forall k,List.length vals<=k<List.length results ->
    wb_load_ok cfg context memory ins (firstn k (wb_eval_from cfg context memory ins vals prog))
      (nth (k-List.length vals) prog (WbLoad 0 (WbIn 0))) (nth k (wb_eval_from cfg context memory ins vals prog) wb_default).
Proof.
  induction prog as [|i rest IH];intros body vals fuel env memory remaining local final Well Length Erase State Run.
  - destruct body;[|discriminate].
    cbn in Run;injection Run as <- <- <-.
    cbn [wb_eval_from];split;[reflexivity|split;[intros id b K;exact K|split;[exact State|split;[cbn in Length;lia|]]]].
    intros k K;cbn in Length;lia.
  - destruct body as [|actual body];[discriminate|].
    cbn [map wb_instructions_at] in Erase;injection Erase as Head Tail.
    cbn [wb_wellformed_at] in Well;apply andb_prop in Well as [WellI WellRest].
    cbn [List.length] in Length.
    cbn [eval_instruction_prefix] in Run;rewrite Context in Run;cbn [bind_execution] in Run.
    destruct fuel as [|fuel];[discriminate|].
    destruct (eval_instruction_in_context Index64 cfg context fuel (eval_region_in_context fuel Index64 cfg context) actual env memory)
      as [[mid state]|r| |r|r] eqn:Step;cbn [bind_execution] in Run;try discriminate.
    set (value:=wb_total cfg context memory ins vals i).
    assert (Room:List.length vals<List.length results) by lia.
    assert (StepFacts:state=memory /\ bind_fresh env (nth (List.length vals) results 0) value=Returned mid /\
      wb_load_ok cfg context memory ins vals i value).
    { destruct i as [op os|op os|v o];cbn [wb_instruction] in Head;cbn [wb_instrb] in WellI.
      - destruct (tc_erase_scalar_inv _ _ _ _ Head) as [actual_op [-> [Ii R]]].
        destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context Step) as [vs [v [L [V [B ->]]]]].
        pose proof (wb_lookup_scalars _ _ _ L) as Ls.
        rewrite (wb_operand_values _ _ _ State WellI) in Ls.
        assert (Args:map (wb_get ins vals) os=map ScalarBinding vs).
        { apply wb_map_some;rewrite map_map in Ls;rewrite !map_map;exact Ls. }
        split;[reflexivity|split;[|exact I]].
        unfold value;cbn [wb_total];rewrite Args,<-(wb_scalar_inversion _ _ _ _ _ Ii R V);exact B.
      - apply andb_prop in WellI as [StrictB WellO].
        apply tc_erase_floating_inv in Head;subst actual.
        destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context Step) as [bs [v [L [V [B ->]]]]].
        pose proof (wb_lookup_bindings _ _ _ L) as Ls.
        rewrite (wb_operand_values _ _ _ State WellO) in Ls.
        apply wb_map_some in Ls.
        unfold wb_float_strictb in StrictB;apply negb_true_iff in StrictB.
        split;[reflexivity|split;[|exact I]].
        unfold value;cbn [wb_total];rewrite Ls,<-(wb_float_inversion _ _ _ _ _ StrictB V);exact B.
      - apply andb_prop in WellI as [Vb Ob];apply Nat.ltb_lt in Vb.
        apply tc_erase_load_inv in Head;subst actual.
        destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context Step) as [d [vs [lv [D [L [Load [B ->]]]]]]].
        destruct State as [In Res].
        unfold lookup_runtime_view in D;rewrite (In v Vb) in D.
        pose proof (wb_lookup_scalars _ _ _ L) as Ls;cbn [map] in Ls.
        rewrite (wb_operand_value _ _ _ (conj In Res) Ob) in Ls.
        destruct vs as [|s [|]];cbn in Ls;try discriminate;injection Ls as Ls.
        assert (View:nth v ins wb_default=d).
        { destruct (nth v ins wb_default);cbn in D;try discriminate;injection D as <-;reflexivity. }
        assert (Value:value=lv).
        { unfold value;cbn [wb_total];rewrite Ls,View;unfold wb_load_total.
          destruct d as [sv|md|fv|[] md];try (rewrite Load;reflexivity);
          destruct s as [[] i|t];try (rewrite Load;reflexivity);
          destruct (tc_floating_load_word cfg context memory md i lv Load) as [-> _];reflexivity. }
        split;[reflexivity|split;[rewrite Value;exact B|]].
        unfold wb_load_ok;exists s;split;[exact Ls|rewrite View,Value;exact Load]. }
    destruct StepFacts as [-> [Bind Ok]].
    destruct (wb_state_step _ _ _ _ Room State Bind) as [State' Keep1].
    assert (Length':List.length (vals++[value])+List.length rest=List.length results) by (rewrite length_app;cbn;lia).
    assert (Well':wb_wellformed_at (List.length inputs) (List.length (vals++[value])) rest=true)
      by (rewrite length_app;cbn;rewrite Nat.add_1_r;exact WellRest).
    assert (Erase':map tc_erase body=wb_instructions_at inputs results (List.length (vals++[value])) rest)
      by (rewrite length_app;cbn;rewrite Nat.add_1_r;exact Tail).
    destruct (IH body (vals++[value]) fuel mid memory remaining local final Well' Length' Erase' State' Run)
      as [Final [Keep2 [StateF [LengthF Loads]]]].
    cbn [wb_eval_from];fold value.
    split;[exact Final|split;[intros id b K;apply Keep2,Keep1,K|split;[exact StateF|split;[exact LengthF|]]]].
    intros k K.
    destruct (Nat.eq_dec k (List.length vals)) as [->|Other].
    + rewrite Nat.sub_diag;cbn [nth].
      destruct (wb_eval_from_extends cfg context memory ins rest (vals++[value])) as [suffix Ext].
      rewrite Ext,<-app_assoc,firstn_app,firstn_all,Nat.sub_diag;cbn [firstn];rewrite app_nil_r.
      rewrite app_nth2,Nat.sub_diag by lia;cbn [nth app];exact Ok.
    + replace (k-List.length vals) with (S (k-List.length (vals++[value]))) by (rewrite length_app;cbn;lia).
      cbn [nth];apply Loads;rewrite length_app;cbn;lia.
Qed.

Theorem wb_execution : forall prog body fuel env memory remaining local final,
  wb_wellformed (List.length inputs) prog=true ->
  List.length prog=List.length results ->
  map tc_erase body=wb_instructions inputs results prog ->
  (forall k,k<List.length inputs -> env (nth k inputs 0)=Some (nth k ins wb_default)) ->
  eval_instruction_prefix fuel Index64 cfg context body env memory=Returned (remaining,(local,final)) ->
  final=memory /\ tc_keeps env local /\
  (forall k,k<List.length results -> local (nth k results 0)=Some (nth k (wb_eval cfg context memory ins prog) wb_default)) /\
  forall k,k<List.length results ->
    wb_load_ok cfg context memory ins (firstn k (wb_eval cfg context memory ins prog))
      (nth k prog (WbLoad 0 (WbIn 0))) (nth k (wb_eval cfg context memory ins prog) wb_default).
Proof.
  intros prog body fuel env memory remaining local final Well Length Erase Inputs Run.
  assert (State:wb_state env []) by (split;[exact Inputs|cbn;lia]).
  destruct (wb_execution_at prog body [] fuel env memory remaining local final Well ltac:(cbn;lia) Erase State Run)
    as [Final [Keep [[_ Res] [LengthF Loads]]]].
  unfold wb_eval;split;[exact Final|split;[exact Keep|split]].
  - intros k K;apply Res;rewrite LengthF;exact K.
  - intros k K;pose proof (Loads k ltac:(cbn;lia)) as L;rewrite Nat.sub_0_r in L;exact L.
Qed.
End Block.

(** ** Evaluation against an expected value list, one position at a time *)
Lemma wb_firstn_snoc : forall (A:Type) (l:list A) n d,n<List.length l -> firstn (S n) l=firstn n l++[nth n l d].
Proof.
  intros A l;induction l as [|x l IH];intros n d L;cbn in L;[lia|].
  destruct n as [|n];[reflexivity|].
  change (firstn (S (S n)) (x::l)) with (x::firstn (S n) l).
  rewrite (IH n d ltac:(lia));reflexivity.
Qed.
Theorem wb_eval_spec : forall cfg context memory ins prog expected,
  List.length expected=List.length prog ->
  (forall k,k<List.length prog ->
    wb_total cfg context memory ins (firstn k expected) (nth k prog (WbLoad 0 (WbIn 0)))=nth k expected wb_default) ->
  wb_eval cfg context memory ins prog=expected.
Proof.
  intros cfg context memory ins prog expected Len Steps.
  assert (G:forall p m,m+List.length p=List.length expected ->
    (forall k,k<List.length p -> wb_total cfg context memory ins (firstn (m+k) expected)
      (nth k p (WbLoad 0 (WbIn 0)))=nth (m+k) expected wb_default) ->
    wb_eval_from cfg context memory ins (firstn m expected) p=expected).
  { induction p as [|i p IH];intros m L Sp;cbn [wb_eval_from].
    - cbn in L;rewrite Nat.add_0_r in L;rewrite L,firstn_all;reflexivity.
    - cbn in L.
      pose proof (Sp 0 ltac:(cbn;lia)) as S0;rewrite Nat.add_0_r in S0;cbn [nth] in S0.
      rewrite S0,<-wb_firstn_snoc by lia.
      apply IH;[lia|].
      intros k K;replace (S m+k) with (m+S k) by lia;apply (Sp (S k));cbn;lia. }
  unfold wb_eval;apply (G prog 0);[lia|intros k K;exact (Steps k K)].
Qed.

(** A successful pure prefix of scalar instructions is the same successful instruction prefix. *)
Definition wb_scalar_instrb (i:structured_instruction) := match i with ScalarInstruction _ _ _=>true | _=>false end.
Theorem wb_pure_prefix : forall cfg context prefix env local memory,
  check_execution_context Index64 context=Returned tt -> forallb wb_scalar_instrb prefix=true ->
  Kcert.Analyses.prefix.PurePrefix.eval_pure_prefix Index64 context prefix env=Returned local ->
  eval_instruction_prefix (List.length prefix) Index64 cfg context prefix env memory=Returned (0,(local,memory)).
Proof.
  intros cfg context prefix;induction prefix as [|i rest IH];intros env local memory Context Scalar Run.
  - cbn in Run|-*;injection Run as <-;reflexivity.
  - cbn [forallb] in Scalar;apply andb_prop in Scalar as [Si Sr].
    destruct i as [r op os| | | | | | | | | | |];cbn in Si;try discriminate.
    cbn [Kcert.Analyses.prefix.PurePrefix.eval_pure_prefix] in Run.
    destruct (Kcert.Analyses.prefix.PurePrefix.eval_pure_instruction Index64 context (ScalarInstruction r op os) env)
      as [mid|x| |x|x] eqn:E;cbn [bind_execution] in Run;try discriminate.
    assert (Step:eval_instruction_in_context Index64 cfg context (List.length rest)
      (eval_region_in_context (List.length rest) Index64 cfg context) (ScalarInstruction r op os) env memory=Returned (mid,memory)).
    { unfold Kcert.Analyses.prefix.PurePrefix.eval_pure_instruction in E;unfold eval_instruction_in_context.
      rewrite Context in E|-*;cbn [bind_execution] in E|-*.
      destruct (lookup_scalars env os) as [args|x| |x|x];cbn [bind_execution] in E|-*;try discriminate.
      destruct (eval_scalar Index64 op args) as [v|x| |x|x];cbn [bind_execution] in E|-*;try discriminate.
      rewrite E;reflexivity. }
    cbn [List.length eval_instruction_prefix];rewrite Context;cbn [bind_execution].
    rewrite Step;cbn [bind_execution].
    apply IH;assumption.
Qed.
