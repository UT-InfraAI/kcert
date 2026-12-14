(** * Generic source-run facts for the RNN layer source (M10).

    Instruction inversions over successful sequential runs
    ([eval_region_in_context]), word loads and stores through flat FP32
    views ([view_at], phases/WordMemory), counted loops without carried values
    that preserve an invariant indexed by the induction variable, and
    straight-line floating bodies, whose values are those of [rs_eval]
    (RnnStep.v) on the bindings they read. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes RuntimeMemory
 Structured RuntimeStructured StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref AddressBinding LaunchContext AccessEvents OrderedTileGemm.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Analyses.software Require Import FloatingSoftwareExecution.
From Kcert.Analyses.integer Require Import SubgroupSourceExecution.
From Kcert.Analyses.execution Require Import StructuredBodyCorrespondence.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceSteps Tf32SourceIteration.
From Kcert.Analyses.phases Require Import ViewAccess WordMemory.
From Kcert.Analyses.grid Require Import RnnStep.
Import ListNotations.
Open Scope Z_scope.

(** ** Words *)

Definition rs_valid (w:Z) := 0<=w<2^32.
Lemma rs_valid_raw : forall w,rs_valid w <-> floating_raw_valid Binary32 w.
Proof. intros w;unfold rs_valid,floating_raw_valid;change (floating_capacity Binary32) with (2^32);lia. Qed.
Lemma rs_fma_valid : forall a b c,rs_valid (gt_fma_word a b c).
Proof.
  intros a b c;apply rs_valid_raw;unfold gt_fma_word.
  destruct (floating_compute_fma Binary32 NearestEven a b c) eqn:E;[eapply floating_compute_fma_valid;exact E|].
  unfold floating_raw_valid;cbn;lia.
Qed.
Lemma rs_add_valid : forall a b,rs_valid (gt_binary_word ComputeAdd a b).
Proof.
  intros a b;apply rs_valid_raw;unfold gt_binary_word.
  destruct (floating_compute_binary Binary32 NearestEven ComputeAdd a b) eqn:E;[eapply floating_compute_binary_valid;exact E|].
  unfold floating_raw_valid;cbn;lia.
Qed.
Lemma rs_zero_valid : rs_valid 0.
Proof. unfold rs_valid;lia. Qed.

(** The FP32 FMA and addition on word bindings. *)
Lemma rs_fma_eval : forall hw a b c value,rs_valid a -> rs_valid b -> rs_valid c ->
  eval_floating_in hw Index64 (FloatFMA Binary32 NearestEven) [rs_word_binding a;rs_word_binding b;rs_word_binding c]=Returned value ->
  value=rs_word_binding (gt_fma_word a b c).
Proof.
  intros hw a b c value Va Vb Vc V;floating_in_reduce_in V;apply rs_valid_raw in Va,Vb,Vc.
  destruct (floating_compute_fma_total Binary32 NearestEven _ _ _ Va Vb Vc) as [result Computed].
  unfold rs_word_binding in V;rewrite (eval_floating_fma_bits Index64 Binary32 NearestEven _ _ _ result Va Vb Vc Computed) in V.
  injection V as <-;unfold rs_word_binding,gt_fma_word;rewrite Computed;reflexivity.
Qed.
Lemma rs_add_eval : forall hw a b value,rs_valid a -> rs_valid b ->
  eval_floating_in hw Index64 (FloatBinary Binary32 NearestEven ComputeAdd) [rs_word_binding a;rs_word_binding b]=Returned value ->
  value=rs_word_binding (gt_binary_word ComputeAdd a b).
Proof.
  intros hw a b value Va Vb V;floating_in_reduce_in V;apply rs_valid_raw in Va,Vb.
  destruct (floating_compute_binary_total Binary32 NearestEven ComputeAdd _ _ Va Vb) as [result Computed].
  unfold rs_word_binding in V;rewrite (eval_floating_binary_bits Index64 Binary32 NearestEven ComputeAdd _ _ result Va Vb Computed) in V.
  injection V as <-;unfold rs_word_binding,gt_binary_word;rewrite Computed;reflexivity.
Qed.

(** ** Index arithmetic *)

Definition rs_index_value opcode x y := match opcode with
  | Add=>x+y | Sub=>x-y | Mul=>x*y | DivU=>x/y | RemU=>x mod y | _=>0 end.
Lemma rs_index_binary : forall opcode op x y value,
  scalar_instruction op=Binary opcode -> scalar_result op=Index -> In opcode [Add;Sub;Mul;DivU;RemU] ->
  0<=rs_index_value opcode x y<scalar_half Index64 Index ->
  eval_scalar Index64 op [Bits Index x;Bits Index y]=Returned value -> value=Bits Index (rs_index_value opcode x y).
Proof.
  intros opcode op x y value Opcode Result Member Rv Eval.
  destruct (tc_eval_scalar_payload _ _ _ _ Eval) as [payload [Payload ->]].
  unfold eval_scalar_payload in Payload;rewrite Opcode in Payload;cbn [payload_of] in Payload;unfold eval_binary_payload in Payload.
  rewrite Result,<-(tc_make_index_small _ Rv).
  destruct Member as [<-|[<-|[<-|[<-|[<-|[]]]]]];cbn in Payload;
    try (destruct (y=?0);[discriminate|]);injection Payload as <-;reflexivity.
Qed.

(** ** Erasure of scalar properties

    The template is compared with the kernel after erasing scalar
    properties ([tc_erase], recursively); a successful run of the kernel is a
    successful run of its erasure with the same result. *)
Fixpoint rs_erase (region:structured_region) : structured_region :=
  match region with
  | RegionEnd kind values=>RegionEnd kind values
  | RegionDo instruction rest=>RegionDo (rs_erase_instruction instruction) (rs_erase rest) end
with rs_erase_instruction (instruction:structured_instruction) : structured_instruction :=
  match instruction with
  | ScalarInstruction result operation operands=>
    ScalarInstruction result (tc_op (scalar_instruction operation) (scalar_operands operation) (scalar_result operation)) operands
  | IfInstruction condition results types yes no=>IfInstruction condition results types (rs_erase yes) (rs_erase no)
  | ForInstruction lower upper step induction arguments initial results types body=>
    ForInstruction lower upper step induction arguments initial results types (rs_erase body)
  | other=>other end.

Lemma rs_erase_scalar : forall iw op args value,eval_scalar iw op args=Returned value ->
  eval_scalar iw (tc_op (scalar_instruction op) (scalar_operands op) (scalar_result op)) args=Returned value.
Proof.
  intros iw op args value H;unfold eval_scalar,validate_scalar_operation in *;cbn [tc_op scalar_instruction scalar_operands scalar_result scalar_properties].
  destruct (scalar_shape_check _ _ _);[|discriminate].
  destruct (properties_check _ _);cbn [andb] in H|-*;[|discriminate].
  destruct (literal_check _ _ _);[|discriminate].
  exact H.
Qed.

Theorem rs_erase_run : forall fuel iw cfg context expected types region env memory result,
  eval_region_in_context fuel iw cfg context expected types region env memory=Returned result ->
  eval_region_in_context fuel iw cfg context expected types (rs_erase region) env memory=Returned result.
Proof.
  induction fuel as [|fuel IH];intros iw cfg context expected types region env memory result Run;
    cbn [eval_region_in_context] in Run|-*;destruct (check_execution_context iw context) as [[]|r| |r|r];
    cbn [bind_execution] in Run|-*;try discriminate.
  destruct region as [kind values|instruction rest];[exact Run|cbn [rs_erase]].
  destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) instruction env memory)
    as [[local next]|r| |r|r] eqn:I;cbn [bind_execution] in Run;try discriminate.
  assert (E:eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context)
    (rs_erase_instruction instruction) env memory=Returned (local,next)).
  { destruct instruction;cbn [rs_erase_instruction];try exact I;unfold eval_instruction_in_context in I|-*;
      destruct (check_execution_context iw context) as [[]|r| |r|r];cbn [bind_execution] in I|-*;try discriminate.
    - destruct (lookup_scalars env operands) as [args|r| |r|r];cbn [bind_execution] in I|-*;try discriminate.
      destruct (eval_scalar iw operation args) as [v|r| |r|r] eqn:S;cbn [bind_execution] in I;try discriminate.
      rewrite (rs_erase_scalar _ _ _ _ S);exact I.
    - destruct (lookup_scalar env condition) as [v|r| |r|r];cbn [bind_execution] in I|-*;try discriminate.
      unfold bind_instruction_results in I|-*.
      destruct (eval_runtime_if iw types0 v (eval_region_in_context fuel iw cfg context YieldExit types0 yes env)
        (eval_region_in_context fuel iw cfg context YieldExit types0 no env) memory) as [[vals m]|r| |r|r] eqn:If;
        cbn [bind_execution] in I;try discriminate.
      replace (eval_runtime_if iw types0 v (eval_region_in_context fuel iw cfg context YieldExit types0 (rs_erase yes) env)
        (eval_region_in_context fuel iw cfg context YieldExit types0 (rs_erase no) env) memory) with (Returned (vals,m:byte_memory));
        [exact I|symmetry].
      unfold eval_runtime_if,eval_typed_if in If|-*.
      destruct (scalar_arguments_check _ _ _);[|discriminate].
      destruct v as [t z|t];[|discriminate].
      unfold check_typed_region_result in If|-*.
      destruct (z=?0);
        [destruct (eval_region_in_context fuel iw cfg context YieldExit types0 no env memory) as [[a b]|r| |r|r] eqn:R
        |destruct (eval_region_in_context fuel iw cfg context YieldExit types0 yes env memory) as [[a b]|r| |r|r] eqn:R];
        cbn [bind_execution] in If;try discriminate;rewrite (IH _ _ _ _ _ _ _ _ _ R);exact If.
    - destruct (lookup_scalar env lower) as [lo|r| |r|r];cbn [bind_execution] in I|-*;try discriminate.
      destruct (lookup_scalar env upper) as [hi|r| |r|r];cbn [bind_execution] in I|-*;try discriminate.
      destruct (lookup_scalar env step) as [delta|r| |r|r];cbn [bind_execution] in I|-*;try discriminate.
      destruct (lookup_bindings env initial) as [vals|r| |r|r];cbn [bind_execution] in I|-*;try discriminate.
      destruct (_ && _);[|discriminate].
      unfold bind_instruction_results in I|-*.
      destruct (eval_runtime_for fuel iw types0 _ lo hi delta vals memory) as [[out m]|r| |r|r] eqn:For;
        cbn [bind_execution] in I;try discriminate.
      destruct (eval_runtime_for_transport fuel iw types0
        (fun iv carried m=>bind_execution (bind_runtime_values env (induction::arguments) (ScalarBinding (make_bits iw Index iv)::carried))
          (fun local=>eval_region_in_context fuel iw cfg context YieldExit types0 body local m))
        (fun iv carried m=>bind_execution (bind_runtime_values env (induction::arguments) (ScalarBinding (make_bits iw Index iv)::carried))
          (fun local=>eval_region_in_context fuel iw cfg context YieldExit types0 (rs_erase body) local m))
        (fun _=>True) lo hi delta vals memory out m) as [For' _];
        [|exact Logic.I|exact For|rewrite For';exact I].
      intros i carried current n s _ B;split;[|exact Logic.I].
      destruct (bind_runtime_values env (induction::arguments) _) as [l|r| |r|r];cbn [bind_execution] in B|-*;try discriminate.
      exact (IH _ _ _ _ _ _ _ _ _ B). }
  rewrite E;cbn [bind_execution];exact (IH _ _ _ _ _ _ _ _ _ Run).
Qed.

(** ** Instruction steps *)
Section Steps.
Variable cfg:byte_memory_config.
Variable context:thread_execution_context.
Hypothesis Context:check_execution_context Index64 context=Returned tt.
Local Notation owner:=(execution_access_context context).

(** A view ready for [mode] in some allocation of the given domain and base. *)
Definition rs_view mode memory descriptor extent :=
  exists domain base,view_at Index64 cfg owner mode memory descriptor extent domain base.
Lemma rs_view_headers : forall mode memory other descriptor extent,
  rs_view mode memory descriptor extent -> memory_headers_equal memory other -> rs_view mode other descriptor extent.
Proof. intros mode memory other descriptor extent [domain [base At]] Same;exists domain,base;eapply view_at_headers;eassumption. Qed.

Lemma rs_load : forall fuel run result view index env memory local next descriptor extent position w,
  eval_instruction_in_context Index64 cfg context fuel run (LoadInstruction result view [index]) env memory=Returned (local,next) ->
  rs_view ReadAccess memory descriptor extent -> 0<=position<extent ->
  env view=Some (FloatingMemrefBinding Binary32 descriptor) -> env index=Some (ScalarBinding (Bits Index position)) ->
  word_at memory (view_allocation descriptor) position (flat_store_bytes cfg w) -> rs_valid w ->
  bind_fresh env result (rs_word_binding w)=Returned local /\ next=memory.
Proof.
  intros fuel run result view index env memory local next descriptor extent position w I [domain [base [allocation [Ready _]]]]
    Range View Index [actual [Found Read]] Valid.
  destruct (tc_load_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [d [values [value [L [S [E [B ->]]]]]]].
  unfold lookup_runtime_view in L;rewrite View in L;injection L as <-.
  cbn [lookup_scalars] in S;rewrite Index in S;cbn [bind_execution lookup_scalars] in S;injection S as <-.
  rewrite (ready_found _ _ _ _ _ _ _ _ Ready) in Found;injection Found as <-.
  unfold eval_runtime_memref_load in E;rewrite (flat_traced_load _ _ _ _ _ _ _ _ _ Ready Range Read) in E.
  cbn [erase_access bind_execution] in E;injection E as <-.
  rewrite (proj1 (load_stored_raw cfg w Valid)) in B;split;[exact B|reflexivity].
Qed.

Lemma rs_store : forall fuel run view value index env memory local next descriptor extent position w,
  eval_instruction_in_context Index64 cfg context fuel run (StoreInstruction view value [index]) env memory=Returned (local,next) ->
  rs_view WriteAccess memory descriptor extent -> 0<=position<extent ->
  env view=Some (FloatingMemrefBinding Binary32 descriptor) -> env index=Some (ScalarBinding (Bits Index position)) ->
  env value=Some (rs_word_binding w) -> rs_valid w ->
  local=env /\ next=store_word memory (view_allocation descriptor) position (flat_store_bytes cfg w).
Proof.
  intros fuel run view value index env memory local next descriptor extent position w I [domain [base [allocation [Ready _]]]]
    Range View Index Value Valid.
  unfold eval_instruction_in_context in I;rewrite Context in I;cbn [bind_execution] in I.
  unfold lookup_runtime_view in I;rewrite View in I;cbn [bind_execution] in I.
  unfold lookup_binding in I;rewrite Value in I;cbn [bind_execution lookup_scalars] in I;rewrite Index in I;cbn [bind_execution] in I.
  unfold eval_runtime_memref_store,rs_word_binding in I;cbn [bind_execution] in I;rewrite (flat_traced_store _ _ _ _ _ _ _ _ _ Ready Range) in I.
  - cbn [erase_access bind_execution] in I;injection I as <- <-;split;[reflexivity|].
    unfold store_word;rewrite (ready_found _ _ _ _ _ _ _ _ Ready);reflexivity.
  - apply floating_raw_validb_spec,rs_valid_raw,Valid.
  - unfold value_wfb;rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt;change (scalar_modulus Index64 (Integer W32)) with (2^32);
      unfold rs_valid in Valid;lia.
Qed.

Lemma rs_scalar : forall fuel run result op a b env memory local next x y,
  eval_instruction_in_context Index64 cfg context fuel run (ScalarInstruction result op [a;b]) env memory=Returned (local,next) ->
  env a=Some (ScalarBinding (Bits Index x)) -> env b=Some (ScalarBinding (Bits Index y)) ->
  exists value,eval_scalar Index64 op [Bits Index x;Bits Index y]=Returned value /\
    bind_fresh env result (ScalarBinding value)=Returned local /\ next=memory.
Proof.
  intros fuel run result op a b env memory local next x y I Ha Hb.
  destruct (tc_scalar_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [values [value [L [E [B ->]]]]].
  cbn [lookup_scalars] in L;rewrite Ha,Hb in L;cbn [bind_execution] in L;injection L as <-.
  exists value;split;[exact E|split;[exact B|reflexivity]].
Qed.

(** A counted loop with no carried values and step 1. *)
Definition rs_unit_body (run:region_runner) (env:runtime_environment) induction body :=
  fun (iv:Z) (carried:list runtime_binding) (m:byte_memory)=>
    bind_execution (bind_runtime_values env [induction] (ScalarBinding (make_bits Index64 Index iv)::carried))
      (fun local=>run YieldExit ([]:list runtime_type) body local m).
Lemma rs_signed_small : forall z,0<=z<scalar_half Index64 Index -> signed_bits Index64 Index z=z.
Proof.
  intros z R;unfold signed_bits;change (scalar_half Index64 Index) with 9223372036854775808 in *.
  unfold normalize_bits;change (scalar_modulus Index64 Index) with 18446744073709551616;
    rewrite Z.mod_small by lia;destruct (z >=? 9223372036854775808) eqn:E;[apply Z.geb_le in E;lia|reflexivity].
Qed.
Lemma rs_index_args : forall lo hi,0<=lo<scalar_half Index64 Index -> 0<=hi<scalar_half Index64 Index ->
  scalar_arguments_check Index64 [Index;Index;Index] [Bits Index lo;Bits Index hi;Bits Index 1]=true.
Proof.
  intros lo hi Rl Rh;change (scalar_half Index64 Index) with 9223372036854775808 in *;cbn [scalar_arguments_check value_type].
  unfold value_wfb;change (scalar_modulus Index64 Index) with 18446744073709551616;cbn [scalar_type_eqb].
  repeat rewrite Bool.andb_true_iff;repeat rewrite Z.leb_le;repeat rewrite Z.ltb_lt;cbn;lia.
Qed.

Lemma rs_for_unit : forall fuel run lo hi st induction body env memory local next lov hiv,
  eval_instruction_in_context Index64 cfg context fuel run (ForInstruction lo hi st induction [] [] [] [] body) env memory=
    Returned (local,next) ->
  env lo=Some (ScalarBinding (Bits Index lov)) -> env hi=Some (ScalarBinding (Bits Index hiv)) ->
  env st=Some (ScalarBinding (Bits Index 1)) ->
  0<=lov<scalar_half Index64 Index -> 0<=hiv<scalar_half Index64 Index ->
  local=env /\ exists out,run_runtime_for fuel Index64 [] (rs_unit_body run env induction body) lov hiv 1 [] memory=Returned (out,next).
Proof.
  intros fuel run lo hi st induction body env memory local next lov hiv I Hlo Hhi Hst Rlo Rhi.
  unfold eval_instruction_in_context in I;rewrite Context in I;cbn [bind_execution] in I.
  unfold lookup_scalar in I;rewrite Hlo,Hhi,Hst in I;cbn [bind_execution lookup_bindings length Nat.eqb andb] in I.
  unfold bind_instruction_results in I.
  unfold eval_runtime_for,eval_typed_for in I;rewrite (rs_index_args _ _ Rlo Rhi) in I;cbn [andb] in I.
  rewrite (rs_signed_small _ Rlo),(rs_signed_small _ Rhi) in I.
  replace (signed_bits Index64 Index 1) with 1 in I by reflexivity;cbn [Z.ltb Z.compare] in I.
  match type of I with context[run_typed_for fuel Index64 ?c ?b lov hiv 1 [] memory]=>
    destruct (run_typed_for fuel Index64 c b lov hiv 1 [] memory) as [[out m]|r| |r|r] eqn:R end;
    cbn [bind_execution] in I;try discriminate.
  destruct out;cbn [bind_runtime_values bind_execution] in I;[|discriminate].
  injection I as <- <-;split;[reflexivity|exists [];exact R].
Qed.

(** A counted loop of step 1 with no carried values that takes an invariant
    indexed by the induction variable from [i] to [i+1] ends in it at the
    upper bound. *)
Lemma rs_unit_loop : forall (Inv:Z->byte_memory->Prop) fuel body lov hiv memory out final,
  lov<=hiv -> Inv lov memory ->
  (forall i m vals m',lov<=i<hiv -> Inv i m -> body i [] m=Returned (vals,m') -> Inv (i+1) m') ->
  run_runtime_for fuel Index64 [] body lov hiv 1 [] memory=Returned (out,final) -> Inv hiv final.
Proof.
  intros Inv fuel body lov hiv memory out final Le Start Step.
  revert lov memory Le Start Step;induction fuel as [|fuel IH];intros lov memory Le Start Step Run;
    unfold run_runtime_for in Run;cbn [run_typed_for] in Run;
    destruct (lov <? hiv) eqn:Active;try discriminate.
  - apply Z.ltb_ge in Active;injection Run as _ <-;replace hiv with lov by lia;exact Start.
  - apply Z.ltb_lt in Active;destruct (signed_index_rangeb Index64 (lov+1));[|discriminate].
    unfold check_typed_region_result in Run.
    destruct (body lov [] memory) as [[vals m']|r| |r|r] eqn:B;cbn [bind_execution] in Run;try discriminate.
    destruct (runtime_arguments_check Index64 [] vals) eqn:Check;cbn [bind_execution] in Run;[|discriminate].
    destruct vals;[|cbn in Check;discriminate].
    assert (Next:Inv (lov+1) m') by exact (Step lov memory [] m' (conj (Z.le_refl _) Active) Start B).
    eapply (IH (lov+1) m');[lia|exact Next| |exact Run].
    intros i m vs m'' Range;apply Step;lia.
  - apply Z.ltb_ge in Active;injection Run as _ <-;replace hiv with lov by lia;exact Start.
Qed.

(** A counted loop of step 1 carrying one FP32 word into one result. *)
Definition rs_fold_body (run:region_runner) (env:runtime_environment) induction argument body :=
  fun (iv:Z) (carried:list runtime_binding) (m:byte_memory)=>
    bind_execution (bind_runtime_values env [induction;argument] (ScalarBinding (make_bits Index64 Index iv)::carried))
      (fun local=>run YieldExit [FloatingType Binary32] body local m).
Lemma rs_for_fold : forall fuel run lo hi st induction argument initial result body env memory local next lov hiv seed,
  eval_instruction_in_context Index64 cfg context fuel run
    (ForInstruction lo hi st induction [argument] [initial] [result] [FloatingType Binary32] body) env memory=Returned (local,next) ->
  env lo=Some (ScalarBinding (Bits Index lov)) -> env hi=Some (ScalarBinding (Bits Index hiv)) ->
  env st=Some (ScalarBinding (Bits Index 1)) -> env initial=Some (rs_word_binding seed) -> rs_valid seed ->
  0<=lov<scalar_half Index64 Index -> 0<=hiv<scalar_half Index64 Index ->
  exists vals,run_runtime_for fuel Index64 [FloatingType Binary32] (rs_fold_body run env induction argument body) lov hiv 1
    [rs_word_binding seed] memory=Returned (vals,next) /\ bind_runtime_values env [result] vals=Returned local.
Proof.
  intros fuel run lo hi st induction argument initial result body env memory local next lov hiv seed I Hlo Hhi Hst Hinit Valid Rlo Rhi.
  unfold eval_instruction_in_context in I;rewrite Context in I;cbn [bind_execution] in I.
  unfold lookup_scalar in I;rewrite Hlo,Hhi,Hst in I;cbn [bind_execution lookup_bindings length Nat.eqb andb] in I.
  rewrite Hinit in I;cbn [bind_execution lookup_bindings length Nat.eqb andb] in I.
  unfold bind_instruction_results in I.
  unfold eval_runtime_for,eval_typed_for in I;rewrite (rs_index_args _ _ Rlo Rhi) in I;cbn [andb] in I.
  assert (Typed:runtime_arguments_check Index64 [FloatingType Binary32] [rs_word_binding seed]=true).
  { cbn;unfold rs_word_binding;cbn;rewrite Bool.andb_true_r.
    apply floating_raw_validb_spec,rs_valid_raw,Valid. }
  rewrite Typed in I;cbn [andb] in I.
  rewrite (rs_signed_small _ Rlo),(rs_signed_small _ Rhi) in I.
  replace (signed_bits Index64 Index 1) with 1 in I by reflexivity;cbn [Z.ltb Z.compare] in I.
  match type of I with context[run_typed_for fuel Index64 ?c ?b lov hiv 1 ?v memory]=>
    destruct (run_typed_for fuel Index64 c b lov hiv 1 v memory) as [[out m]|r| |r|r] eqn:R end;
    cbn [bind_execution] in I;try discriminate.
  destruct (bind_runtime_values env [result] out) as [l|r| |r|r] eqn:B;cbn [bind_execution] in I;try discriminate.
  injection I as <- <-;exists out;split;[exact R|exact B].
Qed.
End Steps.

(** ** Straight-line floating bodies *)

Fixpoint rs_prepend (instructions:list structured_instruction) (rest:structured_region) : structured_region :=
  match instructions with []=>rest | instruction::others=>RegionDo instruction (rs_prepend others rest) end.
Definition rs_result instruction := match instruction with FloatingInstruction id _ _=>id | _=>0%nat end.
(** Every instruction is a floating instruction whose operands are in scope:
    the inputs, or results of earlier instructions. *)
Fixpoint rs_closed (scope:list nat) (body:list structured_instruction) : bool :=
  match body with
  | []=>true
  | FloatingInstruction id _ operands::rest=>forallb (fun operand=>tc_wf_inb operand scope) operands && rs_closed (id::scope) rest
  | _::_=>false end.

Lemma rs_update_bind : forall env id value next,bind_fresh env id value=Returned next -> next=rs_update env id value.
Proof. intros env id value next B;unfold bind_fresh in B;destruct (env id);[discriminate|injection B as <-;reflexivity]. Qed.

Lemma rs_lookup_agree : forall env penv operands scope,
  forallb (fun operand=>tc_wf_inb operand scope) operands=true -> (forall id,In id scope -> env id=penv id) ->
  lookup_bindings env operands=lookup_bindings penv operands.
Proof.
  induction operands as [|operand rest IH];intros scope Scoped Agree;[reflexivity|].
  cbn [forallb] in Scoped;apply Bool.andb_true_iff in Scoped as [Here Rest].
  unfold tc_wf_inb in Here;apply existsb_exists in Here as [x [Member E]];apply Nat.eqb_eq in E;subst x.
  cbn [lookup_bindings];rewrite (Agree _ Member),(IH _ Rest Agree);reflexivity.
Qed.

Theorem rs_body_run : forall cfg context body scope rest fuel expected types env memory result penv,
  check_execution_context Index64 context=Returned tt ->
  eval_region_in_context fuel Index64 cfg context expected types (rs_prepend body rest) env memory=Returned result ->
  rs_closed scope body=true -> (forall id,In id scope -> env id=penv id) ->
  exists fuel' local penv',rs_eval (config_hardware cfg) penv body=Some penv' /\
    (forall id,In id (map rs_result body++scope) -> local id=penv' id) /\
    (forall id,~In id (map rs_result body) -> local id=env id) /\
    eval_region_in_context fuel' Index64 cfg context expected types rest local memory=Returned result.
Proof.
  intros cfg context body;induction body as [|instruction others IH];
    intros scope rest fuel expected types env memory result penv Context Run Closed Agree.
  - exists fuel,env,penv;split;[reflexivity|split;[exact Agree|split;[reflexivity|exact Run]]].
  - destruct instruction as [| | | | | | | | | |id op operands|];try discriminate.
    cbn [rs_closed] in Closed;apply Bool.andb_true_iff in Closed as [Scoped Closed].
    destruct result as [rv rm];cbn [rs_prepend] in Run;destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f [e [m [_ [I Run']]]]].
    destruct (tc_floating_instruction _ _ _ _ _ _ _ _ _ _ _ Context I) as [vs [v [L [V [B ->]]]]].
    rewrite (rs_lookup_agree _ _ _ _ Scoped Agree) in L.
    apply rs_update_bind in B;subst e.
    destruct (IH (id::scope) rest f expected types (rs_update env id v) memory (rv,rm) (rs_update penv id v) Context Run' Closed)
      as [f' [local [penv' [Eval [Agree' [Frame Run'']]]]]].
    { intros x [<-|Member];unfold rs_update;[rewrite Nat.eqb_refl;reflexivity|].
      destruct (Nat.eqb x id);[reflexivity|exact (Agree _ Member)]. }
    exists f',local,penv';split;[cbn [rs_eval];rewrite L,V;exact Eval|split].
    + intros x Member;apply Agree';cbn [map rs_result] in Member;apply in_app_or in Member as [[<-|M]|M];
        apply in_or_app;[right;left;reflexivity|left;exact M|right;right;exact M].
    + split;[|exact Run''].
      intros x Out;cbn [map rs_result] in Out;rewrite Frame by (intros M;apply Out;right;exact M);unfold rs_update.
      destruct (Nat.eqb_spec x id);[subst;exfalso;apply Out;left;reflexivity|reflexivity].
Qed.

Lemma rs_bind_lookup : forall inputs id w,NoDup (map fst inputs) -> In (id,w) inputs -> rs_bind inputs id=Some (rs_word_binding w).
Proof.
  intros inputs id w;unfold rs_bind.
  assert (General:forall start,NoDup (map fst inputs) -> In (id,w) inputs ->
    fold_left (fun env entry=>rs_update env (fst entry) (rs_word_binding (snd entry))) inputs start id=Some (rs_word_binding w)).
  { induction inputs as [|[i x] rest IH];intros start Distinct Member;[destruct Member|].
    cbn [fold_left fst snd];inversion Distinct as [|? ? Out Distinct'];subst.
    destruct Member as [E|Member].
    - injection E as -> ->.
      assert (Keep:forall l s,~In id (map fst l) -> s id=Some (rs_word_binding w) ->
        fold_left (fun env entry=>rs_update env (fst entry) (rs_word_binding (snd entry))) l s id=Some (rs_word_binding w)).
      { induction l as [|[a b] l IHl];intros s NotIn Here;[exact Here|cbn [fold_left fst snd]].
        apply IHl;[intros M;apply NotIn;right;exact M|unfold rs_update].
        destruct (Nat.eqb_spec id a);[subst;exfalso;apply NotIn;left;reflexivity|exact Here]. }
      apply Keep;[exact Out|unfold rs_update;rewrite Nat.eqb_refl;reflexivity].
    - apply IH;assumption. }
  apply General.
Qed.
Lemma rs_bind_agree : forall inputs env,NoDup (map fst inputs) ->
  (forall id w,In (id,w) inputs -> env id=Some (rs_word_binding w)) ->
  forall id,In id (map fst inputs) -> env id=rs_bind inputs id.
Proof.
  intros inputs env Distinct Bound id Member;apply in_map_iff in Member as [[i w] [E Member]];cbn in E;subst i.
  rewrite (Bound _ _ Member),(rs_bind_lookup _ _ _ Distinct Member);reflexivity.
Qed.

(** ** Natural-number index steps *)
Definition rs_nat_value opcode (x y:nat) : nat := match opcode with
  | Add=>x+y | Sub=>x-y | Mul=>x*y | DivU=>x/y | RemU=>x mod y | _=>0 end.
Lemma rs_nat_scalar : forall cfg context fuel run result opcode a b env memory local next x y,
  check_execution_context Index64 context=Returned tt ->
  eval_instruction_in_context Index64 cfg context fuel run (ScalarInstruction result (tc_index_op opcode) [a;b]) env memory=
    Returned (local,next) ->
  env a=Some (ScalarBinding (Bits Index (Z.of_nat x))) -> env b=Some (ScalarBinding (Bits Index (Z.of_nat y))) ->
  In opcode [Add;Sub;Mul;DivU;RemU] -> (opcode=Sub -> (y<=x)%nat) -> Z.of_nat (rs_nat_value opcode x y)<2^62 ->
  bind_fresh env result (ScalarBinding (Bits Index (Z.of_nat (rs_nat_value opcode x y))))=Returned local /\ next=memory.
Proof.
  intros cfg context fuel run result opcode a b env memory local next x y Context I Ha Hb Member SubOk Bound.
  destruct (rs_scalar _ _ Context _ _ _ _ _ _ _ _ _ _ _ _ I Ha Hb) as [value [E [B ->]]].
  assert (Same:rs_index_value opcode (Z.of_nat x) (Z.of_nat y)=Z.of_nat (rs_nat_value opcode x y)).
  { destruct Member as [<-|[<-|[<-|[<-|[<-|[]]]]]];cbn [rs_index_value rs_nat_value];
      [lia|rewrite Nat2Z.inj_sub by (apply SubOk;reflexivity);reflexivity|lia|symmetry;apply Nat2Z.inj_div|symmetry;apply Nat2Z.inj_mod]. }
  rewrite (rs_index_binary opcode (tc_index_op opcode) (Z.of_nat x) (Z.of_nat y) value eq_refl eq_refl Member) in B;
    [rewrite Same in B;split;[exact B|reflexivity]|rewrite Same;change (scalar_half Index64 Index) with (2^63);lia|exact E].
Qed.

(** The end of a loop body yielding one bound value. *)
Lemma rs_yield : forall fuel cfg context types id env memory vals final binding,
  check_execution_context Index64 context=Returned tt ->
  eval_region_in_context fuel Index64 cfg context YieldExit types (RegionEnd YieldExit [id]) env memory=Returned (vals,final) ->
  env id=Some binding -> vals=[binding] /\ final=memory.
Proof.
  intros fuel cfg context types id env memory vals final binding Context Run Bound.
  destruct fuel;cbn [eval_region_in_context] in Run;rewrite Context in Run;cbn [bind_execution exit_eqb] in Run;[discriminate|].
  cbn [lookup_bindings] in Run;rewrite Bound in Run;cbn [bind_execution] in Run.
  unfold check_runtime_region_result,check_typed_region_result in Run;cbn [bind_execution] in Run.
  destruct (runtime_arguments_check _ _ _);[injection Run as <- <-;split;reflexivity|discriminate].
Qed.
Lemma rs_yield_unit : forall fuel cfg context env memory vals final,
  check_execution_context Index64 context=Returned tt ->
  eval_region_in_context fuel Index64 cfg context YieldExit [] (RegionEnd YieldExit []) env memory=Returned (vals,final) ->
  final=memory.
Proof.
  intros fuel cfg context env memory vals final Context Run.
  destruct fuel;cbn [eval_region_in_context] in Run;rewrite Context in Run;cbn [bind_execution exit_eqb] in Run;[discriminate|].
  cbn [lookup_bindings] in Run;unfold check_runtime_region_result,check_typed_region_result in Run;cbn [bind_execution] in Run.
  destruct (runtime_arguments_check _ _ _);[injection Run as _ <-;reflexivity|discriminate].
Qed.

(** Keep every known binding across a fresh binding. *)
Ltac rs_keep B :=
  lazymatch type of B with bind_fresh ?env ?id ?v=Returned ?next=>
    repeat match goal with H:env ?x=Some ?b |- _=>
      let H':=fresh "K" in pose proof (tc_fresh_keep _ _ _ _ _ _ B H) as H';clear H end;
    let F:=fresh "F" in pose proof (tc_fresh _ _ _ _ B) as F;clear B end.
(** One region step. *)
Ltac rs_head Run :=
  let f:=fresh "f" in let e:=fresh "env" in let m:=fresh "m" in let I:=fresh "I" in let R:=fresh "Run" in
  destruct (subgroup_source_region_head _ _ _ _ _ _ _ _ _ _ _ _ Run) as [f [e [m [_ [I R]]]]];clear Run;rename R into Run.
(** One index step. *)
Ltac rs_index Context Run :=
  rs_head Run;
  match goal with I:eval_instruction_in_context _ _ _ _ _ (ScalarInstruction _ (tc_index_op _) _) _ _=Returned _ |- _=>
    let B:=fresh "B" in let E:=fresh "E" in
    edestruct (rs_nat_scalar _ _ _ _ _ _ _ _ _ _ _ _ _ _ Context I) as [B E];
      [eassumption|eassumption|cbn;tauto|try (intros;discriminate)|cbn [rs_nat_value]|];
    [..|clear I;subst;rs_keep B] end.
