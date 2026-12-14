(** * Operand provenance of the observed FMA terms.
    [fma_provenanceb] checks that the left FMA operand is an FP32 product of
    two FP16 extensions and the right one an i32 conversion. Then every word
    term the observer records satisfies [fma_term_ok]. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia Reals.Reals.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary BinarySingleNaN.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingMode FloatingCompute FloatingConversions FloatingNumericalBudget
  FloatingOps RuntimeBinding RuntimeTypes ExecutionOutcome StructuredIR.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Spec.numerics Require Import FlocqBridge FloatingArithmetic FloatingComputeBridge FloatingConversionBridge
  FloatingUnits HalfProducts HalfDotScalar HalfProductFma.
From Kcert.Analyses.execution Require Import IterationFootprints StructuredBindingFrame RegionComparison.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.numerics Require Import ReassociatedFmaChains.
From Kcert.Forms.reassociate_fma_carries Require Import Syntax FoldSteps Observer.
Import ListNotations.
Open Scope Z_scope.

(** ** Static check *)
(** The operation and operands of the first top-level floating instruction binding [id]. *)
Fixpoint fma_defining (instructions:list structured_instruction) (id:nat) : option (floating_operation*list nat) :=
  match instructions with
  | []=>None
  | FloatingInstruction result op args::rest=>if Nat.eqb result id then Some (op,args) else fma_defining rest id
  | _::rest=>fma_defining rest id end.
Definition fma_defined_byb instructions id op : option (list nat) :=
  match fma_defining instructions id with
  | Some (found,args)=>if floating_operation_eqb found op then Some args else None
  | None=>None end.
Definition fma_extend_resultb instructions id :=
  match fma_defined_byb instructions id FloatExtend with Some [_]=>true | _=>false end.
Definition fma_half_operandb (shape:fma_source_shape) id :=
  fma_extend_resultb (shape_block_prefix shape) id || fma_extend_resultb (shape_term_prefix shape) id.
Definition fma_multiply := FloatBinary Binary32 NearestEven ComputeMultiply.
Definition fma_from_i32 := FloatFromInteger true W32 Binary32 NearestEven.
Definition fma_pair_provenanceb (shape:fma_source_shape) (l r:nat) : bool :=
  match fma_defined_byb (shape_term_prefix shape) l fma_multiply with
  | Some [p;q]=>fma_half_operandb shape p && fma_half_operandb shape q
  | _=>false end &&
  match fma_defined_byb (shape_term_prefix shape) r fma_from_i32 with
  | Some [_]=>true | _=>false end.
Definition fma_provenanceb (shape:fma_source_shape) : bool :=
  forallb (fun '(_,l,r)=>fma_pair_provenanceb shape l r) (shape_term_fmas shape).

Lemma fma_defining_in : forall instructions id op args,
  fma_defining instructions id=Some (op,args) -> In (FloatingInstruction id op args) instructions.
Proof.
  induction instructions as [|instruction rest IH];intros id op args H;cbn in H;[discriminate|].
  destruct instruction;try (right;apply IH;exact H).
  match type of H with context [Nat.eqb ?result id]=>destruct (Nat.eqb result id) eqn:E end;[|right;apply IH;exact H].
  apply Nat.eqb_eq in E;inversion H;subst;left;reflexivity.
Qed.
Lemma fma_defined_by_in : forall instructions id op args,
  fma_defined_byb instructions id op=Some args -> In (FloatingInstruction id op args) instructions.
Proof.
  intros instructions id op args H;unfold fma_defined_byb in H.
  destruct (fma_defining instructions id) as [[found found_args]|] eqn:D;[|discriminate].
  destruct (floating_operation_eqb found op) eqn:Q;[|discriminate].
  apply floating_operation_eqb_spec in Q;inversion H;subst;apply fma_defining_in;exact D.
Qed.
Lemma fma_extend_result_in : forall instructions id,
  fma_extend_resultb instructions id=true -> exists source,In (FloatingInstruction id FloatExtend [source]) instructions.
Proof.
  intros instructions id H;unfold fma_extend_resultb in H.
  destruct (fma_defined_byb instructions id FloatExtend) as [[|source [|]]|] eqn:D;try discriminate.
  exists source;apply fma_defined_by_in;exact D.
Qed.
Lemma fma_provenance_spec : forall shape next l r,
  fma_provenanceb shape=true -> In (next,l,r) (shape_term_fmas shape) ->
  exists p q source,
    In (FloatingInstruction l fma_multiply [p;q]) (shape_term_prefix shape) /\
    fma_half_operandb shape p=true /\ fma_half_operandb shape q=true /\
    In (FloatingInstruction r fma_from_i32 [source]) (shape_term_prefix shape).
Proof.
  intros shape next l r H Inside;unfold fma_provenanceb in H;rewrite forallb_forall in H;specialize (H _ Inside).
  cbn in H;unfold fma_pair_provenanceb in H;apply andb_true_iff in H as [L R].
  destruct (fma_defined_byb _ l fma_multiply) as [[|p [|q [|]]]|] eqn:DL;try discriminate.
  destruct (fma_defined_byb _ r fma_from_i32) as [[|source [|]]|] eqn:DR;try discriminate.
  apply andb_true_iff in L as [P Q].
  exists p,q,source;repeat split;try assumption;apply fma_defined_by_in;assumption.
Qed.

(** ** Bindings of top-level floating instructions in a prefix run *)
Lemma lookup_bindings_preserved : forall ids env next values,
  existing_bindings_preserved env next -> lookup_bindings env ids=Returned values -> lookup_bindings next ids=Returned values.
Proof.
  induction ids as [|id ids IH];intros env next values P L;cbn in L|-*;[exact L|].
  destruct (env id) as [value|] eqn:E;[|discriminate].
  rewrite (P _ _ E).
  destruct (lookup_bindings env ids) as [rest|reason| |reason|reason] eqn:Lr;cbn [bind_execution] in L;try discriminate.
  rewrite (IH _ _ _ P Lr);exact L.
Qed.
Lemma floating_instruction_step : forall iw cfg context fuel run r op args env memory next state,
  eval_instruction_in_context iw cfg context fuel run (FloatingInstruction r op args) env memory=Returned (next,state) ->
  exists values value,lookup_bindings env args=Returned values /\
    eval_floating_in (config_hardware cfg) iw op values=Returned value /\ next r=Some value.
Proof.
  intros iw cfg context fuel run r op args env memory next state H;unfold eval_instruction_in_context in H.
  destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in H;try discriminate.
  destruct (lookup_bindings env args) as [values|reason| |reason|reason] eqn:L;cbn [bind_execution] in H;try discriminate.
  destruct (eval_floating_in (config_hardware cfg) iw op values) as [value|reason| |reason|reason] eqn:V;
    cbn [bind_execution] in H;try discriminate.
  unfold bind_fresh in H;destruct (env r);cbn [bind_execution] in H;[discriminate|].
  inversion H;subst;exists values,value;split;[reflexivity|split;[exact V|cbn;rewrite Nat.eqb_refl;reflexivity]].
Qed.
(** A completed prefix run binds the result of each of its top-level
    floating instructions to that instruction's value on the final
    bindings of its operands. *)
Theorem prefix_floating_binding : forall instructions fuel iw cfg context env memory remaining local final r op args,
  eval_instruction_prefix fuel iw cfg context instructions env memory=Returned (remaining,(local,final)) ->
  In (FloatingInstruction r op args) instructions ->
  exists values value,lookup_bindings local args=Returned values /\
    eval_floating_in (config_hardware cfg) iw op values=Returned value /\ local r=Some value.
Proof.
  induction instructions as [|instruction following IH];intros fuel iw cfg context env memory remaining local final r op args E I;
    [destruct I|].
  cbn [eval_instruction_prefix] in E.
  destruct (check_execution_context iw context) as [[]|reason| |reason|reason];cbn [bind_execution] in E;try discriminate.
  destruct fuel as [|rest];[discriminate|].
  destruct (eval_instruction_in_context iw cfg context rest (eval_region_in_context rest iw cfg context) instruction env memory)
    as [[next state]|reason| |reason|reason] eqn:Estep;cbn [bind_execution] in E;try discriminate.
  destruct I as [->|I];[|eapply IH;eassumption].
  destruct (floating_instruction_step _ _ _ _ _ _ _ _ _ _ _ _ Estep) as [values [value [L [V B]]]].
  assert (P:existing_bindings_preserved next local) by
    (intros id held H;eapply instruction_prefix_preserves_existing;eassumption).
  exists values,value;repeat split;[|exact V|apply P;exact B].
  eapply lookup_bindings_preserved;[|exact L].
  intros id held H;apply P;eapply structured_instruction_preserves_existing;eassumption.
Qed.
Lemma lookup_single : forall env id values,
  lookup_bindings env [id]=Returned values -> exists value,env id=Some value /\ values=[value].
Proof.
  intros env id values L;cbn in L;destruct (env id) as [value|];[|discriminate].
  inversion L;subst;exists value;split;reflexivity.
Qed.
Lemma lookup_pair : forall env first second values,
  lookup_bindings env [first;second]=Returned values ->
  exists x y,env first=Some x /\ env second=Some y /\ values=[x;y].
Proof.
  intros env first second values L;cbn in L;destruct (env first) as [x|];[|discriminate].
  destruct (env second) as [y|];cbn in L;[|discriminate].
  inversion L;subst;exists x,y;repeat split.
Qed.

(** ** Numeric facts *)
Lemma reference_nonfinite_real : forall f (value:reference_value f),
  reference_finite f value=false -> reference_real f value=0%R.
Proof. intros f [s|s|s pl v|s m e v] H;cbn in H|-*;try discriminate;reflexivity. Qed.
(** An FP16 -> FP32 extension has magnitude below 2^16 (zero when not finite). *)
Theorem half_extend_magnitude : forall raw extended,
  floating_raw_valid Binary16 raw ->
  floating_compute_format Binary16 Binary32 NearestEven raw=Some extended ->
  floating_raw_valid Binary32 extended /\
  (Rabs (reference_real Binary32 (reference_from_bits Binary32 extended)) < bpow radix2 16)%R.
Proof.
  intros raw extended Valid Extend.
  destruct (compute_half_extension_decoded _ _ Valid Extend) as [ExtendedValid Decoded].
  split;[exact ExtendedValid|].
  destruct (reference_finite Binary16 (reference_from_bits Binary16 raw)) eqn:Finite.
  - destruct (compute_half_widen_finite _ _ _ Valid Finite Extend) as [_ [_ ->]].
    exact (reference_real_magnitude Binary16 (reference_from_bits Binary16 raw)).
  - rewrite Decoded,reference_nonfinite_real by (apply reference_format_nonfinite;exact Finite).
    rewrite Rabs_R0;apply bpow_gt_0.
Qed.
Lemma finite_units_magnitude : forall raw units k,
  0<=k -> floating_finite_units Binary32 raw=Some units ->
  (Rabs (reference_real Binary32 (reference_from_bits Binary32 raw)) <= bpow radix2 k)%R ->
  Z.abs units<=2^(k+149).
Proof.
  intros raw units k K Units Bound.
  destruct (finite_units_reference _ _ _ Units) as [_ Real].
  rewrite Real in Bound;change (floating_unit_exponent Binary32) with (-149) in Bound.
  rewrite Rabs_mult,<- abs_IZR,(Rabs_pos_eq (bpow radix2 (-149))) in Bound by apply bpow_ge_0.
  apply le_IZR;rewrite (IZR_Zpower radix2) by lia;rewrite bpow_plus.
  apply Rmult_le_reg_r with (bpow radix2 (-149));[apply bpow_gt_0|].
  rewrite Rmult_assoc,<- bpow_plus;change (149+-149) with 0;cbn [bpow];rewrite Rmult_1_r;exact Bound.
Qed.
Lemma fp32_round_bound : forall x k,
  (Rabs x<=bpow radix2 k)%R -> (-149<k)%Z ->
  (Rabs (reference_round Binary32 NearestEven x)<=bpow radix2 k)%R.
Proof.
  intros x k Bound K;unfold reference_round.
  apply abs_round_le_generic;[apply FLT_exp_valid;reflexivity|apply valid_rnd_round_mode| |exact Bound].
  apply generic_format_bpow;unfold SpecFloat.fexp,SpecFloat.emin;cbn [reference_precision reference_emax];
  match goal with |- context [reference_precision ?f] => change (reference_precision f) with 24 | _ => idtac end;
  match goal with |- context [reference_emax ?f] => change (reference_emax f) with 128 | _ => idtac end;lia.
Qed.
(** The FP32 nearest-even product of two words below 2^16 is valid with units at most 2^181 when finite. *)
Theorem fp32_small_product_units : forall x y product,
  (Rabs (reference_real Binary32 (reference_from_bits Binary32 x)) < bpow radix2 16)%R ->
  (Rabs (reference_real Binary32 (reference_from_bits Binary32 y)) < bpow radix2 16)%R ->
  floating_compute_binary Binary32 NearestEven ComputeMultiply x y=Some product ->
  floating_raw_valid Binary32 product /\
  forall units,floating_finite_units Binary32 product=Some units -> Z.abs units<=2^181.
Proof.
  intros x y product Bx By Product.
  rewrite (floating_compute_binary_reference Binary32 NearestEven FloatingMultiply) in Product.
  split;[exact (floating_binary_valid _ _ _ _ _ _ Product)|intros units Units].
  apply floating_binary_decoded in Product.
  apply (finite_units_magnitude product units 32);[lia|exact Units|rewrite Product].
  set (X:=reference_from_bits Binary32 x) in *;set (Y:=reference_from_bits Binary32 y) in *.
  assert (Exact:(Rabs (reference_real Binary32 X*reference_real Binary32 Y)<=bpow radix2 32)%R).
  { rewrite Rabs_mult;change 32 with (16+16);rewrite bpow_plus.
    apply Rmult_le_compat;try apply Rabs_pos;apply Rlt_le;assumption. }
  pose proof (fp32_round_bound _ _ Exact ltac:(lia)) as Round.
  pose proof (Binary.Bmult_correct _ _ (reference_precision_positive Binary32) (reference_precision_bounded Binary32)
    (fun _ _=>reference_nan Binary32) (reference_mode NearestEven) X Y) as C.
  rewrite Rlt_bool_true in C.
  - destruct C as [Real _];unfold reference_real at 1;unfold reference_binary;rewrite Real;exact Round.
  - eapply Rle_lt_trans;[exact Round|apply bpow_lt;reflexivity].
Qed.
Lemma signed_i32_bound : forall iw raw, -2^31<=signed_bits iw (Integer W32) raw<=2^31.
Proof.
  intros iw raw;unfold signed_bits,normalize_bits,scalar_half,scalar_modulus;cbn [scalar_bits integer_bits].
  change (2^Z.of_nat 32) with 4294967296;change (2^Z.of_nat (32-1)) with 2147483648.
  pose proof (Z.mod_pos_bound raw 4294967296 ltac:(lia)).
  destruct (raw mod 4294967296>=?2147483648) eqn:E;rewrite Z.geb_leb in E;[apply Z.leb_le in E|apply Z.leb_gt in E];
    change (2^31) with 2147483648;lia.
Qed.
(** An integer of magnitude at most 2^31 converts to a finite FP32 word with units at most 2^180. *)
Theorem fp32_from_integer_units : forall integer,
  -2^31<=integer<=2^31 ->
  exists units,floating_finite_units Binary32 (floating_compute_from_integer Binary32 NearestEven integer)=Some units /\
    Z.abs units<=2^180.
Proof.
  intros integer Range;rewrite compute_from_integer_reference.
  pose proof (BinarySingleNaN.binary_normalize_correct _ _ (reference_precision_positive Binary32)
    (reference_precision_bounded Binary32) (reference_mode NearestEven) integer 0 false) as C;cbv zeta in C.
  assert (Value:F2R (Float radix2 integer 0)=IZR integer) by (unfold F2R;cbn [Fnum Fexp bpow];apply Rmult_1_r).
  rewrite Value in C.
  assert (Exact:(Rabs (IZR integer)<=bpow radix2 31)%R).
  { rewrite <- abs_IZR,<- (IZR_Zpower radix2) by lia;apply IZR_le;cbn [radix_val radix2];lia. }
  pose proof (fp32_round_bound _ _ Exact ltac:(lia)) as Round;unfold reference_round in Round.
  rewrite Rlt_bool_true in C by (eapply Rle_lt_trans;[exact Round|apply bpow_lt;reflexivity]).
  destruct C as [Real [Finite _]].
  set (word:=reference_to_bits Binary32 (reference_from_integer Binary32 NearestEven integer)).
  assert (Decoded:reference_from_bits Binary32 word=reference_from_integer Binary32 NearestEven integer)
    by apply reference_value_roundtrip.
  destruct (finite_units_complete Binary32 word (reference_bits_valid _ _)) as [units Units].
  { rewrite Decoded;unfold reference_finite,reference_from_integer;rewrite Binary.is_finite_BSN2B;exact Finite. }
  exists units;split;[exact Units|].
  apply (finite_units_magnitude word units 31);[lia|exact Units|].
  rewrite Decoded;unfold reference_real,reference_from_integer;rewrite Binary.B2R_BSN2B,Real;exact Round.
Qed.

(** ** Instruction-level operand facts *)
Theorem extend_word_magnitude : forall hw iw input word,
  eval_floating_in hw iw FloatExtend [input]=Returned (fp32_binding word) ->
  floating_raw_valid Binary32 word /\
  (Rabs (reference_real Binary32 (reference_from_bits Binary32 word)) < bpow radix2 16)%R.
Proof.
  intros hw iw input word H;floating_in_reduce_in H.
  destruct (eval_half_extension_input _ _ _ H) as [[raw [bits [_ [Valid [Result Extend]]]]]|[_ Poison]];
    [|discriminate].
  injection Result as ->;exact (half_extend_magnitude _ _ Valid Extend).
Qed.
Lemma extend_cases : forall hw iw input value,
  eval_floating_in hw iw FloatExtend [input]=Returned value ->
  (exists word,value=fp32_binding word /\
    (Rabs (reference_real Binary32 (reference_from_bits Binary32 word)) < bpow radix2 16)%R) \/
  value=FloatingBinding (FloatPoison Binary32).
Proof.
  intros hw iw input value H;pose proof H as Copy;floating_in_reduce_in H.
  destruct (eval_half_extension_input _ _ _ H) as [[raw [bits [_ [_ [Result _]]]]]|[_ Poison]];[left|right;exact Poison].
  subst value;exists bits;split;[reflexivity|exact (proj2 (extend_word_magnitude _ _ _ _ Copy))].
Qed.
(** The FP32 product of two FP16 extensions is a valid word with units at most 2^181 when finite. *)
Theorem half_product_operand_ok : forall hw iw first second extended_first extended_second word,
  eval_floating_in hw iw FloatExtend [first]=Returned extended_first ->
  eval_floating_in hw iw FloatExtend [second]=Returned extended_second ->
  eval_floating_in hw iw fma_multiply [extended_first;extended_second]=Returned (fp32_binding word) ->
  floating_raw_valid Binary32 word /\ forall units,floating_finite_units Binary32 word=Some units -> Z.abs units<=2^181.
Proof.
  intros hw iw first second extended_first extended_second word First Second H.
  unfold fma_multiply in H;floating_in_reduce_in H;apply eval_floating_payload_returned in H;unfold fp32_binding in H.
  destruct (extend_cases _ _ _ _ First) as [[x [-> Bx]]| ->];
  destruct (extend_cases _ _ _ _ Second) as [[y [-> By]]| ->];
    unfold fp32_binding in H;cbn [eval_floating_payload floating_operation_poison floating_operation_result] in H;
    try discriminate.
  unfold floating_raw_outcome in H.
  destruct (floating_compute_binary Binary32 NearestEven ComputeMultiply x y) as [product|] eqn:P;[|discriminate].
  injection H as ->;exact (fp32_small_product_units _ _ _ Bx By P).
Qed.
(** A signed i32 -> FP32 conversion word is finite with units at most 2^180. *)
Theorem from_i32_operand_ok : forall hw iw input word,
  eval_floating_in hw iw fma_from_i32 [input]=Returned (fp32_binding word) ->
  exists units,floating_finite_units Binary32 word=Some units /\ Z.abs units<=2^180.
Proof.
  intros hw iw input word H.
  unfold fma_from_i32 in H;floating_in_reduce_in H;apply eval_floating_payload_returned in H;unfold fp32_binding in H.
  destruct input as [[t raw|t]|descriptor|[f raw|f]|f descriptor];
    cbn -[signed_bits floating_compute_from_integer] in H;try discriminate.
  injection H as <-;apply fp32_from_integer_units,signed_i32_bound.
Qed.

(** ** Observed terms *)
Lemma fma_collect_in : forall {A} fuel (body:Z->execution_outcome (list A)) index upper step result item,
  fma_collect fuel body index upper step=Returned result -> In item result ->
  exists at_index part,body at_index=Returned part /\ In item part.
Proof.
  intros A fuel body;induction fuel as [|fuel IH];intros index upper step result item H I;cbn in H;
    destruct (index<?upper);try discriminate;try (inversion H;subst;destruct I).
  destruct (body index) as [head|reason| |reason|reason] eqn:B;cbn [bind_execution] in H;try discriminate.
  destruct (fma_collect fuel body (index+step) upper step) as [tail|reason| |reason|reason] eqn:T;
    cbn [bind_execution] in H;try discriminate.
  inversion H;subst;apply in_app_or in I as [I|I];[exists index,head;auto|eapply IH;eassumption].
Qed.
Lemma fma_chain_bindings_in : forall env fmas terms x y,
  fma_chain_bindings env fmas=Returned terms -> In (x,y) terms ->
  exists next l r,In (next,l,r) fmas /\ env l=Some x /\ env r=Some y.
Proof.
  induction fmas as [|[[next l] r] rest IH];intros terms x y H I;cbn [fma_chain_bindings] in H.
  - inversion H;subst;destruct I.
  - unfold fma_term_bindings in H.
    destruct (env l) as [xl|] eqn:L;[|discriminate].
    destruct (env r) as [xr|] eqn:R;cbn [bind_execution] in H;[|discriminate].
    destruct (fma_chain_bindings env rest) as [more| | | |] eqn:More;cbn [bind_execution] in H;try discriminate.
    inversion H;subst;destruct I as [E|I].
    + inversion E;subst;exists next,l,r;repeat split;[left;reflexivity|exact L|exact R].
    + destruct (IH more x y eq_refl I) as [n' [l' [r' [In' [Hl Hr]]]]];exists n',l',r';repeat split;[right;exact In'|exact Hl|exact Hr].
Qed.
Lemma observe_sub_term : forall iw cfg context fuel shape env memory sub terms x y,
  fma_observe_sub iw cfg context fuel shape env memory sub=Returned terms -> In (x,y) terms ->
  exists local remaining after final next l r,
    In (next,l,r) (shape_term_fmas shape) /\
    bind_runtime_values env [loop_induction (shape_sub shape);shape_sub_carry shape]
      [ScalarBinding (make_bits iw Index sub);fma_zero_binding]=Returned local /\
    eval_instruction_prefix fuel iw cfg context (shape_term_prefix shape) local memory=Returned (remaining,(after,final)) /\
    after l=Some x /\ after r=Some y.
Proof.
  intros iw cfg context fuel shape env memory sub terms x y H I;unfold fma_observe_sub in H.
  destruct (bind_runtime_values _ _ _) as [local|reason| |reason|reason] eqn:Bind;cbn [bind_execution] in H;try discriminate.
  destruct (eval_instruction_prefix _ _ _ _ _ local memory) as [[remaining [after final]]|reason| |reason|reason] eqn:Run;
    cbn [bind_execution] in H;try discriminate.
  destruct (fma_chain_bindings_in _ _ _ _ _ H I) as [next [l [r [InF [Hl Hr]]]]].
  exists local,remaining,after,final,next,l,r;auto.
Qed.
(** The value of an FP16-extension operand on the bindings after the term prefix. *)
Lemma half_operand_value : forall iw cfg context fuel shape block_env memory r1 after_block m1 term_env r2 after_term m2 id,
  fma_half_operandb shape id=true ->
  eval_instruction_prefix fuel iw cfg context (shape_block_prefix shape) block_env memory=Returned (r1,(after_block,m1)) ->
  existing_bindings_preserved after_block term_env ->
  eval_instruction_prefix fuel iw cfg context (shape_term_prefix shape) term_env memory=Returned (r2,(after_term,m2)) ->
  exists input value,eval_floating_in (config_hardware cfg) iw FloatExtend [input]=Returned value /\ after_term id=Some value.
Proof.
  intros iw cfg context fuel shape block_env memory r1 after_block m1 term_env r2 after_term m2 id Half Block Into Term.
  apply orb_true_iff in Half as [Half|Half];destruct (fma_extend_result_in _ _ Half) as [source I].
  - destruct (prefix_floating_binding _ _ _ _ _ _ _ _ _ _ _ _ _ Block I) as [values [value [L [V B]]]].
    destruct (lookup_single _ _ _ L) as [input [_ ->]].
    exists input,value;split;[exact V|].
    eapply instruction_prefix_preserves_existing;[exact Term|apply Into;exact B].
  - destruct (prefix_floating_binding _ _ _ _ _ _ _ _ _ _ _ _ _ Term I) as [values [value [L [V B]]]].
    destruct (lookup_single _ _ _ L) as [input [_ ->]].
    exists input,value;split;assumption.
Qed.
Theorem observed_block_provenance : forall iw cfg context fuel shape env memory b terms,
  fma_provenanceb shape=true ->
  fma_observe_block iw cfg context fuel shape env memory b=Returned terms ->
  forall x y,In (x,y) terms -> forall a c,x=fp32_binding a -> y=fp32_binding c -> fma_term_ok a c.
Proof.
  intros iw cfg context fuel shape env memory b terms Check Observe x y I a c -> ->.
  unfold fma_observe_block in Observe.
  destruct (bind_runtime_values _ _ _) as [local|reason| |reason|reason] eqn:Bind;cbn [bind_execution] in Observe;try discriminate.
  destruct (eval_instruction_prefix _ _ _ _ _ local memory) as [[r1 [after_block m1]]|reason| |reason|reason] eqn:Block;
    cbn [bind_execution] in Observe;try discriminate.
  destruct (fma_loop_bounds iw after_block (shape_sub shape)) as [[[lower upper] step]|reason| |reason|reason];
    cbn [bind_execution] in Observe;try discriminate.
  destruct (fma_collect_in _ _ _ _ _ _ _ Observe I) as [sub [part [Sub In]]].
  destruct (observe_sub_term _ _ _ _ _ _ _ _ _ _ _ Sub In) as [term_env [r2 [after_term [m2 [next [l [r [InF [Into [Term [Hx Hy]]]]]]]]]]].
  destruct (fma_provenance_spec _ _ _ _ Check InF) as [p [q [source [Left [P [Q Right]]]]]].
  apply bind_runtime_values_preserves_existing in Into.
  destruct (half_operand_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P Block Into Term) as [ip [vp [Ep Bp]]].
  destruct (half_operand_value _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q Block Into Term) as [iq [vq [Eq Bq]]].
  destruct (prefix_floating_binding _ _ _ _ _ _ _ _ _ _ _ _ _ Term Left) as [values [value [L [V B]]]].
  destruct (lookup_pair _ _ _ _ L) as [xp [xq [Hp [Hq ->]]]].
  rewrite Bp in Hp;rewrite Bq in Hq;injection Hp as <-;injection Hq as <-.
  rewrite Hx in B;injection B as <-.
  destruct (half_product_operand_ok _ _ _ _ _ _ _ Ep Eq V) as [Valid Units].
  destruct (prefix_floating_binding _ _ _ _ _ _ _ _ _ _ _ _ _ Term Right) as [values' [value' [L' [V' B']]]].
  destruct (lookup_single _ _ _ L') as [input [_ ->]].
  rewrite Hy in B';injection B' as <-.
  split;[exact Valid|split;[exact Units|exact (from_i32_operand_ok _ _ _ _ V')]].
Qed.
