(** * Actual transport expansion reconstructs scalar source-lane executions.
    Macro arithmetic establishes the substituted memory-index values.
    Every computation and byte effect uses the existing instruction evaluator. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ExecutionOutcome RuntimeBinding StructuredIR StaticStructured NormalizedVector.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext ThreadStep VectorTransport.
From Kcert.Analyses Require Import memory.RankOneAccess admission.LaunchAdmission admission.IndexQuotientAdmission admission.IndexRemainderAdmission
  prefix.ConstantPrefixBindings.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.BodyCorrespondence memory.GlobalMemoryContext execution.IterationFootprints prefix.PurePrefix vector.VectorScalarRenaming vector.VectorLaneProjection vector.VectorLaneInverse vector.VectorLanePlan vector.VectorLaneEmbedding vector.VectorLaneReference vector.VectorIndexAliases vector.VectorGroupIndices vector.VectorMacroProjection.
Import ListNotations.
Open Scope Z_scope.

Definition vector_prefix_region prefix following := fold_right RegionDo following prefix.

Theorem vector_pure_prefix_region_origin : forall prefix iw cfg context fuel following env memory final,
  Forall (fun instruction=>pure_prefix_instruction instruction=true) prefix ->
  check_execution_context iw context=Returned tt ->
  eval_region_in_context fuel iw cfg context YieldExit [] (vector_prefix_region prefix following) env memory=Returned ([],final) ->
  exists local remaining,
    eval_pure_prefix iw context prefix env=Returned local /\
    eval_region_in_context remaining iw cfg context YieldExit [] following local memory=Returned ([],final).
Proof.
  induction prefix as [|instruction rest IH];intros iw cfg context fuel following env memory final Hpure Hcontext E.
  - exists env,fuel;split;[reflexivity|exact E].
  - inversion Hpure as [|head tail Hhead Htail];subst.
    destruct fuel as [|fuel];cbn [vector_prefix_region fold_right eval_region_in_context] in E;
      rewrite Hcontext in E;cbn [bind_execution] in E;[discriminate|].
    rewrite (pure_instruction_memory_independent iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      instruction env memory Hhead) in E.
    destruct (eval_pure_instruction iw context instruction env) as [middle|r| |r|r] eqn:Emiddle;
      cbn [bind_execution] in E;try discriminate.
    destruct (IH iw cfg context fuel following middle memory final Htail Hcontext E) as [local [remaining [Elocal Etail]]].
    exists local,remaining;split;[cbn [eval_pure_prefix];rewrite Emiddle;cbn [bind_execution];exact Elocal|exact Etail].
Qed.

Theorem vector_elementwise_preserves_existing : forall iw cfg context fuel run instruction before memory after final,
  (exists ids,elementwise_instruction_ids instruction=Some ids) ->
  eval_instruction_in_context iw cfg context fuel run instruction before memory=Returned (after,final) ->
  existing_bindings_preserved before after.
Proof.
  intros iw cfg context fuel run instruction before memory after final [ids Eids] E.
  destruct instruction;cbn [elementwise_instruction_ids] in Eids;try discriminate.
  all:unfold eval_instruction_in_context in E.
  all:destruct (check_execution_context _ _) as [[]|r| |r|r];cbn [bind_execution] in E;try discriminate.
  all:repeat match type of E with
    | context[bind_execution ?outcome ?callback]=>let payload:=fresh "payload" in let reason:=fresh "reason" in
        let equation:=fresh "Eoperation" in destruct outcome as [payload|reason| |reason|reason] eqn:equation;
        cbn [bind_execution] in E;try discriminate end.
  all:try (inversion E;subst;intros id binding Ebind;exact Ebind).
  all:inversion E;subst;eapply bind_fresh_preserves_existing;eassumption.
Qed.

Definition vector_present_alias_agreement pairs (env:runtime_environment) :=
  forall original alias,In (original,alias) pairs -> exists binding,env original=Some binding /\ env alias=Some binding.
Lemma vector_present_alias_agreement_values : forall pairs env,
  vector_present_alias_agreement pairs env -> vector_index_alias_agreement pairs env.
Proof. intros pairs env H original alias Hin;destruct (H _ _ Hin) as [binding [Efirst Esecond]];congruence. Qed.
Lemma vector_present_alias_agreement_preserved : forall pairs before after,
  existing_bindings_preserved before after -> vector_present_alias_agreement pairs before ->
  vector_present_alias_agreement pairs after.
Proof.
  intros pairs before after Hpreserve H original alias Hin;destruct (H _ _ Hin) as [binding [Efirst Esecond]].
  exists binding;split;apply Hpreserve;assumption.
Qed.

Definition vector_group_bindings (canonical:list nat) base_index index (env:runtime_environment) :=
  env base_index=Some (ScalarBinding (Bits Index index)) /\
  forall lane id,nth_error canonical lane=Some id -> env id=Some (ScalarBinding (Bits Index (index+Z.of_nat lane))).

(** A group of [length canonical] lanes uses one transport per four lanes.
    The packet at lane offset zero uses the group element index; a later
    packet uses the canonical induction of its first lane. *)
Definition vector_packet_index base_index (canonical:list nat) offset :=
  match offset with O=>base_index | S _=>nth offset canonical 0%nat end.
Definition vector_packet_canonical (canonical:list nat) offset : lane_four nat :=
  {|lane_zero:=nth offset canonical 0%nat;lane_one:=nth (offset+1) canonical 0%nat;
    lane_two:=nth (offset+2) canonical 0%nat;lane_three:=nth (offset+3) canonical 0%nat|}.

Lemma vector_group_binding_nth : forall canonical base_index index env lane,
  vector_group_bindings canonical base_index index env -> (lane<List.length canonical)%nat ->
  env (nth lane canonical 0%nat)=Some (ScalarBinding (Bits Index (index+Z.of_nat lane))).
Proof. intros canonical base_index index env lane [_ H] Hlane;apply H;apply nth_error_nth';exact Hlane. Qed.

Theorem vector_packet_bindings : forall canonical base_index index env offset,
  vector_group_bindings canonical base_index index env -> (offset+4<=List.length canonical)%nat ->
  env (vector_packet_index base_index canonical offset)=Some (ScalarBinding (Bits Index (index+Z.of_nat offset))) /\
  env (lane_zero (vector_packet_canonical canonical offset))=Some (ScalarBinding (Bits Index (index+Z.of_nat offset))) /\
  env (lane_one (vector_packet_canonical canonical offset))=Some (ScalarBinding (Bits Index (index+Z.of_nat offset+1))) /\
  env (lane_two (vector_packet_canonical canonical offset))=Some (ScalarBinding (Bits Index (index+Z.of_nat offset+2))) /\
  env (lane_three (vector_packet_canonical canonical offset))=Some (ScalarBinding (Bits Index (index+Z.of_nat offset+3))).
Proof.
  intros canonical base_index index env offset Hbindings Hoffset.
  pose proof (vector_group_binding_nth _ _ _ _ offset Hbindings ltac:(lia)) as B0.
  pose proof (vector_group_binding_nth _ _ _ _ (offset+1) Hbindings ltac:(lia)) as B1.
  pose proof (vector_group_binding_nth _ _ _ _ (offset+2) Hbindings ltac:(lia)) as B2.
  pose proof (vector_group_binding_nth _ _ _ _ (offset+3) Hbindings ltac:(lia)) as B3.
  rewrite Nat2Z.inj_add,Z.add_assoc in B1,B2,B3;cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in B1,B2,B3.
  cbn [vector_packet_canonical lane_zero lane_one lane_two lane_three];repeat split;try assumption.
  destruct offset as [|offset];cbn [vector_packet_index];[rewrite Z.add_0_r;exact (proj1 Hbindings)|exact B0].
Qed.

Lemma vector_group_bindings_preserved : forall canonical base_index index before after,
  existing_bindings_preserved before after -> vector_group_bindings canonical base_index index before ->
  vector_group_bindings canonical base_index index after.
Proof.
  intros canonical base_index index before after Hpreserve [Ebase Elanes].
  split;[apply Hpreserve;exact Ebase|intros lane id Eid;apply Hpreserve;apply Elanes;exact Eid].
Qed.

(** * Modular-consecutive packets.
    A lane copy of [r = remui i, p], where [i] is the canonical induction of
    lane [k] and [p] is a checked prefix constant [d], records the fact that
    [r] holds [(index+k) mod d]. When four divides both [d] and the first
    element index of a packet, four such facts at consecutive lanes hold
    consecutive values; the existing transport arithmetic then reproduces them. *)
Definition vector_divisor_ok (divisor:Z) := 0<divisor<2147483648 /\ divisor mod 4=0.
Definition vector_divisor_okb (divisor:Z) := (0<?divisor) && (divisor<?2147483648) && (divisor mod 4=?0).
Lemma vector_divisor_okb_sound : forall divisor,vector_divisor_okb divisor=true -> vector_divisor_ok divisor.
Proof.
  intros divisor H;unfold vector_divisor_okb in H;rewrite !Bool.andb_true_iff,!Z.ltb_lt,Z.eqb_eq in H.
  unfold vector_divisor_ok;lia.
Qed.
Lemma vector_divisor_half : forall iw,2147483648<=scalar_half iw Index.
Proof. intros [];apply Z.leb_le;reflexivity. Qed.

Definition vector_modular_invariant (divisors:list (nat*Z)) (facts:list (nat*nat*Z)) index (env:runtime_environment) :=
  (forall id divisor,In (id,divisor) divisors -> vector_divisor_ok divisor /\ env id=Some (ScalarBinding (Bits Index divisor))) /\
  (forall id lane divisor,In (id,lane,divisor) facts -> vector_divisor_ok divisor /\
    env id=Some (ScalarBinding (Bits Index ((index+Z.of_nat lane) mod divisor)))).

Definition vector_divisor_bindings (divisors:list (nat*Z)) (env:runtime_environment) :=
  forall id divisor,In (id,divisor) divisors -> vector_divisor_ok divisor /\ env id=Some (ScalarBinding (Bits Index divisor)).
Lemma vector_divisor_bindings_initial : forall divisors index env,
  vector_divisor_bindings divisors env -> vector_modular_invariant divisors [] index env.
Proof. intros divisors index env H;split;[exact H|intros id lane divisor []]. Qed.
Lemma vector_divisor_bindings_preserved : forall divisors before after,
  existing_bindings_preserved before after -> vector_divisor_bindings divisors before -> vector_divisor_bindings divisors after.
Proof.
  intros divisors before after Hpreserve H id divisor Hin;destruct (H _ _ Hin) as [Hok B];split;[exact Hok|apply Hpreserve;exact B].
Qed.
Lemma vector_width_quad_index : forall width index,
  Nat.modulo width 4=O -> (Z.of_nat width*index) mod 4=0.
Proof.
  intros width index H;apply Nat.Lcm0.mod_divide in H as [k Ek];subst width.
  rewrite Nat2Z.inj_mul;change (Z.of_nat 4) with 4.
  replace (Z.of_nat k*4*index) with ((Z.of_nat k*index)*4) by ring;apply Z.mod_mul;lia.
Qed.

Fixpoint vector_lane_position (canonical:list nat) id : option nat := match canonical with
  | []=>None
  | head::rest=>if Nat.eqb head id then Some O else option_map S (vector_lane_position rest id) end.
Lemma vector_lane_position_some : forall canonical id lane,
  vector_lane_position canonical id=Some lane -> nth_error canonical lane=Some id.
Proof.
  induction canonical as [|head rest IH];intros id lane E;cbn [vector_lane_position] in E;[discriminate|].
  destruct (Nat.eqb head id) eqn:Ehead;[apply Nat.eqb_eq in Ehead;inversion E;subst;reflexivity|].
  destruct (vector_lane_position rest id) as [other|] eqn:Eother;cbn in E;[|discriminate].
  inversion E;subst lane;cbn;apply IH;exact Eother.
Qed.
Definition vector_divisor_lookup (divisors:list (nat*Z)) id :=
  match find (fun entry=>Nat.eqb id (fst entry)) divisors with Some entry=>Some (snd entry) | None=>None end.
Lemma vector_divisor_lookup_in : forall divisors id divisor,
  vector_divisor_lookup divisors id=Some divisor -> In (id,divisor) divisors.
Proof.
  intros divisors id divisor E;unfold vector_divisor_lookup in E.
  destruct (find (fun entry=>Nat.eqb id (fst entry)) divisors) as [[first second]|] eqn:Efind;[|discriminate].
  inversion E;subst second;apply find_some in Efind as [Hin Heq];cbn in Heq;apply Nat.eqb_eq in Heq;subst;exact Hin.
Qed.
Definition vector_remainder_fact divisors canonical instruction : option (nat*nat*Z) := match instruction with
  | ScalarInstruction result {|scalar_instruction:=Binary RemU;scalar_operands:=[Index;Index];scalar_result:=Index;scalar_properties:=[]|}
      [numerator;divisor]=>
      match vector_lane_position canonical numerator,vector_divisor_lookup divisors divisor with
      | Some lane,Some value=>Some (result,lane,value) | _,_=>None end
  | _=>None end.
Definition vector_extend_facts divisors canonical instruction facts :=
  match vector_remainder_fact divisors canonical instruction with Some fact=>fact::facts | None=>facts end.
Lemma vector_remainder_fact_shape : forall divisors canonical instruction result lane value,
  vector_remainder_fact divisors canonical instruction=Some (result,lane,value) ->
  exists numerator divisor,instruction=ScalarInstruction result index_remainder_operation [numerator;divisor] /\
    nth_error canonical lane=Some numerator /\ In (divisor,value) divisors.
Proof.
  intros divisors canonical instruction result lane value E.
  destruct instruction;cbn [vector_remainder_fact] in E;try discriminate.
  repeat match type of E with
    | context[match ?x with _=>_ end]=>let H:=fresh "E" in destruct x eqn:H;try discriminate
    end.
  inversion E;subst.
  match goal with
  | P:vector_lane_position _ ?n=Some _,D:vector_divisor_lookup _ ?d=Some _ |- _=>
      exists n,d;split;[reflexivity|split;[apply vector_lane_position_some;exact P|apply vector_divisor_lookup_in;exact D]]
  end.
Qed.

Theorem vector_index_remainder_binding : forall iw context result numerator divisor n d env local,
  check_execution_context iw context=Returned tt ->
  env numerator=Some (ScalarBinding (Bits Index n)) -> env divisor=Some (ScalarBinding (Bits Index d)) ->
  0<=n<scalar_half iw Index -> 0<d<scalar_half iw Index ->
  eval_pure_instruction iw context (ScalarInstruction result index_remainder_operation [numerator;divisor]) env=Returned local ->
  local result=Some (ScalarBinding (Bits Index (n mod d))).
Proof.
  intros iw context result numerator divisor n d env local Hcontext Bn Bd Hn Hd E.
  assert (Hnw:value_well_formed iw (Bits Index n)) by (unfold value_well_formed;pose proof (index_half_modulus iw);lia).
  assert (Hdw:value_well_formed iw (Bits Index d)) by (unfold value_well_formed;pose proof (index_half_modulus iw);lia).
  assert (Hrw:value_well_formed iw (Bits Index (n mod d))).
  { unfold value_well_formed;pose proof (index_half_modulus iw);pose proof (Z.mod_pos_bound n d ltac:(lia));lia. }
  unfold eval_pure_instruction in E;rewrite Hcontext in E;cbn [lookup_scalars bind_execution] in E.
  rewrite Bn,Bd in E;cbn [bind_execution] in E;rewrite (index_remainder_eval iw n d Hnw Hdw ltac:(lia)) in E.
  unfold make_bits in E;rewrite (normalize_bits_small _ _ _ Hrw) in E;cbn [bind_execution] in E.
  eapply bind_fresh_lookup;exact E.
Qed.

Lemma vector_modular_invariant_preserved : forall divisors facts index before after,
  existing_bindings_preserved before after -> vector_modular_invariant divisors facts index before ->
  vector_modular_invariant divisors facts index after.
Proof.
  intros divisors facts index before after Hpreserve [Hdivisors Hfacts];split.
  - intros id divisor Hin;destruct (Hdivisors _ _ Hin) as [Hok B];split;[exact Hok|apply Hpreserve;exact B].
  - intros id lane divisor Hin;destruct (Hfacts _ _ _ Hin) as [Hok B];split;[exact Hok|apply Hpreserve;exact B].
Qed.

Theorem vector_extend_facts_step : forall divisors canonical base_index facts index iw cfg context fuel run instruction env memory after final,
  check_execution_context iw context=Returned tt ->
  vector_group_bindings canonical base_index index env -> 0<=index -> index+Z.of_nat (List.length canonical)<=scalar_half iw Index ->
  vector_modular_invariant divisors facts index env -> existing_bindings_preserved env after ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (after,final) ->
  vector_modular_invariant divisors (vector_extend_facts divisors canonical instruction facts) index after.
Proof.
  intros divisors canonical base_index facts index iw cfg context fuel run instruction env memory after final
    Hcontext Hbindings Hindex Hlast Hinvariant Hpreserve E.
  pose proof (vector_modular_invariant_preserved _ _ _ _ _ Hpreserve Hinvariant) as Hafter.
  unfold vector_extend_facts;destruct (vector_remainder_fact divisors canonical instruction) as [[[result lane] value]|] eqn:Efact;
    [|exact Hafter].
  destruct (vector_remainder_fact_shape _ _ _ _ _ _ Efact) as [numerator [divisor [-> [Elane Hdivisor]]]].
  destruct Hinvariant as [Hdivisors Hfacts].
  destruct (Hdivisors _ _ Hdivisor) as [Hok Bdivisor].
  pose proof (proj2 Hbindings _ _ Elane) as Bnumerator.
  assert (Hlane:(lane<List.length canonical)%nat) by (apply nth_error_Some;rewrite Elane;discriminate).
  rewrite (pure_instruction_memory_independent iw cfg context fuel run
    (ScalarInstruction result index_remainder_operation [numerator;divisor]) env memory eq_refl) in E.
  destruct (eval_pure_instruction iw context (ScalarInstruction result index_remainder_operation [numerator;divisor]) env)
    as [local|r| |r|r] eqn:Elocal;cbn [bind_execution] in E;try discriminate;inversion E;subst local final.
  pose proof (vector_divisor_half iw) as Hhalf;destruct Hok as [Hpositive Hfour].
  assert (Hn:0<=index+Z.of_nat lane<scalar_half iw Index) by lia.
  assert (Hd:0<value<scalar_half iw Index) by lia.
  pose proof (vector_index_remainder_binding iw context result numerator divisor (index+Z.of_nat lane) value env after
    Hcontext Bnumerator Bdivisor Hn Hd Elocal) as Bresult.
  destruct Hafter as [Hdivisors_after Hfacts_after];split;[exact Hdivisors_after|].
  intros id other divisor' [Heq|Hin];[inversion Heq;subst id other divisor'|apply Hfacts_after;exact Hin].
  split;[split;assumption|exact Bresult].
Qed.

(** The index of a modular packet is computed by five fresh index operations,
    [4 * ((b / 4) mod (d / 4))] for the packet's first element index [b]. It
    equals [b mod d] and its interval, unlike the remainder's, stays three
    below [d], so the existing interval admission bounds the transport. *)
Definition vector_modular_index_prefix base packet quarter : list structured_instruction :=
  [ScalarInstruction base (vector_index_constant_operation 4) [];
   ScalarInstruction (base+1)%nat (vector_index_constant_operation quarter) [];
   ScalarInstruction (base+2)%nat index_quotient_operation [packet;base];
   ScalarInstruction (base+3)%nat index_remainder_operation [(base+2)%nat;(base+1)%nat];
   ScalarInstruction (base+4)%nat (index_arithmetic_operation IndexProduct) [(base+3)%nat;base]].

Lemma vector_scalar_binary_eval : forall iw context result operation first second x y value env,
  check_execution_context iw context=Returned tt ->
  env first=Some (ScalarBinding (Bits Index x)) -> env second=Some (ScalarBinding (Bits Index y)) ->
  eval_scalar iw operation [Bits Index x;Bits Index y]=Returned (make_bits iw Index value) ->
  value_well_formed iw (Bits Index value) ->
  eval_pure_instruction iw context (ScalarInstruction result operation [first;second]) env=
    bind_fresh env result (ScalarBinding (Bits Index value)).
Proof.
  intros iw context result operation first second x y value env Hcontext Efirst Esecond Eeval Hvalue.
  unfold eval_pure_instruction;rewrite Hcontext;cbn [lookup_scalars bind_execution].
  rewrite Efirst,Esecond;cbn [bind_execution];rewrite Eeval;unfold make_bits;rewrite (normalize_bits_small _ _ _ Hvalue).
  reflexivity.
Qed.

Lemma vector_modular_index_shift : forall value divisor,
  0<=value -> value mod 4=0 -> vector_divisor_ok divisor -> (value/4) mod (divisor/4)*4=value mod divisor.
Proof.
  intros value divisor Hvalue Hfour [Hpositive Hdivisor].
  apply Z.mod_divide in Hfour as [a Ea];[|lia];apply Z.mod_divide in Hdivisor as [n En];[|lia];subst value divisor.
  rewrite !Z.div_mul by lia;symmetry;apply Z.mul_mod_distr_r;lia.
Qed.

Theorem vector_modular_index_values : forall iw context base packet divisor value before after,
  check_execution_context iw context=Returned tt ->
  before packet=Some (ScalarBinding (Bits Index value)) -> 0<=value<scalar_half iw Index -> value mod 4=0 ->
  vector_divisor_ok divisor ->
  eval_pure_prefix iw context (vector_modular_index_prefix base packet (divisor/4)) before=Returned after ->
  after (base+4)%nat=Some (ScalarBinding (Bits Index (value mod divisor))).
Proof.
  intros iw context base packet divisor value before after Hcontext Bpacket Hvalue Hfour Hok E.
  pose proof (vector_divisor_half iw) as Hhalf;pose proof (index_half_modulus iw) as Hmod.
  pose proof Hok as [Hd _].
  pose (quarter:=divisor/4).
  assert (Hquarter:0<quarter<divisor) by (unfold quarter;destruct Hok as [_ H];apply Z.mod_divide in H as [n ->];[|lia];
    rewrite Z.div_mul by lia;lia).
  assert (W4:value_well_formed iw (Bits Index 4)) by (unfold value_well_formed;lia).
  assert (Wq:value_well_formed iw (Bits Index quarter)) by (unfold value_well_formed;lia).
  assert (Wv:value_well_formed iw (Bits Index value)) by (unfold value_well_formed;lia).
  assert (Hdiv:0<=value/4<=value) by (split;[apply Z.div_pos|apply Z.div_le_upper_bound];lia).
  assert (Wd:value_well_formed iw (Bits Index (value/4))) by (unfold value_well_formed;lia).
  pose proof (Z.mod_pos_bound (value/4) quarter ltac:(lia)) as Hrem.
  assert (Wr:value_well_formed iw (Bits Index ((value/4) mod quarter))) by (unfold value_well_formed;lia).
  assert (Hq4:4*quarter<=divisor) by (unfold quarter;apply Z.mul_div_le;lia).
  assert (Wp:value_well_formed iw (Bits Index ((value/4) mod quarter*4))) by (unfold value_well_formed;nia).
  unfold vector_modular_index_prefix in E;fold quarter in E;cbn [eval_pure_prefix] in E.
  destruct (eval_pure_instruction _ _ _ before) as [e1|r| |r|r] eqn:E1;cbn [bind_execution] in E;try discriminate.
  destruct (eval_pure_instruction _ _ _ e1) as [e2|r| |r|r] eqn:E2;cbn [bind_execution] in E;try discriminate.
  destruct (eval_pure_instruction _ _ _ e2) as [e3|r| |r|r] eqn:E3;cbn [bind_execution] in E;try discriminate.
  destruct (eval_pure_instruction _ _ _ e3) as [e4|r| |r|r] eqn:E4;cbn [bind_execution] in E;try discriminate.
  destruct (eval_pure_instruction _ _ _ e4) as [e5|r| |r|r] eqn:E5;cbn [bind_execution] in E;try discriminate.
  inversion E;subst after.
  assert (C1:e1 base=Some (ScalarBinding (Bits Index 4))).
  { pose proof (index_constant_binding_runtime iw context (ScalarInstruction base (vector_index_constant_operation 4) []) before e1 base 4 eq_refl E1) as B.
    unfold make_bits in B;rewrite (normalize_bits_small _ _ _ W4) in B;exact B. }
  assert (C2:e2 (base+1)%nat=Some (ScalarBinding (Bits Index quarter))).
  { pose proof (index_constant_binding_runtime iw context (ScalarInstruction (base+1)%nat (vector_index_constant_operation quarter) []) e1 e2 (base+1)%nat quarter eq_refl E2) as B.
    unfold make_bits in B;rewrite (normalize_bits_small _ _ _ Wq) in B;exact B. }
  assert (P2:e2 packet=Some (ScalarBinding (Bits Index value))).
  { eapply pure_instruction_preserves_existing;[exact E2|];eapply pure_instruction_preserves_existing;[exact E1|exact Bpacket]. }
  assert (C12:e2 base=Some (ScalarBinding (Bits Index 4))) by (eapply pure_instruction_preserves_existing;[exact E2|exact C1]).
  rewrite (vector_scalar_binary_eval iw context (base+2)%nat index_quotient_operation packet base value 4 (value/4) e2
    Hcontext P2 C12 (index_quotient_eval iw value 4 Wv W4 ltac:(lia)) Wd) in E3.
  pose proof (bind_fresh_lookup _ _ _ _ E3) as Q3.
  assert (C23:e3 (base+1)%nat=Some (ScalarBinding (Bits Index quarter))) by (eapply bind_fresh_preserves_existing;[exact E3|exact C2]).
  rewrite (vector_scalar_binary_eval iw context (base+3)%nat index_remainder_operation (base+2)%nat (base+1)%nat (value/4) quarter
    ((value/4) mod quarter) e3 Hcontext Q3 C23 (index_remainder_eval iw (value/4) quarter Wd Wq ltac:(lia)) Wr) in E4.
  pose proof (bind_fresh_lookup _ _ _ _ E4) as R4.
  assert (C14:e4 base=Some (ScalarBinding (Bits Index 4))).
  { eapply bind_fresh_preserves_existing;[exact E4|];eapply bind_fresh_preserves_existing;[exact E3|exact C12]. }
  rewrite (vector_scalar_binary_eval iw context (base+4)%nat (index_arithmetic_operation IndexProduct) (base+3)%nat base
    ((value/4) mod quarter) 4 ((value/4) mod quarter*4) e4 Hcontext R4 C14
    (index_arithmetic_eval iw IndexProduct _ _ Wr W4) Wp) in E5.
  rewrite (bind_fresh_lookup _ _ _ _ E5);unfold quarter;rewrite vector_modular_index_shift by (try assumption;lia);reflexivity.
Qed.

Lemma vector_offset_quad : forall index offset,
  index mod 4=0 -> Nat.modulo offset 4=O -> (index+Z.of_nat offset) mod 4=0.
Proof.
  intros index offset Hfour Hoffset;apply Nat.Lcm0.mod_divide in Hoffset as [k Ek];subst offset.
  rewrite Nat2Z.inj_mul;change (Z.of_nat 4) with 4.
  rewrite Z.add_mod,Z.mod_mul,Hfour by lia;reflexivity.
Qed.

Theorem vector_modular_index_fact : forall canonical base_index divisors facts offset divisor index iw context base before after,
  check_execution_context iw context=Returned tt ->
  vector_group_bindings canonical base_index index before -> vector_modular_invariant divisors facts index before ->
  (offset+4<=List.length canonical)%nat -> Nat.modulo offset 4=O -> vector_divisor_ok divisor ->
  0<=index -> index+Z.of_nat (List.length canonical)<=scalar_half iw Index -> index mod 4=0 ->
  eval_pure_prefix iw context (vector_modular_index_prefix base (vector_packet_index base_index canonical offset) (divisor/4)) before=
    Returned after ->
  vector_modular_invariant divisors (((base+4)%nat,offset,divisor)::facts) index after.
Proof.
  intros canonical base_index divisors facts offset divisor index iw context base before after
    Hcontext Hbindings Hinvariant Hwidth Hoffset Hok Hindex Hlast Hfour Eprefix.
  pose proof (pure_prefix_preserves_existing _ _ _ _ _ Eprefix) as Hpreserve.
  destruct (vector_modular_invariant_preserved _ _ _ _ _ Hpreserve Hinvariant) as [Hdivisors Hfacts].
  destruct (vector_packet_bindings _ _ _ _ offset Hbindings Hwidth) as [Bpacket _].
  pose proof (vector_modular_index_values iw context base _ divisor (index+Z.of_nat offset) before after Hcontext Bpacket
    ltac:(lia) (vector_offset_quad _ _ Hfour Hoffset) Hok Eprefix) as B.
  split;[exact Hdivisors|].
  intros id lane divisor' [Heq|Hin];[inversion Heq;subst id lane divisor';split;[exact Hok|exact B]|apply Hfacts;exact Hin].
Qed.

Theorem vector_modular_prefix_scope : forall iw context base packet quarter before after id,
  (id<base)%nat ->
  eval_pure_prefix iw context (vector_modular_index_prefix base packet quarter) before=Returned after -> after id=before id.
Proof.
  intros iw context base packet quarter before after id Hid E.
  eapply (vector_pure_scalar_prefix_scope (vector_modular_index_prefix base packet quarter) iw context before after id);[|exact E].
  unfold vector_modular_index_prefix;cbn [flat_map instruction_result_ids app];intros Hin;
    repeat destruct Hin as [Heq|Hin];try contradiction;lia.
Qed.

Theorem vector_modular_prefix_preserves_lane_projection : forall iw context base packet quarter before after bound fresh width lane local_ids source,
  (bound<=fresh)%nat -> (lane<width)%nat -> (fresh+width*bound<=base)%nat ->
  vector_renamed_environment bound (vector_lane_rename bound fresh lane local_ids) source before ->
  eval_pure_prefix iw context (vector_modular_index_prefix base packet quarter) before=Returned after ->
  vector_renamed_environment bound (vector_lane_rename bound fresh lane local_ids) source after.
Proof.
  intros iw context base packet quarter before after bound fresh width lane local_ids source Hfresh Hlane Hbase Hprojection E id Hid.
  rewrite (vector_modular_prefix_scope iw context base packet quarter before after
    (vector_lane_rename bound fresh lane local_ids id)
    ltac:(pose proof (vector_lane_name_below_macro bound fresh width lane local_ids id Hfresh Hlane Hid);lia) E).
  apply Hprojection;exact Hid.
Qed.

Definition vector_packet_lanes canonical base_index (facts:list (nat*nat*Z)) offset transport (lanes:lane_four nat) :=
  (normalized_vector_index transport=vector_packet_index base_index canonical offset /\ lanes=vector_packet_canonical canonical offset) \/
  (exists divisor,In (normalized_vector_index transport,offset,divisor) facts /\ Nat.modulo offset 4=O /\
    In (lane_zero lanes,offset,divisor) facts /\ In (lane_one lanes,(offset+1)%nat,divisor) facts /\
    In (lane_two lanes,(offset+2)%nat,divisor) facts /\ In (lane_three lanes,(offset+3)%nat,divisor) facts).

Lemma vector_consecutive_mod : forall base divisor shift,
  0<=base -> 0<divisor -> base mod 4=0 -> divisor mod 4=0 -> 0<=shift<4 ->
  (base+shift) mod divisor=base mod divisor+shift.
Proof.
  intros base divisor shift Hbase Hdivisor Hfour_base Hfour_divisor Hshift.
  apply Z.mod_divide in Hfour_base as [m Em];[|lia];apply Z.mod_divide in Hfour_divisor as [n En];[|lia].
  pose proof (Z.mod_pos_bound base divisor Hdivisor) as Hbound.
  assert (Hresidue:(base mod divisor) mod 4=0).
  { rewrite (Z.mod_eq base divisor) by lia;set (q:=base/divisor).
    replace (base-divisor*q) with ((m-n*q)*4) by (rewrite Em,En;ring);apply Z.mod_mul;lia. }
  apply Z.mod_divide in Hresidue as [k Ek];[|lia].
  pose proof (Z.div_mod base divisor ltac:(lia)) as Hsplit.
  symmetry;apply Z.mod_unique with (q:=base/divisor);lia.
Qed.

Theorem vector_packet_lane_values : forall canonical base_index divisors facts offset transport lanes index env iw,
  vector_packet_lanes canonical base_index facts offset transport lanes ->
  vector_group_bindings canonical base_index index env -> vector_modular_invariant divisors facts index env ->
  (offset+4<=List.length canonical)%nat -> 0<=index -> index+Z.of_nat (List.length canonical)<=scalar_half iw Index ->
  index mod 4=0 ->
  exists value,0<=value /\ value+3<scalar_half iw Index /\
    env (normalized_vector_index transport)=Some (ScalarBinding (Bits Index value)) /\
    env (lane_zero lanes)=Some (ScalarBinding (Bits Index value)) /\
    env (lane_one lanes)=Some (ScalarBinding (Bits Index (value+1))) /\
    env (lane_two lanes)=Some (ScalarBinding (Bits Index (value+2))) /\
    env (lane_three lanes)=Some (ScalarBinding (Bits Index (value+3))).
Proof.
  intros canonical base_index divisors facts offset transport lanes index env iw
    [[Eindex Elanes]|[divisor [Hindex_fact [Hoffset [H0 [H1 [H2 H3]]]]]]] Hbindings [Hdivisors Hfacts] Hwidth Hnonnegative Hlast Hfour.
  - destruct (vector_packet_bindings _ _ _ _ offset Hbindings Hwidth) as [Bbase [Bzero [Bone [Btwo Bthree]]]].
    exists (index+Z.of_nat offset);subst lanes;rewrite Eindex;repeat split;try assumption;lia.
  - destruct (Hfacts _ _ _ H0) as [[Hpositive Hdivisor] B0].
    destruct (Hfacts _ _ _ H1) as [_ B1];destruct (Hfacts _ _ _ H2) as [_ B2];destruct (Hfacts _ _ _ H3) as [_ B3].
    destruct (Hfacts _ _ _ Hindex_fact) as [_ Bindex].
    pose proof (vector_offset_quad _ _ Hfour Hoffset) as Hbase.
    assert (Hshift:forall shift,0<=shift<4 ->
      (index+Z.of_nat offset+shift) mod divisor=(index+Z.of_nat offset) mod divisor+shift).
    { intros shift Hshift;apply vector_consecutive_mod;try assumption;lia. }
    rewrite !Nat2Z.inj_add,!Z.add_assoc in B1,B2,B3;cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in B1,B2,B3.
    rewrite (Hshift 1 ltac:(lia)) in B1;rewrite (Hshift 2 ltac:(lia)) in B2;rewrite (Hshift 3 ltac:(lia)) in B3.
    pose proof (Z.mod_pos_bound (index+Z.of_nat offset+3) divisor ltac:(lia)) as Hrange.
    rewrite (Hshift 3 ltac:(lia)) in Hrange.
    pose proof (vector_divisor_half iw).
    pose proof (Z.mod_pos_bound (index+Z.of_nat offset) divisor ltac:(lia)).
    exists ((index+Z.of_nat offset) mod divisor);repeat split;try assumption;lia.
Qed.

Theorem vector_macro_alias_present : forall canonical base_index divisors facts offset transport lanes index iw context before after,
  check_execution_context iw context=Returned tt ->
  vector_packet_lanes canonical base_index facts offset transport lanes ->
  vector_group_bindings canonical base_index index before -> vector_modular_invariant divisors facts index before ->
  (offset+4<=List.length canonical)%nat -> 0<=index -> index+Z.of_nat (List.length canonical)<=scalar_half iw Index ->
  index mod 4=0 ->
  eval_pure_prefix iw context (vector_group_index_prefix transport) before=Returned after ->
  vector_present_alias_agreement (vector_macro_index_aliases transport lanes) after /\
  vector_group_bindings canonical base_index index after /\ vector_modular_invariant divisors facts index after.
Proof.
  intros canonical base_index divisors facts offset transport lanes index iw context before after
    Hcontext Hlanes Hbindings Hinvariant Hwidth Hindex Hlast Hfour Eprefix.
  pose proof (pure_prefix_preserves_existing _ _ _ _ _ Eprefix) as Hpreserve.
  destruct (vector_packet_lane_values _ _ _ _ _ _ _ _ _ iw Hlanes Hbindings Hinvariant Hwidth Hindex Hlast Hfour)
    as [value [Hvalue [Hbound [Bindex [Bzero [Bone [Btwo Bthree]]]]]]].
  destruct (vector_group_index_values transport iw context before after value Hcontext Bindex Hvalue Hbound Eprefix)
    as [Vzero [Vone [Vtwo Vthree]]].
  split;[|split;[eapply vector_group_bindings_preserved;eassumption|eapply vector_modular_invariant_preserved;eassumption]].
  pose proof (Hpreserve _ _ Bzero) as Pzero;pose proof (Hpreserve _ _ Bone) as Pone;
    pose proof (Hpreserve _ _ Btwo) as Ptwo;pose proof (Hpreserve _ _ Bthree) as Pthree.
  cbn [normalized_vector_indices lane_zero lane_one lane_two lane_three] in Vzero,Vone,Vtwo,Vthree.
  intros original alias Hin;unfold vector_macro_index_aliases in Hin;
    destruct lanes as [l0 l1 l2 l3];cbn [four_lanes combine lane_zero lane_one lane_two lane_three] in Hin,Pzero,Pone,Ptwo,Pthree.
  destruct Hin as [Heq|[Heq|[Heq|[Heq|Hfalse]]]];[| | | |contradiction];inversion Heq;subst original alias.
  all:eexists;split;eassumption.
Qed.

Inductive vector_expanded_lane_template bound fresh local_ids canonical base_index (divisors:list (nat*Z)) :
    list (nat*nat*Z) -> list (nat*nat) -> list structured_region -> structured_region -> structured_region -> list structured_region -> Prop :=
| VectorExpandedEnd : forall facts aliases bodies,
    Forall (fun body=>body=RegionEnd YieldExit []) bodies ->
    vector_expanded_lane_template bound fresh local_ids canonical base_index divisors facts aliases bodies
      (RegionEnd YieldExit []) (RegionEnd YieldExit []) bodies
| VectorExpandedStep : forall facts aliases bodies lane instruction following renamed expanded erased final,
    nth_error bodies lane=Some (RegionDo instruction following) -> (lane<List.length canonical)%nat ->
    bounded_elementwise_instruction bound instruction ->
    (forall result,In result (instruction_result_ids instruction) -> In result local_ids) ->
    vector_rename_instruction (vector_lane_rename bound fresh lane local_ids) instruction=Some renamed ->
    vector_expanded_lane_template bound fresh local_ids canonical base_index divisors
      (vector_extend_facts divisors canonical renamed facts) aliases
      (vector_replace_lane lane following bodies) expanded erased final ->
    vector_expanded_lane_template bound fresh local_ids canonical base_index divisors facts aliases bodies
      (RegionDo (vector_alias_memory_instruction aliases renamed) expanded) (RegionDo renamed erased) final
| VectorExpandedMacro : forall facts aliases bodies transport offset lanes expanded erased final,
    vector_packet_lanes canonical base_index facts offset transport lanes ->
    (offset+4<=List.length canonical)%nat ->
    (fresh+List.length canonical*bound<=normalized_vector_fresh_base transport)%nat ->
    vector_expanded_lane_template bound fresh local_ids canonical base_index divisors facts
      (vector_macro_index_aliases transport lanes) bodies expanded erased final ->
    vector_expanded_lane_template bound fresh local_ids canonical base_index divisors facts aliases bodies
      (vector_prefix_region (vector_group_index_prefix transport) expanded) erased final
| VectorExpandedModularIndex : forall facts aliases bodies base offset divisor expanded erased final,
    (offset+4<=List.length canonical)%nat -> Nat.modulo offset 4=O -> vector_divisor_ok divisor ->
    (fresh+List.length canonical*bound<=base)%nat ->
    vector_expanded_lane_template bound fresh local_ids canonical base_index divisors (((base+4)%nat,offset,divisor)::facts)
      aliases bodies expanded erased final ->
    vector_expanded_lane_template bound fresh local_ids canonical base_index divisors facts aliases bodies
      (vector_prefix_region (vector_modular_index_prefix base (vector_packet_index base_index canonical offset) (divisor/4)) expanded)
      erased final.

Theorem vector_expanded_template_erased_plan : forall bound fresh local_ids canonical base_index divisors facts aliases bodies expanded erased final,
  vector_expanded_lane_template bound fresh local_ids canonical base_index divisors facts aliases bodies expanded erased final ->
  exists lanes,vector_lane_body_plan bound fresh local_ids bodies lanes erased final.
Proof.
  intros bound fresh local_ids canonical base_index divisors facts aliases bodies expanded erased final H;induction H.
  - exists [];constructor;exact H.
  - destruct IHvector_expanded_lane_template as [lanes Hplan];exists (lane::lanes);econstructor;eassumption.
  - exact IHvector_expanded_lane_template.
  - exact IHvector_expanded_lane_template.
Qed.

Theorem vector_expanded_lane_actual_inverse : forall bound fresh local_ids canonical base_index divisors facts aliases bodies expanded erased final_bodies,
  vector_expanded_lane_template bound fresh local_ids canonical base_index divisors facts aliases bodies expanded erased final_bodies ->
  forall iw cfg context sources merged memory fuel index final,
    vector_source_bodies sources=bodies -> (bound<=fresh)%nat ->
    check_execution_context iw context=Returned tt -> memory_global_domains memory ->
    vector_lane_projections bound fresh local_ids sources merged ->
    (forall lane source,nth_error sources lane=Some source -> (lane<List.length canonical)%nat) ->
    vector_present_alias_agreement aliases merged -> vector_group_bindings canonical base_index index merged ->
    vector_modular_invariant divisors facts index merged -> index mod 4=0 ->
    0<=index -> index+Z.of_nat (List.length canonical)<=scalar_half iw Index ->
    eval_region_in_context fuel iw cfg context YieldExit [] expanded merged memory=Returned ([],final) ->
  exists steps final_sources,
    vector_scalar_lane_plan bound fresh local_ids iw cfg context sources memory erased steps final_sources final /\
    vector_source_bodies final_sources=final_bodies /\ memory_global_domains final.
Proof.
  intros bound fresh local_ids canonical base_index divisors facts aliases bodies expanded erased final_bodies Htemplate.
  induction Htemplate as [facts aliases bodies Hfinished|
    facts aliases bodies lane instruction following renamed expanded erased final_bodies Ebody Hlane Hbounded Hlocals Erename Htail IH|
    facts aliases bodies transport offset lanes expanded erased final_bodies Hpacket Hoffset Hmacro Htail IH|
    facts aliases bodies base offset divisor expanded erased final_bodies Hoffset Hquad Hok Hbase Htail IH];
    intros iw cfg context sources merged memory fuel index final Ebodies Hfresh Hcontext Hglobal Hprojections Hlanes Hpresent Hbindings
      Hmodular Hfour Hnonnegative Hindex E.
  - destruct fuel;cbn [eval_region_in_context] in E;rewrite Hcontext in E;cbn [bind_execution] in E;[discriminate|].
    cbn in E;inversion E;subst final.
    exists 0%nat,sources;split;[|auto].
    constructor;unfold vector_lane_sources_finished;rewrite <-Ebodies in Hfinished;
      unfold vector_source_bodies in Hfinished;apply Forall_map in Hfinished;exact Hfinished.
  - assert (Esource_body:nth_error (vector_source_bodies sources) lane=Some (RegionDo instruction following)) by (rewrite Ebodies;exact Ebody).
    unfold vector_source_bodies in Esource_body;rewrite nth_error_map in Esource_body.
    destruct (nth_error sources lane) as [[source_body source_env]|] eqn:Esource;[|discriminate].
    inversion Esource_body;subst source_body.
    destruct fuel as [|fuel];cbn [eval_region_in_context] in E;
      rewrite Hcontext in E;cbn [bind_execution] in E;[discriminate|].
    rewrite (vector_alias_memory_instruction_execution aliases iw cfg context fuel (eval_region_in_context fuel iw cfg context)
      renamed merged memory (vector_present_alias_agreement_values _ _ Hpresent)) in E.
    destruct (eval_instruction_in_context iw cfg context fuel (eval_region_in_context fuel iw cfg context) renamed merged memory)
      as [[after middle]|r| |r|r] eqn:Ehead;cbn [bind_execution] in E;try discriminate.
    pose proof (Hprojections lane _ Esource) as Hcurrent;cbn [vector_source_environment] in Hcurrent.
    destruct (vector_renamed_instruction_inverse bound (vector_lane_rename bound fresh lane local_ids) iw cfg context fuel
      (eval_region_in_context fuel iw cfg context) instruction renamed source_env merged memory after middle Hcontext
      (vector_lane_rename_injective _ _ _ _ Hfresh) Hcurrent Hbounded Erename Ehead) as [local [Elocal Hlocal]].
    assert (Hmiddle:memory_global_domains middle).
    { destruct (bounded_elementwise_instruction_correspondence bound iw cfg context context fuel fuel
        (eval_region_in_context fuel iw cfg context) (eval_region_in_context fuel iw cfg context)
        instruction source_env source_env memory local middle Hcontext Hcontext Hglobal
        (environments_agree_below_refl _ _) Hbounded Elocal) as [unchanged [Eunchanged [Hsame Hdomains]]];exact Hdomains. }
    assert (Hsupported:exists ids,elementwise_instruction_ids renamed=Some ids).
    { destruct Hbounded as [ids [Eids Hids]];destruct instruction;cbn [elementwise_instruction_ids] in Eids;try discriminate;
        cbn [vector_rename_instruction] in Erename;inversion Erename;subst renamed;eexists;reflexivity. }
    pose proof (vector_elementwise_preserves_existing _ _ _ _ _ _ _ _ _ _ Hsupported Ehead) as Hpreserve.
    pose (changed:=vector_replace_lane lane {|vector_source_body:=following;vector_source_environment:=local|} sources).
    assert (Echanged:vector_source_bodies changed=vector_replace_lane lane following bodies).
    { unfold vector_source_bodies,changed;rewrite vector_replace_lane_map;cbn [vector_source_body].
      change (vector_replace_lane lane following (vector_source_bodies sources)=vector_replace_lane lane following bodies).
      rewrite Ebodies;reflexivity. }
    assert (Pchanged:vector_lane_projections bound fresh local_ids changed after).
    { intros other source Eother;unfold changed in Eother;destruct (Nat.eq_dec other lane) as [->|Hdifferent].
      - rewrite (vector_replace_lane_selected _ _ _ _ _ Esource) in Eother;inversion Eother;subst source;exact Hlocal.
      - rewrite vector_replace_lane_other in Eother by exact Hdifferent.
        eapply (vector_primitive_preserves_other_projection bound fresh lane other local_ids
          (vector_source_environment source) iw cfg context fuel (eval_region_in_context fuel iw cfg context)
          instruction merged memory after middle Hfresh ltac:(congruence) Hbounded Hlocals
          (Hprojections other source Eother) renamed Erename Ehead). }
    assert (Lchanged:forall other source,nth_error changed other=Some source -> (other<List.length canonical)%nat).
    { intros other source Eother;unfold changed in Eother;destruct (Nat.eq_dec other lane) as [->|Hdifferent];[exact Hlane|].
      rewrite vector_replace_lane_other in Eother by exact Hdifferent;eapply Hlanes;exact Eother. }
    destruct (IH iw cfg context changed after middle fuel index final Echanged Hfresh Hcontext Hmiddle Pchanged Lchanged
      (vector_present_alias_agreement_preserved _ _ _ Hpreserve Hpresent)
      (vector_group_bindings_preserved _ _ _ _ _ Hpreserve Hbindings)
      (vector_extend_facts_step _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Hcontext Hbindings Hnonnegative Hindex Hmodular Hpreserve Ehead)
      Hfour Hnonnegative Hindex E)
      as [steps [final_sources [Hactual [Efinal Hfinal]]]].
    assert (Hprimitive:primitive_instruction instruction=true).
    { destruct Hbounded as [ids [Eids Hids]];destruct instruction;cbn [elementwise_instruction_ids] in Eids;try discriminate;reflexivity. }
    rewrite (vector_primitive_runner_independent instruction iw cfg context fuel 0
      (eval_region_in_context fuel iw cfg context) no_nested_runner source_env memory Hprimitive) in Elocal.
    exists (S steps),final_sources;split;[econstructor;eassumption|auto].
  - destruct (vector_pure_prefix_region_origin (vector_group_index_prefix transport) iw cfg context fuel expanded merged memory final
      ltac:(unfold vector_group_index_prefix;repeat constructor;reflexivity) Hcontext E)
      as [after [remaining [Eprefix Etail]]].
    destruct (vector_macro_alias_present _ _ _ _ _ _ _ _ _ _ _ _ Hcontext Hpacket Hbindings Hmodular Hoffset Hnonnegative Hindex Hfour Eprefix)
      as [Hnewpresent [Hafter_bindings Hafter_modular]].
    assert (Hafter_projection:vector_lane_projections bound fresh local_ids sources after).
    { intros lane source Esource;eapply vector_macro_preserves_lane_projection;
        [exact Hfresh|eapply Hlanes;exact Esource|exact Hmacro|apply Hprojections;exact Esource|exact Eprefix]. }
    exact (IH iw cfg context sources after memory remaining index final Ebodies Hfresh Hcontext Hglobal
      Hafter_projection Hlanes Hnewpresent Hafter_bindings Hafter_modular Hfour Hnonnegative Hindex Etail).
  - destruct (vector_pure_prefix_region_origin (vector_modular_index_prefix base (vector_packet_index base_index canonical offset) (divisor/4)) iw cfg context fuel expanded merged memory final
      ltac:(unfold vector_modular_index_prefix;repeat constructor;reflexivity) Hcontext E)
      as [after [remaining [Eprefix Etail]]].
    pose proof (pure_prefix_preserves_existing _ _ _ _ _ Eprefix) as Hpreserve.
    assert (Hafter_projection:vector_lane_projections bound fresh local_ids sources after).
    { intros lane source Esource;eapply vector_modular_prefix_preserves_lane_projection;
        [exact Hfresh|eapply Hlanes;exact Esource|exact Hbase|apply Hprojections;exact Esource|exact Eprefix]. }
    exact (IH iw cfg context sources after memory remaining index final Ebodies Hfresh Hcontext Hglobal
      Hafter_projection Hlanes (vector_present_alias_agreement_preserved _ _ _ Hpreserve Hpresent)
      (vector_group_bindings_preserved _ _ _ _ _ Hpreserve Hbindings)
      (vector_modular_index_fact _ _ _ _ _ _ _ _ _ _ _ _ Hcontext Hbindings Hmodular Hoffset Hquad Hok Hnonnegative Hindex Hfour Eprefix)
      Hfour Hnonnegative Hindex Etail).
Qed.
