(** Canonical private SSA identities realize the exact ordered runtime product.
    Caller facts provide absence and the real true flag; no execution result is
    replaced by a modeled answer. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue ExecutionOutcome RuntimeBinding RuntimeStructured StructuredIR SequenceAdmission.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import readonly.ReadonlyPairedCarriedLoops execution.TerminalValueLoopExecution execution.StructuredBodyCorrespondence execution.BoundedExecution base.BoundedEnvironment base.BoundedBindingDomain staging.DenseOutputSource staging.DenseMemberCallback
 staging.RegisterProductRegion staging.ScopedMemberProduct staging.ScopedRegisterProduct staging.ScopedRegisterLoop
 staging.ReadonlyRegisterProduct.
From Kcert.Analyses.staging Require Import DenseMemberRuntime.
Import ListNotations.

Lemma admission_fact_ids_bound_absent : forall facts bound iw cfg context base environment,
 Forall(fun entry=>(fst entry<bound)%nat)facts->
 admission_environment_models iw cfg context base facts environment->
 environment_absent_above bound environment.
Proof.
 intros facts bound iw cfg context base environment Bounded Models id Above.
 assert(Missing:admission_lookup facts id=None).
 { clear Models;induction Bounded as[|[key fact]facts Key Rest IH];[reflexivity|].
   cbn[admission_lookup];cbn in Key.
   destruct(Nat.eqb id key)eqn:Equal;[apply Nat.eqb_eq in Equal;lia|exact IH]. }
 specialize(Models id);rewrite Missing in Models;exact Models.
Qed.

Lemma source_product_member_bounded : forall base geometry description seed member,
 identities_below(product_source_bound base geometry)
  [dense_inner_induction(dense_output_inner description);product_private_input base geometry]->
 bounded_structured_regionb(product_source_bound base geometry)
  (dense_member_callback description(product_member_controls base geometry member))=true->
 source_register_member_bounded(product_source_bound base geometry)
  (dense_product_source_member base geometry description seed member).
Proof.
 intros;unfold source_register_member_bounded,dense_product_source_member;cbn.
 repeat split;try assumption;unfold product_callback_result;lia.
Qed.

Lemma canonical_scoped_member_shape : forall members base geometry description seed,
 map(scoped_register_instance(FloatingType Binary32)(product_common_induction base geometry))
  (map(dense_product_source_member base geometry description seed)members)=
 map(product_member_application base geometry description)members.
Proof. induction members;intros;cbn;[reflexivity|f_equal;apply IHmembers]. Qed.

Lemma canonical_product_operands : forall members base geometry description seed,
 map source_register_operand(map(dense_product_source_member base geometry description seed)members)=
 map(product_carry_argument base geometry)members.
Proof. induction members;intros;cbn;[reflexivity|f_equal;apply IHmembers]. Qed.
Lemma canonical_product_results : forall members base geometry description seed,
 map source_register_result(map(dense_product_source_member base geometry description seed)members)=
 map(product_callback_result base geometry)members.
Proof. induction members;intros;cbn;[reflexivity|f_equal;apply IHmembers]. Qed.

Lemma injective_nat_map_nodup : forall(f:nat->nat)members,
 (forall first second,f first=f second->first=second)->NoDup members->NoDup(map f members).
Proof.
 intros f members Injective Unique;induction Unique;cbn;constructor;[|exact IHUnique].
 intro Member;apply in_map_iff in Member as[other[Equal Member]].
 apply Injective in Equal;subst;contradiction.
Qed.

Lemma canonical_joint_ids_unique : forall base geometry,
 NoDup(product_common_induction base geometry::map(product_carry_argument base geometry)(seq 0(product_member_count geometry))).
Proof.
 intros;constructor.
 - intro Member;apply in_map_iff in Member as[index[Equal Member]].
   unfold product_common_induction,product_carry_argument in Equal;lia.
 - apply injective_nat_map_nodup;[intros;unfold product_carry_argument in H;lia|apply seq_NoDup].
Qed.
Lemma canonical_callback_ids_unique : forall base geometry,
 NoDup(map(product_callback_result base geometry)(seq 0(product_member_count geometry))).
Proof.
 intros;apply injective_nat_map_nodup;[intros;unfold product_callback_result in H;lia|apply seq_NoDup].
Qed.
Lemma canonical_callback_joint_separate : forall base geometry id,
 In id(map(product_callback_result base geometry)(seq 0(product_member_count geometry)))->
 ~In id(product_common_induction base geometry::map(product_carry_argument base geometry)(seq 0(product_member_count geometry))).
Proof.
 intros base geometry id Member Other.
 apply in_map_iff in Member as[index[<- Index]];apply in_seq in Index.
 cbn in Other;destruct Other as[Same|Other].
 - unfold product_common_induction,product_callback_result in Same;lia.
 - apply in_map_iff in Other as[other[Same Other]];apply in_seq in Other.
   unfold product_callback_result,product_carry_argument in Same;lia.
Qed.

Lemma canonical_joint_ids_above : forall base geometry,
 Forall(fun id=>(product_source_bound base geometry<=id)%nat)
  (product_common_induction base geometry::map(product_carry_argument base geometry)(seq 0(product_member_count geometry))).
Proof.
 intros;constructor;[unfold product_common_induction;lia|].
 apply Forall_forall;intros id Member;apply in_map_iff in Member as[index[<- Member]].
 unfold product_carry_argument;lia.
Qed.
Lemma canonical_callback_ids_above : forall base geometry id,
 In id(map(product_callback_result base geometry)(seq 0(product_member_count geometry)))->
 (product_source_bound base geometry<=id)%nat.
Proof.
 intros base geometry id Member;apply in_map_iff in Member as[index[<- Member]].
 unfold product_callback_result;lia.
Qed.

Theorem canonical_product_constructs_actual_common_loop : forall base geometry description seed source_fuel source_loop_fuel target_fuel
 iw cfg context environment lower upper stride outputs memory,
 let members:=map(dense_product_source_member base geometry description seed)(seq 0(product_member_count geometry))in
 check_execution_context iw context=Returned tt->
 Forall(source_register_member_bounded(product_source_bound base geometry))members->
 Forall(fun member=>readonly_carried_body(register_member_body member))
  (dense_private_runtime_members(seq 0(product_member_count geometry))base geometry description seed source_fuel iw cfg context environment)->
 environment_absent_above(product_source_bound base geometry)environment->
 lookup_scalar environment(base+2)%nat=Returned(Bits(Integer W1)1%Z)->
 (product_member_count geometry+S source_fuel<=target_fuel)%nat->(source_loop_fuel<=target_fuel)%nat->
 eval_runtime_for source_loop_fuel iw(repeat(FloatingType Binary32)(product_member_count geometry))
  (register_product_body iw(FloatingType Binary32)
   (dense_private_runtime_members(seq 0(product_member_count geometry))base geometry description seed source_fuel iw cfg context environment))
  lower upper stride(repeat seed(product_member_count geometry))memory=Returned(outputs,memory)->
 eval_runtime_for target_fuel iw(repeat(FloatingType Binary32)(product_member_count geometry))
  (ordinary_terminal_loop_body target_fuel iw cfg context environment(product_common_induction base geometry)
   (map(product_carry_argument base geometry)(seq 0(product_member_count geometry)))
   (repeat(FloatingType Binary32)(product_member_count geometry))
   (scoped_product_region(base+2)%nat(product_member_applications base geometry description)))
  lower upper stride(repeat seed(product_member_count geometry))memory=Returned(outputs,memory).
Proof.
 intros base geometry description seed source_fuel source_loop_fuel target_fuel iw cfg context environment lower upper stride outputs memory.
 cbn zeta;intros Context Bounded Readonly Absent Condition BodyFuel LoopFuel Source.
 set(members:=map(dense_product_source_member base geometry description seed)(seq 0(product_member_count geometry))).
 assert(Count:length members=product_member_count geometry)by(unfold members;rewrite length_map,length_seq;reflexivity).
 assert(Runtimes:map(source_register_runtime_member source_fuel iw cfg context environment(FloatingType Binary32))members=
  dense_private_runtime_members(seq 0(product_member_count geometry))base geometry description seed source_fuel iw cfg context environment)
  by(unfold members,dense_private_runtime_members;rewrite map_map;reflexivity).
 assert(Operands:map source_register_operand members=map(product_carry_argument base geometry)(seq 0(product_member_count geometry)))
  by(apply canonical_product_operands).
 assert(Results:map source_register_result members=map(product_callback_result base geometry)(seq 0(product_member_count geometry)))
  by(apply canonical_product_results).
 destruct(actual_common_register_loop members(repeat seed(product_member_count geometry))outputs memory source_fuel source_loop_fuel target_fuel
  (product_source_bound base geometry)iw cfg context environment environment(FloatingType Binary32)(product_common_induction base geometry)(base+2)%nat
  lower upper stride memory Context(environments_agree_below_refl _ _)Bounded
  ltac:(rewrite Runtimes;exact Readonly)
  ltac:(rewrite Operands;apply canonical_joint_ids_unique)
  ltac:(rewrite Operands;apply canonical_joint_ids_above)
  ltac:(intros id Member;apply Absent;pose proof(canonical_joint_ids_above base geometry)as Bounds;
   rewrite Operands in Member;apply Forall_forall with(x:=id)in Bounds;assumption)
  ltac:(rewrite Results;apply canonical_callback_ids_unique)
  ltac:(intros id Member;apply Absent;eapply canonical_callback_ids_above;rewrite<-Results;exact Member)
  ltac:(rewrite Results,Operands;apply canonical_callback_joint_separate)
  Condition ltac:(rewrite Count;exact BodyFuel)LoopFuel
  ltac:(rewrite Count,Runtimes;exact Source))as[Unchanged Execute].
 rewrite Count,Operands in Execute.
 unfold members in Execute at 1.
 rewrite canonical_scoped_member_shape in Execute;exact Execute.
Qed.

Definition canonical_private_member_shapeb base geometry description member:=
 Nat.ltb(dense_inner_induction(dense_output_inner description))(product_source_bound base geometry)&&
 Nat.ltb(product_private_input base geometry)(product_source_bound base geometry)&&
 bounded_structured_regionb(product_source_bound base geometry)
  (dense_member_callback description(product_member_controls base geometry member)).
Lemma canonical_private_member_shapeb_sound : forall base geometry description member seed,
 canonical_private_member_shapeb base geometry description member=true->
 source_register_member_bounded(product_source_bound base geometry)(dense_product_source_member base geometry description seed member).
Proof.
 intros base geometry description member seed Shape.
 unfold canonical_private_member_shapeb in Shape;rewrite !Bool.andb_true_iff in Shape;destruct Shape as[[Induction Argument]Body].
 apply Nat.ltb_lt in Induction;apply Nat.ltb_lt in Argument.
 apply source_product_member_bounded;[repeat constructor;assumption|exact Body].
Qed.
Definition canonical_prefix_facts_shapeb facts base geometry:=
 forallb(fun entry=>Nat.ltb(fst entry)(product_source_bound base geometry))facts&&
 match admission_lookup facts(base+2)%nat with Some(AdmissionIntegerConstant W1 1)=>true|_=>false end.
Lemma canonical_prefix_facts_shape : forall facts base geometry,
 canonical_prefix_facts_shapeb facts base geometry=true->
 Forall(fun entry=>(fst entry<product_source_bound base geometry)%nat)facts/\
 admission_lookup facts(base+2)%nat=Some(AdmissionIntegerConstant W1 1%Z).
Proof.
 intros facts base geometry Shape;unfold canonical_prefix_facts_shapeb in Shape.
 apply Bool.andb_true_iff in Shape as[Bounded Flag];split.
 - apply Forall_forall;intros entry Member;apply forallb_forall with(x:=entry)in Bounded;[apply Nat.ltb_lt;exact Bounded|exact Member].
 - destruct(admission_lookup facts(base+2)%nat)as[fact|]eqn:Lookup;try discriminate.
   destruct fact;try discriminate;destruct width;try discriminate;destruct literal;try discriminate.
   destruct p;try discriminate;reflexivity.
Qed.
Lemma canonical_prefix_flag_lookup : forall facts base geometry iw cfg context memory environment,
 canonical_prefix_facts_shapeb facts base geometry=true->
 admission_environment_models iw cfg context memory facts environment->
 lookup_scalar environment(base+2)%nat=Returned(Bits(Integer W1)1%Z).
Proof.
 intros facts base geometry iw cfg context memory environment Shape Models.
 destruct(canonical_prefix_facts_shape _ _ _ Shape)as[Bounded Flag].
 specialize(Models(base+2)%nat);rewrite Flag in Models.
 destruct Models as[binding[Binding Typed]].
 cbn[admission_binding_models]in Typed;subst binding.
 unfold lookup_scalar;rewrite Binding;reflexivity.
Qed.
