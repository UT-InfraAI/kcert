(** * Exact scalar-lane execution with fresh SSA names.
    Renaming changes identifiers only. Operations and raw runtime values stay
    unchanged. The supported body has scalar operations, loads, and stores. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding
  StructuredIR RuntimeMemory NormalizedPrimitive.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext.
From Kcert.Analyses Require Import base.BoundedEnvironment rewrite.BodyCorrespondence memory.GlobalMemoryContext.
Import ListNotations.

Definition vector_renaming_injective bound (rename:nat->nat) :=
  forall first second,(first<bound)%nat -> (second<bound)%nat -> rename first=rename second -> first=second.
Definition vector_renamed_environment bound (rename:nat->nat) first second :=
  environments_agree_below bound first (fun id=>second (rename id)).

Definition vector_lane_rename bound fresh lane local_ids id :=
  if existsb (Nat.eqb id) local_ids then (fresh+lane*bound+id)%nat else id.
Theorem vector_lane_rename_local : forall bound fresh lane local_ids id,
  In id local_ids -> vector_lane_rename bound fresh lane local_ids id=(fresh+lane*bound+id)%nat.
Proof.
  intros;unfold vector_lane_rename.
  assert (E:existsb (Nat.eqb id) local_ids=true).
  { apply existsb_exists;exists id;split;[exact H|apply Nat.eqb_refl]. }
  rewrite E;reflexivity.
Qed.
Theorem vector_lane_rename_free : forall bound fresh lane local_ids id,
  ~In id local_ids -> vector_lane_rename bound fresh lane local_ids id=id.
Proof.
  intros;unfold vector_lane_rename;destruct (existsb (Nat.eqb id) local_ids) eqn:E;[|reflexivity].
  apply existsb_exists in E as [other [Hin Heq]];apply Nat.eqb_eq in Heq;subst;contradiction.
Qed.
Theorem vector_lane_rename_injective : forall bound fresh lane local_ids,
  (bound<=fresh)%nat -> vector_renaming_injective bound (vector_lane_rename bound fresh lane local_ids).
Proof.
  intros bound fresh lane local_ids Hfresh first second Hfirst Hsecond E.
  unfold vector_lane_rename in E.
  destruct (existsb (Nat.eqb first) local_ids),(existsb (Nat.eqb second) local_ids);lia.
Qed.
Theorem vector_lane_names_disjoint : forall bound fresh first_lane second_lane local_ids first second,
  (bound<=fresh)%nat -> (first<bound)%nat -> (second<bound)%nat ->
  In first local_ids -> In second local_ids -> first_lane<>second_lane ->
  vector_lane_rename bound fresh first_lane local_ids first<>
    vector_lane_rename bound fresh second_lane local_ids second.
Proof.
  intros bound fresh first_lane second_lane local_ids first second Hfresh Hfirst Hsecond Hin_first Hin_second Hlanes E.
  rewrite !vector_lane_rename_local in E by assumption.
  destruct (Nat.lt_ge_cases first_lane second_lane);nia.
Qed.
Theorem vector_lane_name_above_source : forall bound fresh lane local_ids id,
  (bound<=fresh)%nat -> In id local_ids ->
  (bound<=vector_lane_rename bound fresh lane local_ids id)%nat.
Proof. intros;rewrite vector_lane_rename_local by assumption;lia. Qed.

Definition vector_rename_instruction rename instruction : option structured_instruction := match instruction with
  | ScalarInstruction result operation operands=>Some (ScalarInstruction (rename result) operation (map rename operands))
  | FloatingInstruction result operation operands=>Some (FloatingInstruction (rename result) operation (map rename operands))
  | LoadInstruction result view indices=>Some (LoadInstruction (rename result) (rename view) (map rename indices))
  | StoreInstruction view value indices=>Some (StoreInstruction (rename view) (rename value) (map rename indices))
  | _=>None end.
Fixpoint vector_rename_region rename body : option structured_region := match body with
  | RegionEnd YieldExit []=>Some (RegionEnd YieldExit [])
  | RegionDo instruction following=>match vector_rename_instruction rename instruction,vector_rename_region rename following with
    | Some head,Some tail=>Some (RegionDo head tail) | _,_=>None end
  | _=>None end.

Lemma vector_lookup_scalars_renamed : forall ids rename env,
  lookup_scalars env (map rename ids)=lookup_scalars (fun id=>env (rename id)) ids.
Proof. induction ids;intros;cbn [map lookup_scalars];[reflexivity|rewrite IHids;reflexivity]. Qed.
Lemma vector_lookup_bindings_renamed : forall ids rename env,
  lookup_bindings env (map rename ids)=lookup_bindings (fun id=>env (rename id)) ids.
Proof. induction ids;intros;cbn [map lookup_bindings];[reflexivity|rewrite IHids;reflexivity]. Qed.
Theorem vector_renamed_bind_fresh : forall bound rename first second id value local,
  vector_renaming_injective bound rename -> vector_renamed_environment bound rename first second ->
  (id<bound)%nat -> bind_fresh first id value=Returned local ->
  exists after,bind_fresh second (rename id) value=Returned after /\
    vector_renamed_environment bound rename local after.
Proof.
  intros bound rename first second id value local Hinjective Hagree Hid E;unfold bind_fresh in E.
  destruct (first id) as [binding|] eqn:Efirst;[discriminate|];inversion E;subst local.
  exists (fun other=>if Nat.eqb other (rename id) then Some value else second other);split.
  - unfold bind_fresh;rewrite <-(Hagree _ Hid),Efirst;reflexivity.
  - intros other Hother;cbn.
    destruct (Nat.eqb other id) eqn:Eid.
    + apply Nat.eqb_eq in Eid;subst other;rewrite Nat.eqb_refl;reflexivity.
    + assert (Erename:Nat.eqb (rename other) (rename id)=false).
      { apply Nat.eqb_neq;intros Eequal;apply Nat.eqb_neq in Eid;apply Eid;apply Hinjective;assumption. }
      rewrite Erename;apply Hagree;exact Hother.
Qed.

Theorem vector_renamed_instruction_execution : forall bound rename iw cfg first_context second_context
    first_fuel second_fuel first_run second_run instruction renamed first second memory local final,
  check_execution_context iw first_context=Returned tt -> check_execution_context iw second_context=Returned tt ->
  memory_global_domains memory -> vector_renaming_injective bound rename ->
  vector_renamed_environment bound rename first second -> bounded_elementwise_instruction bound instruction ->
  vector_rename_instruction rename instruction=Some renamed ->
  eval_instruction_in_context iw cfg first_context first_fuel first_run instruction first memory=Returned (local,final) ->
  exists after,eval_instruction_in_context iw cfg second_context second_fuel second_run renamed second memory=Returned (after,final) /\
    vector_renamed_environment bound rename local after /\ memory_global_domains final.
Proof.
  intros bound rename iw cfg first_context second_context first_fuel second_fuel first_run second_run instruction renamed
    first second memory local final Hfirst Hsecond Hglobal Hinjective Hagree [ids [Eids Hids]] Erename E.
  destruct instruction;cbn [elementwise_instruction_ids] in Eids;try discriminate;injection Eids as <-;
    cbn [vector_rename_instruction] in Erename;inversion Erename;subst renamed.
  all:inversion Hids as [|head tail Hhead Htail];subst.
  all:unfold eval_instruction_in_context in E|-*;rewrite Hfirst in E;rewrite Hsecond;cbn [bind_execution] in E|-*.
  - rewrite vector_lookup_scalars_renamed,<-(bounded_lookup_scalars _ _ _ _ Hagree Htail).
    destruct (lookup_scalars first operands) as [args|r| |r|r];cbn [bind_execution] in E|-*;try discriminate.
    destruct (eval_scalar iw operation args) as [value|r| |r|r];cbn [bind_execution] in E|-*;try discriminate.
    destruct (bind_fresh first result (ScalarBinding value)) as [next|r| |r|r] eqn:Ebind;cbn [bind_execution] in E;try discriminate.
    inversion E;subst local final.
    destruct (vector_renamed_bind_fresh _ _ _ _ _ _ _ Hinjective Hagree Hhead Ebind) as [after [Eafter Hafter]].
    exists after;rewrite Eafter;cbn [bind_execution];auto.
  - inversion Htail as [|head tail Hview Hindices];subst.
    change (lookup_runtime_view second (rename view)) with (lookup_runtime_view (fun id=>second (rename id)) view).
    rewrite <-(bounded_lookup_view _ _ _ _ Hagree Hview),vector_lookup_scalars_renamed,
      <-(bounded_lookup_scalars _ _ _ _ Hagree Hindices).
    destruct (lookup_runtime_view first view) as [source|r| |r|r];cbn [bind_execution] in E|-*;try discriminate.
    destruct (lookup_scalars first indices) as [args|r| |r|r];cbn [bind_execution] in E|-*;try discriminate.
    rewrite <-(global_runtime_load_context iw cfg (execution_access_context first_context)
      (execution_access_context second_context) memory source args Hglobal).
    destruct (eval_runtime_memref_load iw cfg (execution_access_context first_context) memory source args) as [value|r| |r|r];
      cbn [bind_execution] in E|-*;try discriminate.
    destruct (bind_fresh first result value) as [next|r| |r|r] eqn:Ebind;cbn [bind_execution] in E;try discriminate.
    inversion E;subst local final.
    destruct (vector_renamed_bind_fresh _ _ _ _ _ _ _ Hinjective Hagree Hhead Ebind) as [after [Eafter Hafter]].
    exists after;rewrite Eafter;cbn [bind_execution];auto.
  - inversion Htail as [|head tail Hvalue Hindices];subst.
    change (lookup_runtime_view second (rename view)) with (lookup_runtime_view (fun id=>second (rename id)) view).
    change (lookup_binding second (rename value)) with (lookup_binding (fun id=>second (rename id)) value).
    rewrite <-(bounded_lookup_view _ _ _ _ Hagree Hhead),<-(bounded_lookup_binding _ _ _ _ Hagree Hvalue),
      vector_lookup_scalars_renamed,<-(bounded_lookup_scalars _ _ _ _ Hagree Hindices).
    destruct (lookup_runtime_view first view) as [source|r| |r|r];cbn [bind_execution] in E|-*;try discriminate.
    destruct (lookup_binding first value) as [binding|r| |r|r];cbn [bind_execution] in E|-*;try discriminate.
    destruct (lookup_scalars first indices) as [args|r| |r|r];cbn [bind_execution] in E|-*;try discriminate.
    rewrite <-(global_runtime_store_context iw cfg (execution_access_context first_context)
      (execution_access_context second_context) memory source args binding Hglobal).
    destruct (eval_runtime_memref_store iw cfg (execution_access_context first_context) memory source args binding) as [next|r| |r|r] eqn:Estore;
      cbn [bind_execution] in E|-*;try discriminate.
    inversion E;subst local final;exists second;split;[reflexivity|];split;[exact Hagree|].
    eapply runtime_store_global_domains;[exact Hglobal|exact Estore].
  - rewrite vector_lookup_bindings_renamed,<-(bounded_lookup_bindings _ _ _ _ Hagree Htail).
    destruct (lookup_bindings first operands) as [args|r| |r|r];cbn [bind_execution] in E|-*;try discriminate.
    destruct (eval_floating_in _ iw operation args) as [value|r| |r|r];cbn [bind_execution] in E|-*;try discriminate.
    destruct (bind_fresh first result value) as [next|r| |r|r] eqn:Ebind;cbn [bind_execution] in E;try discriminate.
    inversion E;subst local final.
    destruct (vector_renamed_bind_fresh _ _ _ _ _ _ _ Hinjective Hagree Hhead Ebind) as [after [Eafter Hafter]].
    exists after;rewrite Eafter;cbn [bind_execution];auto.
Qed.

Theorem vector_renamed_region_execution : forall body bound rename fuel iw cfg first_context second_context
    renamed first second memory final,
  check_execution_context iw first_context=Returned tt -> check_execution_context iw second_context=Returned tt ->
  memory_global_domains memory -> vector_renaming_injective bound rename ->
  vector_renamed_environment bound rename first second -> bounded_elementwise_region bound body ->
  vector_rename_region rename body=Some renamed ->
  eval_region_in_context fuel iw cfg first_context YieldExit [] body first memory=Returned ([],final) ->
  eval_region_in_context fuel iw cfg second_context YieldExit [] renamed second memory=Returned ([],final) /\
    memory_global_domains final.
Proof.
  induction body as [kind ids|instruction following IH];intros bound rename fuel iw cfg first_context second_context
    renamed first second memory final Hfirst Hsecond Hglobal Hinjective Hagree Hbounded Erename E.
  - destruct kind,ids;cbn [bounded_elementwise_region] in Hbounded;try contradiction;
      cbn [vector_rename_region] in Erename;inversion Erename;subst renamed.
    destruct fuel;cbn [eval_region_in_context] in E|-*;rewrite Hfirst in E;rewrite Hsecond;
      cbn [bind_execution] in E|-*;try discriminate;inversion E;subst final;auto.
  - cbn [bounded_elementwise_region] in Hbounded;destruct Hbounded as [Hhead Htail].
    cbn [vector_rename_region] in Erename.
    destruct (vector_rename_instruction rename instruction) as [head|] eqn:Ehead;[|discriminate].
    destruct (vector_rename_region rename following) as [tail|] eqn:Etail;[|discriminate].
    inversion Erename;subst renamed.
    destruct fuel;cbn [eval_region_in_context] in E|-*;rewrite Hfirst in E;rewrite Hsecond;
      cbn [bind_execution] in E|-*;[discriminate|].
    destruct (eval_instruction_in_context iw cfg first_context fuel (eval_region_in_context fuel iw cfg first_context)
      instruction first memory) as [[local state]|r| |r|r] eqn:Estep;cbn [bind_execution] in E;try discriminate.
    destruct (vector_renamed_instruction_execution bound rename iw cfg first_context second_context fuel fuel
      (eval_region_in_context fuel iw cfg first_context) (eval_region_in_context fuel iw cfg second_context)
      instruction head first second memory local state Hfirst Hsecond Hglobal Hinjective Hagree Hhead Ehead Estep)
      as [after [Eafter [Hafter Hstate]]].
    rewrite Eafter;cbn [bind_execution].
    exact (IH bound rename fuel iw cfg first_context second_context tail local after state final
      Hfirst Hsecond Hstate Hinjective Hafter Htail Etail E).
Qed.

Definition vector_rename_primitive rename operation : normalized_primitive :=
  {|primitive_name:=primitive_name operation;
    primitive_operands:=map (fun pair=>(rename (fst pair),snd pair)) (primitive_operands operation);
    primitive_results:=map (fun pair=>(rename (fst pair),snd pair)) (primitive_results operation);
    primitive_attributes:=primitive_attributes operation;primitive_region_count:=primitive_region_count operation;
    primitive_static_site:=primitive_static_site operation|}.
