(** * Two-run correspondence of a consumer iteration and its fused copy (#1639).
    [gf_region] relates a source region [R1] (one iteration body of the consumer's loop, run with its
    induction at [i = S*g + col], [0 <= col < S]) to the region [R2] that the fused stage runs in its
    place. [R2] is [R1] renamed, except that a load of a substituted view ([Tv]) at the group's own
    index [g] is omitted, and its result is renamed to an SSA value ([target]) that the fused stage
    computed earlier (array contraction of a group intermediate to a scalar).
    Index facts are affine in the group [g] (row) and [col] (column). The rule [i / S = g] for
    [i = S*g + col] lets a body written over flat element indices load its group's intermediate.
    Environments are related weakly ([gf_env]): every source binding of an identity in scope is the
    fused binding of its renaming. The substituted results are bound in the fused environment
    before the source binds them, so the exact renaming relation cannot hold there.
    The main theorem relates two given runs: equal results, and a [group_effect] on memory. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingOps ExecutionOutcome RuntimeBinding RuntimeTypes
  Structured RuntimeStructured StructuredIR RuntimeMemory.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref MemoryEquivalence LaunchContext.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.memory Require Import IndexProvenance.
From Kcert.Analyses.prefix Require Import PrefixExecution.
From Kcert.Analyses.execution Require Import IterationFootprints ScopedStructuredRenaming.
From Kcert.Analyses.samefusion Require Import SameIndexMemory SameIndexLoop SameIndexTransport SameIndexNest InlineRegion SameGroupEffect.
Import ListNotations.
Open Scope Z_scope.

(** ** Loops: two given runs with a related body, with the iteration range exposed. *)
Lemma run_typed_for_related_range : forall (P:byte_memory->byte_memory->Prop) fuel1 fuel2 iw check
  (body1 body2:typed_loop_body runtime_binding) lo iv upper step values m1 m2 out1 f1 out2 f2,
  0<step -> lo<=iv ->
  (forall i vs c1 c2 v1 s1 v2 s2,lo<=i<upper -> P c1 c2 -> body1 i vs c1=Returned (v1,s1) ->
     body2 i vs c2=Returned (v2,s2) -> v1=v2 /\ P s1 s2) ->
  P m1 m2 ->
  run_typed_for fuel1 iw check body1 iv upper step values m1=Returned (out1,f1) ->
  run_typed_for fuel2 iw check body2 iv upper step values m2=Returned (out2,f2) ->
  out1=out2 /\ P f1 f2.
Proof.
  intros P fuel1;induction fuel1 as [|fuel1 IH];
  intros fuel2 iw check body1 body2 lo iv upper step values m1 m2 out1 f1 out2 f2 Step Low Body Start Run1 Run2;
  destruct fuel2 as [|fuel2];cbn [run_typed_for] in Run1,Run2;destruct (iv<?upper) eqn:Less;try discriminate;
  try (injection Run1 as <- <-;injection Run2 as <- <-;split;[reflexivity|exact Start]).
  destruct (signed_index_rangeb iw (iv+step));[|discriminate].
  unfold check_typed_region_result in Run1,Run2.
  destruct (body1 iv values m1) as [[v1 s1]|r| |r|r] eqn:B1;cbn [bind_execution] in Run1;try discriminate.
  destruct (body2 iv values m2) as [[v2 s2]|r| |r|r] eqn:B2;cbn [bind_execution] in Run2;try discriminate.
  apply Z.ltb_lt in Less.
  destruct (Body iv values m1 m2 v1 s1 v2 s2 ltac:(lia) Start B1 B2) as [<- Next].
  destruct (check v1);cbn [bind_execution] in Run1,Run2;[|discriminate].
  eapply (IH fuel2 iw check body1 body2 lo (iv+step));try eassumption;lia.
Qed.

Lemma eval_runtime_for_related_range : forall (P:byte_memory->byte_memory->Prop) fuel1 fuel2 iw types
  (body1 body2:typed_loop_body runtime_binding) lower upper step values m1 m2 out1 f1 out2 f2,
  (forall i vs c1 c2 v1 s1 v2 s2,loop_value iw lower<=i<loop_value iw upper -> P c1 c2 ->
     body1 i vs c1=Returned (v1,s1) -> body2 i vs c2=Returned (v2,s2) -> v1=v2 /\ P s1 s2) ->
  P m1 m2 ->
  eval_runtime_for fuel1 iw types body1 lower upper step values m1=Returned (out1,f1) ->
  eval_runtime_for fuel2 iw types body2 lower upper step values m2=Returned (out2,f2) ->
  out1=out2 /\ P f1 f2.
Proof.
  intros P fuel1 fuel2 iw types body1 body2 lower upper step values m1 m2 out1 f1 out2 f2 Body Start Run1 Run2.
  unfold eval_runtime_for,eval_typed_for in Run1,Run2.
  destruct (scalar_arguments_check iw [Index;Index;Index] [lower;upper;step]&&runtime_arguments_check iw types values);
  [|discriminate].
  destruct lower as [tl lo|tl],upper as [tu hi|tu],step as [ts st|ts];try discriminate.
  destruct (0<?signed_bits iw Index st) eqn:Positive;[|discriminate].
  apply Z.ltb_lt in Positive.
  exact (run_typed_for_related_range P fuel1 fuel2 iw _ body1 body2 (signed_bits iw Index lo) _ _ _ values m1 m2
    out1 f1 out2 f2 Positive (Z.le_refl _) Body Start Run1 Run2).
Qed.

(** ** Index facts *)
Definition gf_affineb facts id r c k :=
  match affine_lookup facts id with
  | Some e=>(affine_row e=?r) && (affine_column e=?c) && (affine_constant e=?k)
  | None=>false end.
Lemma gf_affineb_sound : forall facts id r c k,
  gf_affineb facts id r c k=true ->
  affine_lookup facts id=Some {|affine_row:=r;affine_column:=c;affine_constant:=k|}.
Proof.
  intros facts id r c k H;unfold gf_affineb in H.
  destruct (affine_lookup facts id) as [[er ec ek]|];[|discriminate].
  cbn in H;repeat rewrite Bool.andb_true_iff in H;destruct H as [[Hr Hc] Hk].
  apply Z.eqb_eq in Hr,Hc,Hk;subst;reflexivity.
Qed.
Definition gf_literalb facts id z := gf_affineb facts id 0 0 z.

Definition is_divu_index (op:scalar_operation) :=
  match scalar_instruction op,scalar_result op with Binary DivU,Index=>true | _,_=>false end.

Lemma is_divu_index_sound : forall op,is_divu_index op=true -> scalar_instruction op=Binary DivU /\ scalar_result op=Index.
Proof.
  intros op H;unfold is_divu_index in H.
  destruct (scalar_instruction op);try discriminate.
  match goal with b:binary_opcode |- _=>destruct b end;try discriminate.
  destruct (scalar_result op);try discriminate;split;reflexivity.
Qed.

(** Facts after one instruction: [affine_instruction_facts], plus the quotient rule. *)
Definition gf_fact_step (S:Z) facts instruction :=
  match instruction with
  | ScalarInstruction result op [a;b]=>
      if is_divu_index op && gf_affineb facts a S 1 0 && gf_literalb facts b S
      then (result,affine_row_index)::facts
      else affine_instruction_facts facts instruction
  | _=>affine_instruction_facts facts instruction end.

Lemma lookup_fact_value : forall iw row column facts env id r c k,
  affine_environment_models iw row column facts env ->
  affine_lookup facts id=Some {|affine_row:=r;affine_column:=c;affine_constant:=k|} ->
  env id=Some (ScalarBinding (make_bits iw Index (r*row+c*column+k))).
Proof.
  intros iw row column facts env id r c k Models Lookup.
  rewrite (Models _ _ (affine_lookup_member _ _ _ Lookup));reflexivity.
Qed.

Lemma make_bits_index_small : forall iw z,0<=z<scalar_modulus iw Index -> make_bits iw Index z=Bits Index z.
Proof. intros iw z H;unfold make_bits;rewrite normalize_bits_small by exact H;reflexivity. Qed.

Lemma half_le_modulus : forall iw,scalar_half iw Index<scalar_modulus iw Index.
Proof. intros iw;pose proof (scalar_modulus_positive iw Index) as P;
  rewrite (index_modulus_twice iw) in P|-*;lia. Qed.

(** The quotient rule: [(S*g + col) / S = g] for [0 <= col < S], without wrapping. *)
Theorem gf_fact_step_sound : forall S instruction iw cfg context fuel run g col facts env memory local final,
  0<S -> 0<=g -> S*g+S<=scalar_half iw Index -> 0<=col<S ->
  affine_primitiveb instruction=true -> affine_environment_models iw g col facts env ->
  eval_instruction_in_context iw cfg context fuel run instruction env memory=Returned (local,final) ->
  affine_environment_models iw g col (gf_fact_step S facts instruction) local.
Proof.
  intros S instruction iw cfg context fuel run g col facts env memory local final
    Spos Gpos Wrap Col Leaf Models Run.
  assert (Default:affine_environment_models iw g col (affine_instruction_facts facts instruction) local)
    by (eapply affine_instruction_facts_sound;eassumption).
  destruct instruction as [result op operands| | | | | | | | | | |];cbn [gf_fact_step];try exact Default.
  destruct operands as [|a [|b [|c rest]]];try exact Default.
  destruct (is_divu_index op && gf_affineb facts a S 1 0 && gf_literalb facts b S) eqn:Rule;[|exact Default].
  repeat rewrite Bool.andb_true_iff in Rule;destruct Rule as [[Div Fa] Fb].
  apply gf_affineb_sound in Fa;unfold gf_literalb in Fb;apply gf_affineb_sound in Fb.
  pose proof (lookup_fact_value _ _ _ _ _ _ _ _ _ Models Fa) as Ea.
  pose proof (lookup_fact_value _ _ _ _ _ _ _ _ _ Models Fb) as Eb.
  pose proof (affine_primitive_preserves_existing _ _ _ _ _ _ _ _ _ _ Leaf Run) as Preserve.
  pose proof (half_le_modulus iw) as HM.
  assert (SG:0<=S*g) by (apply Z.mul_nonneg_nonneg;lia).
  assert (Ra:0<=S*g+1*col+0<scalar_modulus iw Index) by lia.
  assert (Rb:0<=0*g+0*col+S<scalar_modulus iw Index) by lia.
  rewrite (make_bits_index_small _ _ Ra) in Ea;rewrite (make_bits_index_small _ _ Rb) in Eb.
  replace (S*g+1*col+0) with (S*g+col) in Ea by ring;replace (0*g+0*col+S) with S in Eb by ring.
  assert (Q:(S*g+col)/S=g) by (symmetry;apply Z.div_unique with (r:=col);lia).
  assert (Hresult:local result=Some (ScalarBinding (make_bits iw Index g))).
  { unfold eval_instruction_in_context in Run.
    destruct (check_execution_context _ _) as [[]|r| |r|r];cbn [bind_execution] in Run;try discriminate.
    cbn [lookup_scalars] in Run;rewrite Ea,Eb in Run;cbn [bind_execution] in Run.
    destruct (eval_scalar iw op _) as [value|r| |r|r] eqn:Evalue;cbn [bind_execution] in Run;try discriminate.
    destruct (is_divu_index_sound _ Div) as [Eopcode Etype].
    unfold eval_scalar in Evalue;destruct (validate_scalar_operation _ _);[|discriminate].
    destruct (scalar_arguments_check _ _ _);[|discriminate].
    unfold eval_scalar_payload in Evalue;rewrite Eopcode in Evalue.
    cbn [eval_binary_payload payload_of] in Evalue.
    replace (S =? 0) with false in Evalue by (symmetry;apply Z.eqb_neq;lia).
    cbn [bind_execution] in Evalue;rewrite Etype in Evalue;cbn [pack_scalar] in Evalue.
    injection Evalue as <-;rewrite Q in Run.
    destruct (bind_fresh env result _) as [next|r| |r|r] eqn:Ebind;cbn [bind_execution] in Run;try discriminate.
    injection Run as <- <-;eapply bind_fresh_lookup;exact Ebind. }
  intros id expression [Epair|Hin].
  - injection Epair as <- <-;rewrite Hresult;rewrite affine_value_row;reflexivity.
  - eapply Preserve;eapply Models;exact Hin.
Qed.

Lemma affine_scalar_primitive : forall result op operands,affine_primitiveb (ScalarInstruction result op operands)=true.
Proof. intros;reflexivity. Qed.

Lemma gf_fact_step_nonscalar : forall S facts instruction,
  (forall result op operands,instruction<>ScalarInstruction result op operands) ->
  gf_fact_step S facts instruction=facts.
Proof.
  intros S facts instruction NotScalar;destruct instruction;cbn;try reflexivity.
  exfalso;eapply NotScalar;reflexivity.
Qed.

Lemma preserved_trans : forall a b c,existing_bindings_preserved a b -> existing_bindings_preserved b c ->
  existing_bindings_preserved a c.
Proof. intros a b c H G id v E;apply G,H,E. Qed.
Lemma preserved_refl : forall a,existing_bindings_preserved a a.
Proof. intros a id v E;exact E. Qed.

(** ** The weak renaming relation of environments *)
Section WeakRenaming.
Variables (scope:nat->Prop) (rename:nat->nat).

Definition gf_env (L1 L2:runtime_environment) := forall id,scope id -> L1 id<>None -> L2 (rename id)=L1 id.

Lemma gf_env_bound : forall L1 L2 id b,gf_env L1 L2 -> scope id -> L1 id=Some b -> L2 (rename id)=Some b.
Proof. intros L1 L2 id b E S H;rewrite (E id S) by congruence;exact H. Qed.

Lemma gf_lookup_scalar : forall L1 L2 id v,gf_env L1 L2 -> scope id ->
  lookup_scalar L1 id=Returned v -> lookup_scalar L2 (rename id)=Returned v.
Proof.
  intros L1 L2 id v E S H;unfold lookup_scalar in *;destruct (L1 id) as [b|] eqn:X;[|discriminate].
  rewrite (gf_env_bound _ _ _ _ E S X);exact H.
Qed.
Lemma gf_lookup_binding : forall L1 L2 id v,gf_env L1 L2 -> scope id ->
  lookup_binding L1 id=Returned v -> lookup_binding L2 (rename id)=Returned v.
Proof.
  intros L1 L2 id v E S H;unfold lookup_binding in *;destruct (L1 id) as [b|] eqn:X;[|discriminate].
  rewrite (gf_env_bound _ _ _ _ E S X);exact H.
Qed.
Lemma gf_lookup_view : forall L1 L2 id v,gf_env L1 L2 -> scope id ->
  lookup_runtime_view L1 id=Returned v -> lookup_runtime_view L2 (rename id)=Returned v.
Proof.
  intros L1 L2 id v E S H;unfold lookup_runtime_view in *;destruct (L1 id) as [b|] eqn:X;[|discriminate].
  rewrite (gf_env_bound _ _ _ _ E S X);exact H.
Qed.
Lemma gf_lookup_scalars : forall ids L1 L2 v,gf_env L1 L2 -> Forall scope ids ->
  lookup_scalars L1 ids=Returned v -> lookup_scalars L2 (map rename ids)=Returned v.
Proof.
  induction ids as [|id rest IH];intros L1 L2 v E S H;[exact H|].
  inversion S as [|h t Sh St];subst.
  cbn [lookup_scalars map] in *;destruct (L1 id) as [b|] eqn:X;[|discriminate].
  rewrite (gf_env_bound _ _ _ _ E Sh X).
  destruct b;try discriminate.
  destruct (lookup_scalars L1 rest) as [vs|r| |r|r] eqn:Er;cbn [bind_execution] in H;try discriminate.
  rewrite (IH _ _ _ E St Er);exact H.
Qed.
Lemma gf_lookup_bindings : forall ids L1 L2 v,gf_env L1 L2 -> Forall scope ids ->
  lookup_bindings L1 ids=Returned v -> lookup_bindings L2 (map rename ids)=Returned v.
Proof.
  induction ids as [|id rest IH];intros L1 L2 v E S H;[exact H|].
  inversion S as [|h t Sh St];subst.
  cbn [lookup_bindings map] in *;destruct (L1 id) as [b|] eqn:X;[|discriminate].
  rewrite (gf_env_bound _ _ _ _ E Sh X).
  destruct (lookup_bindings L1 rest) as [vs|r| |r|r] eqn:Er;cbn [bind_execution] in H;try discriminate.
  rewrite (IH _ _ _ E St Er);exact H.
Qed.

Hypothesis Injective : scoped_renaming_injective scope rename.

Lemma gf_bind_fresh : forall L1 L2 id value L1' L2',gf_env L1 L2 -> scope id ->
  bind_fresh L1 id value=Returned L1' -> bind_fresh L2 (rename id) value=Returned L2' -> gf_env L1' L2'.
Proof.
  intros L1 L2 id value L1' L2' E S B1 B2;unfold bind_fresh in B1,B2.
  destruct (L1 id);[discriminate|];destruct (L2 (rename id));[discriminate|].
  injection B1 as <-;injection B2 as <-.
  intros other So Bound.
  destruct (Nat.eqb other id) eqn:Same.
  - apply Nat.eqb_eq in Same;subst;rewrite Nat.eqb_refl;reflexivity.
  - assert (Diff:Nat.eqb (rename other) (rename id)=false).
    { apply Nat.eqb_neq;intro R;apply Nat.eqb_neq in Same;apply Same;apply Injective;assumption. }
    rewrite Diff;apply E;assumption.
Qed.

Lemma gf_bind_values : forall ids L1 L2 values L1' L2',gf_env L1 L2 -> Forall scope ids ->
  bind_runtime_values L1 ids values=Returned L1' -> bind_runtime_values L2 (map rename ids) values=Returned L2' ->
  gf_env L1' L2'.
Proof.
  induction ids as [|id rest IH];intros L1 L2 values L1' L2' E S B1 B2;
  destruct values as [|value values];cbn [bind_runtime_values map] in B1,B2;try discriminate.
  - injection B1 as <-;injection B2 as <-;exact E.
  - inversion S as [|h t Sh St];subst.
    destruct (bind_fresh L1 id value) as [n1|r| |r|r] eqn:F1;cbn [bind_execution] in B1;try discriminate.
    destruct (bind_fresh L2 (rename id) value) as [n2|r| |r|r] eqn:F2;cbn [bind_execution] in B2;try discriminate.
    exact (IH n1 n2 values L1' L2' (gf_bind_fresh _ _ _ _ _ _ E Sh F1 F2) St B1 B2).
Qed.
End WeakRenaming.

(** ** The region relation *)
Section GroupRegion.
Variables (iw:index_width) (cfg:byte_memory_config) (context:thread_execution_context).
Hypothesis Context : check_execution_context iw context=Returned tt.
Variables (scope:nat->Prop) (rename:nat->nat) (Lv Sv Tv:nat->bool) (target:nat->nat) (S g col:Z).
Variables (Etop Etop2:runtime_environment) (Reads W:nat->Prop).
Let D0 := fun _:nat=>False.

Definition gf_subst_load instruction := match instruction with
  | LoadInstruction x v [idx]=>if Tv v then Some (x,v,idx) else None
  | _=>None end.
Definition gf_view_ok instruction : Prop := match instruction with
  | LoadInstruction _ v _=>Lv v=true
  | StoreInstruction v _ _=>Sv v=true
  | _=>True end.

Definition gf_head_rel (rel:list (nat*affine_index)->structured_region->structured_region->Prop) facts instruction instruction' : Prop :=
  match instruction,instruction' with
  | ForInstruction lower upper step induction arguments initial results types nested,
    ForInstruction lower' upper' step' induction' arguments' initial' results' types' nested'=>
      (lower',upper',step',induction',arguments',initial',results',types')=
        (rename lower,rename upper,rename step,rename induction,map rename arguments,
         map rename initial,map rename results,types) /\
      Forall scope (lower::upper::step::induction::arguments++initial++results) /\ rel facts nested nested'
  | IfInstruction condition results types yes no,IfInstruction condition' results' types' yes' no'=>
      (condition',results',types')=(rename condition,map rename results,types) /\
      Forall scope (condition::results) /\ rel facts yes yes' /\ rel facts no no'
  | _,_=>scoped_primitive_ids scope instruction /\
      vector_rename_instruction rename instruction=Some instruction' /\ gf_view_ok instruction
  end.

Fixpoint gf_region facts body renamed {struct body} : Prop :=
  match body with
  | RegionEnd kind ids=>match renamed with
      | RegionEnd kind' ids'=>kind=kind' /\ map rename ids=ids' /\ Forall scope ids
      | _=>False end
  | RegionDo instruction following=>
      match gf_subst_load instruction with
      | Some (x,v,idx)=>scope x /\ rename x=target v /\ gf_affineb facts idx 1 0 0=true /\
          gf_region facts following renamed
      | None=>match renamed with
          | RegionDo instruction' following'=>
              (match instruction,instruction' with
               | ForInstruction lower upper step induction arguments initial results types nested,
                 ForInstruction lower' upper' step' induction' arguments' initial' results' types' nested'=>
                 (lower',upper',step',induction',arguments',initial',results',types')=
                   (rename lower,rename upper,rename step,rename induction,map rename arguments,
                    map rename initial,map rename results,types) /\
                 Forall scope (lower::upper::step::induction::arguments++initial++results) /\
                 gf_region facts nested nested'
               | IfInstruction condition results types yes no,IfInstruction condition' results' types' yes' no'=>
                 (condition',results',types')=(rename condition,map rename results,types) /\
                 Forall scope (condition::results) /\ gf_region facts yes yes' /\ gf_region facts no no'
               | _,_=>scoped_primitive_ids scope instruction /\
                   vector_rename_instruction rename instruction=Some instruction' /\ gf_view_ok instruction
               end) /\ gf_region (gf_fact_step S facts instruction) following following'
          | _=>False end end
  end.

Definition view_in (P:nat->Prop) v :=
  exists b d,Etop v=Some b /\ runtime_view_layout b=Some d /\ P (view_allocation d).

Hypothesis Injective : scoped_renaming_injective scope rename.
Hypothesis LoadViews : forall v,Lv v=true -> view_in Reads v.
Hypothesis StoreViews : forall v,Sv v=true -> view_in W v.
Hypothesis SubViews : forall v,Tv v=true -> view_in (fun id=>~W id) v.
Hypothesis Spos : 0<S.
Hypothesis Gpos : 0<=g.
Hypothesis Col : 0<=col<S.
Hypothesis Wrap : S*g+S<scalar_half iw Index.

(** The fused stage holds, in [target v], the word the producer left at [v[g]]. *)
Definition gf_tok (m:byte_memory) := forall v b val,Tv v=true -> Etop v=Some b ->
  eval_runtime_memref_load iw cfg (execution_access_context context) m b [make_bits iw Index g]=Returned val ->
  Etop2 (target v)=Some val.

Lemma gf_tok_effect : forall m1 m1' m2 m2',group_effect D0 W m1 m1' m2 m2' -> gf_tok m1 -> gf_tok m1'.
Proof.
  intros m1 m1' m2 m2' Effect Tok v b val IsT Eb Load.
  destruct (SubViews v IsT) as [b' [d [Eb' [Layout NotW]]]];rewrite Eb in Eb';injection Eb' as <-.
  apply (Tok v b val IsT Eb).
  rewrite (runtime_load_agree _ _ _ m1 m1' _ _ _ Layout);[exact Load|].
  apply allocation_agree_sym;eapply group_effect_unwritten_agree;eassumption.
Qed.

Lemma view_binding_lookup : forall P v env b,view_in P v -> existing_bindings_preserved Etop env ->
  lookup_runtime_view env v=Returned b ->
  exists d,Etop v=Some b /\ runtime_view_layout b=Some d /\ P (view_allocation d).
Proof.
  intros P v env b [b' [d [E [L Hp]]]] Ext Look.
  rewrite (lookup_runtime_view_layout _ _ _ _ (Ext _ _ E) L) in Look;injection Look as <-.
  exists d;auto.
Qed.

Lemma gf_subst_load_sound : forall instruction x v idx,gf_subst_load instruction=Some (x,v,idx) ->
  instruction=LoadInstruction x v [idx] /\ Tv v=true.
Proof.
  intros instruction x v idx H;destruct instruction;cbn in H;try discriminate.
  destruct indices as [|i [|j rest]];try discriminate.
  destruct (Tv view) eqn:T;[injection H as <- <- <-;auto|discriminate].
Qed.

Lemma mem_agree_after_write : forall m1 m1' m2 m2',
  mem_agree Reads m1 m2 -> group_effect D0 W m1 m1' m2 m2' -> mem_agree Reads m1' m2'.
Proof. intros;eapply mem_agree_after_effect;[|eassumption|eassumption];intros id _ F;exact F. Qed.

(** Primitive instructions executed in both runs. *)
Lemma gf_primitive_step : forall fuel1 fuel2 run1 run2 instruction instruction' L1 L2 m1 m2 L1a m1a L2a m2a,
  scoped_primitive_ids scope instruction -> vector_rename_instruction rename instruction=Some instruction' ->
  gf_view_ok instruction -> existing_bindings_preserved Etop L1 ->
  gf_env scope rename L1 L2 -> mem_agree Reads m1 m2 ->
  eval_instruction_in_context iw cfg context fuel1 run1 instruction L1 m1=Returned (L1a,m1a) ->
  eval_instruction_in_context iw cfg context fuel2 run2 instruction' L2 m2=Returned (L2a,m2a) ->
  gf_env scope rename L1a L2a /\ group_effect D0 W m1 m1a m2 m2a /\
  existing_bindings_preserved L1 L1a /\ existing_bindings_preserved L2 L2a.
Proof.
  intros fuel1 fuel2 run1 run2 instruction instruction' L1 L2 m1 m2 L1a m1a L2a m2a
    [ids [Ids Included]] Rename ViewOk Ext Agree MemAgree Run1 Run2.
  destruct instruction;cbn [elementwise_instruction_ids] in Ids;try discriminate;injection Ids as <-;
  cbn [vector_rename_instruction] in Rename;injection Rename as <-.
  all:inversion Included as [|head tail Head Tail];subst.
  all:unfold eval_instruction_in_context in Run1,Run2;rewrite Context in Run1,Run2;cbn [bind_execution] in Run1,Run2.
  - (* scalar *)
    destruct (lookup_scalars L1 operands) as [args|r| |r|r] eqn:La;cbn [bind_execution] in Run1;try discriminate.
    rewrite (gf_lookup_scalars _ _ _ _ _ _ Agree Tail La) in Run2;cbn [bind_execution] in Run2.
    destruct (eval_scalar iw operation args) as [value|r| |r|r];cbn [bind_execution] in Run1,Run2;try discriminate.
    destruct (bind_fresh L1 result (ScalarBinding value)) as [next|r| |r|r] eqn:B1;cbn [bind_execution] in Run1;
    try discriminate;injection Run1 as <- <-.
    destruct (bind_fresh L2 (rename result) (ScalarBinding value)) as [after|r| |r|r] eqn:B2;cbn [bind_execution] in Run2;
    try discriminate;injection Run2 as <- <-.
    split;[eapply gf_bind_fresh;eassumption|split;[apply group_effect_refl|split;eapply bind_fresh_preserves_existing;eassumption]].
  - (* load *)
    inversion Tail as [|h t View Indices];subst.
    destruct (lookup_runtime_view L1 view) as [b|r| |r|r] eqn:Lb;cbn [bind_execution] in Run1;try discriminate.
    rewrite (gf_lookup_view _ _ _ _ _ _ Agree View Lb) in Run2;cbn [bind_execution] in Run2.
    destruct (view_binding_lookup _ _ _ _ (LoadViews view ViewOk) Ext Lb) as [d [_ [Layout InR]]].
    destruct (lookup_scalars L1 indices) as [args|r| |r|r] eqn:La;cbn [bind_execution] in Run1;try discriminate.
    rewrite (gf_lookup_scalars _ _ _ _ _ _ Agree Indices La) in Run2;cbn [bind_execution] in Run2.
    rewrite <-(load_mem_agree _ _ _ _ _ _ _ _ _ Layout MemAgree InR) in Run2.
    destruct (eval_runtime_memref_load _ _ _ m1 b args) as [value|r| |r|r];cbn [bind_execution] in Run1,Run2;try discriminate.
    destruct (bind_fresh L1 result value) as [next|r| |r|r] eqn:B1;cbn [bind_execution] in Run1;
    try discriminate;injection Run1 as <- <-.
    destruct (bind_fresh L2 (rename result) value) as [after|r| |r|r] eqn:B2;cbn [bind_execution] in Run2;
    try discriminate;injection Run2 as <- <-.
    split;[exact (gf_bind_fresh _ _ Injective _ _ _ _ _ _ Agree Head B1 B2)|split;[apply group_effect_refl|split;eapply bind_fresh_preserves_existing;eassumption]].
  - (* store *)
    inversion Tail as [|h t Value Indices];subst.
    destruct (lookup_runtime_view L1 view) as [b|r| |r|r] eqn:Lb;cbn [bind_execution] in Run1;try discriminate.
    rewrite (gf_lookup_view _ _ _ _ _ _ Agree Head Lb) in Run2;cbn [bind_execution] in Run2.
    destruct (view_binding_lookup _ _ _ _ (StoreViews view ViewOk) Ext Lb) as [d [_ [Layout InW]]].
    destruct (lookup_binding L1 value) as [stored|r| |r|r] eqn:Lv1;cbn [bind_execution] in Run1;try discriminate.
    rewrite (gf_lookup_binding _ _ _ _ _ _ Agree Value Lv1) in Run2;cbn [bind_execution] in Run2.
    destruct (lookup_scalars L1 indices) as [args|r| |r|r] eqn:La;cbn [bind_execution] in Run1;try discriminate.
    rewrite (gf_lookup_scalars _ _ _ _ _ _ Agree Indices La) in Run2;cbn [bind_execution] in Run2.
    destruct (eval_runtime_memref_store _ _ _ m1 b args stored) as [s1|r| |r|r] eqn:S1;
    cbn [bind_execution] in Run1;try discriminate;injection Run1 as <- <-.
    destruct (eval_runtime_memref_store _ _ _ m2 b args stored) as [s2|r| |r|r] eqn:S2;
    cbn [bind_execution] in Run2;try discriminate;injection Run2 as <- <-.
    split;[exact Agree|split;[eapply store_group_effect;eassumption|split;apply preserved_refl]].
  - (* floating *)
    destruct (lookup_bindings L1 operands) as [args|r| |r|r] eqn:La;cbn [bind_execution] in Run1;try discriminate.
    rewrite (gf_lookup_bindings _ _ _ _ _ _ Agree Tail La) in Run2;cbn [bind_execution] in Run2.
    destruct (eval_floating_in _ iw operation args) as [value|r| |r|r];cbn [bind_execution] in Run1,Run2;try discriminate.
    destruct (bind_fresh L1 result value) as [next|r| |r|r] eqn:B1;cbn [bind_execution] in Run1;
    try discriminate;injection Run1 as <- <-.
    destruct (bind_fresh L2 (rename result) value) as [after|r| |r|r] eqn:B2;cbn [bind_execution] in Run2;
    try discriminate;injection Run2 as <- <-.
    split;[eapply gf_bind_fresh;eassumption|split;[apply group_effect_refl|split;eapply bind_fresh_preserves_existing;eassumption]].
Qed.

(** Facts survive any primitive instruction of the first run. *)
Lemma gf_models_step : forall facts instruction fuel run L1 m1 L1a m1a,
  affine_environment_models iw g col facts L1 ->
  existing_bindings_preserved L1 L1a ->
  eval_instruction_in_context iw cfg context fuel run instruction L1 m1=Returned (L1a,m1a) ->
  affine_environment_models iw g col (gf_fact_step S facts instruction) L1a.
Proof.
  intros facts instruction fuel run L1 m1 L1a m1a Models Pres Run.
  destruct instruction as [result op operands| | | | | | | | | | |];
  try (rewrite gf_fact_step_nonscalar by (intros ? ? ? E;discriminate);eapply affine_environment_preserved;eassumption).
  eapply gf_fact_step_sound;try eassumption;[lia|apply affine_scalar_primitive].
Qed.

Lemma lookup_results_end : forall iw types (ids:list nat) L m v m',
  check_runtime_region_result iw types (bind_execution (lookup_bindings L ids) (fun values=>Returned (values,m)))=
    Returned (v,m') -> lookup_bindings L ids=Returned v /\ m'=m.
Proof.
  intros iw0 types ids L m v m' H.
  destruct (lookup_bindings L ids) as [vals|r| |r|r];cbn [bind_execution] in H;
  unfold check_runtime_region_result,check_typed_region_result in H;cbn [bind_execution] in H;try discriminate.
  destruct (runtime_arguments_check iw0 types vals);cbn [bind_execution] in H;[|discriminate].
  injection H as <- <-;auto.
Qed.

Theorem gf_region_effect : forall fuel1 fuel2 facts R1 R2 L1 L2 m1 m2 v1 m1' v2 m2' expected types,
  gf_region facts R1 R2 ->
  existing_bindings_preserved Etop L1 -> existing_bindings_preserved Etop2 L2 ->
  gf_env scope rename L1 L2 ->
  affine_environment_models iw g col facts L1 ->
  mem_agree Reads m1 m2 -> gf_tok m1 ->
  eval_region_in_context fuel1 iw cfg context expected types R1 L1 m1=Returned (v1,m1') ->
  eval_region_in_context fuel2 iw cfg context expected types R2 L2 m2=Returned (v2,m2') ->
  v1=v2 /\ group_effect D0 W m1 m1' m2 m2'.
Proof.
  induction fuel1 as [|f1 IH];
  intros fuel2 facts R1 R2 L1 L2 m1 m2 v1 m1' v2 m2' expected types
    Rel Ext1 Ext2 Agree Models MemAgree Tok Run1 Run2;
  cbn [eval_region_in_context] in Run1;rewrite Context in Run1;cbn [bind_execution] in Run1;[discriminate|].
  destruct R1 as [kind ids|instruction following].
  - (* end *)
    destruct R2 as [kind' ids'|];[|contradiction];destruct Rel as [<- [<- Sc]].
    destruct fuel2 as [|f2];cbn [eval_region_in_context] in Run2;rewrite Context in Run2;cbn [bind_execution] in Run2;
    [discriminate|].
    destruct (exit_eqb kind expected);[|discriminate].
    destruct (lookup_results_end _ _ _ _ _ _ _ Run1) as [V1 ->].
    rewrite (gf_lookup_bindings _ _ _ _ _ _ Agree Sc V1) in Run2.
    unfold check_runtime_region_result,check_typed_region_result in Run2;cbn [bind_execution] in Run2.
    destruct (runtime_arguments_check iw types v1);cbn [bind_execution] in Run2;[|discriminate].
    injection Run2 as <- <-;split;[reflexivity|apply group_effect_refl].
  - cbn [gf_region] in Rel.
    destruct (eval_instruction_in_context iw cfg context f1 (eval_region_in_context f1 iw cfg context) instruction L1 m1)
      as [[L1a m1a]|r| |r|r] eqn:I1;cbn [bind_execution] in Run1;try discriminate.
    destruct (gf_subst_load instruction) as [[[x v] idx]|] eqn:Sub.
    + (* substituted load: first run only *)
      destruct (gf_subst_load_sound _ _ _ _ Sub) as [-> IsT].
      destruct Rel as [Sx [Rx [Fidx Rest]]].
      destruct (SubViews v IsT) as [b [d [Eb [Layout NotW]]]].
      unfold eval_instruction_in_context in I1;rewrite Context in I1;cbn [bind_execution] in I1.
      rewrite (lookup_runtime_view_layout _ _ _ _ (Ext1 _ _ Eb) Layout) in I1;cbn [bind_execution] in I1.
      apply gf_affineb_sound in Fidx.
      pose proof (lookup_fact_value _ _ _ _ _ _ _ _ _ Models Fidx) as Eidx.
      replace (1*g+0*col+0) with g in Eidx by ring.
      cbn [lookup_scalars] in I1;rewrite Eidx in I1;cbn [bind_execution] in I1.
      destruct (eval_runtime_memref_load _ _ _ m1 b _) as [val|r| |r|r] eqn:Load;cbn [bind_execution] in I1;try discriminate.
      destruct (bind_fresh L1 x val) as [next|r| |r|r] eqn:B1;cbn [bind_execution] in I1;try discriminate.
      injection I1 as <- <-.
      pose proof (Tok v b val IsT Eb Load) as Tv2.
      assert (Agree':gf_env scope rename next L2).
      { intros id Hs Bound;unfold bind_fresh in B1;destruct (L1 x);[discriminate|];injection B1 as <-.
        destruct (Nat.eqb id x) eqn:E.
        - apply Nat.eqb_eq in E;subst;rewrite Rx;apply Ext2;exact Tv2.
        - apply Agree;[exact Hs|exact Bound]. }
      pose proof (bind_fresh_preserves_existing _ _ _ _ B1) as P1.
      eapply (IH fuel2 facts following R2 next L2 m1 m2);
        [exact Rest|eapply preserved_trans;eassumption|exact Ext2|exact Agree'|
         eapply affine_environment_preserved;eassumption|exact MemAgree|exact Tok|exact Run1|exact Run2].
    + (* both runs execute the instruction *)
      destruct R2 as [|instruction' following'];[contradiction|];destruct Rel as [Head Rest].
      destruct fuel2 as [|f2];cbn [eval_region_in_context] in Run2;rewrite Context in Run2;cbn [bind_execution] in Run2;
      [discriminate|].
      destruct (eval_instruction_in_context iw cfg context f2 (eval_region_in_context f2 iw cfg context) instruction' L2 m2)
        as [[L2a m2a]|r| |r|r] eqn:I2;cbn [bind_execution] in Run2;try discriminate.
      assert (Step:gf_env scope rename L1a L2a /\ group_effect D0 W m1 m1a m2 m2a /\
        existing_bindings_preserved L1 L1a /\ existing_bindings_preserved L2 L2a).
      { destruct instruction as [| | | | | | | |condition results types0 yes no|lower upper step induction arguments initial results types0 nested| |];
        try (destruct Head as [Prim [Ren Ok]];eapply gf_primitive_step;eassumption).
        - (* if *)
          destruct instruction' as [| | | | | | | |condition' results' types' yes0 no0| | |];
          try (destruct Head as [[? [? ?]] _];discriminate).
          destruct Head as [Names [Sc [Yes No]]];injection Names as -> -> ->.
          inversion Sc as [|h t Hc Hr];subst.
          unfold eval_instruction_in_context in I1,I2;rewrite Context in I1,I2;cbn [bind_execution] in I1,I2.
          destruct (lookup_scalar L1 condition) as [c|r| |r|r] eqn:Ec;cbn [bind_execution] in I1;try discriminate.
          rewrite (gf_lookup_scalar _ _ _ _ _ _ Agree Hc Ec) in I2;cbn [bind_execution] in I2.
          unfold bind_instruction_results,eval_runtime_if,eval_typed_if in I1,I2.
          destruct (scalar_arguments_check iw [Integer W1] [c]);[|discriminate].
          destruct c as [ty z|ty];[|discriminate].
          unfold check_typed_region_result in I1,I2.
          destruct (z=?0).
          + destruct (eval_region_in_context f1 iw cfg context YieldExit types0 no L1 m1) as [[w1 t1]|r| |r|r] eqn:B1;
            cbn [bind_execution] in I1;try discriminate.
            destruct (eval_region_in_context f2 iw cfg context YieldExit types0 no0 L2 m2) as [[w2 t2]|r| |r|r] eqn:B2;
            cbn [bind_execution] in I2;try discriminate.
            destruct (IH f2 facts no no0 L1 L2 m1 m2 w1 t1 w2 t2 YieldExit types0 No Ext1 Ext2 Agree Models
              MemAgree Tok B1 B2) as [<- Eff].
            destruct (runtime_arguments_check iw types0 w1);cbn [bind_execution] in I1,I2;[|discriminate].
            destruct (bind_runtime_values L1 results w1) as [n1|r| |r|r] eqn:Bn1;cbn [bind_execution] in I1;try discriminate.
            injection I1 as <- <-.
            destruct (bind_runtime_values L2 (map rename results) w1) as [n2|r| |r|r] eqn:Bn2;cbn [bind_execution] in I2;
            try discriminate;injection I2 as <- <-.
            split;[eapply gf_bind_values;eassumption|split;[exact Eff|split;eapply bind_values_preserves;eassumption]].
          + destruct (eval_region_in_context f1 iw cfg context YieldExit types0 yes L1 m1) as [[w1 t1]|r| |r|r] eqn:B1;
            cbn [bind_execution] in I1;try discriminate.
            destruct (eval_region_in_context f2 iw cfg context YieldExit types0 yes0 L2 m2) as [[w2 t2]|r| |r|r] eqn:B2;
            cbn [bind_execution] in I2;try discriminate.
            destruct (IH f2 facts yes yes0 L1 L2 m1 m2 w1 t1 w2 t2 YieldExit types0 Yes Ext1 Ext2 Agree Models
              MemAgree Tok B1 B2) as [<- Eff].
            destruct (runtime_arguments_check iw types0 w1);cbn [bind_execution] in I1,I2;[|discriminate].
            destruct (bind_runtime_values L1 results w1) as [n1|r| |r|r] eqn:Bn1;cbn [bind_execution] in I1;try discriminate.
            injection I1 as <- <-.
            destruct (bind_runtime_values L2 (map rename results) w1) as [n2|r| |r|r] eqn:Bn2;cbn [bind_execution] in I2;
            try discriminate;injection I2 as <- <-.
            split;[eapply gf_bind_values;eassumption|split;[exact Eff|split;eapply bind_values_preserves;eassumption]].
        - (* for *)
          destruct instruction' as [| | | | | | | | |lower' upper' step' induction' arguments' initial' results' types' nested0| |];
          try (destruct Head as [[? [? ?]] _];discriminate).
          destruct Head as [Names [Sc Body]];injection Names as -> -> -> -> -> -> -> ->.
          inversion Sc as [|h t Hlo Sc1];subst;inversion Sc1 as [|h t Hhi Sc2];subst;
          inversion Sc2 as [|h t Hst Sc3];subst;inversion Sc3 as [|h t Hj Sc4];subst.
          apply Forall_app in Sc4 as [Hargs Sc5];apply Forall_app in Sc5 as [Hinit Hres].
          unfold eval_instruction_in_context in I1,I2;rewrite Context in I1,I2;cbn [bind_execution] in I1,I2.
          destruct (lookup_scalar L1 lower) as [lo|r| |r|r] eqn:Elo;cbn [bind_execution] in I1;try discriminate.
          destruct (lookup_scalar L1 upper) as [hi|r| |r|r] eqn:Ehi;cbn [bind_execution] in I1;try discriminate.
          destruct (lookup_scalar L1 step) as [st|r| |r|r] eqn:Est;cbn [bind_execution] in I1;try discriminate.
          destruct (lookup_bindings L1 initial) as [vals|r| |r|r] eqn:Ein;cbn [bind_execution] in I1;try discriminate.
          rewrite (gf_lookup_scalar _ _ _ _ _ _ Agree Hlo Elo),(gf_lookup_scalar _ _ _ _ _ _ Agree Hhi Ehi),
            (gf_lookup_scalar _ _ _ _ _ _ Agree Hst Est),(gf_lookup_bindings _ _ _ _ _ _ Agree Hinit Ein),!length_map in I2.
          cbn [bind_execution] in I2.
          destruct (Nat.eqb (length arguments) (length types0) && Nat.eqb (length results) (length types0)) eqn:Arity;
          [|discriminate].
          unfold bind_instruction_results in I1,I2.
          match type of I1 with context [eval_runtime_for f1 iw types0 ?b1 lo hi st vals m1]=>
            set (BODY1:=b1) in I1 end.
          match type of I2 with context [eval_runtime_for f2 iw types0 ?b2 lo hi st vals m2]=>
            set (BODY2:=b2) in I2 end.
          destruct (eval_runtime_for f1 iw types0 BODY1 lo hi st vals m1) as [[out1 s1]|r| |r|r] eqn:Loop1;
          cbn [bind_execution] in I1;try discriminate.
          destruct (eval_runtime_for f2 iw types0 BODY2 lo hi st vals m2) as [[out2 s2]|r| |r|r] eqn:Loop2;
          cbn [bind_execution] in I2;try discriminate.
          destruct (eval_runtime_for_related_range (fun c1 c2=>group_effect D0 W m1 c1 m2 c2) f1 f2 iw types0 BODY1 BODY2
            lo hi st vals m1 m2 out1 s1 out2 s2) as [<- Eff];[|apply group_effect_refl|exact Loop1|exact Loop2|].
          { intros i vs c1 c2 w1 t1 w2 t2 Range P B1 B2;unfold BODY1,BODY2 in B1,B2;cbn beta in B1,B2.
            destruct (bind_runtime_values L1 (induction::arguments) (ScalarBinding (make_bits iw Index i)::vs))
              as [local1|r| |r|r] eqn:Bl1;cbn [bind_execution] in B1;try discriminate.
            destruct (bind_runtime_values L2 (rename induction::map rename arguments) (ScalarBinding (make_bits iw Index i)::vs))
              as [local2|r| |r|r] eqn:Bl2;cbn [bind_execution] in B2;try discriminate.
            pose proof (gf_bind_values _ _ Injective (induction::arguments) _ _ _ _ _ Agree (Forall_cons _ Hj Hargs) Bl1 Bl2) as Rel'.
            pose proof (bind_values_preserves _ _ _ _ Bl1) as P1.
            pose proof (bind_values_preserves _ _ _ _ Bl2) as P2.
            pose proof (mem_agree_after_write _ _ _ _ MemAgree P) as MA.
            pose proof (gf_tok_effect _ _ _ _ P Tok) as Tok'.
            destruct (IH f2 facts nested nested0 local1 local2 c1 c2 w1 t1 w2 t2 YieldExit types0 Body
              (preserved_trans _ _ _ Ext1 P1) (preserved_trans _ _ _ Ext2 P2) Rel'
              (affine_environment_preserved _ _ _ _ _ _ Models P1) MA Tok' B1 B2) as [<- Eff'].
            split;[reflexivity|eapply group_effect_trans;eassumption]. }
          destruct (bind_runtime_values L1 results out1) as [n1|r| |r|r] eqn:Bn1;cbn [bind_execution] in I1;try discriminate.
          injection I1 as <- <-.
          destruct (bind_runtime_values L2 (map rename results) out1) as [n2|r| |r|r] eqn:Bn2;cbn [bind_execution] in I2;
          try discriminate;injection I2 as <- <-.
          split;[eapply gf_bind_values;eassumption|split;[exact Eff|split;eapply bind_values_preserves;eassumption]]. }
      destruct Step as [Agree' [E1 [P1 P2]]].
      destruct (IH f2 (gf_fact_step S facts instruction) following following' L1a L2a m1a m2a v1 m1' v2 m2'
        expected types Rest (preserved_trans _ _ _ Ext1 P1) (preserved_trans _ _ _ Ext2 P2) Agree'
        (gf_models_step _ _ _ _ _ _ _ _ Models P1 I1)
        (mem_agree_after_write _ _ _ _ MemAgree E1) (gf_tok_effect _ _ _ _ E1 Tok) Run1 Run2)
        as [<- E2].
      split;[reflexivity|eapply group_effect_trans;eassumption].
Qed.

End GroupRegion.
