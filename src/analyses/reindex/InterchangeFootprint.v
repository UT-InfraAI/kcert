(** * Decidable per-iteration footprint check for loop interchange (issue #1640).
    The body of a carry-free perfect nest [for i { for j { body } }] is a
    straight-line sequence of scalar, floating, load and store instructions on
    rank-one parameter views. The check walks it with affine index facts over
    the two inductions [(i, j)] ([IndexProvenance]) and collects one access per
    load and store: argument position, element width, mode, affine index.
    It accepts when
    - every store has an affine index [e], nonnegative and below the index half
      range on the iteration box, and injective on it;
    - every access to a stored argument uses the same index and width as each
      store to it (so iteration [(i, j)] touches element [e(i, j)] only);
    - every access to any other argument, and every store to another stored
      argument, is separated from each store by the caller's input contract.
    Then each iteration writes the bytes of its own elements, reads them or
    whole read-only allocations, and distinct iterations are independent:
    write-disjoint and free of cross-iteration read-after-write. The theorems
    below give [iteration_footprint_law] and [iterations_independent] for
    [interchange_step]. No premise, no axiom. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarSemantics ExecutionOutcome RuntimeBinding RuntimeTypes StaticTypes Structured StructuredIR RuntimeMemory RuntimeStructured.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory FiniteMemory Memref LaunchContext ThreadStep KernelArguments.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses Require Import execution.IterationFootprints execution.IterationIndependence memory.RankOneAccess memory.IndexProvenance
 mapping.NestedOwnership reindex.IterationPermutation reindex.InterchangeNest reindex.StraightLineFootprint reindex.InterchangeJoint.
Import ListNotations.
Open Scope Z_scope.

Record interchange_access := {
 access_position:nat; access_width:storage_width; access_write:bool; access_expression:option affine_index
}.

Definition interchange_instruction_access parameters(afacts:affine_facts)instruction:option(list interchange_access):=
 match instruction with
 |ScalarInstruction _ _ _|FloatingInstruction _ _ _=>Some[]
 |LoadInstruction _ view[x]=>match find_iteration_view parameters view with
  |Some(position,width,_)=>Some[{|access_position:=position;access_width:=width;access_write:=false;access_expression:=affine_lookup afacts x|}]
  |None=>None end
 |StoreInstruction view _[x]=>match find_iteration_view parameters view with
  |Some(position,width,_)=>Some[{|access_position:=position;access_width:=width;access_write:=true;access_expression:=affine_lookup afacts x|}]
  |None=>None end
 |_=>None end.
Fixpoint interchange_region_accesses parameters(afacts:affine_facts)body:option(list interchange_access):=
 match body with
 |RegionEnd YieldExit[]=>Some[]
 |RegionDo instruction following=>match interchange_instruction_access parameters afacts instruction,
   interchange_region_accesses parameters(affine_instruction_facts afacts instruction)following with
  |Some head,Some tail=>Some(head++tail) |_,_=>None end
 |_=>None end.

(** ** Box bounds and injectivity of an affine index over [0..RI] x [0..JI]. *)
Definition affine_box_low(RI JI:Z)e:=affine_constant e+Z.min 0(affine_row e*RI)+Z.min 0(affine_column e*JI).
Definition affine_box_high(RI JI:Z)e:=affine_constant e+Z.max 0(affine_row e*RI)+Z.max 0(affine_column e*JI).
Definition affine_injectiveb(RI JI:Z)e:=
 (negb(affine_column e=?0)&&(Z.abs(affine_column e)*(JI+1)<=?Z.abs(affine_row e)))||
 (negb(affine_row e=?0)&&(Z.abs(affine_row e)*(RI+1)<=?Z.abs(affine_column e))).
Definition affine_store_indexb(RI JI half:Z)e:=(0<=?affine_box_low RI JI e)&&(affine_box_high RI JI e<?half)&&affine_injectiveb RI JI e.

Lemma affine_term_box : forall a I R,0<=I<=R->Z.min 0(a*R)<=a*I<=Z.max 0(a*R).
Proof.
 intros a I R Range;destruct(Z_le_gt_dec 0 a).
 - assert(0<=a*I<=a*R)by nia;lia.
 - assert(a*R<=a*I<=0)by nia;lia.
Qed.
Theorem affine_box_value : forall RI JI e I J,0<=I<=RI->0<=J<=JI->
 affine_box_low RI JI e<=affine_value e I J<=affine_box_high RI JI e.
Proof.
 intros RI JI e I J Rows Cols;unfold affine_box_low,affine_box_high,affine_value.
 pose proof(affine_term_box(affine_row e)I RI Rows);pose proof(affine_term_box(affine_column e)J JI Cols);lia.
Qed.
Lemma affine_cancel : forall a b I I' J J' JI,b<>0->Z.abs b*(JI+1)<=Z.abs a->0<=J<=JI->0<=J'<=JI->
 a*I+b*J=a*I'+b*J'->I=I' /\J=J'.
Proof.
 intros a b I I' J J' JI B Dominant Cols Cols' Same.
 assert(Diff:a*(I-I')=b*(J'-J))by lia.
 destruct(Z.eq_dec I I')as[->|Different].
 - split;[reflexivity|].
   assert(b*(J'-J)=0)by lia;apply Z.mul_eq_0 in H;destruct H;[contradiction|lia].
 - exfalso.
   assert(Left:Z.abs a<=Z.abs(a*(I-I'))).
   { rewrite Z.abs_mul;assert(1<=Z.abs(I-I'))by lia;nia. }
   assert(Right:Z.abs(b*(J'-J))<Z.abs b*(JI+1)).
   { rewrite Z.abs_mul;assert(Z.abs(J'-J)<=JI)by lia;assert(0<Z.abs b)by lia;nia. }
   rewrite Diff in Left;lia.
Qed.
Theorem affine_injective_value : forall RI JI e I I' J J',affine_injectiveb RI JI e=true->
 0<=I<=RI->0<=I'<=RI->0<=J<=JI->0<=J'<=JI->affine_value e I J=affine_value e I' J'->I=I' /\J=J'.
Proof.
 intros RI JI e I I' J J' Check Rows Rows' Cols Cols' Same;unfold affine_injectiveb in Check;unfold affine_value in Same.
 apply orb_true_iff in Check;destruct Check as[Check|Check];apply andb_true_iff in Check;destruct Check as[Nonzero Dominant];
 apply negb_true_iff,Z.eqb_neq in Nonzero;apply Z.leb_le in Dominant.
 - exact(affine_cancel _ _ I I' J J' JI Nonzero Dominant Cols Cols' ltac:(lia)).
 - destruct(affine_cancel(affine_column e)(affine_row e)J J' I I' RI Nonzero Dominant Rows Rows' ltac:(lia));auto.
Qed.

Definition affine_eqb(e f:affine_index):bool:=(affine_row e=?affine_row f)&&(affine_column e=?affine_column f)&&(affine_constant e=?affine_constant f).
Lemma affine_eqb_sound : forall e f,affine_eqb e f=true->e=f.
Proof.
 intros[a b c][a' b' c']E;unfold affine_eqb in E;cbn in E;rewrite!andb_true_iff,!Z.eqb_eq in E.
 destruct E as[[->->]->];reflexivity.
Qed.
Definition option_affine_eqb(e f:option affine_index):bool:=match e,f with Some e,Some f=>affine_eqb e f|_,_=>false end.
Lemma option_affine_eqb_sound : forall e f,option_affine_eqb e f=true->exists x,e=Some x /\f=Some x.
Proof. intros[e|][f|]E;cbn in E;try discriminate;apply affine_eqb_sound in E;subst;eauto. Qed.

(** ** The finite check. *)
Definition interchange_pair_check schema(access store:interchange_access):bool:=
 if Nat.eqb(access_position access)(access_position store)
 then option_affine_eqb(access_expression access)(access_expression store)&&storage_eqb(access_width access)(access_width store)
 else iteration_separation_check schema(access_position access)(access_position store).
Definition interchange_store_check(RI JI half:Z)(store:interchange_access):bool:=
 match access_expression store with Some e=>affine_store_indexb RI JI half e|None=>false end.
Definition interchange_footprint_check schema(RI JI half:Z)(accesses:list interchange_access):bool:=
 forallb(fun store=>negb(access_write store)||
  (interchange_store_check RI JI half store&&forallb(fun access=>interchange_pair_check schema access store)accesses))accesses.

(** ** Footprints of iteration [(i, j)] under the caller's argument views. *)
Definition in_element(w:storage_width)(k address:Z):bool:=
 (Z.of_nat(storage_bytes w)*k<=?address)&&(address<?Z.of_nat(storage_bytes w)*k+Z.of_nat(storage_bytes w)).
Definition stored_position(accesses:list interchange_access)p:bool:=
 existsb(fun store=>access_write store&&Nat.eqb(access_position store)p)accesses.
Definition interchange_writes(values:list runtime_binding)(accesses:list interchange_access)(p:nat*nat):footprint:=
 fun id address=>existsb(fun store=>access_write store&&
  match argument_view values(access_position store),access_expression store with
  |Some view,Some e=>Nat.eqb id(view_allocation view)&&in_element(access_width store)(affine_value e(Z.of_nat(fst p))(Z.of_nat(snd p)))address
  |_,_=>false end)accesses.
Definition interchange_reads(values:list runtime_binding)(accesses:list interchange_access)(p:nat*nat):footprint:=
 fun id _=>existsb(fun access=>negb(stored_position accesses(access_position access))&&
  match argument_view values(access_position access)with Some view=>Nat.eqb id(view_allocation view)|None=>false end)accesses.

Lemma existsb_false_iff_forall : forall(A:Type)(f:A->bool)l,(forall x,In x l->f x=false)->existsb f l=false.
Proof.
 intros A f l H;destruct(existsb f l)eqn:E;[|reflexivity].
 apply existsb_exists in E;destruct E as[x[Member Value]];rewrite(H x Member)in Value;discriminate.
Qed.
Lemma in_element_unique : forall w k k' address,in_element w k address=true->in_element w k' address=true->k=k'.
Proof.
 intros w k k' address First Second;unfold in_element in First,Second.
 rewrite andb_true_iff,Z.leb_le,Z.ltb_lt in First,Second;nia.
Qed.

Section Contract.
Context(iw:index_width)(cfg:byte_memory_config)(parameters:list(nat*runtime_type))(schema:input_contract_schema)
 (values:list runtime_binding)(entries:list allocation_entry).
Hypothesis contract:input_contract_valid iw cfg(map snd parameters)schema values entries.

Lemma contract_separated_allocations : forall p q left right,iteration_separation_check schema p q=true->
 argument_view values p=Some left->argument_view values q=Some right->view_allocation left<>view_allocation right.
Proof.
 intros p q left right Check Left Right.
 destruct contract as[_[_[_[_[_[_ Separations]]]]]];rewrite Forall_forall in Separations.
 apply iteration_separation_check_sound in Check;destruct Check as[Pair|Pair];apply Separations in Pair;
 destruct Pair as[l[r[L[R Different]]]];cbn[fst snd]in L,R.
 - rewrite Left in L;rewrite Right in R;injection L as ->;injection R as ->;exact Different.
 - rewrite Left in R;rewrite Right in L;injection L as ->;injection R as ->;congruence.
Qed.

Variables(RI JI:Z)(accesses:list interchange_access).
Hypothesis checked:interchange_footprint_check schema RI JI(scalar_half iw Index)accesses=true.

Lemma checked_store : forall store,In store accesses->access_write store=true->
 (exists e,access_expression store=Some e /\affine_store_indexb RI JI(scalar_half iw Index)e=true) /\
 forall access,In access accesses->interchange_pair_check schema access store=true.
Proof.
 intros store Member Write;unfold interchange_footprint_check in checked;rewrite forallb_forall in checked.
 specialize(checked store Member);rewrite Write in checked;cbn in checked;apply andb_true_iff in checked;destruct checked as[Store Pairs].
 split.
 - unfold interchange_store_check in Store;destruct(access_expression store)as[e|];[eauto|discriminate].
 - rewrite forallb_forall in Pairs;exact Pairs.
Qed.

(** Distinct in-range iterations are independent. *)
Theorem interchange_iterations_independent : forall rows width,Z.of_nat rows<=RI+1->Z.of_nat width<=JI+1->
 iterations_independent(interchange_reads values accesses)(interchange_writes values accesses)(row_major_pairs rows width).
Proof.
 intros rows width Rows Width[i j][i' j']X Y Different id address Write.
 apply row_major_in in X,Y.
 unfold interchange_writes in Write;apply existsb_exists in Write;destruct Write as[store[Member Write]].
 apply andb_true_iff in Write;destruct Write as[IsWrite Write].
 destruct(argument_view values(access_position store))as[view|]eqn:View;[|discriminate].
 destruct(access_expression store)as[e|]eqn:Expression;[|discriminate].
 apply andb_true_iff in Write;destruct Write as[Id Element];apply Nat.eqb_eq in Id;subst id.
 destruct(checked_store store Member IsWrite)as[[e'[Expression' Box]]Pairs];rewrite Expression in Expression';injection Expression' as <-.
 unfold footprint_union;apply orb_false_iff;split.
 - unfold interchange_reads;apply existsb_false_iff_forall;intros access Access.
   destruct(stored_position accesses(access_position access))eqn:Stored;[reflexivity|cbn].
   destruct(argument_view values(access_position access))as[other|]eqn:Other;[|reflexivity].
   apply Nat.eqb_neq;intros Same.
   pose proof(Pairs access Access)as Pair;unfold interchange_pair_check in Pair.
   destruct(Nat.eqb_spec(access_position access)(access_position store))as[Equal|Unequal].
   + assert(stored_position accesses(access_position access)=true)as Bad;[|congruence].
     apply existsb_exists;exists store;rewrite Equal,IsWrite,Nat.eqb_refl;auto.
   + exact(contract_separated_allocations _ _ _ _ Pair Other View(eq_sym Same)).
 - unfold interchange_writes;apply existsb_false_iff_forall;intros other Other.
   destruct(access_write other)eqn:OtherWrite;[cbn|reflexivity].
   destruct(argument_view values(access_position other))as[view'|]eqn:View';[|reflexivity].
   destruct(access_expression other)as[f|]eqn:F;[|reflexivity].
   destruct(Nat.eqb(view_allocation view)(view_allocation view'))eqn:Same;[cbn|reflexivity].
   apply Nat.eqb_eq in Same.
   pose proof(Pairs other Other)as Pair;unfold interchange_pair_check in Pair.
   destruct(Nat.eqb_spec(access_position other)(access_position store))as[Equal|Unequal].
   + apply andb_true_iff in Pair;destruct Pair as[Exprs Widths];apply storage_eqb_spec in Widths.
     destruct(option_affine_eqb_sound _ _ Exprs)as[x[Ex Ey]];assert(f=e)by congruence;subst f.
     rewrite Widths;destruct(in_element(access_width store)(affine_value e(Z.of_nat i')(Z.of_nat j'))address)eqn:Second;[|reflexivity].
     exfalso;apply Different.
     pose proof(in_element_unique _ _ _ _ Element Second)as Value.
     unfold affine_store_indexb in Box;rewrite!andb_true_iff in Box;destruct Box as[[_ _]Injective].
     destruct X as[Xi Xj];destruct Y as[Yi Yj].
     destruct(affine_injective_value RI JI e(Z.of_nat i)(Z.of_nat i')(Z.of_nat j)(Z.of_nat j')Injective ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)Value)as[I J].
     f_equal;lia.
   + exfalso;exact(contract_separated_allocations _ _ _ _ Pair View' View(eq_sym Same)).
Qed.
(** ** The per-iteration footprint law of [interchange_step]. *)
Variable outer:nat.
Lemma interchange_instruction_leaf : forall afacts instruction head,
 interchange_instruction_access parameters afacts instruction=Some head->nested_leaf_instructionb instruction=true.
Proof.
 intros afacts instruction head Access;destruct instruction;cbn in Access|-*;try discriminate;try reflexivity.
Qed.

Lemma written_access_bytes : forall store e x afacts env I J view args offset,
 In store accesses->access_write store=true->access_expression store=Some e->affine_lookup afacts x=Some e->
 argument_view values(access_position store)=Some view->view_offset view=0->view_strides view=[1]->
 view_element view=access_width store->0<=I<=RI->0<=J<=JI->
 affine_environment_models iw I J afacts env->lookup_scalars env[x]=Returned args->resolve_memref_access iw view args=Returned offset->
 forall i j,I=Z.of_nat i->J=Z.of_nat j->
 bytes_within(interchange_writes values accesses(i,j))(view_allocation view)offset(view_element view).
Proof.
 intros store e x afacts env I J view args offset Member Write Expression Lookup View Offset Strides Width Rows Cols Models Args Resolve i j EI EJ.
 destruct(checked_store store Member Write)as[[e'[Expression' Box]]_];rewrite Expression in Expression';injection Expression' as <-.
 unfold affine_store_indexb in Box;rewrite!andb_true_iff,Z.leb_le,Z.ltb_lt in Box;destruct Box as[[Low High]_].
 pose proof(affine_box_value RI JI e I J Rows Cols)as Range.
 pose proof(index_half_modulus iw).
 cbn[lookup_scalars]in Args;rewrite(affine_fact_exact_index iw I J afacts env x e Models Lookup ltac:(lia))in Args.
 cbn[bind_execution]in Args;injection Args as <-.
 rewrite(successful_direct_iteration_offset iw view _ offset Offset Strides Resolve).
 intros k K;unfold interchange_writes;apply existsb_exists;exists store;split;[exact Member|].
 rewrite Write,View,Expression,Nat.eqb_refl;cbn[andb fst snd];subst I J.
 unfold in_element;rewrite<-Width;apply andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia.
Qed.

Lemma interchange_access_within : forall afacts instruction head env i j,
 interchange_instruction_access parameters afacts instruction=Some head->incl head accesses->
 Z.of_nat i<=RI->Z.of_nat j<=JI->
 affine_environment_models iw(Z.of_nat i)(Z.of_nat j)afacts env->iteration_environment parameters values outer(Z.of_nat i)env->
 leaf_access_within iw(footprint_union(interchange_reads values accesses(i,j))(interchange_writes values accesses(i,j)))
  (interchange_writes values accesses(i,j))env instruction.
Proof.
 intros afacts instruction head env i j Access Incl Rows Cols Models Environment.
 destruct instruction as[| result view indices|view value indices| | | | | | | | |];cbn in Access|-*;try exact I;try discriminate.
 - destruct indices as[|x[|]];try discriminate.
   destruct(find_iteration_view parameters view)as[[[position width]extent]|]eqn:Find;[|discriminate].
   injection Access as <-.
   set(access:={|access_position:=position;access_width:=width;access_write:=false;access_expression:=affine_lookup afacts x|}).
   assert(Member:In access accesses)by(apply Incl;left;reflexivity).
   intros binding d args offset EnvView Layout Args Resolve.
   destruct(iteration_argument_layout iw cfg parameters schema values entries view position width extent env outer(Z.of_nat i)contract Find Environment)
   as[binding'[view'[EnvView'[Layout'[Argument[Element[Offset[Extents Strides]]]]]]]].
   rewrite EnvView in EnvView';injection EnvView' as <-;rewrite Layout in Layout';injection Layout' as <-.
   destruct(stored_position accesses position)eqn:Stored.
   + unfold stored_position in Stored;apply existsb_exists in Stored;destruct Stored as[store[Store StoreFlags]].
     apply andb_true_iff in StoreFlags;destruct StoreFlags as[Write Position];apply Nat.eqb_eq in Position.
     destruct(checked_store store Store Write)as[[e[Expression _]]Pairs].
     pose proof(Pairs access Member)as Pair;unfold interchange_pair_check in Pair;cbn[access_position access_expression access_width]in Pair.
     rewrite Position,Nat.eqb_refl in Pair;apply andb_true_iff in Pair;destruct Pair as[Exprs Widths];apply storage_eqb_spec in Widths.
     rewrite Expression in Exprs;destruct(option_affine_eqb_sound _ _ Exprs)as[e'[Lookup Same]];injection Same as <-.
     intros k K;unfold footprint_union;apply orb_true_iff;right.
     refine(written_access_bytes store e x afacts env(Z.of_nat i)(Z.of_nat j)d args offset Store Write Expression Lookup _ Offset Strides _ _ _ Models Args Resolve i j
      eq_refl eq_refl k K);[rewrite Position;exact Argument|unfold access in Widths;cbn in Widths;congruence|lia|lia].
   + intros k K;unfold footprint_union;apply orb_true_iff;left.
     unfold interchange_reads;apply existsb_exists;exists access;split;[exact Member|].
     unfold access;cbn[access_position];rewrite Stored,Argument,Nat.eqb_refl;reflexivity.
 - destruct indices as[|x[|]];try discriminate.
   destruct(find_iteration_view parameters view)as[[[position width]extent]|]eqn:Find;[|discriminate].
   injection Access as <-.
   set(access:={|access_position:=position;access_width:=width;access_write:=true;access_expression:=affine_lookup afacts x|}).
   assert(Member:In access accesses)by(apply Incl;left;reflexivity).
   intros binding d args offset EnvView Layout Args Resolve.
   destruct(iteration_argument_layout iw cfg parameters schema values entries view position width extent env outer(Z.of_nat i)contract Find Environment)
   as[binding'[view'[EnvView'[Layout'[Argument[Element[Offset[Extents Strides]]]]]]]].
   rewrite EnvView in EnvView';injection EnvView' as <-;rewrite Layout in Layout';injection Layout' as <-.
   destruct(checked_store access Member eq_refl)as[[e[Expression _]]_].
   exact(written_access_bytes access e x afacts env(Z.of_nat i)(Z.of_nat j)d args offset Member eq_refl Expression Expression Argument Offset Strides Element
    ltac:(lia)ltac:(lia)Models Args Resolve i j eq_refl eq_refl).
Qed.

Section Walk.
Context(context:thread_execution_context)(i j:nat).
Hypothesis RowBound:Z.of_nat i<=RI.
Hypothesis ColBound:Z.of_nat j<=JI.
Let F:=footprint_union(interchange_reads values accesses(i,j))(interchange_writes values accesses(i,j)).
Let W:=interchange_writes values accesses(i,j).

Lemma interchange_end_result : forall fuel kind ids env memory out final,
 interchange_region_accesses parameters[](RegionEnd kind ids)=Some[]->
 eval_region_in_context fuel iw cfg context YieldExit[](RegionEnd kind ids)env memory=Returned(out,final)->
 final=memory /\forall other,eval_region_in_context fuel iw cfg context YieldExit[](RegionEnd kind ids)env other=Returned(out,other).
Proof.
 intros fuel kind ids env memory out final Accesses Run;destruct kind;[|discriminate];destruct ids;[|discriminate].
 destruct fuel as[|fuel];cbn[eval_region_in_context]in Run|-*;destruct(check_execution_context iw context)as[[]|r| |r|r];
 cbn[bind_execution]in Run|-*;try discriminate.
 cbn[exit_eqb lookup_bindings bind_execution]in Run|-*;unfold check_runtime_region_result,check_typed_region_result in Run|-*;
 cbn in Run|-*;inversion Run;subst;split;[reflexivity|intros;reflexivity].
Qed.

Theorem interchange_region_local : forall body afacts tail env memory other out final fuel,
 interchange_region_accesses parameters afacts body=Some tail->incl tail accesses->
 affine_environment_models iw(Z.of_nat i)(Z.of_nat j)afacts env->iteration_environment parameters values outer(Z.of_nat i)env->
 agree_on F memory other->
 eval_region_in_context fuel iw cfg context YieldExit[]body env memory=Returned(out,final)->
 exists after,eval_region_in_context fuel iw cfg context YieldExit[]body env other=Returned(out,after) /\agree_on F final after.
Proof.
 induction body as[kind ids|instruction following IH];intros afacts tail env memory other out final fuel Accesses Incl Models Environment Agree Run.
 - assert(Empty:interchange_region_accesses parameters[](RegionEnd kind ids)=Some[]).
   { destruct kind,ids;cbn in Accesses|-*;congruence. }
   destruct(interchange_end_result fuel kind ids env memory out final Empty Run)as[->Other].
   exists other;split;[apply Other|exact Agree].
 - cbn[interchange_region_accesses]in Accesses.
   destruct(interchange_instruction_access parameters afacts instruction)as[head|]eqn:Head;[|discriminate].
   destruct(interchange_region_accesses parameters(affine_instruction_facts afacts instruction)following)as[rest|]eqn:Rest;[|discriminate].
   injection Accesses as <-.
   pose proof(interchange_instruction_leaf _ _ _ Head)as Leaf.
   destruct fuel as[|fuel];cbn[eval_region_in_context]in Run|-*;destruct(check_execution_context iw context)as[[]|r| |r|r]eqn:Context;
   cbn[bind_execution]in Run|-*;try discriminate.
   destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
   as[[local middle]|r| |r|r]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   destruct(leaf_instruction_local iw cfg context fuel _ instruction env memory other local middle F W Leaf
    (fun id address Member=>orb_true_intro _ _(or_intror Member))
    (interchange_access_within afacts instruction head env i j Head(fun x X=>Incl x(in_or_app _ _ _(or_introl X)))RowBound ColBound Models Environment)
    Agree Step)as[after[Other Same]].
   rewrite Other;cbn[bind_execution].
   eapply IH;[exact Rest|intros x X;apply Incl,in_or_app;right;exact X| | |exact Same|exact Run].
   + eapply affine_instruction_facts_sound;[unfold affine_primitiveb;rewrite Leaf;reflexivity|exact Models|exact Step].
   + eapply iteration_environment_preserved;[eapply nested_leaf_preserves_existing;eassumption|exact Environment].
Qed.

Theorem interchange_region_frame : forall body afacts tail env memory out final fuel,
 interchange_region_accesses parameters afacts body=Some tail->incl tail accesses->
 affine_environment_models iw(Z.of_nat i)(Z.of_nat j)afacts env->iteration_environment parameters values outer(Z.of_nat i)env->
 eval_region_in_context fuel iw cfg context YieldExit[]body env memory=Returned(out,final)->
 agree_on(footprint_complement W)memory final.
Proof.
 induction body as[kind ids|instruction following IH];intros afacts tail env memory out final fuel Accesses Incl Models Environment Run.
 - assert(Empty:interchange_region_accesses parameters[](RegionEnd kind ids)=Some[]).
   { destruct kind,ids;cbn in Accesses|-*;congruence. }
   destruct(interchange_end_result fuel kind ids env memory out final Empty Run)as[->_];apply agree_on_refl.
 - cbn[interchange_region_accesses]in Accesses.
   destruct(interchange_instruction_access parameters afacts instruction)as[head|]eqn:Head;[|discriminate].
   destruct(interchange_region_accesses parameters(affine_instruction_facts afacts instruction)following)as[rest|]eqn:Rest;[|discriminate].
   injection Accesses as <-.
   pose proof(interchange_instruction_leaf _ _ _ Head)as Leaf.
   destruct fuel as[|fuel];cbn[eval_region_in_context]in Run;destruct(check_execution_context iw context)as[[]|r| |r|r]eqn:Context;
   cbn[bind_execution]in Run;try discriminate.
   destruct(eval_instruction_in_context iw cfg context fuel(eval_region_in_context fuel iw cfg context)instruction env memory)
   as[[local middle]|r| |r|r]eqn:Step;cbn[bind_execution]in Run;try discriminate.
   eapply agree_on_trans;[eapply(leaf_instruction_frame iw cfg context fuel _ instruction env memory local middle F W Leaf);[|exact Step]|].
   + exact(interchange_access_within afacts instruction head env i j Head(fun x X=>Incl x(in_or_app _ _ _(or_introl X)))RowBound ColBound Models Environment).
   + eapply IH;[exact Rest|intros x X;apply Incl,in_or_app;right;exact X| | |exact Run].
     * eapply affine_instruction_facts_sound;[unfold affine_primitiveb;rewrite Leaf;reflexivity|exact Models|exact Step].
     * eapply iteration_environment_preserved;[eapply nested_leaf_preserves_existing;eassumption|exact Environment].
Qed.
End Walk.

Variables(context:thread_execution_context)(body:structured_region)(env:runtime_environment)(inner rows width:nat)(afacts:affine_facts).
Hypothesis parameters_bound:forall position id ty,nth_error parameters position=Some(id,ty)->
 exists value,nth_error values position=Some value /\env id=Some value.
Hypothesis seeds:forall p,interchange_guard env outer inner rows width p=true->
 affine_environment_models iw(Z.of_nat(fst p))(Z.of_nat(snd p))afacts(interchange_env env outer inner p).
Hypothesis walked:interchange_region_accesses parameters afacts body=Some accesses.
Hypothesis rows_bound:Z.of_nat rows<=RI+1.
Hypothesis width_bound:Z.of_nat width<=JI+1.

Lemma interchange_start : forall i j,interchange_guard env outer inner rows width(i,j)=true->
 Z.of_nat i<=RI /\Z.of_nat j<=JI /\iteration_environment parameters values outer(Z.of_nat i)(interchange_env env outer inner(i,j)).
Proof.
 intros i j Guard;pose proof Guard as Spec;apply interchange_guard_spec in Spec;destruct Spec as[I[J[Distinct[OuterFresh InnerFresh]]]].
 split;[lia|split;[lia|split]].
 - intros position id ty Param;destruct(parameters_bound position id ty Param)as[value[Value Bound]].
   exists value;split;[exact Value|unfold interchange_env].
   destruct(Nat.eqb_spec id inner)as[->|_];[congruence|].
   destruct(Nat.eqb_spec id outer)as[->|_];[congruence|exact Bound].
 - unfold interchange_env;cbn[fst].
   destruct(Nat.eqb_spec outer inner)as[Same|_];[contradiction|rewrite Nat.eqb_refl;reflexivity].
Qed.

Theorem interchange_footprint_law :
 iteration_footprint_law(interchange_step iw cfg context body env outer inner rows width)
  (interchange_reads values accesses)(interchange_writes values accesses).
Proof.
 constructor.
 - intros[i j]memory final Step;unfold interchange_step in Step.
   destruct(interchange_guard env outer inner rows width(i,j))eqn:Guard;[|discriminate].
   destruct(eval_region_in_context _ iw cfg context YieldExit[]body _ memory)as[[out after]|r| |r|r]eqn:Run;cbn[bind_execution]in Step;try discriminate.
   injection Step as <-.
   destruct(interchange_start i j Guard)as[I[J Environment]].
   exact(interchange_region_frame context i j I J body afacts accesses _ memory out after _ walked(fun x X=>X)(seeds(i,j)Guard)Environment Run).
 - intros[i j]memory final other Step Agree;unfold interchange_step in Step|-*.
   destruct(interchange_guard env outer inner rows width(i,j))eqn:Guard;[|discriminate].
   destruct(eval_region_in_context _ iw cfg context YieldExit[]body _ memory)as[[out written]|r| |r|r]eqn:Run;cbn[bind_execution]in Step;try discriminate.
   injection Step as ->.
   destruct(interchange_start i j Guard)as[I[J Environment]].
   destruct(interchange_region_local context i j I J body afacts accesses _ memory other out final _ walked(fun x X=>X)(seeds(i,j)Guard)Environment Agree Run)
   as[after[Other Same]].
   rewrite Other;cbn[bind_execution];exists after;split;[reflexivity|].
   eapply agree_on_subset;[|exact Same];intros id address Member;unfold footprint_union;rewrite Member,orb_true_r;reflexivity.
Qed.
End Contract.
