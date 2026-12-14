(** * The meaning of symbolic values
    All lanes of one group share a meaning: the parameters [entry], the
    memory [snapshot] before the launch, two atoms (row and column) and the
    position of the group. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat FSets.FMapPositive Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ScalarTotality ExecutionOutcome RuntimeTypes RuntimeBinding RuntimeMemory FloatingOps
  FloatingBits FloatingBitcast FloatingTransportTotality FloatingArithmeticTotality StaticTypes Structured StructuredIR.
From Kcert.Spec.target Require Import HardwareArithmetic.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory TypedStorage Memref.
From Kcert.Analyses Require Import warpsymbolic.SymbolicTable warpsymbolic.SymbolicRun.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

Definition sy_returned {A} (outcome:execution_outcome A) := match outcome with Returned value=>Some value | _=>None end.
Definition sy_index value := ScalarBinding (make_bits Index64 Index value).
Notation modulus := 18446744073709551616.
Lemma sy_modulus : scalar_modulus Index64 Index=modulus. Proof. reflexivity. Qed.
Lemma sy_index_small : forall value,0<=value<modulus -> sy_index value=ScalarBinding (Bits Index value).
Proof. intros value Range;unfold sy_index,make_bits;rewrite normalize_bits_small;[reflexivity|exact Range]. Qed.
Lemma sy_index_mod : forall a b,a mod modulus=b mod modulus -> sy_index a=sy_index b.
Proof. intros a b Same;unfold sy_index,make_bits,normalize_bits;rewrite sy_modulus,Same;reflexivity. Qed.

Fixpoint sy_scalars bindings := match bindings with
  | []=>Some [] | ScalarBinding value::rest=>option_map (cons value) (sy_scalars rest) | _=>None end.
Lemma sy_scalars_map : forall values,sy_scalars (map ScalarBinding values)=Some values.
Proof. induction values as [|value values IH];[reflexivity|cbn;rewrite IH;reflexivity]. Qed.

Section Meaning.
Variable cfg:byte_memory_config.
Variable owner:access_context.
Variable snapshot:byte_memory.
Variable entry:runtime_environment.
Variable atoms:nat->Z.

Fixpoint sy_denote tree : option runtime_binding :=
  let all:=fix all trees := match trees with
    | []=>Some [] | tree::trees=>match sy_denote tree,all trees with Some value,Some values=>Some (value::values) | _,_=>None end end in
  match tree with
  | TreeConst ty bits=>if value_wfb Index64 (Bits ty bits) then Some (ScalarBinding (Bits ty bits)) else None
  | TreeOffset tree offset=>match sy_denote tree with Some (ScalarBinding (Bits Index value))=>Some (sy_index (value+offset)) | _=>None end
  | TreeWord tree format=>match sy_denote tree with
    | Some (FloatingBinding (FloatBits actual raw))=>if floating_format_eqb actual format then Some (floating_bitcast_to_integer format raw) else None
    | _=>None end
  | TreeAtom atom=>Some (sy_index (atoms atom))
  | TreeParameter parameter=>entry parameter
  | TreeDim view dimension=>match entry view with
    | Some binding=>option_map ScalarBinding (sy_returned (eval_runtime_memref_dim Index64 binding (Bits Index dimension))) | None=>None end
  | TreeLoad view index=>match entry view,sy_denote index with
    | Some binding,Some (ScalarBinding place)=>sy_returned (eval_runtime_memref_load Index64 cfg owner snapshot binding [place]) | _,_=>None end
  | TreeScalar operation arguments=>match all arguments with
    | Some bindings=>match sy_scalars bindings with
      | Some values=>option_map ScalarBinding (sy_returned (eval_scalar Index64 operation values)) | None=>None end
    | None=>None end
  | TreeFloat operation arguments=>match all arguments with
    | Some bindings=>sy_returned (eval_floating_in (config_hardware cfg) Index64 operation bindings) | None=>None end
  | TreeAdd first second=>match sy_denote first,sy_denote second with
    | Some (ScalarBinding (Bits Index x)),Some (ScalarBinding (Bits Index y))=>Some (sy_index (x+y)) | _,_=>None end
  | TreeScale tree factor=>match sy_denote tree with Some (ScalarBinding (Bits Index value))=>Some (sy_index (value*factor)) | _=>None end end.
Fixpoint sy_denotes trees := match trees with
  | []=>Some [] | tree::trees=>match sy_denote tree,sy_denotes trees with Some value,Some values=>Some (value::values) | _,_=>None end end.
Lemma sy_denote_scalar : forall operation arguments,sy_denote (TreeScalar operation arguments)=match sy_denotes arguments with
    | Some bindings=>match sy_scalars bindings with
      | Some values=>option_map ScalarBinding (sy_returned (eval_scalar Index64 operation values)) | None=>None end
    | None=>None end.
Proof. reflexivity. Qed.
Lemma sy_denote_float : forall operation arguments,sy_denote (TreeFloat operation arguments)=match sy_denotes arguments with
    | Some bindings=>sy_returned (eval_floating_in (config_hardware cfg) Index64 operation bindings) | None=>None end.
Proof. reflexivity. Qed.

(** ** Tables *)
Definition sy_extends (first second:sy_table) := forall node tree,PositiveMap.find node (sy_trees first)=Some tree -> PositiveMap.find node (sy_trees second)=Some tree.
Lemma sy_extends_refl : forall table,sy_extends table table. Proof. intros table node tree Found;exact Found. Qed.
Lemma sy_extends_trans : forall a b c,sy_extends a b -> sy_extends b c -> sy_extends a c.
Proof. intros a b c First Second node tree Found;exact (Second _ _ (First _ _ Found)). Qed.
Lemma sy_tree_of_extends : forall first second value tree,sy_extends first second -> sy_tree_of first value=Some tree -> sy_tree_of second value=Some tree.
Proof.
  intros first second value tree Extends Found;destruct value;cbn [sy_tree_of] in *;try exact Found;
    try exact (Extends _ _ Found);destruct (PositiveMap.find node (sy_trees first)) as [child|] eqn:Child;try discriminate;
    rewrite (Extends _ _ Child);exact Found.
Qed.
Lemma sy_trees_of_extends : forall first second values trees,sy_extends first second -> sy_trees_of first values=Some trees -> sy_trees_of second values=Some trees.
Proof.
  intros first second values;induction values as [|value values IH];intros trees Extends Found;[exact Found|cbn [sy_trees_of] in *].
  destruct (sy_tree_of first value) as [tree|] eqn:Tree;[|discriminate];destruct (sy_trees_of first values) as [rest|] eqn:Rest;[|discriminate].
  rewrite (sy_tree_of_extends _ _ _ _ Extends Tree),(IH _ Extends eq_refl);exact Found.
Qed.
Lemma sy_definition_tree_extends : forall first second definition tree,sy_extends first second ->
  sy_definition_tree first definition=Some tree -> sy_definition_tree second definition=Some tree.
Proof.
  intros first second definition tree Extends Found;destruct definition;cbn [sy_definition_tree] in *;try exact Found.
  - destruct (sy_tree_of first index) as [child|] eqn:Child;[|discriminate];rewrite (sy_tree_of_extends _ _ _ _ Extends Child);exact Found.
  - destruct (sy_trees_of first arguments) as [trees|] eqn:Trees;[|discriminate];rewrite (sy_trees_of_extends _ _ _ _ Extends Trees);exact Found.
  - destruct (sy_trees_of first arguments) as [trees|] eqn:Trees;[|discriminate];rewrite (sy_trees_of_extends _ _ _ _ Extends Trees);exact Found.
  - destruct (PositiveMap.find first0 (sy_trees first)) as [a|] eqn:A;[|discriminate];destruct (PositiveMap.find second0 (sy_trees first)) as [b|] eqn:B;[|discriminate].
    rewrite (Extends _ _ A),(Extends _ _ B);exact Found.
  - destruct (PositiveMap.find node (sy_trees first)) as [a|] eqn:A;[|discriminate];rewrite (Extends _ _ A);exact Found.
Qed.

Record sy_good table : Prop := {
  sy_defined:forall node tree,PositiveMap.find node (sy_trees table)=Some tree -> exists binding,sy_denote tree=Some binding;
  sy_entries:forall key definition node,In (definition,node) (sy_bucket table key) ->
    exists tree,sy_definition_tree table definition=Some tree /\ PositiveMap.find node (sy_trees table)=Some tree }.
Lemma sy_good_empty : sy_good sy_empty.
Proof. split;[intros node tree Found;cbn in Found;rewrite PositiveMap.gempty in Found;discriminate|intros key definition node Found;cbn in Found]. 
  unfold sy_bucket in Found;cbn in Found;rewrite PositiveMap.gempty in Found;destruct Found.
Qed.

Lemma sy_node_sound : forall grow table definition next node,sy_good table -> sy_node grow table definition=Some (next,node) ->
  (grow=true -> forall tree,sy_definition_tree table definition=Some tree -> exists binding,sy_denote tree=Some binding) ->
  sy_good next /\ sy_extends table next /\ exists tree binding,sy_definition_tree table definition=Some tree /\
    PositiveMap.find node (sy_trees next)=Some tree /\ sy_denote tree=Some binding.
Proof.
  intros grow table definition next node Good Node Defined;unfold sy_node in Node;destruct (sy_lookup table definition) as [old|] eqn:Lookup.
  - injection Node as <- <-;split;[exact Good|split;[apply sy_extends_refl|]].
    unfold sy_lookup in Lookup;destruct (find _ _) as [[found entry_node]|] eqn:Found;[|discriminate];injection Lookup as <-.
    apply find_some in Found as [Member Same];apply sy_definition_eqb_spec in Same;cbn [fst] in Same;subst found.
    destruct (sy_entries _ Good _ _ _ Member) as [tree [Tree At]];destruct (sy_defined _ Good _ _ At) as [binding Binding].
    exists tree,binding;auto.
  - destruct grow;[|discriminate];destruct (sy_definition_tree table definition) as [tree|] eqn:Tree;[|discriminate].
    destruct (PositiveMap.find (sy_next table) (sy_trees table)) eqn:Free;[discriminate|];injection Node as <- <-.
    destruct (Defined eq_refl _ eq_refl) as [binding Binding].
    assert (Extends:forall count buckets,sy_extends table {|sy_next:=count;sy_trees:=PositiveMap.add (sy_next table) tree (sy_trees table);sy_buckets:=buckets|}).
    { intros count buckets other old Old;cbn [sy_trees];rewrite PositiveMap.gso;[exact Old|intros ->;congruence]. }
    split;[|split;[apply Extends|exists tree,binding;split;[reflexivity|split;[apply PositiveMap.gss|exact Binding]]]].
    split.
    + intros other old Old;cbn [sy_trees] in Old;destruct (Pos.eq_dec other (sy_next table)) as [->|Other].
      * rewrite PositiveMap.gss in Old;injection Old as <-;exists binding;exact Binding.
      * rewrite PositiveMap.gso in Old by exact Other;exact (sy_defined _ Good _ _ Old).
    + intros key found other Member;unfold sy_bucket in Member;cbn [sy_buckets] in Member.
      assert (Cases:(found,other)=(definition,sy_next table) \/ In (found,other) (sy_bucket table key)).
      { destruct (Pos.eq_dec key (sy_key definition)) as [->|Other].
        - rewrite PositiveMap.gss in Member;destruct Member as [Same|Member];[left;congruence|right;exact Member].
        - rewrite PositiveMap.gso in Member by exact Other;right;exact Member. }
      destruct Cases as [Same|Old].
      * injection Same as -> ->;exists tree;split;[exact (sy_definition_tree_extends _ _ _ _ (Extends _ _) Tree)|apply PositiveMap.gss].
      * destruct (sy_entries _ Good _ _ _ Old) as [known [Known At]];exists known.
        split;[exact (sy_definition_tree_extends _ _ _ _ (Extends _ _) Known)|exact (Extends _ _ _ _ At)].
Qed.

(** ** Values. The head values of a native thread come from the position of its group. *)
Variables block group width groups:Z.
Definition sy_output := block*groups+group.
Definition sy_raw table value := match value with
  | SyView parameter _=>entry parameter
  | SyBlock=>Some (ScalarBinding (Bits Index block))
  | SyThread lane=>Some (ScalarBinding (Bits Index (group*width+lane)))
  | SyGroup=>Some (ScalarBinding (Bits Index group))
  | SyBase=>Some (ScalarBinding (Bits Index (block*groups)))
  | SyOutput=>Some (ScalarBinding (Bits Index sy_output))
  | _=>match sy_tree_of table value with Some tree=>sy_denote tree | None=>None end end.
Definition sy_element element binding := match binding with
  | FloatingMemrefBinding format _=>element=FloatingType format
  | MemrefBinding view=>element=ScalarType (storage_type (view_element view)) | _=>False end.
Definition sy_means table value binding := sy_raw table value=Some binding /\ match value with
  | SyView _ element=>sy_element element binding
  | SyThread lane=>0<=lane<width /\ defined_runtime_value Index64 (sy_type value) binding
  | _=>defined_runtime_value Index64 (sy_type value) binding end.
Lemma sy_means_extends : forall first second value binding,sy_extends first second -> sy_means first value binding -> sy_means second value binding.
Proof.
  intros first second value binding Extends [Raw Typed];split;[|exact Typed];destruct value;cbn [sy_raw] in *;try exact Raw;
    match type of Raw with match ?t with _=>_ end=_=>destruct t as [tree|] eqn:Tree;[|discriminate] end;
    rewrite (sy_tree_of_extends _ _ _ _ Extends Tree);exact Raw.
Qed.
Lemma sy_means_unique : forall table value first second,sy_means table value first -> sy_means table value second -> first=second.
Proof. intros table value first second [First _] [Second _];congruence. Qed.
Lemma sy_means_tree : forall table value binding,sy_means table value binding -> sy_plainb value=true ->
  exists tree,sy_tree_of table value=Some tree /\ sy_denote tree=Some binding.
Proof.
  intros table value binding [Raw _] Plain;destruct value;try discriminate;cbn [sy_raw] in Raw;
    match type of Raw with match ?t with _=>_ end=_=>destruct t as [tree|] eqn:Tree;[|discriminate] end;exists tree;auto.
Qed.
Lemma sy_means_trees : forall table values bindings,Forall2 (sy_means table) values bindings -> forallb sy_plainb values=true ->
  exists trees,sy_trees_of table values=Some trees /\ sy_denotes trees=Some bindings.
Proof.
  intros table values bindings Means;induction Means as [|value binding values bindings Head Rest IH];intros Plain;[exists [];auto|].
  cbn [forallb] in Plain;apply Bool.andb_true_iff in Plain as [Here Plain];destruct (sy_means_tree _ _ _ Head Here) as [tree [Tree Value]].
  destruct (IH Plain) as [trees [Trees Values]];exists (tree::trees);cbn [sy_trees_of sy_denotes];rewrite Tree,Trees,Value,Values;auto.
Qed.
Lemma sy_means_typed : forall table value binding ty,sy_means table value binding -> runtime_type_eqb (sy_type value) ty=true ->
  match value with SyView _ _=>False | _=>True end -> defined_runtime_value Index64 ty binding.
Proof.
  intros table value binding ty [_ Typed] Same Value;apply runtime_type_eqb_spec in Same;subst ty;destruct value;try contradiction;try exact Typed;exact (proj2 Typed).
Qed.
Lemma sy_means_index : forall table node offset binding,sy_means table (SyIndex node offset) binding -> exists tree value,
  PositiveMap.find node (sy_trees table)=Some tree /\ sy_denote tree=Some (ScalarBinding (Bits Index value)) /\ binding=sy_index (value+offset).
Proof.
  intros table node offset binding [Raw _];cbn [sy_raw sy_tree_of] in Raw;destruct (PositiveMap.find node (sy_trees table)) as [tree|];[|discriminate].
  cbn [option_map sy_denote] in Raw;destruct (sy_denote tree) as [[[[|] value|]| | |]|] eqn:Denote;try discriminate;injection Raw as <-;exists tree,value;auto.
Qed.
Lemma sy_index_defined : forall value,defined_runtime_value Index64 (ScalarType Index) (sy_index value).
Proof. intros value;split;[reflexivity|apply (make_bits_well_formed Index64 Index)]. Qed.
Lemma sy_index_means : forall table node offset tree value,PositiveMap.find node (sy_trees table)=Some tree ->
  sy_denote tree=Some (ScalarBinding (Bits Index value)) -> sy_means table (sy_shift node offset) (sy_index (value+offset)).
Proof.
  intros table node offset tree value Found Value;split;[|apply sy_index_defined].
  unfold sy_shift;cbn [sy_raw sy_tree_of];rewrite Found;cbn [option_map sy_denote];rewrite Value;f_equal;apply sy_index_mod.
  unfold sy_word;rewrite sy_modulus,Z.add_mod_idemp_r by lia;reflexivity.
Qed.
End Meaning.
