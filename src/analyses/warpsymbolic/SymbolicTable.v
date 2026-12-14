(** * Symbolic values and their shared table
    A symbolic value stands for one runtime binding. Values that are not
    concrete refer to a node of the table. Equal definitions get the same
    node, so two values with equal representations denote the same binding.
    [sy_key] only chooses a bucket; its choice cannot make a lookup wrong. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat FSets.FMapPositive.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics ScalarTotality ExecutionOutcome RuntimeTypes RuntimeBinding FloatingOps
  FloatingBitcast FloatingTransportTotality FloatingArithmeticTotality StaticTypes StructuredIR.
From Kcert.Spec.machine Require Import ByteEncoding Memref.
From Kcert.Analyses Require Import execution.RegionComparison.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

Inductive sy_value :=
  | SyConst (ty:scalar_type) (bits:Z)
  | SyIndex (node:positive) (offset:Z)
  | SyScalar (node:positive) (ty:scalar_type)
  | SyFloat (node:positive) (format:floating_format)
  | SyWord (node:positive) (format:floating_format)
  | SyView (parameter:nat) (element:runtime_type)
  (* parts of the head of a native thread *)
  | SyBlock | SyThread (lane:Z) | SyGroup | SyBase | SyOutput.

Definition sy_type value := match value with
  | SyConst ty _ | SyScalar _ ty=>ScalarType ty
  | SyFloat _ format=>FloatingType format
  | SyWord _ format=>ScalarType (Integer (floating_bitcast_width format))
  | SyView _ element=>element
  | _=>ScalarType Index end.
Definition sy_plainb value := match value with
  | SyConst _ _ | SyIndex _ _ | SyScalar _ _ | SyFloat _ _ | SyWord _ _=>true | _=>false end.

Definition sy_value_eqb first second := match first,second with
  | SyConst a x,SyConst b y=>scalar_type_eqb a b && Z.eqb x y
  | SyIndex a x,SyIndex b y=>Pos.eqb a b && Z.eqb x y
  | SyScalar a x,SyScalar b y=>Pos.eqb a b && scalar_type_eqb x y
  | SyFloat a x,SyFloat b y | SyWord a x,SyWord b y=>Pos.eqb a b && floating_format_eqb x y
  | SyView a x,SyView b y=>Nat.eqb a b && runtime_type_eqb x y
  | SyThread a,SyThread b=>Z.eqb a b
  | SyBlock,SyBlock | SyGroup,SyGroup | SyBase,SyBase | SyOutput,SyOutput=>true
  | _,_=>false end.
Lemma sy_value_eqb_spec : forall first second, sy_value_eqb first second=true -> first=second.
Proof.
  intros [] [] Same;cbn in Same;try discriminate;try reflexivity;repeat rewrite Bool.andb_true_iff in Same;
    rewrite ?Pos.eqb_eq,?Z.eqb_eq,?Nat.eqb_eq,?scalar_type_eqb_spec,?floating_format_eqb_spec,?runtime_type_eqb_spec in Same;
    try (destruct Same;subst;reflexivity);subst;reflexivity.
Qed.

(** ** Definitions of nodes *)
Inductive sy_definition :=
  | DefAtom (atom:nat)
  | DefParameter (parameter:nat)
  | DefDim (view:nat) (dimension:Z)
  | DefLoad (view:nat) (index:sy_value)
  | DefScalar (operation:scalar_operation) (arguments:list sy_value)
  | DefFloat (operation:floating_operation) (arguments:list sy_value)
  | DefAdd (first second:positive)
  | DefScale (node:positive) (factor:Z).
Fixpoint sy_values_eqb first second := match first,second with
  | [],[]=>true | a::first,b::second=>sy_value_eqb a b && sy_values_eqb first second | _,_=>false end.
Lemma sy_values_eqb_spec : forall first second, sy_values_eqb first second=true -> first=second.
Proof.
  induction first as [|a first IH];intros [|b second] Same;try discriminate;[reflexivity|].
  apply Bool.andb_true_iff in Same as [Head Rest];apply sy_value_eqb_spec in Head;apply IH in Rest;subst;reflexivity.
Qed.
Definition sy_definition_eqb first second := match first,second with
  | DefAtom a,DefAtom b | DefParameter a,DefParameter b=>Nat.eqb a b
  | DefDim a x,DefDim b y=>Nat.eqb a b && Z.eqb x y
  | DefLoad a x,DefLoad b y=>Nat.eqb a b && sy_value_eqb x y
  | DefScalar a x,DefScalar b y=>sy_values_eqb x y && scalar_operation_eqb a b
  | DefFloat a x,DefFloat b y=>sy_values_eqb x y && floating_operation_eqb a b
  | DefAdd a x,DefAdd b y=>Pos.eqb a b && Pos.eqb x y
  | DefScale a x,DefScale b y=>Pos.eqb a b && Z.eqb x y
  | _,_=>false end.
Lemma sy_definition_eqb_spec : forall first second, sy_definition_eqb first second=true -> first=second.
Proof.
  intros [] [] Same;cbn in Same;try discriminate;repeat rewrite Bool.andb_true_iff in Same;
    rewrite ?Pos.eqb_eq,?Z.eqb_eq,?Nat.eqb_eq,?scalar_operation_eqb_spec,?floating_operation_eqb_spec in Same;
    try destruct Same;
    repeat match goal with H:sy_values_eqb _ _=true |- _=>apply sy_values_eqb_spec in H | H:sy_value_eqb _ _=true |- _=>apply sy_value_eqb_spec in H end;subst;reflexivity.
Qed.

(** ** The meaning of a node, as a tree that shares its children *)
Inductive sy_tree :=
  | TreeConst (ty:scalar_type) (bits:Z)
  | TreeOffset (tree:sy_tree) (offset:Z)
  | TreeWord (tree:sy_tree) (format:floating_format)
  | TreeAtom (atom:nat)
  | TreeParameter (parameter:nat)
  | TreeDim (view:nat) (dimension:Z)
  | TreeLoad (view:nat) (index:sy_tree)
  | TreeScalar (operation:scalar_operation) (arguments:list sy_tree)
  | TreeFloat (operation:floating_operation) (arguments:list sy_tree)
  | TreeAdd (first second:sy_tree)
  | TreeScale (tree:sy_tree) (factor:Z).

Record sy_table := { sy_next:positive; sy_trees:PositiveMap.t sy_tree; sy_buckets:PositiveMap.t (list (sy_definition*positive)) }.
Definition sy_empty := {|sy_next:=1%positive;sy_trees:=PositiveMap.empty _;sy_buckets:=PositiveMap.empty _|}.
Definition sy_tree_of table value := match value with
  | SyConst ty bits=>Some (TreeConst ty bits)
  | SyIndex node offset=>option_map (fun tree=>TreeOffset tree offset) (PositiveMap.find node (sy_trees table))
  | SyScalar node _ | SyFloat node _=>PositiveMap.find node (sy_trees table)
  | SyWord node format=>option_map (fun tree=>TreeWord tree format) (PositiveMap.find node (sy_trees table))
  | _=>None end.
Fixpoint sy_trees_of table values := match values with
  | []=>Some [] | value::values=>match sy_tree_of table value,sy_trees_of table values with
    | Some tree,Some trees=>Some (tree::trees) | _,_=>None end end.
Definition sy_definition_tree table definition := match definition with
  | DefAtom atom=>Some (TreeAtom atom)
  | DefParameter parameter=>Some (TreeParameter parameter)
  | DefDim view dimension=>Some (TreeDim view dimension)
  | DefLoad view index=>option_map (TreeLoad view) (sy_tree_of table index)
  | DefScalar operation arguments=>option_map (TreeScalar operation) (sy_trees_of table arguments)
  | DefFloat operation arguments=>option_map (TreeFloat operation) (sy_trees_of table arguments)
  | DefAdd first second=>match PositiveMap.find first (sy_trees table),PositiveMap.find second (sy_trees table) with
    | Some first,Some second=>Some (TreeAdd first second) | _,_=>None end
  | DefScale node factor=>option_map (fun tree=>TreeScale tree factor) (PositiveMap.find node (sy_trees table)) end.

(** ** Buckets *)
Fixpoint sy_join first second : positive := match first with
  | xH=>second~0 | xO rest=>(sy_join rest second)~0 | xI rest=>(sy_join rest second)~1 end%positive.
Definition sy_digits value := Z.to_pos (Z.abs value+1).
Definition sy_value_key value := match value with
  | SyConst _ bits=>(sy_digits bits)~0 | SyIndex node offset=>(sy_join node (sy_digits offset))~1
  | SyScalar node _ | SyFloat node _=>node~0 | SyWord node _=>node~1 | _=>1 end%positive.
Definition sy_values_key values := fold_right (fun value key=>sy_join (sy_value_key value) key) 1%positive values.
Definition sy_float_key operation := match operation with
  | FloatConstant _ raw=>sy_digits raw
  | FloatBinary _ _ _=>2 | FloatUnary _ _ _=>3 | FloatFMA _ _=>4 | FloatCompare _ _=>5 | FloatSelect _=>6
  | FloatSoftwareUnary _=>7 | _=>8 end%positive.
Definition sy_key definition := match definition with
  | DefAtom atom | DefParameter atom=>Pos.of_succ_nat atom
  | DefDim view _=>Pos.of_succ_nat view
  | DefLoad view index=>sy_join (Pos.of_succ_nat view) (sy_value_key index)
  | DefScalar _ arguments=>(sy_values_key arguments)~0
  | DefFloat operation arguments=>(sy_join (sy_float_key operation) (sy_values_key arguments))~1
  | DefAdd first second=>(sy_join first second)~1
  | DefScale node factor=>(sy_join node (sy_digits factor))~0 end%positive.
Definition sy_bucket table key := match PositiveMap.find key (sy_buckets table) with Some entries=>entries | None=>[] end.
Definition sy_lookup table definition :=
  option_map snd (find (fun entry=>sy_definition_eqb definition (fst entry)) (sy_bucket table (sy_key definition))).
(** [grow=false] only finds nodes that exist. *)
Definition sy_node (grow:bool) table definition : option (sy_table*positive) := match sy_lookup table definition with
  | Some node=>Some (table,node)
  | None=>if grow then match sy_definition_tree table definition,PositiveMap.find (sy_next table) (sy_trees table) with
    | Some tree,None=>let key:=sy_key definition in let node:=sy_next table in
      Some ({|sy_next:=Pos.succ node;sy_trees:=PositiveMap.add node tree (sy_trees table);
        sy_buckets:=PositiveMap.add key ((definition,node)::sy_bucket table key) (sy_buckets table)|},node)
    | _,_=>None end else None end.
