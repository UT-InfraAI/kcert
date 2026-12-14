(** Ordered 32-word trees. Leaf positions and operand order are explicit;
    the operation has no associativity or commutativity requirement. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From Kcert.Spec.machine Require Import I32Subgroup.
Import ListNotations.
Inductive ordered_word_tree :=
 | OrderedWordLeaf (row lane:nat)
 | OrderedWordNode (first second:ordered_word_tree).
Definition ordered_word_tree_eq_dec:forall a b:ordered_word_tree,{a=b}+{a<>b}.
Proof. decide equality;apply Nat.eq_dec. Defined.
Definition ordered_word_tree_eqb a b:=if ordered_word_tree_eq_dec a b then true else false.
Fixpoint ordered_word_tree_eval {A} (operation:A->A->A) (input:nat->nat->A) tree :=
 match tree with
 | OrderedWordLeaf row lane=>input row lane
 | OrderedWordNode first second=>operation (ordered_word_tree_eval operation input first)
   (ordered_word_tree_eval operation input second)
 end.
Fixpoint ordered_source_tree stage row lane := match stage with
 | O=>OrderedWordLeaf row lane
 | S earlier=>OrderedWordNode (ordered_source_tree earlier row lane)
   (ordered_source_tree earlier row (subgroup_peer earlier lane))
 end.
Record ordered_subgroup_layout := {
 ordered_output_groups:nat;
 ordered_shared_levels:nat;
 ordered_shuffle_levels:nat
}.
Definition ordered_layouts:list ordered_subgroup_layout := [
 {|ordered_output_groups:=1;ordered_shared_levels:=0;ordered_shuffle_levels:=5|};
 {|ordered_output_groups:=2;ordered_shared_levels:=1;ordered_shuffle_levels:=4|};
 {|ordered_output_groups:=4;ordered_shared_levels:=2;ordered_shuffle_levels:=3|};
 {|ordered_output_groups:=8;ordered_shared_levels:=3;ordered_shuffle_levels:=2|};
 {|ordered_output_groups:=16;ordered_shared_levels:=4;ordered_shuffle_levels:=1|};
 {|ordered_output_groups:=32;ordered_shared_levels:=5;ordered_shuffle_levels:=0|}].
Fixpoint ordered_native_tree layout stage physical := match stage with
 | O=>ordered_source_tree (ordered_shared_levels layout)
   (physical mod ordered_output_groups layout) (physical/ordered_output_groups layout)
 | S earlier=>OrderedWordNode (ordered_native_tree layout earlier physical)
   (ordered_native_tree layout earlier (subgroup_peer earlier physical))
 end.
Definition ordered_trees_check := forallb (fun layout=>forallb (fun row=>
 ordered_word_tree_eqb (ordered_native_tree layout (ordered_shuffle_levels layout) row)
   (ordered_source_tree 5 row 0)) (seq 0 (ordered_output_groups layout))) ordered_layouts.
Definition ordered_rows_check := forallb (fun layout=>forallb (fun stage=>forallb (fun physical=>
 Nat.eqb (subgroup_peer stage physical mod ordered_output_groups layout)
   (physical mod ordered_output_groups layout)) subgroup_members)
 (seq 0 (ordered_shuffle_levels layout))) ordered_layouts.

(** Wide 64-word trees. The first source stage pairs words 32 apart; each
    later stage halves the distance, as in the 32-word tree. Physical warp
    zero evaluates the first shared levels from workgroup memory and the
    remaining levels with the same full-mask XOR shuffles. *)
Definition ordered_wide_offsets:list nat:=[32;16;8;4;2;1].
Definition ordered_wide_peer stage lane:=Nat.lxor lane (nth stage ordered_wide_offsets 0).
Fixpoint ordered_wide_source_tree stage row lane := match stage with
 | O=>OrderedWordLeaf row lane
 | S earlier=>OrderedWordNode (ordered_wide_source_tree earlier row lane)
   (ordered_wide_source_tree earlier row (ordered_wide_peer earlier lane))
 end.
Definition ordered_wide_layouts:list ordered_subgroup_layout := [
 {|ordered_output_groups:=1;ordered_shared_levels:=1;ordered_shuffle_levels:=5|};
 {|ordered_output_groups:=2;ordered_shared_levels:=2;ordered_shuffle_levels:=4|};
 {|ordered_output_groups:=4;ordered_shared_levels:=3;ordered_shuffle_levels:=3|};
 {|ordered_output_groups:=8;ordered_shared_levels:=4;ordered_shuffle_levels:=2|};
 {|ordered_output_groups:=16;ordered_shared_levels:=5;ordered_shuffle_levels:=1|};
 {|ordered_output_groups:=32;ordered_shared_levels:=6;ordered_shuffle_levels:=0|}].
Fixpoint ordered_wide_native_tree layout stage physical := match stage with
 | O=>ordered_wide_source_tree (ordered_shared_levels layout)
   (physical mod ordered_output_groups layout) (physical/ordered_output_groups layout)
 | S earlier=>OrderedWordNode (ordered_wide_native_tree layout earlier physical)
   (ordered_wide_native_tree layout earlier (subgroup_peer earlier physical))
 end.
Definition ordered_wide_trees_check := forallb (fun layout=>forallb (fun row=>
 ordered_word_tree_eqb (ordered_wide_native_tree layout (ordered_shuffle_levels layout) row)
   (ordered_wide_source_tree 6 row 0)) (seq 0 (ordered_output_groups layout))) ordered_wide_layouts.
Definition ordered_wide_rows_check := forallb (fun layout=>forallb (fun stage=>forallb (fun physical=>
 Nat.eqb (subgroup_peer stage physical mod ordered_output_groups layout)
   (physical mod ordered_output_groups layout)) subgroup_members)
 (seq 0 (ordered_shuffle_levels layout))) ordered_wide_layouts.

From Stdlib Require Import ZArith.ZArith.
Open Scope Z_scope.
Definition ordered_configuration count:subgroup_configuration :=
 {|subgroup_membermask:=4294967295;subgroup_clamp:=31;
   subgroup_deltas:=firstn count subgroup_offsets|}.
Definition ordered_configurationb count config :=
 Nat.leb count 5 &&
 if subgroup_configuration_eq_dec config (ordered_configuration count) then true else false.
Fixpoint ordered_values (operation:Z->Z->Z) (partials:nat->Z) stage lane :=
 match stage with
 | O=>partials lane
 | S earlier=>operation (ordered_values operation partials earlier lane)
   (ordered_values operation partials earlier (subgroup_peer earlier lane))
 end.
Definition ordered_initial count partials:subgroup_state :=
 {|subgroup_epoch:=0;subgroup_lanes:=fun lane=>
   {|subgroup_control_at:=if Nat.eqb count 0 then SubgroupDone else SubgroupReady 0;
     subgroup_accumulator:=partials lane;subgroup_reads:=[]|};subgroup_published:=None|}.
Definition ordered_local_step count operation state lane:option subgroup_state :=
 if Nat.ltb lane 32 then
 let old:=subgroup_lanes state lane in
 match subgroup_control_at old with
 | SubgroupReady stage=>if Nat.eqb stage (subgroup_epoch state) && Nat.ltb stage count then
   Some (subgroup_with_lane state lane
    {|subgroup_control_at:=SubgroupWaiting stage;subgroup_accumulator:=subgroup_accumulator old;
      subgroup_reads:=subgroup_reads old|}) else None
 | SubgroupExchanged stage received=>if Nat.eqb (S stage) (subgroup_epoch state) && Nat.ltb stage count then
   Some (subgroup_with_lane state lane
    {|subgroup_control_at:=if Nat.eqb (S stage) count then SubgroupDone else SubgroupReady (S stage);
      subgroup_accumulator:=operation (subgroup_accumulator old) received;subgroup_reads:=subgroup_reads old|}) else None
 | _=>None end else None.
Definition ordered_step count operation leader config action state:option subgroup_state :=
 if ordered_configurationb count config && Nat.ltb leader 32 then
 match action with
 | SubgroupLocal lane=>ordered_local_step count operation state lane
 | SubgroupRendezvous=>if Nat.ltb (subgroup_epoch state) count && subgroup_all_waiting state
   then Some (subgroup_exchange state) else None
 | SubgroupPublish=>match subgroup_published state,subgroup_control_at (subgroup_lanes state leader) with
   | None,SubgroupDone=>Some {|subgroup_epoch:=subgroup_epoch state;subgroup_lanes:=subgroup_lanes state;
     subgroup_published:=Some (subgroup_accumulator (subgroup_lanes state leader))|}
   | _,_=>None end
 end else None.
Fixpoint ordered_run count operation leader config actions state := match actions with
 | []=>Some state
 | action::rest=>match ordered_step count operation leader config action state with
   | Some next=>ordered_run count operation leader config rest next
   | None=>None end end.
Inductive ordered_reachable count operation leader config initial:subgroup_state->Prop :=
 | OrderedInitial:ordered_reachable count operation leader config initial initial
 | OrderedAdvance:forall state action next,
   ordered_reachable count operation leader config initial state ->
   ordered_step count operation leader config action state=Some next ->
   ordered_reachable count operation leader config initial next.
