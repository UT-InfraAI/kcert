(** Decode the two ordered reduction suffix stages. Their source SSA
    names are slots in the check, including for every leaf of both trees. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes StructuredIR FloatingValue FloatingOps
  NormalizedOrderedTree.
From Kcert.Spec.machine Require Import OrderedSubgroup.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldPlan WarpFoldValues.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
From Kcert.Analyses.samefusion Require Import SameIndexForm.
From Kcert.Analyses.ordered_gemm Require Import StridedReductionLeaf.
Import ListNotations.
Open Scope nat_scope.

Definition orr_add (operation:structured_instruction) left right :=
  match operation with
  | FloatingInstruction _ (FloatBinary Binary32 NearestEven ComputeAdd) [a;b] =>
    Nat.eqb a left && Nat.eqb b right
  | _=>false end.

Fixpoint orr_lane_adds root input base column (positions:list nat) carry body : option (nat * list structured_instruction) :=
  match positions with
  | []=>Some (carry,body)
  | position::rest=>match body with
    | (ScalarInstruction addr _ [_;literal] as add)::LoadInstruction value view [address]::sum::tail=>
      if sr_add add base literal && tc_constant_is root literal Index (tc_fast_z (column+position)) &&
         Nat.eqb addr address && Nat.eqb view input && orr_add sum carry value
      then orr_lane_adds root input base column rest (tc_result sum) tail else None
    | _=>None end
  end.

Fixpoint orr_lane_components root input base (lane:nat) (carries outputs:list nat)
    body : bool :=
  match carries,outputs with
  | [],[]=>match body with []=>true | _=>false end
  | carry::more,out::others=>
    match orr_lane_adds root input base (4*lane) [0;1;2;3] carry body with
    | Some (value,rest)=>Nat.eqb value out && orr_lane_components root input base (S lane) more others rest
    | None=>false end
  | _,_=>false end.

Definition orr_lane_index_view syntax :=
  match wf_body syntax with _::_::_::LoadInstruction _ input [_]::_=>Some input | _=>None end.

Definition orr_lane_check warps syntax input :=
  let root:=wf_root syntax in
  match wf_row_prefix syntax,wf_column_prefix syntax,wf_body syntax,
        skipn 31 (wf_tail syntax),wf_decode_nodes (firstn 31 (wf_tail syntax)) with
  | [base;outbase],[offset;row],step::start::components,[out],Some nodes=>
    tc_root_constantsb root && tc_constant_is root (wf_zero syntax) Index 0%Z &&
    tc_constant_is root (wf_one syntax) Index 1%Z &&
    tc_constant_is root (wf_columns syntax) Index (tc_fast_z warps) &&
    tc_constant_is root (wf_count syntax) Index 1%Z &&
    sr_mul root base (wf_row syntax) (warps*128) && sr_mul root outbase (wf_row syntax) warps &&
    sr_mul root offset (wf_column syntax) 128 && sr_add row (tc_result base) (tc_result offset) &&
    sr_mul root step (wf_induction syntax) 128 && sr_add start (tc_result row) (tc_result step) &&
    Nat.eqb (length (wf_arguments syntax)) 32 &&
    Nat.eqb (length (wf_initial syntax)) 32 && forallb (tc_root_float_zero root) (wf_initial syntax) &&
    Nat.eqb (length (wf_types syntax)) 32 &&
    forallb (fun ty=>match ty with FloatingType Binary32=>true | _=>false end) (wf_types syntax) &&
    orr_lane_components root input (tc_result start) 0 (wf_arguments syntax) (wf_yields syntax) components &&
    sr_add out (tc_result outbase) (wf_column syntax) && Nat.eqb (wf_index syntax) (tc_result out) &&
    negb (Nat.eqb input (wf_view syntax)) && ordered_tree_rootb (wf_results syntax) nodes (wf_value syntax)
  | _,_,_,_,_=>false end.

Definition orr_lane_decode warps body :=
  match wf_describe body with
  | Some syntax=>match orr_lane_index_view syntax with
    | Some input=>if orr_lane_check warps syntax input then Some (syntax,input) else None
    | None=>None end
  | None=>None end.

Fixpoint orr_load_tree_leaves root view base position remaining body : option (list nat * list structured_instruction) :=
  match remaining with
  | O=>Some ([],body)
  | S rest=>match position,body with
    | O,LoadInstruction id source [address]::tail=>
      if Nat.eqb source view && Nat.eqb address base then
        option_map (fun '(ids,after)=>(id::ids,after)) (orr_load_tree_leaves root view base 1 rest tail)
      else None
    | S _,(ScalarInstruction addr _ [_;constant] as index)::LoadInstruction id source [address]::tail=>
      if sr_add index base constant && tc_constant_is root constant Index (tc_fast_z position) &&
         Nat.eqb addr address && Nat.eqb source view then
        option_map (fun '(ids,after)=>(id::ids,after)) (orr_load_tree_leaves root view base (S position) rest tail)
      else None
    | _,_=>None end
  end.

Definition orr_tree_offsets depth := rev (map (Nat.pow 2) (seq 0 depth)).
Fixpoint orr_tree_from_reverse (offsets:list nat) lane :=
  match offsets with
  | []=>OrderedWordLeaf 0 lane
  | distance::earlier=>OrderedWordNode (orr_tree_from_reverse earlier lane)
      (orr_tree_from_reverse earlier (Nat.lxor lane distance))
  end.
Definition orr_tree_rootb depth ids nodes root :=
  let count:=Nat.pow 2 depth in
  match ordered_tree_build (combine ids (map (OrderedWordLeaf 0) (seq 0 count))) nodes with
  | Some facts=>match ordered_tree_lookup root facts with
    | Some tree=>ordered_word_tree_eqb tree (orr_tree_from_reverse (map (Nat.pow 2) (seq 0 depth)) 0)
    | None=>false end
  | None=>false end.

Record orr_final := {
  orr_loop:store_loop;
  orr_final_input:nat;
  orr_final_root:nat;
  orr_final_body:list structured_instruction
}.

Definition orr_final_tailb (loop:store_loop) root tail :=
  (Nat.eqb (sl_value loop) root || tc_wf_inb (sl_value loop) (ep_tail_results tail)) &&
  forallb (sr_scalar_instructionb None) tail &&
  match ep_tail_scope (sl_prefix loop) 0 0 []
    {|eps_floats:=[root];eps_conditions:=[];eps_indices:=[]|} tail with
  | Some scope=>ep_floatb (sl_prefix loop) scope (sl_value loop)
  | None=>false end.

Definition orr_final_decode_loop depth (loop:store_loop) :=
  let root:=sl_prefix loop in let count:=Nat.pow 2 depth in
  match sl_body loop with
  | start::LoadInstruction id input [address]::rest=>
    if tc_root_constantsb root && tc_constant_is root (sl_lower loop) Index 0%Z &&
       tc_constant_is root (sl_step loop) Index 1%Z &&
       sr_mul root start (sl_induction loop) count && negb (Nat.eqb input (sl_view loop)) then
      match orr_load_tree_leaves root input (tc_result start) 0 count (LoadInstruction id input [address]::rest) with
      | Some (ids,after)=>
        let tree_part:=firstn (count-1) after in
        let tail:=skipn (count-1) after in
        let value:=if depth=?0 then hd 0 ids else tc_result (last tree_part start) in
        match wf_decode_nodes tree_part with
        | Some nodes=>if Nat.eqb (length nodes) (count-1) &&
           orr_tree_rootb depth ids nodes value && orr_final_tailb loop value tail then
            Some {|orr_loop:=loop;orr_final_input:=input;orr_final_root:=value;orr_final_body:=tail|}
          else None
        | None=>None end
      | None=>None end
    else None
  | _=>None end.

Definition orr_final_decode depth body :=
  match describe_store_loop body with
  | Some loop=>orr_final_decode_loop depth loop
  | None=>None end.

Lemma orr_tree_lookup_exact : forall depth ids nodes root,
  orr_tree_rootb depth ids nodes root=true ->
  exists facts,
    ordered_tree_build (combine ids (map (OrderedWordLeaf 0) (seq 0 (Nat.pow 2 depth)))) nodes=Some facts /\
    ordered_tree_lookup root facts=Some (orr_tree_from_reverse (map (Nat.pow 2) (seq 0 depth)) 0).
Proof.
  intros depth ids nodes root Check. unfold orr_tree_rootb in Check.
  destruct (ordered_tree_build _ _) as [facts|] eqn:Build;[|discriminate].
  destruct (ordered_tree_lookup _ _) as [tree|] eqn:Lookup;[|discriminate].
  unfold ordered_word_tree_eqb in Check. destruct (ordered_word_tree_eq_dec tree _);[|discriminate].
  now subst;exists facts.
Qed.

(** Each exchange combines own then peer, including the order of the
    two operands at every node. This does not use associativity. *)
Definition orr_exchange {A} (operation:A->A->A) (values:nat->A) distance lane :=
  operation (values lane) (values (Nat.lxor lane distance)).

Theorem orr_butterfly_exact : forall A (operation:A->A->A) offsets input lane,
  (fold_left (orr_exchange operation) offsets input) lane =
  ordered_word_tree_eval operation (fun _ index=>input index)
    (orr_tree_from_reverse (rev offsets) lane).
Proof.
  intros A operation offsets;induction offsets as [|distance earlier IH] using rev_ind;
    intros input lane;[reflexivity|].
  rewrite fold_left_app,rev_app_distr. cbn [rev app fold_left orr_tree_from_reverse
    ordered_word_tree_eval].
  unfold orr_exchange at 1. rewrite !IH. reflexivity.
Qed.

Lemma orr_lane_decode_checked : forall warps body syntax input,
  orr_lane_decode warps body=Some (syntax,input) ->
  wf_describe body=Some syntax /\ orr_lane_check warps syntax input=true.
Proof.
  intros warps body syntax input Check. unfold orr_lane_decode in Check.
  destruct (wf_describe body) as [parsed|];[|discriminate].
  destruct (orr_lane_index_view parsed) as [view|];[|discriminate].
  destruct (orr_lane_check warps parsed view) eqn:Lane;[|discriminate].
  now injection Check as <- <-.
Qed.

Lemma orr_final_decode_checked : forall depth body final,
  orr_final_decode depth body=Some final ->
  describe_store_loop body=Some (orr_loop final) /\
  orr_final_decode_loop depth (orr_loop final)=Some final.
Proof.
  intros depth body final Check. unfold orr_final_decode in Check.
  destruct (describe_store_loop body) as [loop|] eqn:Loop;[|discriminate].
  assert (Same:orr_loop final=loop).
  { unfold orr_final_decode_loop in Check.
    destruct (sl_body loop) as [|start [|instruction tail]];try discriminate.
    destruct instruction;try discriminate. destruct indices as [|address [|other others]];try discriminate.
    match type of Check with (if ?guard then _ else _)=_ => destruct guard;[|discriminate] end.
    destruct (orr_load_tree_leaves _ _ _ _ _ _) as [[ids after]|];[|discriminate].
    destruct (wf_decode_nodes _) as [nodes|];[|discriminate].
    match type of Check with (if ?guard then _ else _)=_ => destruct guard;[|discriminate] end.
    now injection Check as <-.
  }
  now rewrite Same.
Qed.
