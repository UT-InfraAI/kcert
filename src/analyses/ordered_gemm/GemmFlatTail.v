(** Scalar publication from a flat same-output consumer of a row-major contraction.

    The consumer starts with its intermediate word load. An optional unsigned
    remainder by the checked width supplies the column for readonly operands.
    The shared scalar epilogue checker admits the Binary32 word operations
    and declared arithmetic profiles. Loads use the output index, column
    index, or checked zero lower bound.
    The wide pipeline binder checks argument roles and caller separation. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding StructuredIR ExecutionOutcome.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord.
From Kcert.Analyses.samefusion Require Import SameIndexForm SameIndexNestForm.
Import ListNotations.
Open Scope nat_scope.

Record gf_tail := {
  gf_loop:store_loop;
  gf_input:nat;
  gf_dot:nat;
  gf_column:option nat;
  gf_instructions:list structured_instruction;
  gf_columns:nat
}.

Definition gf_indices loop column :=
  sl_induction loop :: sl_lower loop :: match column with Some id=>[id] | None=>[] end.

Definition gf_instructionb instruction := match instruction with
  | FloatingInstruction _ _ _
  | LoadInstruction _ _ [_]=>true
  | _=>false end.

Definition gf_tail_checkb loop input dot column body :=
  let root:=sl_prefix loop in
  let fixed:=gf_indices loop column in
  forallb gf_instructionb body &&
  (match ep_tail_scope root (sl_induction loop) (sl_lower loop) fixed
     {|eps_floats:=[dot];eps_conditions:=[];eps_indices:=[]|} body with
   | Some _=>true | None=>false end) &&
  (match ep_tail_value body with Some value=>Nat.eqb value (sl_value loop) | None=>false end) &&
  negb (tc_wf_inb input (ep_tail_views body)) &&
  negb (tc_wf_inb (sl_view loop) (ep_tail_views body)).

Definition gf_coordinate_prefix (root:list structured_instruction) (index width:nat) body
    : option nat*list structured_instruction :=
  match body with
  | (ScalarInstruction id _ [_;divisor] as remainder)::rest=>
    if tc_instructions_equalb [tc_erase remainder] [ScalarInstruction id (tc_index_op RemU) [index;divisor]] &&
       tc_constant_is root divisor Index (Z.of_nat width)
    then (Some id,rest) else (None,body)
  | _=>(None,body) end.

Definition gf_decode_tail width body : option gf_tail :=
  match describe_store_loop body with
  | Some loop=>match sl_body loop with
    | LoadInstruction dot input [index]::rest=>
      let '(column,tail):=gf_coordinate_prefix (sl_prefix loop) (sl_induction loop) width rest in
      if (0<?width) && Nat.eqb index (sl_induction loop) &&
        tc_root_constantsb (sl_prefix loop) &&
        tc_constant_is (sl_prefix loop) (sl_lower loop) Index 0%Z &&
        tc_constant_is (sl_prefix loop) (sl_step loop) Index 1%Z &&
        gf_tail_checkb loop input dot column tail
      then Some {|gf_loop:=loop;gf_input:=input;gf_dot:=dot;gf_column:=column;
                  gf_instructions:=tail;gf_columns:=width|}
      else None
    | _=>None end
  | None=>None end.

Definition gf_environment (tail:gf_tail) index column acc :=
  let root:=ep_root_environment (sl_prefix (gf_loop tail)) in
  let lower:=ep_update root (sl_lower (gf_loop tail)) (ep_index_binding 0) in
  let indexed:=ep_update lower (sl_induction (gf_loop tail)) (ep_index_binding index) in
  let coordinates:=match gf_column tail with
      | Some id=>ep_update indexed id (ep_index_binding column)
      | None=>indexed end in
  ep_update coordinates (gf_dot tail) (ep_word_binding acc).

Definition gf_word_at hw (tail:gf_tail) load index column (acc:Z) : Z :=
  match ep_run hw load index (gf_environment tail index column acc) (gf_instructions tail) with
  | Some env=>match env (sl_value (gf_loop tail)) with
    | Some (FloatingBinding (FloatBits Binary32 word))=>word | _=>acc end
  | None=>acc end.

Lemma gf_word_at_run : forall hw tail load index column acc final word,
  ep_run hw load index (gf_environment tail index column acc) (gf_instructions tail)=Some final ->
  final (sl_value (gf_loop tail))=Some (ep_word_binding word) ->
  gf_word_at hw tail load index column acc=word.
Proof. intros hw tail load index column acc final word Run Value;unfold gf_word_at;now rewrite Run,Value. Qed.

Definition gf_flat_word hw tail load index acc := gf_word_at hw tail load index (index mod gf_columns tail) acc.
Definition gf_tile_word hw tail load row column acc :=
  gf_word_at hw tail load (row*gf_columns tail+column) column acc.

Theorem gf_flat_is_tile_word : forall hw tail load row column acc,
  column<gf_columns tail ->
  gf_flat_word hw tail load (row*gf_columns tail+column) acc=gf_tile_word hw tail load row column acc.
Proof.
  intros hw tail load row column acc InBounds.
  unfold gf_flat_word,gf_tile_word.
  replace ((row*gf_columns tail+column) mod gf_columns tail) with column by
    (symmetry;rewrite Nat.add_mod by lia;rewrite Nat.mod_mul by lia;
     cbn;rewrite Nat.mod_mod by lia;apply Nat.mod_small;exact InBounds).
  reflexivity.
Qed.

Theorem gf_decode_shape : forall width body plan,
  gf_decode_tail width body=Some plan ->
  gf_columns plan=width /\ (0<width) /\ describe_store_loop body=Some (gf_loop plan) /\
  exists suffix,sl_body (gf_loop plan)=LoadInstruction (gf_dot plan) (gf_input plan)
       [sl_induction (gf_loop plan)]::suffix /\
  gf_coordinate_prefix (sl_prefix (gf_loop plan)) (sl_induction (gf_loop plan)) width suffix=
    (gf_column plan,gf_instructions plan) /\
  gf_tail_checkb (gf_loop plan) (gf_input plan) (gf_dot plan) (gf_column plan) (gf_instructions plan)=true.
Proof.
  intros width body plan;unfold gf_decode_tail.
  destruct (describe_store_loop body) as [loop|] eqn:Loop;[|discriminate].
  destruct (sl_body loop) as [|head suffix] eqn:Body;[discriminate|].
  destruct head;try discriminate.
  match goal with |- context[match ?indices with _=>_ end]=>
    destruct indices as [|i [|j rest]];try discriminate end.
  destruct (gf_coordinate_prefix (sl_prefix loop) (sl_induction loop) width suffix) as [column tail] eqn:Prefix.
  match goal with |- context[if ?condition then _ else _]=>destruct condition eqn:Check;[|discriminate] end.
  intro Bound;injection Bound as <-;cbn.
  repeat rewrite Bool.andb_true_iff in Check.
  destruct Check as [[[[[Positive Index] Root] Lower] Step] Accepted].
  apply Nat.ltb_lt in Positive. apply Nat.eqb_eq in Index. subst i.
  repeat split;try assumption;eexists;repeat split;try eassumption.
Qed.
