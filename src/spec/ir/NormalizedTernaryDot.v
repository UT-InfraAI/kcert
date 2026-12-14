(** A packed ternary dot retains the exact scalar instruction run.
    The finite recognizer owns all identifiers and derives its native inputs
    from the scalar body. No proposed arithmetic fact is accepted from search. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps StructuredIR NormalizedTypes NormalizedFloating NormalizedPrimitive NormalizedFp16LoadRun.
From Kcert.Spec.machine Require Import ByteEncoding TypedStorage Memref.
From Kcert.Spec.target Require Import Vector.
Import ListNotations.
Open Scope string_scope.

Record ternary_dot_lane := {
 dot_lane_index_constant:nat; dot_lane_shift_constant:nat;
 dot_lane_index:nat; dot_lane_byte:nat; dot_lane_wide:nat;
 dot_lane_shifted:nat; dot_lane_code:nat; dot_lane_signed:nat;
 dot_lane_product:nat; dot_lane_sum:nat
}.
Record ternary_dot_inputs := {
 dot_view:nat; dot_view_type:normalized_type; dot_index:nat;
 dot_word:nat; dot_mask:nat; dot_bias:nat; dot_accumulator:nat
}.
Record normalized_ternary_dot := {
 ternary_dot_body:list normalized_primitive;
 ternary_dot_fresh_base:nat
}.
Definition ternary_dot_expansion dot := ternary_dot_body dot.
Definition dot_i32 := NormalizedInteger 32 Signless.
Definition dot_i8 := NormalizedInteger 8 Signless.
Definition dot_primitive name operands results attributes : normalized_primitive :=
 {|primitive_name:=name;primitive_operands:=operands;primitive_results:=results;
   primitive_attributes:=attributes;primitive_region_count:=0;primitive_static_site:=0%N|}.
Definition dot_constant name ty value := dot_primitive "arith.constant" [] [(name,ty)] [("value",IntegerLiteral value ty)].
Definition dot_binary name ty a b out := dot_primitive name [(a,ty);(b,ty)] [(out,ty)] [].
Definition dot_lane_expansion inputs previous offset lane := [
 dot_constant (dot_lane_index_constant lane) NormalizedIndex (Z.of_nat offset);
 dot_constant (dot_lane_shift_constant lane) dot_i32 (2*(Z.of_nat offset/4)+8*(Z.of_nat offset mod 4));
 dot_binary "arith.addi" NormalizedIndex (dot_index inputs) (dot_lane_index_constant lane) (dot_lane_index lane);
 dot_primitive "memref.load" [(dot_view inputs,dot_view_type inputs);(dot_lane_index lane,NormalizedIndex)] [(dot_lane_byte lane,dot_i8)] [];
 dot_primitive "arith.extsi" [(dot_lane_byte lane,dot_i8)] [(dot_lane_wide lane,dot_i32)] [];
 dot_binary "arith.shrui" dot_i32 (dot_word inputs) (dot_lane_shift_constant lane) (dot_lane_shifted lane);
 dot_binary "arith.andi" dot_i32 (dot_lane_shifted lane) (dot_mask inputs) (dot_lane_code lane);
 dot_binary "arith.subi" dot_i32 (dot_lane_code lane) (dot_bias inputs) (dot_lane_signed lane);
 dot_binary "arith.muli" dot_i32 (dot_lane_wide lane) (dot_lane_signed lane) (dot_lane_product lane);
 dot_binary "arith.addi" dot_i32 previous (dot_lane_product lane) (dot_lane_sum lane)].

(** The normalized equality deliberately ignores site IDs: these ten integer
    instructions have no site-dependent operation. Overflow promises refuse. *)
Definition dot_plain_attributes operation :=
 if String.eqb (primitive_name operation) "arith.addi" || String.eqb (primitive_name operation) "arith.subi" ||
    String.eqb (primitive_name operation) "arith.muli" then
  match primitive_attributes operation with
  | [(key,IntegerOverflowFlags false false)] => if String.eqb key "overflowFlags" then [] else primitive_attributes operation
  | _ => primitive_attributes operation end
 else primitive_attributes operation.
Definition dot_canonical_primitive operation :=
 {|primitive_name:=primitive_name operation;primitive_operands:=primitive_operands operation;
   primitive_results:=primitive_results operation;primitive_attributes:=dot_plain_attributes operation;
   primitive_region_count:=primitive_region_count operation;primitive_static_site:=0%N|}.
Definition dot_single_result operation : option nat := match primitive_results operation with [(id,_) ]=>Some id | _=>None end.
Definition dot_lane_ids body : option ternary_dot_lane := match body with
 | [a;b;c;d;e;f;g;h;i;j] =>
   match dot_single_result a,dot_single_result b,dot_single_result c,dot_single_result d,dot_single_result e,
     dot_single_result f,dot_single_result g,dot_single_result h,dot_single_result i,dot_single_result j with
   | Some ai,Some bi,Some ci,Some di,Some ei,Some fi,Some gi,Some hi,Some ii,Some ji =>
     Some {|dot_lane_index_constant:=ai;dot_lane_shift_constant:=bi;dot_lane_index:=ci;dot_lane_byte:=di;
       dot_lane_wide:=ei;dot_lane_shifted:=fi;dot_lane_code:=gi;dot_lane_signed:=hi;dot_lane_product:=ii;dot_lane_sum:=ji|}
   | _,_,_,_,_,_,_,_,_,_=>None end
 | _=>None end.
Definition dot_initial_inputs body : option ternary_dot_inputs :=
 match nth_error body 2,nth_error body 3,nth_error body 5,nth_error body 6,nth_error body 7,nth_error body 9 with
 | Some a,Some b,Some c,Some d,Some e,Some f =>
   match primitive_operands a,primitive_operands b,primitive_operands c,primitive_operands d,primitive_operands e,primitive_operands f with
   | [(base,_);_],[(view,ty);_],[(word,_);_],[_;(mask,_)],[_;(bias,_)],[(acc,_);_] =>
     Some {|dot_view:=view;dot_view_type:=ty;dot_index:=base;dot_word:=word;dot_mask:=mask;dot_bias:=bias;dot_accumulator:=acc|}
   | _,_,_,_,_,_=>None end
 | _,_,_,_,_,_=>None end.
Definition dot_viewb ty := match ty with
 | NormalizedMemref width GlobalSpace [Some extent] NormalizedIdentity => Nat.eqb width 8 && (0 <? extent)%Z
 | _=>false end.
Definition dot_live_inputs inputs := [dot_view inputs;dot_index inputs;dot_word inputs;dot_mask inputs;dot_bias inputs;dot_accumulator inputs].
Definition dot_inputs_not_definedb inputs body :=
 forallb (fun id=>negb (existsb (load_run_defines id) body)) (dot_live_inputs inputs).
Definition fresh_ternary_dot base dot :=
 {|ternary_dot_body:=ternary_dot_body dot;ternary_dot_fresh_base:=base|}.
Theorem fresh_ternary_dot_expansion : forall base dot,
 ternary_dot_expansion (fresh_ternary_dot base dot)=ternary_dot_expansion dot.
Proof. reflexivity. Qed.

(* Each nested type is decided once and referenced; [repeat decide equality]
   copied the type and attribute deciders into every field (10 MB extracted). *)
Local Ltac dot_leaf_dec := first [apply string_dec | apply Nat.eq_dec | apply Z.eq_dec | apply N.eq_dec | apply bool_dec | decide equality].
Definition dot_type_eq_dec : forall a b:normalized_type, {a=b}+{a<>b}.
Proof. decide equality; repeat (first [apply list_eq_dec | apply option_eq_dec | dot_leaf_dec]). Defined.
Definition dot_floating_attribute_eq_dec : forall a b:normalized_floating_attribute, {a=b}+{a<>b}.
Proof. decide equality; first [apply dot_type_eq_dec | repeat (first [apply list_eq_dec | dot_leaf_dec])]. Defined.
Definition dot_attribute_eq_dec : forall a b:normalized_attribute, {a=b}+{a<>b}.
Proof. decide equality; first [apply dot_type_eq_dec | apply dot_floating_attribute_eq_dec
  | repeat (first [apply list_eq_dec | apply option_eq_dec | dot_leaf_dec])]. Defined.
Definition dot_primitive_eq_dec : forall a b:normalized_primitive, {a=b}+{a<>b}.
Proof.
  decide equality; first [apply N.eq_dec | apply Nat.eq_dec | apply string_dec
  | apply list_eq_dec; decide equality; first [apply dot_type_eq_dec | apply Nat.eq_dec]
  | apply list_eq_dec; decide equality; first [apply dot_attribute_eq_dec | apply string_dec]].
Defined.
Definition dot_primitive_eqb a b := if dot_primitive_eq_dec a b then true else false.
Lemma dot_primitive_eqb_exact : forall a b, dot_primitive_eqb a b=true <-> a=b.
Proof. intros;unfold dot_primitive_eqb;destruct (dot_primitive_eq_dec a b);split;congruence. Qed.

(** Besides the normalized shape, check the actual integer decoder's instruction
    recipe. Properties stay in the original instruction and are validated by
    admission; this projection never invents an evaluation fact. *)
Inductive dot_instruction_recipe :=
 | DotScalarRecipe (id:nat) (opcode:scalar_opcode) (inputs:list scalar_type) (result:scalar_type) (operands:list nat)
 | DotLoadRecipe (id view index:nat).
Definition dot_recipe_of_instruction instruction := match instruction with
 | ScalarInstruction id operation operands=>Some (DotScalarRecipe id (scalar_instruction operation)
     (scalar_operands operation) (scalar_result operation) operands)
 | LoadInstruction id view [index]=>Some (DotLoadRecipe id view index)
 | _=>None end.
Definition dot_primitive_recipe operation :=
 match lookup_named (primitive_name operation) primitive_codes,
   decode_annotations Index64 (primitive_operands operation),decode_annotations Index64 (primitive_results operation) with
 | Some code,Some inputs,Some outputs=>
   match construct_code Index64 code (primitive_attributes operation) (primitive_static_site operation)
     (map fst (primitive_operands operation)) inputs (map fst (primitive_results operation)) outputs with
   | Some instruction=>dot_recipe_of_instruction instruction | None=>None end
 | _,_,_=>None end.
Fixpoint dot_recipes body := match body with
 | []=>Some []
 | head::rest=>match dot_primitive_recipe head,dot_recipes rest with
   | Some first,Some following=>Some (first::following) | _,_=>None end end.
Definition dot_lane_recipes inputs previous offset lane := [
 DotScalarRecipe (dot_lane_index_constant lane) (Constant (normalize_bits Index64 Index (Z.of_nat offset))) [] Index [];
 DotScalarRecipe (dot_lane_shift_constant lane) (Constant (normalize_bits Index64 (Integer W32)
   (2*(Z.of_nat offset/4)+8*(Z.of_nat offset mod 4)))) [] (Integer W32) [];
 DotScalarRecipe (dot_lane_index lane) (Binary Add) [Index;Index] Index [dot_index inputs;dot_lane_index_constant lane];
 DotLoadRecipe (dot_lane_byte lane) (dot_view inputs) (dot_lane_index lane);
 DotScalarRecipe (dot_lane_wide lane) (Cast ExtendS) [Integer W8] (Integer W32) [dot_lane_byte lane];
 DotScalarRecipe (dot_lane_shifted lane) (Binary ShiftRightU) [Integer W32;Integer W32] (Integer W32) [dot_word inputs;dot_lane_shift_constant lane];
 DotScalarRecipe (dot_lane_code lane) (Binary And) [Integer W32;Integer W32] (Integer W32) [dot_lane_shifted lane;dot_mask inputs];
 DotScalarRecipe (dot_lane_signed lane) (Binary Sub) [Integer W32;Integer W32] (Integer W32) [dot_lane_code lane;dot_bias inputs];
 DotScalarRecipe (dot_lane_product lane) (Binary Mul) [Integer W32;Integer W32] (Integer W32) [dot_lane_wide lane;dot_lane_signed lane];
 DotScalarRecipe (dot_lane_sum lane) (Binary Add) [Integer W32;Integer W32] (Integer W32) [previous;dot_lane_product lane]].
Definition dot_recipe_list_eq_dec : forall a b:list dot_instruction_recipe,{a=b}+{a<>b}.
Proof. apply list_eq_dec; decide equality; repeat (first [apply list_eq_dec | dot_leaf_dec]). Defined.
Definition dot_lane_semanticb inputs previous offset source lane :=
 match dot_recipes source with
 | Some recipes=>if dot_recipe_list_eq_dec recipes (dot_lane_recipes inputs previous offset lane) then true else false
 | None=>false end.
Lemma dot_checked_pairs_exact : forall source expected,
 List.length source=List.length expected ->
 forallb (fun pair=>dot_primitive_eqb (dot_canonical_primitive (fst pair)) (snd pair)) (combine source expected)=true ->
 map dot_canonical_primitive source=expected.
Proof.
 induction source as [|head rest IH];intros expected Length Checked;destruct expected as [|first tail];try discriminate;[reflexivity|].
 cbn in Length,Checked|-*;apply Bool.andb_true_iff in Checked as [Head Tail].
 apply dot_primitive_eqb_exact in Head;rewrite Head;f_equal;apply IH;[lia|exact Tail].
Qed.
Definition dot_lane_checkedb inputs previous offset source lane :=
 (forallb (fun pair=>dot_primitive_eqb (dot_canonical_primitive (fst pair)) (snd pair))
   (combine source (dot_lane_expansion inputs previous offset lane)) && Nat.eqb (List.length source) 10) &&
 dot_lane_semanticb inputs previous offset source lane.
Theorem dot_checked_lane_exact : forall inputs previous offset source lane,
 dot_lane_checkedb inputs previous offset source lane=true ->
 map dot_canonical_primitive source=dot_lane_expansion inputs previous offset lane.
Proof.
 intros inputs previous offset source lane Checked;unfold dot_lane_checkedb in Checked.
 apply Bool.andb_true_iff in Checked as [Shape _].
 apply Bool.andb_true_iff in Shape as [Pairs Length];apply Nat.eqb_eq in Length.
 apply dot_checked_pairs_exact;[rewrite Length;reflexivity|exact Pairs].
Qed.
Theorem dot_checked_lane_recipes : forall inputs previous offset source lane,
 dot_lane_checkedb inputs previous offset source lane=true ->
 dot_recipes source=Some (dot_lane_recipes inputs previous offset lane).
Proof.
 intros inputs previous offset source lane Checked;unfold dot_lane_checkedb in Checked.
 apply Bool.andb_true_iff in Checked as [_ Checked];unfold dot_lane_semanticb in Checked.
 destruct (dot_recipes source) as [recipes|] eqn:Recipes;[|discriminate].
 destruct (dot_recipe_list_eq_dec recipes (dot_lane_recipes inputs previous offset lane));[congruence|discriminate].
Qed.
Fixpoint decode_dot_lanes remaining inputs previous offset body : option (list ternary_dot_lane) :=
 match remaining with
 | O=>match body with []=>Some [] | _=>None end
 | S count=>let lane_body:=firstn 10 body in
   match dot_lane_ids lane_body with
   | Some lane=>if dot_lane_checkedb inputs previous offset lane_body lane then
     match decode_dot_lanes count inputs (dot_lane_sum lane) (S offset) (skipn 10 body) with
     | Some rest=>Some (lane::rest) | None=>None end else None
   | None=>None end
 end.
Definition decode_ternary_dot dot :=
 match dot_initial_inputs (ternary_dot_body dot) with
 | Some inputs=>if dot_viewb (dot_view_type inputs) && dot_inputs_not_definedb inputs (ternary_dot_body dot) then
   match decode_dot_lanes 16 inputs (dot_accumulator inputs) 0 (ternary_dot_body dot) with
   | Some lanes=>Some (inputs,lanes) | None=>None end else None
 | None=>None end.
Definition ternary_dot_shapeb dot := match decode_ternary_dot dot with Some _=>true | None=>false end.
Definition ternary_dot_packet_shape : vector_transport_shape :=
 {|transport_width:=4;transport_kind:=IntegerStorage Store32;transport_space:=GlobalSpace|}.
Definition ternary_dot_transportb bits checked :=
 Z.eqb bits 64 && Z.eqb (vector_required_alignment (checked_vector_capabilities checked)) 16 &&
 vector_transport_supportedb (checked_vector_capabilities checked) ternary_dot_packet_shape.
Lemma decode_dot_lanes_length : forall count inputs previous offset body lanes,
 decode_dot_lanes count inputs previous offset body=Some lanes -> List.length lanes=count.
Proof.
 induction count;intros inputs previous offset body lanes Decode.
 - change ((match body with []=>Some [] | _=>None end)=Some lanes) in Decode.
   destruct body;[injection Decode as <-;reflexivity|discriminate].
 - change ((match dot_lane_ids (firstn 10 body) with
     | Some lane=>if dot_lane_checkedb inputs previous offset (firstn 10 body) lane then
       match decode_dot_lanes count inputs (dot_lane_sum lane) (S offset) (skipn 10 body) with
       | Some rest=>Some (lane::rest) | None=>None end else None
     | None=>None end)=Some lanes) in Decode.
   destruct (dot_lane_ids (firstn 10 body)) as [lane|];[|discriminate].
   destruct (dot_lane_checkedb inputs previous offset (firstn 10 body) lane);[|discriminate].
   destruct (decode_dot_lanes count inputs (dot_lane_sum lane) (S offset) (skipn 10 body)) as [rest|] eqn:Rest;[|discriminate].
   injection Decode as <-;cbn;f_equal;eapply IHcount;exact Rest.
Qed.
Theorem ternary_dot_has_sixteen_lanes : forall dot inputs lanes,
 decode_ternary_dot dot=Some (inputs,lanes) -> List.length lanes=16%nat.
Proof.
 intros dot inputs lanes Decode;unfold decode_ternary_dot in Decode.
 destruct (dot_initial_inputs (ternary_dot_body dot)) as [found|];[|discriminate].
 destruct (dot_viewb (dot_view_type found) && dot_inputs_not_definedb found (ternary_dot_body dot));[|discriminate].
 destruct (decode_dot_lanes 16 found (dot_accumulator found) 0 (ternary_dot_body dot)) as [results|] eqn:Results;[|discriminate].
 injection Decode as <- <-;eapply decode_dot_lanes_length;exact Results.
Qed.
