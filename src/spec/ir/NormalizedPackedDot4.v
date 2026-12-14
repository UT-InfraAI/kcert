(** A signed four-byte dot over arbitrary i32 words. The complete checked
    scalar expansion stays authoritative; this form introduces no loads. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps NormalizedTypes NormalizedPrimitive
 NormalizedFp16LoadRun NormalizedTernaryDot.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

Record packed_dot4_lane := {
 pd4_shift:nat; pd4_left_shift:nat; pd4_left_byte:nat; pd4_left_signed:nat;
 pd4_right_shift:nat; pd4_right_byte:nat; pd4_right_signed:nat;
 pd4_product:nat; pd4_sum:nat
}.
Record packed_dot4_inputs := {pd4_left:nat;pd4_right:nat;pd4_accumulator:nat}.
Record normalized_packed_dot4 := {packed_dot4_body:list normalized_primitive;packed_dot4_fresh_base:nat}.
Definition packed_dot4_expansion dot:=packed_dot4_body dot.
Definition fresh_packed_dot4 base dot:=
 {|packed_dot4_body:=packed_dot4_body dot;packed_dot4_fresh_base:=base|}.
Definition pd4_cast name from_type to_type input output:=
 dot_primitive name [(input,from_type)] [(output,to_type)] [].
Definition pd4_lane_expansion inputs previous offset lane := [
 dot_constant (pd4_shift lane) dot_i32 (8*Z.of_nat offset);
 dot_binary "arith.shrui" dot_i32 (pd4_left inputs) (pd4_shift lane) (pd4_left_shift lane);
 pd4_cast "arith.trunci" dot_i32 dot_i8 (pd4_left_shift lane) (pd4_left_byte lane);
 pd4_cast "arith.extsi" dot_i8 dot_i32 (pd4_left_byte lane) (pd4_left_signed lane);
 dot_binary "arith.shrui" dot_i32 (pd4_right inputs) (pd4_shift lane) (pd4_right_shift lane);
 pd4_cast "arith.trunci" dot_i32 dot_i8 (pd4_right_shift lane) (pd4_right_byte lane);
 pd4_cast "arith.extsi" dot_i8 dot_i32 (pd4_right_byte lane) (pd4_right_signed lane);
 dot_binary "arith.muli" dot_i32 (pd4_left_signed lane) (pd4_right_signed lane) (pd4_product lane);
 dot_binary "arith.addi" dot_i32 previous (pd4_product lane) (pd4_sum lane)].
Definition pd4_lane_recipes inputs previous offset lane := [
 DotScalarRecipe (pd4_shift lane) (Constant (normalize_bits Index64 (Integer W32) (8*Z.of_nat offset))) [] (Integer W32) [];
 DotScalarRecipe (pd4_left_shift lane) (Binary ShiftRightU) [Integer W32;Integer W32] (Integer W32) [pd4_left inputs;pd4_shift lane];
 DotScalarRecipe (pd4_left_byte lane) (Cast Truncate) [Integer W32] (Integer W8) [pd4_left_shift lane];
 DotScalarRecipe (pd4_left_signed lane) (Cast ExtendS) [Integer W8] (Integer W32) [pd4_left_byte lane];
 DotScalarRecipe (pd4_right_shift lane) (Binary ShiftRightU) [Integer W32;Integer W32] (Integer W32) [pd4_right inputs;pd4_shift lane];
 DotScalarRecipe (pd4_right_byte lane) (Cast Truncate) [Integer W32] (Integer W8) [pd4_right_shift lane];
 DotScalarRecipe (pd4_right_signed lane) (Cast ExtendS) [Integer W8] (Integer W32) [pd4_right_byte lane];
 DotScalarRecipe (pd4_product lane) (Binary Mul) [Integer W32;Integer W32] (Integer W32) [pd4_left_signed lane;pd4_right_signed lane];
 DotScalarRecipe (pd4_sum lane) (Binary Add) [Integer W32;Integer W32] (Integer W32) [previous;pd4_product lane]].
Definition pd4_lane_ids body : option packed_dot4_lane := match body with
 | [a;b;c;d;e;f;g;h;i]=>
   match dot_single_result a,dot_single_result b,dot_single_result c,dot_single_result d,dot_single_result e,
     dot_single_result f,dot_single_result g,dot_single_result h,dot_single_result i with
   | Some ai,Some bi,Some ci,Some di,Some ei,Some fi,Some gi,Some hi,Some ii=>
     Some {|pd4_shift:=ai;pd4_left_shift:=bi;pd4_left_byte:=ci;pd4_left_signed:=di;
       pd4_right_shift:=ei;pd4_right_byte:=fi;pd4_right_signed:=gi;pd4_product:=hi;pd4_sum:=ii|}
   | _,_,_,_,_,_,_,_,_=>None end
 | _=>None end.
Definition pd4_initial_inputs body : option packed_dot4_inputs :=
 match nth_error body 1,nth_error body 4,nth_error body 8 with
 | Some lop,Some rop,Some sum=>match primitive_operands lop,primitive_operands rop,primitive_operands sum with
   | [(a,_);_],[(b,_);_],[(acc,_);_]=>Some {|pd4_left:=a;pd4_right:=b;pd4_accumulator:=acc|}
   | _,_,_=>None end
 | _,_,_=>None end.
Definition pd4_canonical_primitive operation :=
 let plain:=dot_canonical_primitive operation in
 {|primitive_name:=primitive_name plain;primitive_operands:=primitive_operands plain;
   primitive_results:=primitive_results plain;primitive_region_count:=primitive_region_count plain;
   primitive_static_site:=primitive_static_site plain;
   primitive_attributes:=if String.eqb (primitive_name plain) "arith.trunci" then
     match primitive_attributes plain with
     | [(key,IntegerOverflowFlags false false)]=>if String.eqb key "overflowFlags" then [] else primitive_attributes plain
     | _=>primitive_attributes plain end else primitive_attributes plain|}.
Definition pd4_lane_checkedb inputs previous offset body lane:=
 Nat.eqb (List.length body) 9 &&
 forallb (fun pair=>dot_primitive_eqb (pd4_canonical_primitive (fst pair)) (snd pair))
   (combine body (pd4_lane_expansion inputs previous offset lane)) &&
 match dot_recipes body with
 | Some recipes=>if dot_recipe_list_eq_dec recipes (pd4_lane_recipes inputs previous offset lane) then true else false
 | None=>false end.
Lemma pd4_checked_pairs_exact : forall source expected,
 List.length source=List.length expected ->
 forallb (fun pair=>dot_primitive_eqb (pd4_canonical_primitive (fst pair)) (snd pair)) (combine source expected)=true ->
 map pd4_canonical_primitive source=expected.
Proof.
 induction source as [|head rest IH];intros expected Length Checked;destruct expected as [|first tail];try discriminate;[reflexivity|].
 cbn in Length,Checked|-*;apply Bool.andb_true_iff in Checked as [Head Tail].
 apply dot_primitive_eqb_exact in Head;rewrite Head;f_equal;apply IH;[lia|exact Tail].
Qed.
Theorem pd4_checked_lane_shape : forall inputs previous offset body lane,
 pd4_lane_checkedb inputs previous offset body lane=true ->
 map pd4_canonical_primitive body=pd4_lane_expansion inputs previous offset lane.
Proof.
 intros inputs previous offset body lane Checked;unfold pd4_lane_checkedb in Checked.
 repeat rewrite Bool.andb_true_iff in Checked;destruct Checked as [[Length Pairs] _].
 apply Nat.eqb_eq in Length;apply pd4_checked_pairs_exact;[rewrite Length;reflexivity|exact Pairs].
Qed.
Theorem pd4_checked_lane_recipes : forall inputs previous offset body lane,
 pd4_lane_checkedb inputs previous offset body lane=true ->
 dot_recipes body=Some (pd4_lane_recipes inputs previous offset lane).
Proof.
 intros inputs previous offset body lane Checked;unfold pd4_lane_checkedb in Checked.
 apply Bool.andb_true_iff in Checked as [_ Checked].
 destruct (dot_recipes body) as [recipes|] eqn:Recipes;[|discriminate].
 destruct (dot_recipe_list_eq_dec recipes (pd4_lane_recipes inputs previous offset lane));[congruence|discriminate].
Qed.
Fixpoint decode_pd4_lanes count inputs previous offset body : option (list packed_dot4_lane):=
 match count with
 | O=>match body with []=>Some []|_=>None end
 | S rest=>match pd4_lane_ids (firstn 9 body) with
   | Some lane=>if pd4_lane_checkedb inputs previous offset (firstn 9 body) lane then
     match decode_pd4_lanes rest inputs (pd4_sum lane) (S offset) (skipn 9 body) with
     | Some following=>Some (lane::following)|None=>None end else None
   | None=>None end end.
Definition decode_packed_dot4 dot:=
 match pd4_initial_inputs (packed_dot4_body dot) with
 | Some inputs=>if forallb (fun id=>negb (existsb (load_run_defines id) (packed_dot4_body dot)))
     [pd4_left inputs;pd4_right inputs;pd4_accumulator inputs] then
   match decode_pd4_lanes 4 inputs (pd4_accumulator inputs) 0 (packed_dot4_body dot) with
   | Some lanes=>Some (inputs,lanes)|None=>None end else None
 | None=>None end.
Definition packed_dot4_shapeb dot:=match decode_packed_dot4 dot with Some _=>true|None=>false end.
Fixpoint pd4_all_recipes inputs previous offset lanes:=match lanes with
 | []=>[]|lane::rest=>pd4_lane_recipes inputs previous offset lane++pd4_all_recipes inputs (pd4_sum lane) (S offset) rest end.
Lemma pd4_decoded_length : forall count inputs previous offset body lanes,
 decode_pd4_lanes count inputs previous offset body=Some lanes -> List.length lanes=count.
Proof.
 induction count;intros inputs previous offset body lanes Decode.
 - change ((match body with []=>Some []|_=>None end)=Some lanes) in Decode.
   destruct body;[injection Decode as <-;reflexivity|discriminate].
 - cbn [decode_pd4_lanes] in Decode.
   destruct (pd4_lane_ids (firstn 9 body)) as [lane|];[|discriminate].
   destruct (pd4_lane_checkedb inputs previous offset (firstn 9 body) lane);[|discriminate].
   destruct (decode_pd4_lanes count inputs (pd4_sum lane) (S offset) (skipn 9 body)) as [rest|] eqn:Rest;[|discriminate].
   injection Decode as <-;cbn;f_equal;eapply IHcount;exact Rest.
Qed.
Theorem packed_dot4_has_four_lanes : forall dot inputs lanes,
 decode_packed_dot4 dot=Some (inputs,lanes) -> List.length lanes=4%nat.
Proof.
 intros dot inputs lanes Decode;unfold decode_packed_dot4 in Decode.
 destruct (pd4_initial_inputs (packed_dot4_body dot)) as [found|];[|discriminate].
 destruct (forallb _ _);[|discriminate].
 destruct (decode_pd4_lanes 4 found (pd4_accumulator found) 0 (packed_dot4_body dot)) as [results|] eqn:Results;[|discriminate].
 injection Decode as <- <-;eapply pd4_decoded_length;exact Results.
Qed.
