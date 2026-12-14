(** Fresh native macro names leave their checked scalar expansion unchanged. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From Kcert.Spec.ir Require Import NormalizedMacro NormalizedPackedHalf NormalizedInt4Pair NormalizedInt4RawPair NormalizedFp16LoadRun NormalizedTernaryDot NormalizedConstantLookup NormalizedPackedDot4 NormalizedOrderedJoin NormalizedReadonlyCache NormalizedStructured NormalizedBFloatFma.
Definition freshen_normalized_macro base macro:=match macro with
 |NormalizedReadonlyCacheMacro cache=>NormalizedReadonlyCacheMacro(fresh_readonly_cache base cache)
 |NormalizedHalfPairMacro operation=>NormalizedHalfPairMacro
 {|half_pair_kind:=half_pair_kind operation;half_pair_first_low:=half_pair_first_low operation;half_pair_first_high:=half_pair_first_high operation;
 half_pair_second_low:=half_pair_second_low operation;half_pair_second_high:=half_pair_second_high operation;
 half_pair_result_low:=half_pair_result_low operation;half_pair_result_high:=half_pair_result_high operation;half_pair_fresh_base:=base|}
 |NormalizedInt4PairMacro operation=>NormalizedInt4PairMacro(fresh_int4_pair base operation)
 |NormalizedInt4RawPairMacro operation=>NormalizedInt4RawPairMacro(fresh_raw_int4_pair base operation)
 |NormalizedFp16LoadRunMacro operation=>NormalizedFp16LoadRunMacro(fresh_fp16_load_run base operation)
 |NormalizedTernaryDotMacro operation=>NormalizedTernaryDotMacro(fresh_ternary_dot base operation)
 |NormalizedConstantLookupMacro operation=>NormalizedConstantLookupMacro(fresh_constant_lookup base operation)
 |NormalizedPackedDot4Macro operation=>NormalizedPackedDot4Macro(fresh_packed_dot4 base operation)
 |NormalizedOrderedJoinMacro side operation=>NormalizedOrderedJoinMacro side(fresh_ordered_join side base operation)
 |NormalizedBFloatFmaMacro operation=>NormalizedBFloatFmaMacro(fresh_bfloat_fma base operation)end.
Theorem freshened_macro_has_the_same_expansion:forall base macro,
 normalized_macro_expansion(freshen_normalized_macro base macro)=normalized_macro_expansion macro.
Proof. intros base[[]|[]|[]|[]|[]|[]|[]|[]|[] []|[]];reflexivity. Qed.
Theorem freshened_macro_has_the_same_shape:forall base macro,
 normalized_macro_shapeb(freshen_normalized_macro base macro)=normalized_macro_shapeb macro.
Proof. intros base[[]|[]|[]|[]|[]|[]|[]|[]|[] []|[]];reflexivity. Qed.
Theorem freshened_macro_uses_the_requested_base:forall base macro,
 normalized_macro_fresh_base(freshen_normalized_macro base macro)=base.
Proof. intros base[[]|[]|[]|[]|[]|[]|[]|[]|[] []|[]];reflexivity. Qed.
Fixpoint freshen_normalized_macro_region base(region:normalized_region){struct region}:normalized_region*nat:=
 match region with NormalizedRegion header body=>let '(body,next):=freshen_normalized_macro_body base body in(NormalizedRegion header body,next)end
with freshen_normalized_macro_body base(body:normalized_body){struct body}:normalized_body*nat:=match body with
 |NormalizedEnd operation=>(NormalizedEnd operation,base)
 |NormalizedDo instruction tail=>let '(instruction,middle):=freshen_normalized_macro_instruction base instruction in
   let '(tail,next):=freshen_normalized_macro_body middle tail in(NormalizedDo instruction tail,next)
 |NormalizedMacroDo macro tail=>let '(tail,next):=freshen_normalized_macro_body(S base)tail in
   (NormalizedMacroDo(freshen_normalized_macro base macro)tail,next)
 |NormalizedVectorDo vector tail=>let '(tail,next):=freshen_normalized_macro_body base tail in(NormalizedVectorDo vector tail,next)
 |NormalizedPacketDo packet tail=>let '(tail,next):=freshen_normalized_macro_body base tail in(NormalizedPacketDo packet tail,next)end
with freshen_normalized_macro_instruction base(instruction:normalized_instruction){struct instruction}:normalized_instruction*nat:=match instruction with
 |NormalizedForInstruction operation region=>let '(region,next):=freshen_normalized_macro_region base region in(NormalizedForInstruction operation region,next)
 |NormalizedIfInstruction operation yes no=>let '(yes,middle):=freshen_normalized_macro_region base yes in
   let '(no,next):=freshen_normalized_macro_region middle no in(NormalizedIfInstruction operation yes no,next)
 |_ =>(instruction,base)end.
