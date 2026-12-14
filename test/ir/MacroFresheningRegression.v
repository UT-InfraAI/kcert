(** Ordered tiling gives cloned native macros distinct names and exact scalar results. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome FloatingValue RuntimeBinding StructuredIR StaticTypes NormalizedTypes
 NormalizedMacro NormalizedPackedHalf NormalizedStructured.
From Kcert.Analyses Require Import rewrite.NormalizedMacroFreshening.
From Kcert.Emit Require Import NormalizedPrinter.
From Kcert.Forms.loop_tile_ordered Require Import Rewrite.
From Kcert.Test.ir Require Import OrderedTileRewriteRegression.
Import ListNotations.
Open Scope string_scope.
Open Scope Z_scope.
Definition macro_fixture:normalized_macro:=NormalizedHalfPairMacro
 {|half_pair_kind:=NormalizedHalfPairMultiply;half_pair_first_low:=20;half_pair_first_high:=21;
 half_pair_second_low:=22;half_pair_second_high:=23;half_pair_result_low:=24;half_pair_result_high:=25;half_pair_fresh_base:=50|}.
Definition macro_fixture_body:=match fixture_loop_body with NormalizedRegion header body=>NormalizedRegion header(NormalizedMacroDo macro_fixture body)end.
Definition macro_fixture_original:=NormalizedDo(NormalizedForInstruction fixture_header macro_fixture_body)fixture_return.
Definition macro_fixture_tiled:=ordered_tile_selected[]100 4 2 fixture_header macro_fixture_body fixture_return.
Example a_cloned_macro_gets_distinct_native_names:
 match macro_fixture_tiled with Some body=>map normalized_macro_fresh_base(normalized_body_macros body)|None=>[]end=[121;50]%nat.
Proof. vm_compute;reflexivity. Qed.
Example the_native_macro_uniqueness_guard_accepts_tiling:
 match macro_fixture_tiled with Some body=>normalized_distinct_naturalsb(map normalized_macro_fresh_base(normalized_body_macros body))|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example copied_macro_arithmetic_is_unchanged:
 normalized_macro_expansion(freshen_normalized_macro 121 macro_fixture)=normalized_macro_expansion macro_fixture.
Proof. apply freshened_macro_has_the_same_expansion. Qed.
Definition macro_fixture_types:type_environment:=fun id=>if existsb(Nat.eqb id)[20;21;22;23]%nat then Some(FloatingType Binary16)else fixture_types id.
Definition macro_fixture_environment lane upper stride:runtime_environment:=fun id=>
 if existsb(Nat.eqb id)[20;21;22;23]%nat then Some(FloatingBinding(FloatBits Binary16 15360))else fixture_environment lane upper stride id.
Definition macro_fixture_values source lane upper:=match decode_normalized_body Index64 macro_fixture_types FunctionTerminator[index_type]source with
 |Some body=>bind_execution(eval_function 256 Index64 fixture_config fixture_context[index_type]body(macro_fixture_environment lane upper 2)fixture_memory)
 (fun '(values,_)=>Returned values)|None=>Unsupported "macro fixture decode"end.
Example tiled_macro_body_retains_the_ordered_fold:
 match macro_fixture_tiled with Some body=>macro_fixture_values body 1 8|None=>Unsupported "missing tile"end=
 Returned[ScalarBinding(Bits Index 37)].
Proof. vm_compute;reflexivity. Qed.
Example tiled_macro_body_covers_full_groups_and_cleanup:
 match macro_fixture_tiled with Some body=>map(fun rows=>macro_fixture_values body 1 rows)[0;1;2;7;8;9;19]
 |None=>[]end=map(fun rows=>macro_fixture_values macro_fixture_original 1 rows)[0;1;2;7;8;9;19].
Proof. vm_compute;reflexivity. Qed.
