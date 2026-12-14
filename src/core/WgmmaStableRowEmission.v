(** Native publication of exact stable row folds. The transform is materialized
    once in a row-private shared view, and each leaf owns its source columns. *)
From Stdlib Require Import Arith.PeanoNat ArithRing Bool.Bool Lists.List Strings.String ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import FloatingOps FloatingValue FloatingSoftware.
From Kcert.Analyses.ordered_gemm Require Import StableRowSyntax.
From Kcert.Core Require Import WgmmaStableRowSource WgmmaTmaRnePointwise WgmmaOrderedRowPlan NativeKernelModule.
From Kcert.Framework Require Import SourcePipeline.
From Kcert.Analyses.plans Require Import Tf32RowConvPlan.
From Kcert.Emit Require Import NormalizedPrinter FloatingLiteral Tf32ConvPlan WgmmaTf32GemmPrinter WgmmaWideGemmPrinter WgmmaRnaDirectPrinter Tf32RowConvText.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.

Definition srb_gemm_entry := orp_gemm_entry.
Definition srb_row_entry := "stable_row_reduce".
Definition srb_gemm_arguments plan :=
  let row:=srb_row plan in
  [PipelineArgument (srb_a plan);PipelineArgument (srb_b plan);PipelineArgument (srb_matrix row);
   srb_rows row;srb_depth plan].
Definition srb_row_arguments plan :=
  ([PipelineArgument (srb_matrix plan);PipelineArgument (srb_output plan);srb_rows plan] ++
   map (fun '(argument,_)=>PipelineArgument argument) (srb_readonly_layout plan))%list.
Definition srb_gemm_maps plan := orp_wide_maps (srb_gemm plan).

Definition srb_f32_type words := "memref<"++wg_n words++"xf32>".
Definition srb_matrix_type plan := srb_f32_type (srb_capacity plan*srb_width plan).
Definition srb_output_type plan := srb_f32_type (srb_output_words plan).
Definition srb_shared_words plan := srb_width plan+srb_leaf_columns plan+1.
Definition srb_shared_type plan := "memref<"++wg_n (srb_shared_words plan)++"xf32, 3>".
Definition srb_shared_bytes plan := 4*srb_shared_words plan.

Definition srb_load result view coordinate typ :=
  ww_line (result++" = memref.load "++view++"["++coordinate++"] : "++typ).
Definition srb_store value view coordinate typ :=
  ww_line ("memref.store "++value++", "++view++"["++coordinate++"] : "++typ).
Definition srb_shared_load plan result coordinate :=
  srb_load (ww_name result) (ww_name "shared") (ww_name coordinate) (srb_shared_type plan).
Definition srb_shared_store plan value coordinate :=
  srb_store value (ww_name "shared") (ww_name coordinate) (srb_shared_type plan).

Definition srb_word tag slot := ww_name (tag++"_v"++wg_n slot).
Definition srb_const tag word :=
  option_map (fun text=>ww_line (tag++" = arith.constant "++text++" : f32"))
    (floating_literal_text Binary32 word).
Definition srb_operand tag carry literal ref :=
  match ref with
  | StableLocal i=>Some ("",srb_word tag i)
  | StableLiteral word=>option_map (fun text=>(text,literal)) (srb_const literal word)
  | StableCarry=>Some ("",carry) end.

Definition srb_instruction_text tag carry (read:nat->stable_index->string->option string) index instruction :=
  let output:=srb_word tag index in
  match instruction with
  | StableLoad argument coordinate=>read argument coordinate output
  | StableApply op operands=>
    let count:=List.length operands in
    match normalized_options (map (fun '(position,operand)=>
          srb_operand tag carry (output++"_c"++wg_n position) operand) (combine (seq 0 count) operands)) with
    | Some inputs=>
      let names:=map snd inputs in
      option_map (fun text=>tc_join (map fst inputs)++text)
        (scalar_epilogue_floating_text
          (fun id=>if Nat.eqb id count then output else nth id names "") count op (seq 0 count))
    | None=>None end
  end.

Definition srb_program_text tag carry read program :=
  let body:=stable_body program in
  match normalized_options (map (fun '(i,instruction)=>srb_instruction_text tag carry read i instruction)
          (combine (seq 0 (List.length body)) body)),
        srb_operand tag carry (ww_name (tag++"_result")) (stable_result program) with
  | Some text,Some (literal,result)=>Some (tc_join text++literal,result)
  | _,_=>None end.

Definition srb_nonmatrix_read plan argument words index output :=
  let layout:=srb_readonly_layout plan in
  option_map (fun entry=>srb_load output (normalized_ssa (snd entry)) index (srb_f32_type words))
    (find (fun '((bound,extent),_)=>Nat.eqb bound argument && Nat.eqb extent words)
      (combine layout (seq 3 (List.length layout)))).

Definition srb_transform_read plan argument coordinate output :=
  match coordinate with
  | StableElement=>if Nat.eqb argument (srb_matrix plan)
    then Some (srb_load output (normalized_ssa 0) (ww_name "element") (srb_matrix_type plan)) else None
  | StableColumn=>srb_nonmatrix_read plan argument (srb_width plan) (ww_name "col") output
  | StableSingleton=>srb_nonmatrix_read plan argument 1 (ww_name "c0") output
  | StableRow=>None end.

Definition srb_finish_read plan argument coordinate output :=
  match coordinate with
  | StableRow=>
    if Nat.eqb argument (srb_fold_output (srb_max_final plan)) then
      let maxword:=ww_name "maxword" in
      Some (ww_line (output++" = arith.select "++normalized_software_true_name++", "++
        maxword++", "++maxword++" : f32"))
    else None
  | _=>None end.

Definition srb_combine result operator carry value :=
  match operator with
  | StableSum=>ww_line (result++" = arith.addf "++carry++", "++value++" : f32")
  | StableMax=>
    ww_line (result++"_keep = arith.cmpf ole, "++value++", "++carry++" : f32")++
    ww_line (result++" = arith.select "++result++"_keep, "++carry++", "++value++" : f32")
  end.

Definition srb_seed operator := match operator with StableMax=>ww_name "neg_inf" | StableSum=>ww_name "zero" end.
Definition srb_loop result coordinate lower upper step carry seed body :=
  ww_line (ww_name result++" = scf.for "++ww_name coordinate++" = "++ww_name lower++
     " to "++ww_name upper++" step "++ww_name step++" iter_args("++ww_name carry++
     " = "++seed++") -> (f32) {") ++ body ++ wd_last.
Definition srb_yield value := ww_line ("scf.yield "++value++" : f32").

Definition srb_vector_extract output vector lane :=
  ww_line (output++" = vector.extract "++ww_name vector++"["++wg_n lane++"] : f32 from vector<4xf32>").
Definition srb_vector_load result view coordinate typ :=
  ww_line (ww_name result++" = vector.load "++view++"["++ww_name coordinate++"] {alignment = 16} : "++
    typ++", vector<4xf32>").
Definition srb_vector_store value view coordinate typ :=
  ww_line ("vector.store "++ww_name value++", "++view++"["++ww_name coordinate++"] {alignment = 16} : "++
    typ++", vector<4xf32>").
Fixpoint srb_comma (words:list string) :=
  match words with [] => "" | [word] => word | word::rest => word++", "++srb_comma rest end.
Definition srb_vector_pack result (words:list string) :=
  ww_line (ww_name result++" = vector.from_elements "++srb_comma words++" : vector<4xf32>").

Definition srb_vector_scheduleb plan := Nat.eqb (srb_width plan mod 4) 0.

(** Every column of a row lies in exactly one thread's four-column chunk: column [c] is lane [c mod 4] of the chunk
    [4 t + 4 leaves i] with [t = (c / 4) mod leaves] and [i = (c / 4) / leaves]. *)
Lemma srb_vector_chunk_owner : forall leaves column, 0<leaves ->
  column = 4*((column/4) mod leaves) + 4*leaves*((column/4)/leaves) + column mod 4 /\
  (column/4) mod leaves<leaves /\ column mod 4<4.
Proof.
  intros leaves column Positive.
  pose proof (Nat.div_mod_eq column 4) as A. pose proof (Nat.div_mod_eq (column/4) leaves) as B.
  split;[|split;apply Nat.mod_upper_bound;lia].
  remember (column/4) as q eqn:Q. remember (q/leaves) as u eqn:U. remember (q mod leaves) as v eqn:V.
  rewrite A at 1. rewrite B. nia.
Qed.

Lemma srb_vector_chunk_unique : forall leaves t i lane t' i' lane', 0<leaves ->
  t<leaves -> t'<leaves -> lane<4 -> lane'<4 ->
  4*t+4*leaves*i+lane = 4*t'+4*leaves*i'+lane' -> t=t' /\ i=i' /\ lane=lane'.
Proof.
  intros leaves t i lane t' i' lane' Positive T T' L L' Same.
  replace (4*t+4*leaves*i+lane) with (4*(t+leaves*i)+lane) in Same by ring.
  replace (4*t'+4*leaves*i'+lane') with (4*(t'+leaves*i')+lane') in Same by ring.
  remember (t+leaves*i) as x eqn:X. remember (t'+leaves*i') as x' eqn:X'.
  assert (Lane:lane=lane' /\ x=x') by (clear X X';lia). destruct Lane as [Lane Chunk]. subst lane'. rewrite <- Chunk in X'.
  assert (I:i=x/leaves) by (apply (Nat.div_unique x leaves i t);[lia|rewrite X;ring]).
  assert (I':i'=x/leaves) by (apply (Nat.div_unique x leaves i' t');[lia|rewrite X';ring]).
  assert (Same_i:i=i') by (rewrite I,I';reflexivity). subst i'.
  repeat split;lia.
Qed.

Definition srb_program_profiles program :=
  flat_map (fun instruction=>match instruction with
    | StableApply (FloatSoftwareUnary algorithm) _=>[floating_software_profile algorithm]
    | _=>[] end) (stable_body program).
Definition srb_arithmetic_profiles plan :=
  nodup string_dec ((srb_program_profiles (srb_transform plan)++
    [floating_software_profile (srb_exponential plan)]++
    match srb_finalization plan with SrbNormalize _=>[] | SrbLogSumExp post=>srb_program_profiles post end)%list).
