(** The checked source of the single-pass TF32 GEMM epilogue with GroupNorm moment partials (#1343).

    The source is two loop nests at the root of one kernel:

      root constants;
      nest 1: the single-TF32 GEMM with a straight-line epilogue that stores C (Tf32MmaGemmEpilogueRecipe.v,
              [te_source_recipe], checked on the root with nest 2 removed);
      nest 2: for every active row [r < rows] and group [g < G = N/W], the partials of
              spec/machine/Tf32MmaGemmPartials.v ([tgp_moments]) of the stored words C[r*N + g*W + c] into
              P[2*(r*G + g)] and P[2*(r*G + g) + 1];
      return.

    Nest 2 is matched structurally ([tmp_nest_template]): its identifiers are read in definition order
    ([tmp_instruction_ids]) and the nest, with its scalar properties erased ([rs_erase_instruction], as every
    template comparison does: a run of a nest is a run of its erasure, [rs_erase_run]), must be the template over
    them, with its own constants (2G, G, W, W/8,
    8, 2, the four lane offsets 0, 2, 4, 6, N and +0.0) at the head of its outer loop. Its only outside operands are
    the GEMM's [zero], [one] and [rows] (whose values the GEMM template checks), C and P.

    The partials view P is a Binary32 caller view at its own parameter position, distinct from A, B, C and every
    epilogue view ([tmp_view_checkb]); the pass and the native plan also require the contract to separate P from
    every other pointer argument ([native_argument_noaliasb]), so P is disjoint from C, A, B and every view the
    epilogue reads. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeTypes StaticTypes StaticStructured StructuredIR
  FloatingBits FloatingCompute FloatingOps NormalizedPrimitive NormalizedTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import OrderedTileGemm Tf32MmaGemmPartials.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupCallerViews SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldComponent WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmRecipe GemmEpilogueTemplate.
From Kcert.Analyses.split_tf32 Require Import Tf32MmaGemmEpilogueRecipe.
From Kcert.Analyses.grid Require Import RnnSourceRun.
Import ListNotations.
Open Scope nat_scope.

(** ** The two nests *)
Lemma tmp_take_straight_decomposition : forall body prefix rest,
  wf_take_straight body=(prefix,rest) -> body=fold_right RegionDo rest prefix.
Proof.
  induction body as [kind values|instruction following IH];intros prefix rest Taken;cbn in Taken.
  - injection Taken as <- <-;reflexivity.
  - destruct (warp_fold_straightb instruction).
    + destruct (wf_take_straight following) as [inner tail] eqn:Inner.
      injection Taken as <- <-;cbn;f_equal;apply IH;reflexivity.
    + injection Taken as <- <-;reflexivity.
Qed.

(** The root without nest 2, and nest 2. *)
Definition tmp_split (body:structured_region) : option (structured_region*structured_instruction) :=
  let '(root,tail):=wf_take_straight body in
  match tail with
  | RegionDo first (RegionDo nest (RegionEnd ReturnExit []))=>
    Some (fold_right RegionDo (RegionDo first (RegionEnd ReturnExit [])) root,nest)
  | _=>None end.

Theorem tmp_split_sound : forall body gemm nest,tmp_split body=Some (gemm,nest) ->
  exists root first,body=fold_right RegionDo (RegionDo first (RegionDo nest (RegionEnd ReturnExit []))) root /\
  gemm=fold_right RegionDo (RegionDo first (RegionEnd ReturnExit [])) root.
Proof.
  intros body gemm nest Split;unfold tmp_split in Split.
  destruct (wf_take_straight body) as [root tail] eqn:Taken.
  apply tmp_take_straight_decomposition in Taken;subst body.
  destruct tail as [kind values|first next];[discriminate|].
  destruct next as [kind values|found rest];[discriminate|].
  destruct rest as [kind values|other rest];[|discriminate].
  destruct kind;[discriminate|];destruct values;[|discriminate].
  injection Split as <- <-;exists root,first;split;reflexivity.
Qed.

(** ** Nest 2 *)
(** The identifiers an instruction defines, in definition order. *)
Fixpoint tmp_region_ids (region:structured_region) : list nat :=
  match region with
  | RegionEnd _ _=>[]
  | RegionDo instruction rest=>tmp_instruction_ids instruction++tmp_region_ids rest end
with tmp_instruction_ids (instruction:structured_instruction) : list nat :=
  match instruction with
  | ScalarInstruction result _ _ | LoadInstruction result _ _ | FloatingInstruction result _ _=>[result]
  | ForInstruction _ _ _ induction arguments _ results _ body=>induction::arguments++results++tmp_region_ids body
  | _=>[] end.

(** The view of the first store of a region (the partials view). *)
Fixpoint tmp_region_store (region:structured_region) : option nat :=
  match region with
  | RegionEnd _ _=>None
  | RegionDo instruction rest=>match tmp_instruction_store instruction with
    | Some view=>Some view | None=>tmp_region_store rest end end
with tmp_instruction_store (instruction:structured_instruction) : option nat :=
  match instruction with
  | StoreInstruction view _ _=>Some view
  | ForInstruction _ _ _ _ _ _ _ _ body=>tmp_region_store body
  | _=>None end.

Definition tmp_region (instructions:list structured_instruction) (finish:structured_region) :=
  fold_right RegionDo finish instructions.
Definition tmp_k (result value:nat) := ScalarInstruction result (tc_op (Constant (tc_fast_z value)) [] Index) [].
Definition tmp_ix opcode (result a b:nat) := ScalarInstruction result (tc_index_op opcode) [a;b].
Definition tmp_fx opcode (result a b:nat) := FloatingInstruction result (FloatBinary Binary32 NearestEven opcode) [a;b].
Definition tmp_f32 := FloatingType Binary32.

(** The layout of the identifiers (104 of them):
    - 0 the row; 1-12 the constants 2G, G, W, W/8, 8, 2, 0, 2, 4, 6, N, +0.0; 13 [r*N]; 14 [r*2G];
    - 15 the group; 16 [g*W]; 17 the group's first index; 18 the shift (its first word);
    - lane [t] at [19 + 19*t]: the tile, the two carries, the two results, then [8j], [first + 8j], the column, its
      word, [d], [d*d], the two sums, the next column, its word, [d], [d*d], the two sums;
    - 95-100 [(a0 + a1)], [(a2 + a3)], their sum, and the same for [b]; 101 [2g]; 102, 103 the two P indices. *)
Definition tmp_lane_base (t:nat) := 19+19*t.
Definition tmp_lane (x:nat->nat) (zero one c:nat) (t:nat) : structured_instruction :=
  let y:=fun i=>x (tmp_lane_base t+i) in
  ForInstruction zero (x 4) one (y 0) [y 1;y 2] [x 12;x 12] [y 3;y 4] [tmp_f32;tmp_f32]
    (tmp_region
      [tmp_ix Mul (y 5) (y 0) (x 5);
       tmp_ix Add (y 6) (x 17) (y 5);
       tmp_ix Add (y 7) (y 6) (x (7+t));
       LoadInstruction (y 8) c [y 7];
       tmp_fx ComputeSubtract (y 9) (y 8) (x 18);
       tmp_fx ComputeMultiply (y 10) (y 9) (y 9);
       tmp_fx ComputeAdd (y 11) (y 1) (y 9);
       tmp_fx ComputeAdd (y 12) (y 2) (y 10);
       tmp_ix Add (y 13) (y 7) one;
       LoadInstruction (y 14) c [y 13];
       tmp_fx ComputeSubtract (y 15) (y 14) (x 18);
       tmp_fx ComputeMultiply (y 16) (y 15) (y 15);
       tmp_fx ComputeAdd (y 17) (y 11) (y 15);
       tmp_fx ComputeAdd (y 18) (y 12) (y 16)]
      (RegionEnd YieldExit [y 17;y 18])).

Definition tmp_group_loop (x:nat->nat) (zero one c p:nat) : structured_instruction :=
  let a t:=x (tmp_lane_base t+3) in let b t:=x (tmp_lane_base t+4) in
  ForInstruction zero (x 2) one (x 15) [] [] [] []
    (tmp_region
      ([tmp_ix Mul (x 16) (x 15) (x 3);
        tmp_ix Add (x 17) (x 13) (x 16);
        LoadInstruction (x 18) c [x 17]]++
       map (tmp_lane x zero one c) [0;1;2;3]++
       [tmp_fx ComputeAdd (x 95) (a 0) (a 1);
        tmp_fx ComputeAdd (x 96) (a 2) (a 3);
        tmp_fx ComputeAdd (x 97) (x 95) (x 96);
        tmp_fx ComputeAdd (x 98) (b 0) (b 1);
        tmp_fx ComputeAdd (x 99) (b 2) (b 3);
        tmp_fx ComputeAdd (x 100) (x 98) (x 99);
        tmp_ix Mul (x 101) (x 15) (x 6);
        tmp_ix Add (x 102) (x 14) (x 101);
        tmp_ix Add (x 103) (x 102) one;
        StoreInstruction p (x 97) [x 102];
        StoreInstruction p (x 100) [x 103]])
      (RegionEnd YieldExit [])).

Definition tmp_nest_template (W N zero one rows c p:nat) (xs:list nat) : structured_instruction :=
  let x:=fun i=>nth i xs 0 in
  ForInstruction zero rows one (x 0) [] [] [] []
    (tmp_region
      [tmp_k (x 1) (2*(N/W)); tmp_k (x 2) (N/W); tmp_k (x 3) W; tmp_k (x 4) (W/8); tmp_k (x 5) 8; tmp_k (x 6) 2;
       tmp_k (x 7) 0; tmp_k (x 8) 2; tmp_k (x 9) 4; tmp_k (x 10) 6; tmp_k (x 11) N;
       FloatingInstruction (x 12) (FloatConstant Binary32 0) [];
       tmp_ix Mul (x 13) (x 0) (x 11);
       tmp_ix Mul (x 14) (x 0) (x 1);
       tmp_group_loop x zero one c p]
      (RegionEnd YieldExit [])).

Definition tmp_instruction_equalb (a b:structured_instruction) :=
  if structured_instruction_eq_dec a b then true else false.
Lemma tmp_instruction_equalb_spec : forall a b,tmp_instruction_equalb a b=true <-> a=b.
Proof. intros;unfold tmp_instruction_equalb;destruct (structured_instruction_eq_dec a b);intuition discriminate. Qed.

(** The check of nest 2 against the GEMM it follows: with its scalar properties erased, the template over its own
    identifiers, which are fresh (distinct
    from each other, from the GEMM's [zero], [one], [rows], C and P, from every parameter and every root
    identifier). *)
Definition tmp_nest_checkb (parameters:list (nat*runtime_type)) (syntax:warp_fold_syntax) (W N c p:nat)
  (nest:structured_instruction) :=
  let xs:=tmp_instruction_ids nest in
  let outside:=map fst parameters++flat_map instruction_result_ids (wf_root syntax) in
  tgp_widthb W && Nat.eqb (N mod 128) 0 && (0<?N) &&
  Nat.eqb (List.length xs) 104 &&
  tmp_instruction_equalb (rs_erase_instruction nest) (tmp_nest_template W N (wf_zero syntax) (wf_one syntax) (wf_rows syntax) c p xs) &&
  tc_distinctb (xs++[wf_zero syntax;wf_one syntax;wf_rows syntax;c;p]) &&
  forallb (fun id=>negb (tc_wf_inb id outside)) xs.

(** The partials view: a Binary32 caller view at its own position, not A, B, C or an epilogue view. *)
Definition tmp_view_checkb (parameters:list (nat*runtime_type)) (positions:gm_positions) (views:list (nat*nat))
  (p ppos:nat) :=
  subgroup_caller_fp32_viewb parameters p &&
  (match nth_error parameters ppos with Some (id,FloatingMemrefType Binary32 _)=>Nat.eqb id p | _=>false end) &&
  negb (existsb (Nat.eqb ppos) ([gpos_a positions;gpos_b positions;gpos_c positions]++map snd views)).

Definition tmp_gemm_recipe :=
  (warp_fold_syntax*gm_ids*gt_arithmetic*gm_dims*gm_positions*list structured_instruction*list (nat*nat))%type.

(** The source-level recipe: the GEMM epilogue recipe of nest 1, nest 2, the partials view and its position. *)
Definition tmp_source_recipe (W:nat) (parameters:list (nat*runtime_type)) (body:structured_region)
  : option (tmp_gemm_recipe*structured_instruction*nat*nat) :=
  match tmp_split body with
  | Some (gemm,nest)=>
    match te_source_recipe parameters gemm with
    | Some (syntax,ids,arith,d,positions,epilogue,views)=>
      match tmp_instruction_store nest with
      | Some p=>match wf_parameter_position parameters p with
        | Some ppos=>
          if tmp_nest_checkb parameters syntax W (gmd_columns d) (wf_view syntax) p nest &&
            tmp_view_checkb parameters positions views p ppos then
            Some ((syntax,ids,arith,d,positions,epilogue,views),nest,p,ppos)
          else None
        | None=>None end
      | None=>None end
    | None=>None end
  | None=>None end.

Theorem tmp_source_recipe_sound : forall W parameters body gemm_recipe nest p ppos,
  tmp_source_recipe W parameters body=Some (gemm_recipe,nest,p,ppos) ->
  exists gemm,tmp_split body=Some (gemm,nest) /\ te_source_recipe parameters gemm=Some gemm_recipe /\
  tmp_instruction_store nest=Some p /\ wf_parameter_position parameters p=Some ppos /\
  match gemm_recipe with (syntax,ids,arith,d,positions,epilogue,views)=>
    tmp_nest_checkb parameters syntax W (gmd_columns d) (wf_view syntax) p nest=true /\
    tmp_view_checkb parameters positions views p ppos=true end.
Proof.
  intros W parameters body gemm_recipe nest p ppos Checked;unfold tmp_source_recipe in Checked.
  destruct (tmp_split body) as [[gemm found]|] eqn:Split;[|discriminate].
  destruct (te_source_recipe parameters gemm) as [[[[[[[syntax ids] arith] d] positions] epilogue] views]|] eqn:Gemm;
    [|discriminate].
  destruct (tmp_instruction_store found) as [view|] eqn:Store;[|discriminate].
  destruct (wf_parameter_position parameters view) as [position|] eqn:Position;[|discriminate].
  destruct (tmp_nest_checkb _ _ _ _ _ _ _ && _) eqn:Checks;[|discriminate].
  apply Bool.andb_true_iff in Checks as [Nest View].
  injection Checked as <- <- <- <-.
  exists gemm;repeat split;assumption.
Qed.

(** The facts a checked nest gives: the template, the identifiers' count and freshness. *)
Lemma tmp_nest_checkb_sound : forall parameters syntax W N c p nest,
  tmp_nest_checkb parameters syntax W N c p nest=true ->
  tgp_widthb W=true /\ N mod 128=0 /\ 0<N /\ List.length (tmp_instruction_ids nest)=104 /\
  rs_erase_instruction nest=tmp_nest_template W N (wf_zero syntax) (wf_one syntax) (wf_rows syntax) c p (tmp_instruction_ids nest) /\
  tc_distinctb (tmp_instruction_ids nest++[wf_zero syntax;wf_one syntax;wf_rows syntax;c;p])=true.
Proof.
  intros parameters syntax W N c p nest Checked;unfold tmp_nest_checkb in Checked.
  repeat rewrite Bool.andb_true_iff in Checked.
  destruct Checked as [[[[[[Width Columns] Positive] Count] Template] Distinct] _].
  apply Nat.eqb_eq in Columns,Count;apply Nat.ltb_lt in Positive;apply tmp_instruction_equalb_spec in Template.
  repeat split;assumption.
Qed.

(** The width a source declares: the first admitted width whose template it matches. *)
Definition tmp_source_width (parameters:list (nat*runtime_type)) (body:structured_region) : option nat :=
  find (fun W=>match tmp_source_recipe W parameters body with Some _=>true | None=>false end) [16;32;64].
