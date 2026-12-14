(** Source form for the im2col conv with half-tile fragment moments (#988, moments part; the fused source of
    bench/problems/kernelbench_l2_conv_norm/fragments.fused_source; study/compiler_requests/gh200-l2-moments-fold).

    The owner is a conv row [r = b*OC + c] (the outer mapped loop) and a slot [j < slots] (the inner mapped loop).
    The slot folds the 64 candidates [q = 64*(b*OP/64 + j) + k] of its global half-tile in increasing [k] from
    [(+0, +0)]. Each candidate computes the conv's term fold at position [q mod OP] (the conv source's own term
    body, unchanged), stores it at [y[r*OP + q mod OP]], and, when [q] lies in image [b], adds [d = sum - anchor[r]]
    and its rounded square to the two carries (a select keeps them otherwise). The slot stores its two carries at
    [ybase + 2*(r*slots + j)] and the next word, in the same output view.

    The conv the term fold belongs to is the plain conv source's form: its row prefix is the conv source's row
    prefix (batch, channel, base, weight base, output base), its column is the candidate's position, and its tail
    is the conv's output index. [wcmm_conv] reassembles that conv syntax and [tg_source_checkb] checks it, so the
    term fold, its operands and the shape are the conv template's. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeTypes StaticTypes
  StructuredIR FloatingBits FloatingCompute FloatingConversions FloatingOps FloatingHardware
  NormalizedPrimitive NormalizedTypes NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Tf32ConvContraction.
From Kcert.Analyses.rewrite Require Import NormalizedSourceRewrite NormalizedFunctionBody.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.integer Require Import SubgroupCallerViews SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvRecipe Tf32ConvFacts WgmmaConvFoldRecipe.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue.
Import ListNotations.
Open Scope nat_scope.

(** The parsed pieces. Identifiers are the source's own; [wcmm_conv] is the conv the term fold belongs to. *)
Record wcmm_loops := {
  wcmm_conv:warp_fold_syntax;
  wcmm_setup:list structured_instruction;     (* the four instructions after the conv's row prefix *)
  wcmm_slots:nat; wcmm_slot:nat;
  wcmm_slot_setup:list structured_instruction;
  wcmm_fragment:nat; wcmm_candidate:nat;
  wcmm_carries:list nat; wcmm_seeds:list nat; wcmm_sums:list nat;
  wcmm_candidate_setup:list structured_instruction;
  wcmm_lane:list structured_instruction; wcmm_yields:list nat;
  wcmm_after:list structured_instruction;
  wcmm_first_index:nat; wcmm_second_index:nat
}.

Definition wcmm_slot_region (l:wcmm_loops) :=
  let c:=wcmm_conv l in
  let post:=fold_right RegionDo (RegionEnd YieldExit (wcmm_yields l)) (wcmm_lane l) in
  let candidate:=fold_right RegionDo (RegionDo (wf_fold_instruction c)
    (fold_right RegionDo (RegionDo (wf_store c) post) (wf_tail c))) (wcmm_candidate_setup l) in
  let after:=fold_right RegionDo
    (RegionDo (StoreInstruction (wf_view c) (nth 0 (wcmm_sums l) 0) [wcmm_first_index l])
      (RegionDo (StoreInstruction (wf_view c) (nth 1 (wcmm_sums l) 0) [wcmm_second_index l]) (RegionEnd YieldExit [])))
    (wcmm_after l) in
  fold_right RegionDo
    (RegionDo (ForInstruction (wf_zero c) (wcmm_fragment l) (wf_one c) (wcmm_candidate l) (wcmm_carries l)
      (wcmm_seeds l) (wcmm_sums l) [FloatingType Binary32;FloatingType Binary32] candidate) after)
    (wcmm_slot_setup l).
(** The whole body, as the source writes it. *)
Definition wcmm_kernel (l:wcmm_loops) :=
  let c:=wcmm_conv l in
  fold_right RegionDo
    (RegionDo (ForInstruction (wf_zero c) (wf_rows c) (wf_one c) (wf_row c) [] [] [] []
      (fold_right RegionDo
        (RegionDo (ForInstruction (wf_zero c) (wcmm_slots l) (wf_one c) (wcmm_slot l) [] [] [] [] (wcmm_slot_region l))
          (RegionEnd YieldExit []))
        (wf_row_prefix c++wcmm_setup l)))
      (RegionEnd ReturnExit []))
    (wf_root c).

(** Parse the decoded body. The candidate is accepted only after reassembly and the checks below. *)
Definition wcmm_parse body : option wcmm_loops :=
  let '(root,top):=wf_take_straight body in
  match top with
  | RegionDo (ForInstruction z rows one r [] [] [] [] row) (RegionEnd ReturnExit []) =>
    let '(setup,next):=wf_take_straight row in
    match next with
    | RegionDo (ForInstruction _ slots _ j [] [] [] [] slotr) (RegionEnd YieldExit []) =>
      let '(sprefix,snext):=wf_take_straight slotr in
      match snext with
      | RegionDo (ForInstruction _ frag _ k carries seeds sums _ cand) after =>
        let '(kprefix,krest):=wf_take_straight cand in
        match krest,wf_take_straight after with
        | RegionDo (ForInstruction tz n tone t args init dots tys terms) post,
          (afters,RegionDo (StoreInstruction ov1 v1 [i1]) (RegionDo (StoreInstruction _ v2 [i2]) (RegionEnd YieldExit []))) =>
          let '(ctail,crest):=wf_take_straight post in
          match crest,wf_parse_fold terms with
          | RegionDo (StoreInstruction view value [index]) post2,Some (term_body,term_yield) =>
            match wf_parse_fold post2 with
            | Some (lane,yields) =>
              let conv:={|wf_root:=root;wf_zero:=z;wf_one:=one;wf_rows:=rows;wf_row:=r;
                wf_row_prefix:=firstn 5 setup;wf_columns:=tc_operand (nth 4 setup (UnsupportedInstruction EmptyString)) 1;
                wf_column:=tc_result (last kprefix (UnsupportedInstruction EmptyString));wf_column_prefix:=[];
                wf_count:=n;wf_induction:=t;wf_arguments:=args;wf_initial:=init;wf_results:=dots;
                wf_types:=tys;wf_body:=term_body;wf_yields:=term_yield;wf_tail:=ctail;
                wf_view:=view;wf_index:=index;wf_value:=value|} in
              Some {|wcmm_conv:=conv;wcmm_setup:=skipn 5 setup;wcmm_slots:=slots;wcmm_slot:=j;
                wcmm_slot_setup:=sprefix;wcmm_fragment:=frag;wcmm_candidate:=k;wcmm_carries:=carries;
                wcmm_seeds:=seeds;wcmm_sums:=sums;wcmm_candidate_setup:=kprefix;wcmm_lane:=lane;
                wcmm_yields:=yields;wcmm_after:=afters;wcmm_first_index:=i1;wcmm_second_index:=i2|}
            | None=>None end
          | _,_=>None end
        | _,_=>None end
      | _=>None end
    | _=>None end
  | _=>None end.

(** ** Templates *)
Definition wcmm_ult := tc_op (Compare ULt) [Index;Index] (Integer W1).
Definition wcmm_float opcode := FloatBinary Binary32 NearestEven opcode.

(** The identifiers the templates name, read by position from the parsed pieces. *)
Record wcmm_ids := {
  wmi_image:nat; wmi_next:nat; wmi_first:nat; wmi_part:nat;
  wmi_tile:nat; wmi_start:nat;
  wmi_q:nat; wmi_low:nat; wmi_high:nat; wmi_inside:nat;
  wmi_shift:nat; wmi_anchor:nat; wmi_d:nat; wmi_sq:nat; wmi_a1:nat; wmi_b1:nat; wmi_an:nat; wmi_bn:nat;
  wmi_slot2_slot:nat; wmi_slot2:nat; wmi_pair:nat; wmi_ybase:nat; wmi_grid:nat
}.
Definition wcmm_propose (l:wcmm_loops) : wcmm_ids :=
  let at_ (xs:list structured_instruction) i:=nth i xs (UnsupportedInstruction EmptyString) in
  let s:=wcmm_setup l in let sp:=wcmm_slot_setup l in let kp:=wcmm_candidate_setup l in
  let ln:=wcmm_lane l in let af:=wcmm_after l in
  {|wmi_image:=tc_result (at_ s 0);wmi_next:=tc_result (at_ s 1);wmi_first:=tc_result (at_ s 2);
    wmi_part:=tc_result (at_ s 3);wmi_tile:=tc_result (at_ sp 0);wmi_start:=tc_result (at_ sp 1);
    wmi_q:=tc_result (at_ kp 0);wmi_low:=tc_result (at_ kp 1);wmi_high:=tc_result (at_ kp 2);
    wmi_inside:=tc_result (at_ kp 3);
    wmi_shift:=tc_result (at_ ln 0);wmi_anchor:=tc_view (at_ ln 0);wmi_d:=tc_result (at_ ln 1);
    wmi_sq:=tc_result (at_ ln 2);wmi_a1:=tc_result (at_ ln 3);wmi_b1:=tc_result (at_ ln 4);
    wmi_an:=tc_result (at_ ln 5);wmi_bn:=tc_result (at_ ln 6);
    wmi_slot2_slot:=tc_result (at_ af 0);wmi_slot2:=tc_result (at_ af 1);wmi_pair:=tc_operand (at_ af 1) 1;
    wmi_ybase:=tc_operand (at_ af 2) 0;
    wmi_grid:=tc_result (last (wf_root (wcmm_conv l)) (UnsupportedInstruction EmptyString))|}.

Definition wcmm_setup_template (l:wcmm_loops) ids (cids:tg_ids) :=
  let c:=wcmm_conv l in let base:=tgi_base cids in
  [ScalarInstruction (wmi_image ids) (tc_index_op Mul) [tid_batch base;tid_lout base];
   ScalarInstruction (wmi_next ids) (tc_index_op Add) [wmi_image ids;tid_lout base];
   ScalarInstruction (wmi_first ids) (tc_index_op DivU) [wmi_image ids;wcmm_fragment l];
   ScalarInstruction (wmi_part ids) (tc_index_op Mul) [wf_row c;wcmm_slots l]].
Definition wcmm_slot_template (l:wcmm_loops) ids :=
  [ScalarInstruction (wmi_tile ids) (tc_index_op Add) [wmi_first ids;wcmm_slot l];
   ScalarInstruction (wmi_start ids) (tc_index_op Mul) [wmi_tile ids;wcmm_fragment l]].
Definition wcmm_candidate_template (l:wcmm_loops) ids (cids:tg_ids) :=
  let c:=wcmm_conv l in let base:=tgi_base cids in
  [ScalarInstruction (wmi_q ids) (tc_index_op Add) [wmi_start ids;wcmm_candidate l];
   ScalarInstruction (wmi_low ids) tg_uge [wmi_q ids;wmi_image ids];
   ScalarInstruction (wmi_high ids) wcmm_ult [wmi_q ids;wmi_next ids];
   ScalarInstruction (wmi_inside ids) tg_flag_and [wmi_low ids;wmi_high ids];
   ScalarInstruction (wf_column c) (tc_index_op RemU) [wmi_q ids;tid_lout base]].
Definition wcmm_lane_template (l:wcmm_loops) ids :=
  let c:=wcmm_conv l in let a:=nth 0 (wcmm_carries l) 0 in let b:=nth 1 (wcmm_carries l) 0 in
  let sum:=wf_value c in
  [LoadInstruction (wmi_shift ids) (wmi_anchor ids) [wf_row c];
   FloatingInstruction (wmi_d ids) (wcmm_float ComputeSubtract) [sum;wmi_shift ids];
   FloatingInstruction (wmi_sq ids) (wcmm_float ComputeMultiply) [wmi_d ids;wmi_d ids];
   FloatingInstruction (wmi_a1 ids) (wcmm_float ComputeAdd) [a;wmi_d ids];
   FloatingInstruction (wmi_b1 ids) (wcmm_float ComputeAdd) [b;wmi_sq ids];
   FloatingInstruction (wmi_an ids) (FloatSelect Binary32) [wmi_inside ids;wmi_a1 ids;a];
   FloatingInstruction (wmi_bn ids) (FloatSelect Binary32) [wmi_inside ids;wmi_b1 ids;b]].
Definition wcmm_after_template (l:wcmm_loops) ids :=
  let c:=wcmm_conv l in
  [ScalarInstruction (wmi_slot2_slot ids) (tc_index_op Add) [wmi_part ids;wcmm_slot l];
   ScalarInstruction (wmi_slot2 ids) (tc_index_op Mul) [wmi_slot2_slot ids;wmi_pair ids];
   ScalarInstruction (wcmm_first_index l) (tc_index_op Add) [wmi_ybase ids;wmi_slot2 ids];
   ScalarInstruction (wcmm_second_index l) (tc_index_op Add) [wcmm_first_index l;wf_one c]].

(** The new identifiers: distinct from each other and from the conv template's. *)
Definition wcmm_new_ids (l:wcmm_loops) ids :=
  [wcmm_slot l;wcmm_candidate l;wmi_image ids;wmi_next ids;wmi_first ids;wmi_part ids;wmi_tile ids;wmi_start ids;
   wmi_q ids;wmi_low ids;wmi_high ids;wmi_inside ids;wmi_shift ids;wmi_d ids;wmi_sq ids;wmi_a1 ids;wmi_b1 ids;
   wmi_an ids;wmi_bn ids;wmi_slot2_slot ids;wmi_slot2 ids;wcmm_first_index l;wcmm_second_index l]
  ++wcmm_carries l++wcmm_sums l.

Definition wcmm_source_checkb body (l:wcmm_loops) (cids:tg_ids) s (slots ybase:Z) :=
  let c:=wcmm_conv l in let root:=wf_root c in let ids:=wcmm_propose l in let base:=tgi_base cids in
  structured_region_equalb body (wcmm_kernel l) &&
  tg_source_checkb c cids s && negb (tg_bias s || tg_weight_flipped s) &&
  tc_instructions_equalb (map tc_erase (wcmm_setup l)) (wcmm_setup_template l ids cids) &&
  tc_instructions_equalb (map tc_erase (wcmm_slot_setup l)) (wcmm_slot_template l ids) &&
  tc_instructions_equalb (map tc_erase (wcmm_candidate_setup l)) (wcmm_candidate_template l ids cids) &&
  tc_instructions_equalb (wcmm_lane l) (wcmm_lane_template l ids) &&
  tc_nat_listb (wcmm_yields l) [wmi_an ids;wmi_bn ids] &&
  tc_instructions_equalb (map tc_erase (wcmm_after l)) (wcmm_after_template l ids) &&
  Nat.eqb (List.length (wcmm_carries l)) 2 && Nat.eqb (List.length (wcmm_sums l)) 2 &&
  (match wcmm_seeds l with [s1;s2]=>tc_root_float_zero root s1 && tc_root_float_zero root s2 | _=>false end) &&
  tc_constant_is root (wcmm_fragment l) Index 64 &&
  tc_constant_is root (wcmm_slots l) Index slots &&
  tc_constant_is root (wmi_pair ids) Index 2 &&
  tc_constant_is root (wmi_ybase ids) Index ybase &&
  (0 <? slots)%Z && (0 <=? ybase)%Z &&
  tc_distinctb (wcmm_new_ids l ids++[wf_row c;wf_column c;wcmm_fragment l;wcmm_slots l;wmi_pair ids;wmi_ybase ids;
    wmi_grid ids;
    wmi_anchor ids;wf_view c;wf_value c;tid_obase base;tid_batch base;tid_lout base]).

Record wcmm_recipe := {
  wcmm_reference:normalized_function; wcmm_decoded:decoded_function; wcmm_syntax:wcmm_loops;
  wcmm_conv_ids:tg_ids; wcmm_shape:tg_shape; wcmm_slot_count:Z; wcmm_ybase:Z; wcmm_grid:Z;
  wcmm_input_position:nat; wcmm_weight_position:nat; wcmm_anchor_position:nat;
  wcmm_output_position:nat; wcmm_rows_position:nat
}.

Definition wcmm_parameters_checkb params (c:warp_fold_syntax) cids ids output rows :=
  tg_views_checkb params c cids output && subgroup_caller_fp32_viewb params (wmi_anchor ids) &&
  subgroup_parameter_read_views_checkb params output [wmi_anchor ids] &&
  match nth_error params rows with Some (_,ScalarType Index)=>true | _=>false end.

(** The source is checked as written (serial): the request marks its outer loop and maps no loop (the serial path of
    forms/tf32_wgmma/Extension.v, as for the phase store), and the printer reads it as checked. *)
Definition wcmm_check_recipe f : option wcmm_recipe :=
  let ref:=f in
  match decode_normalized_function Index64 ref with
    | Some d=>let body:=decoded_body (decoded_function_region d) in
      match wcmm_parse body with
      | Some l=>let c:=wcmm_conv l in let cids:=tg_propose c in let ids:=wcmm_propose l in
        let base:=tgi_base cids in let params:=decoded_function_parameters d in
        match tg_source_shape c cids,tc_root_constant (wf_root c) (wcmm_slots l) Index,
          tc_root_constant (wf_root c) (wmi_ybase ids) Index,tc_root_constant (wf_root c) (wmi_grid ids) Index,
          wf_parameter_position params (tid_input base),wf_parameter_position params (tid_weight base),
          wf_parameter_position params (wmi_anchor ids),wf_parameter_position params (wf_view c),
          wf_parameter_position params (wf_rows c) with
        | Some s,Some slots,Some ybase,Some grid,Some x,Some w,Some a,Some out,Some rows=>
          if wcmm_source_checkb body l cids s slots ybase && wcmm_parameters_checkb params c cids ids out rows then
            Some {|wcmm_reference:=ref;wcmm_decoded:=d;wcmm_syntax:=l;wcmm_conv_ids:=cids;wcmm_shape:=s;
              wcmm_slot_count:=slots;wcmm_ybase:=ybase;wcmm_grid:=grid;wcmm_input_position:=x;wcmm_weight_position:=w;
              wcmm_anchor_position:=a;wcmm_output_position:=out;wcmm_rows_position:=rows|}
          else None
        | _,_,_,_,_,_,_,_,_=>None end
      | None=>None end
    | None=>None end.

Definition wcmm_serial_recipeb source := match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with
    | [f]=>match wcmm_check_recipe f with Some _=>true | None=>false end | _=>false end
  | _=>false end.

Theorem wcmm_check_recipe_sound : forall f r, wcmm_check_recipe f=Some r ->
  let l:=wcmm_syntax r in let c:=wcmm_conv l in
  let d:=wcmm_decoded r in let body:=decoded_body (decoded_function_region d) in
  let params:=decoded_function_parameters d in let cids:=wcmm_conv_ids r in let ids:=wcmm_propose l in
  wcmm_reference r=f /\
  decode_normalized_function Index64 (wcmm_reference r)=Some d /\ wcmm_parse body=Some l /\
  cids=tg_propose c /\ body=wcmm_kernel l /\ tg_source_facts c cids (wcmm_shape r) /\
  wcmm_source_checkb body l cids (wcmm_shape r) (wcmm_slot_count r) (wcmm_ybase r)=true /\
  tc_root_constant (wf_root c) (wcmm_slots l) Index=Some (wcmm_slot_count r) /\
  tc_root_constant (wf_root c) (wmi_ybase ids) Index=Some (wcmm_ybase r) /\
  tc_root_constant (wf_root c) (wmi_grid ids) Index=Some (wcmm_grid r) /\
  wf_parameter_position params (tid_input (tgi_base cids))=Some (wcmm_input_position r) /\
  wf_parameter_position params (tid_weight (tgi_base cids))=Some (wcmm_weight_position r) /\
  wf_parameter_position params (wmi_anchor ids)=Some (wcmm_anchor_position r) /\
  wf_parameter_position params (wf_view c)=Some (wcmm_output_position r) /\
  wf_parameter_position params (wf_rows c)=Some (wcmm_rows_position r) /\
  wcmm_parameters_checkb params c cids ids (wcmm_output_position r) (wcmm_rows_position r)=true.
Proof.
  intros f r Checked. unfold wcmm_check_recipe in Checked.
  destruct (decode_normalized_function Index64 f) as [d|] eqn:Dec; [|discriminate].
  destruct (wcmm_parse _) as [l|] eqn:Parsed; [|discriminate].
  destruct (tg_source_shape _ _) as [s|] eqn:Shape; [|discriminate].
  destruct (tc_root_constant _ (wcmm_slots l) Index) as [slots|] eqn:Slots; [|discriminate].
  destruct (tc_root_constant _ (wmi_ybase _) Index) as [ybase|] eqn:Ybase; [|discriminate].
  destruct (tc_root_constant _ (wmi_grid _) Index) as [grid|] eqn:Grid; [|discriminate].
  repeat match type of Checked with context [wf_parameter_position ?p ?v] =>
    destruct (wf_parameter_position p v) eqn:?; [|discriminate] end.
  destruct (wcmm_source_checkb _ _ _ _ _ _ && _) eqn:Checks; [|discriminate].
  injection Checked as <-. apply andb_true_iff in Checks as [Source Params].
  pose proof Source as Structure. unfold wcmm_source_checkb in Structure.
  repeat rewrite andb_true_iff in Structure.
  destruct Structure as [[[[[[[[[[[[[[[[[[Body Conv] _] _] _] _] _] _] _] _] _] _] _] _] _] _] _] _] _].
  apply structured_region_equalb_spec in Body. apply tg_source_checkb_sound in Conv.
  cbn zeta. repeat first [assumption | reflexivity | split].
Qed.

(** The constants and templates a checked source satisfies. *)
Lemma wcmm_source_fields body l cids s slots ybase :
  let c:=wcmm_conv l in let root:=wf_root c in let ids:=wcmm_propose l in
  wcmm_source_checkb body l cids s slots ybase=true ->
  tg_bias s=false /\ tg_weight_flipped s=false /\
  map tc_erase (wcmm_setup l)=wcmm_setup_template l ids cids /\
  map tc_erase (wcmm_slot_setup l)=wcmm_slot_template l ids /\
  map tc_erase (wcmm_candidate_setup l)=wcmm_candidate_template l ids cids /\
  wcmm_lane l=wcmm_lane_template l ids /\ wcmm_yields l=[wmi_an ids;wmi_bn ids] /\
  map tc_erase (wcmm_after l)=wcmm_after_template l ids /\
  List.length (wcmm_carries l)=2 /\ List.length (wcmm_sums l)=2 /\
  tc_constant_is root (wcmm_fragment l) Index 64=true /\ tc_constant_is root (wcmm_slots l) Index slots=true /\
  tc_constant_is root (wmi_pair ids) Index 2=true /\ tc_constant_is root (wmi_ybase ids) Index ybase=true /\
  (0<slots)%Z /\ (0<=ybase)%Z.
Proof.
  intros c root ids Check. unfold wcmm_source_checkb in Check. repeat rewrite andb_true_iff in Check.
  destruct Check as [[[[[[[[[[[[[[[[[[_ _] NoBias] Setup] Slot] Cand] Lane] Yields] After] Carries] Sums] _]
    Frag] SlotC] Pair] Ybase] SPos] YPos] _].
  apply negb_true_iff,orb_false_iff in NoBias as [NB NF].
  apply tc_instructions_equalb_spec in Setup,Slot,Cand,Lane,After.
  apply Nat.eqb_eq in Carries,Sums. apply Z.ltb_lt in SPos. apply Z.leb_le in YPos.
  unfold tc_nat_listb in Yields. destruct (list_eq_dec _ _ _) as [Y|];[|discriminate].
  repeat split;assumption.
Qed.
