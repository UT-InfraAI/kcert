(** The accepted decoded ordered FP32 GEMM source (#252, #411).

    root constants (zero, one, P, N, [Q], [RB, SB], +0.0);
    for r < rows { [bq = r / RB; bbat = bq * SB;]
      [abase = r * P;]                                        (A row-major)
      | [ar = r % RB; abat = bq * SA; arp = ar * P; abase = abat + arp;]   (A batched, #425)
      | [ar = r % RB; abat = bq * SA; abase = abat + ar;]   (A batched and transposed, #457)
      cbase = r * N;
      for c < N {
        dot = for k < kact iter_args(acc = +0.0) {
          aidx = abase + k                    (A row-major)
          | abase = k * P; aidx = abase + r   (A transposed)
          | arp = k * P; aidx = arp + abase   (A batched and transposed, #457)
          bbase = k * N; bin = bbase + c      (B row-major)
          | bbase = c * Q; bin = bbase + k    (B transposed)
          [bidx = bbat + bin;]                (batched B; otherwise bin is bidx)
          av = A[aidx]; bv = B[bidx];
          next = fma(av, bv, acc)                        (FMA body)
          | prod = mul(av, bv); next = add(acc, prod)    (strict multiply/add body)
          | ah = rna(av); ad = sub(av, ah); al = rna(ad);
            bh = rna(bv); bd = sub(bv, bh); bl = rna(bd);
            t1 = fma(al, bh, acc); t2 = fma(ah, bl, t1); next = fma(ah, bh, t2)   (split-TF32 body, #433)
          | ar = rna(av); br = rna(bv); next = fma(ar, br, acc) }   (single-TF32 body, #581)
        [keep = cmpi uge|ule, c, r; value = select keep, dot, +0.0;]   (masked epilogue, #425)
        cidx = cbase + c; C[cidx] = dot (or value) } }

    [rows] and [kact] are caller scalars; [P], [N], [Q], [RB] and [SB] are
    constants. The row-major form without a batch is the original template
    (#252); the others serve transposed operands and batched products (#411):
    a batch of [RB] rows shares the B words at [(r/RB)*SB]. The split-TF32
    body (#433) rounds with the seven-instruction [tf32-rna/v1] graph of
    Tf32SourceTemplate.v ([rna]) and subtracts with the strict [arith.subf];
    the single-TF32 body (#581) rounds both loaded words with the same graph.
    The decomposition
    reuses [warp_fold_syntax]; this module proposes the form and the
    identities and checks every instruction exactly (scalar properties are
    erased: they only affect schema validation). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes RuntimeBinding StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
Import ListNotations.
Open Scope nat_scope.
Open Scope list_scope.

(** The source form (#411): a transposed A, a transposed B, batched B words. *)
Record gm_form := {gf_at:bool;gf_bt:bool;gf_batched:bool;
  gf_ab:bool}.   (* a batched A (#425): batch [r/RB] of A starts [SA] words on, rows [P] apart *)
Definition gm_row_major_form := {|gf_at:=false;gf_bt:=false;gf_batched:=false;gf_ab:=false|}.

(** The identities of one [tf32-rna/v1] graph (bitcast, andi, cmpi ugt, addi, andi, select, bitcast). *)
Record gm_rna_ids := {gr_b:nat;gr_m:nat;gr_n:nat;gr_a:nat;gr_k:nat;gr_s:nat;gr_r:nat}.
(** The identities of the split-TF32 body (#433): the five word constants, the
    four roundings, the two subtractions and the two inner FMAs. *)
Record gm_split_ids := {
  gs_mag:nat;gs_inf:nat;gs_half:nat;gs_keep:nat;gs_nan:nat;
  gs_ah:gm_rna_ids;gs_ad:nat;gs_al:gm_rna_ids;gs_bh:gm_rna_ids;gs_bd:nat;gs_bl:gm_rna_ids;
  gs_t1:nat;gs_t2:nat}.
(** The word constants as Conv1d identities, for the shared rounding lemmas. *)
Definition gm_word_ids sp : tc_ids :=
  {|tid_oc:=0;tid_len:=0;tid_bstride:=0;tid_lout:=0;tid_terms:=0;tid_kw:=0;
    tid_mag:=gs_mag sp;tid_inf:=gs_inf sp;tid_half:=gs_half sp;tid_keep:=gs_keep sp;tid_nan:=gs_nan sp;
    tid_input:=0;tid_weight:=0;tid_batch:=0;tid_channel:=0;tid_base:=0;tid_wbase:=0;tid_obase:=0;
    tid_ic:=0;tid_tap:=0;tid_rowv:=0;tid_col:=0;tid_local:=0;tid_addr:=0;tid_x:=0;tid_widx:=0;tid_w:=0;
    tid_wb:=0;tid_wm:=0;tid_wn:=0;tid_wa:=0;tid_wk:=0;tid_ws:=0;tid_wr:=0;
    tid_xb:=0;tid_xm:=0;tid_xn:=0;tid_xa:=0;tid_xk:=0;tid_xs:=0;tid_xr:=0;tid_next:=0;tid_outidx:=0|}.
Definition gm_rna_template sp loaded r :=
  tc_rna_template (gm_word_ids sp) loaded (gr_b r) (gr_m r) (gr_n r) (gr_a r) (gr_k r) (gr_s r) (gr_r r).
Definition gm_rna_results r := [gr_b r;gr_m r;gr_n r;gr_a r;gr_k r;gr_s r;gr_r r].

Record gm_ids := {
  gid_pitch:nat;gid_columns:nat;gid_a:nat;gid_b:nat;
  gid_abase:nat;gid_cbase:nat;
  gid_aidx:nat;gid_bbase:nat;gid_bidx:nat;gid_av:nat;gid_bv:nat;gid_prod:nat;gid_next:nat;
  gid_cidx:nat;
  gid_bpitch:nat;gid_brows:nat;gid_bstride:nat;gid_bq:nat;gid_bbat:nat;gid_binner:nat;
  gid_keep:nat;gid_dot:nat;
  gid_ar:nat;gid_abat:nat;gid_arp:nat;gid_astride:nat;
  gid_split:gm_split_ids}.   (* the split-TF32 body (#433) *)   (* batched A (#425) *)   (* masked epilogue (#425): the predicate and the fold result *)

(** A transposed A whose row term is the row itself: no A base in the row
    prefix. A batched transposed A (#457) has the base [(r/RB)*SA + r mod RB]. *)
Definition gm_at_row f := gf_at f && negb (gf_ab f).
(** The K-row product [k*P] of a transposed body, and the row term it is added to. *)
Definition gm_akp f ids := if gf_ab f then gid_arp ids else gid_abase ids.
Definition gm_arow f syntax ids := if gf_ab f then gid_abase ids else wf_row syntax.

(** The instruction counts of the A and B index parts. *)
Definition gm_na f := if gf_at f then 2 else 1.
Definition gm_nb f := if gf_batched f then 3 else 2.
(** The B index before the batch offset. *)
Definition gm_binner f ids := if gf_batched f then gid_binner ids else gid_bidx ids.

Definition gm_a_template f syntax ids :=
  if gf_at f then
    [ScalarInstruction (gm_akp f ids) (tc_index_op Mul) [wf_induction syntax;gid_pitch ids];
     ScalarInstruction (gid_aidx ids) (tc_index_op Add) [gm_akp f ids;gm_arow f syntax ids]]
  else [ScalarInstruction (gid_aidx ids) (tc_index_op Add) [gid_abase ids;wf_induction syntax]].
Definition gm_b_core_template f syntax ids :=
  if gf_bt f then
    [ScalarInstruction (gid_bbase ids) (tc_index_op Mul) [wf_column syntax;gid_bpitch ids];
     ScalarInstruction (gm_binner f ids) (tc_index_op Add) [gid_bbase ids;wf_induction syntax]]
  else
    [ScalarInstruction (gid_bbase ids) (tc_index_op Mul) [wf_induction syntax;gid_columns ids];
     ScalarInstruction (gm_binner f ids) (tc_index_op Add) [gid_bbase ids;wf_column syntax]].
Definition gm_b_batch_template f ids :=
  if gf_batched f then [ScalarInstruction (gid_bidx ids) (tc_index_op Add) [gid_bbat ids;gid_binner ids]] else [].
Definition gm_b_template f syntax ids := gm_b_core_template f syntax ids++gm_b_batch_template f ids.
Definition gm_loads_template ids :=
  [LoadInstruction (gid_av ids) (gid_a ids) [gid_aidx ids];
   LoadInstruction (gid_bv ids) (gid_b ids) [gid_bidx ids]].
Definition gm_load_template f syntax ids :=
  gm_a_template f syntax ids++gm_b_template f syntax ids++gm_loads_template ids.
(** The split-TF32 body (#433) after the loads: 33 instructions. *)
Definition gm_split_template syntax ids :=
  let sp:=gid_split ids in
  gm_rna_template sp (gid_av ids) (gs_ah sp)++
  [FloatingInstruction (gs_ad sp) (FloatBinary Binary32 NearestEven ComputeSubtract) [gid_av ids;gr_r (gs_ah sp)]]++
  gm_rna_template sp (gs_ad sp) (gs_al sp)++
  gm_rna_template sp (gid_bv ids) (gs_bh sp)++
  [FloatingInstruction (gs_bd sp) (FloatBinary Binary32 NearestEven ComputeSubtract) [gid_bv ids;gr_r (gs_bh sp)]]++
  gm_rna_template sp (gs_bd sp) (gs_bl sp)++
  [FloatingInstruction (gs_t1 sp) (FloatFMA Binary32 NearestEven) [gr_r (gs_al sp);gr_r (gs_bh sp);nth 0 (wf_arguments syntax) 0];
   FloatingInstruction (gs_t2 sp) (FloatFMA Binary32 NearestEven) [gr_r (gs_ah sp);gr_r (gs_bl sp);gs_t1 sp];
   FloatingInstruction (gid_next ids) (FloatFMA Binary32 NearestEven) [gr_r (gs_ah sp);gr_r (gs_bh sp);gs_t2 sp]].
(** The single-TF32 body (#581) after the loads: 15 instructions. Its roundings
    reuse the identities [gs_ah] and [gs_bh] of the split body's records. *)
Definition gm_tf32_template syntax ids :=
  let sp:=gid_split ids in
  gm_rna_template sp (gid_av ids) (gs_ah sp)++
  gm_rna_template sp (gid_bv ids) (gs_bh sp)++
  [FloatingInstruction (gid_next ids) (FloatFMA Binary32 NearestEven) [gr_r (gs_ah sp);gr_r (gs_bh sp);nth 0 (wf_arguments syntax) 0]].
(** The bodies that round with [tf32-rna/v1] and so name its word constants. *)
Definition gm_roundedb arith := match arith with GtSplitTf32 | GtTf32=>true | _=>false end.
Definition gm_arith_template arith syntax ids := match arith with
  | GtFma=>[FloatingInstruction (gid_next ids) (FloatFMA Binary32 NearestEven) [gid_av ids;gid_bv ids;nth 0 (wf_arguments syntax) 0]]
  | GtMulAdd=>[FloatingInstruction (gid_prod ids) (FloatBinary Binary32 NearestEven ComputeMultiply) [gid_av ids;gid_bv ids];
      FloatingInstruction (gid_next ids) (FloatBinary Binary32 NearestEven ComputeAdd) [nth 0 (wf_arguments syntax) 0;gid_prod ids]]
  | GtSplitTf32=>gm_split_template syntax ids
  | GtTf32=>gm_tf32_template syntax ids end.
Definition gm_body_template f arith syntax ids := gm_load_template f syntax ids++gm_arith_template arith syntax ids.
Definition gm_batch_row_template f syntax ids :=
  if gf_batched f then
    [ScalarInstruction (gid_bq ids) (tc_index_op DivU) [wf_row syntax;gid_brows ids];
     ScalarInstruction (gid_bbat ids) (tc_index_op Mul) [gid_bq ids;gid_bstride ids]] else [].
Definition gm_a_row_template f syntax ids :=
  if gf_at f then
    (if gf_ab f then
      [ScalarInstruction (gid_ar ids) (tc_index_op RemU) [wf_row syntax;gid_brows ids];
       ScalarInstruction (gid_abat ids) (tc_index_op Mul) [gid_bq ids;gid_astride ids];
       ScalarInstruction (gid_abase ids) (tc_index_op Add) [gid_abat ids;gid_ar ids]]
     else [])
  else if gf_ab f then
    [ScalarInstruction (gid_ar ids) (tc_index_op RemU) [wf_row syntax;gid_brows ids];
     ScalarInstruction (gid_abat ids) (tc_index_op Mul) [gid_bq ids;gid_astride ids];
     ScalarInstruction (gid_arp ids) (tc_index_op Mul) [gid_ar ids;gid_pitch ids];
     ScalarInstruction (gid_abase ids) (tc_index_op Add) [gid_abat ids;gid_arp ids]]
  else [ScalarInstruction (gid_abase ids) (tc_index_op Mul) [wf_row syntax;gid_pitch ids]].
Definition gm_row_template f syntax ids :=
  gm_batch_row_template f syntax ids++gm_a_row_template f syntax ids++
  [ScalarInstruction (gid_cbase ids) (tc_index_op Mul) [wf_row syntax;gid_columns ids]].

(** Proposal of the form: a batched row prefix starts with an unsigned
    division; an A-transposed one has no A base; a B-transposed body's B base
    multiplies the column; a batched prefix of seven instructions has a
    batched A (#425), and one of six a batched transposed A (#457). The checks
    below decide. *)
Definition gm_divu_head (row:list structured_instruction) := match row with
  | ScalarInstruction _ operation _::_=>match scalar_instruction operation with Binary DivU=>true | _=>false end
  | _=>false end.
Definition gm_form_of syntax : gm_form :=
  let batched:=gm_divu_head (wf_row_prefix syntax) in
  let six:=batched && Nat.eqb (List.length (wf_row_prefix syntax)) 6 in
  let transposed_a:=Nat.eqb (List.length (wf_row_prefix syntax)) (if batched then 3 else 1) || six in
  let na:=if transposed_a then 2 else 1 in
  {|gf_at:=transposed_a;
    gf_bt:=Nat.eqb (tc_operand (nth na (wf_body syntax) (UnsupportedInstruction EmptyString)) 0) (wf_column syntax);
    gf_batched:=batched;
    gf_ab:=batched && Nat.eqb (List.length (wf_row_prefix syntax)) 7 || six|}.

(** The masked epilogue (#425): a three-instruction tail whose head compares
    the column with the row ([uge]: keep [column >= row]; [ule]: keep
    [column <= row]). The checks below decide. *)
Definition gm_mask_of syntax : gt_mask_kind := match wf_tail syntax with
  | [ScalarInstruction _ operation _;_;_]=>match scalar_instruction operation with
    | Compare UGe=>GtMaskUpper | Compare ULe=>GtMaskLower | _=>GtMaskNone end
  | _=>GtMaskNone end.
Definition gm_mask_predicate mask := match mask with GtMaskLower=>ULe | _=>UGe end.
Definition gm_tail_template mask syntax ids :=
  match mask with
  | GtMaskNone=>[]
  | _=>[ScalarInstruction (gid_keep ids) (tc_op (Compare (gm_mask_predicate mask)) [Index;Index] (Integer W1))
          [wf_column syntax;wf_row syntax];
        FloatingInstruction (wf_value syntax) (FloatSelect Binary32) [gid_keep ids;gid_dot ids;nth 0 (wf_initial syntax) 0]] end++
  [ScalarInstruction (gid_cidx ids) (tc_index_op Add) [gid_cbase ids;wf_column syntax]].
(** The stored word is the fold result, or the select of a masked epilogue. *)
Definition gm_fold_result mask syntax ids := match mask with GtMaskNone=>wf_value syntax | _=>gid_dot ids end.
Definition gm_mask_ids mask ids := match mask with GtMaskNone=>[] | _=>[gid_keep ids;gid_dot ids] end.

Definition gm_arith_of syntax :=
  let f:=gm_form_of syntax in
  if Nat.eqb (List.length (wf_body syntax)) (gm_na f+gm_nb f+35) then GtSplitTf32
  else if Nat.eqb (List.length (wf_body syntax)) (gm_na f+gm_nb f+17) then GtTf32
  else if Nat.eqb (List.length (wf_body syntax)) (gm_na f+gm_nb f+4) then GtMulAdd else GtFma.
(** The identities of a split body, by position from its first rounding [o]. *)
Definition gm_rna_propose (at_:nat->structured_instruction) o :=
  {|gr_b:=tc_result (at_ o);gr_m:=tc_result (at_ (o+1));gr_n:=tc_result (at_ (o+2));gr_a:=tc_result (at_ (o+3));
    gr_k:=tc_result (at_ (o+4));gr_s:=tc_result (at_ (o+5));gr_r:=tc_result (at_ (o+6))|}.
Definition gm_split_propose (at_:nat->structured_instruction) o :=
  {|gs_mag:=tc_operand (at_ (o+1)) 1;gs_inf:=tc_operand (at_ (o+2)) 1;gs_half:=tc_operand (at_ (o+3)) 1;
    gs_keep:=tc_operand (at_ (o+4)) 1;gs_nan:=tc_operand (at_ (o+5)) 1;
    gs_ah:=gm_rna_propose at_ o;gs_ad:=tc_result (at_ (o+7));gs_al:=gm_rna_propose at_ (o+8);
    gs_bh:=gm_rna_propose at_ (o+15);gs_bd:=tc_result (at_ (o+22));gs_bl:=gm_rna_propose at_ (o+23);
    gs_t1:=tc_result (at_ (o+30));gs_t2:=tc_result (at_ (o+31))|}.
(** The identities of a single-TF32 body (#581): the roundings of A at [o] and of B at [o+7]. *)
Definition gm_tf32_propose (at_:nat->structured_instruction) o :=
  let sp:=gm_split_propose at_ o in
  {|gs_mag:=gs_mag sp;gs_inf:=gs_inf sp;gs_half:=gs_half sp;gs_keep:=gs_keep sp;gs_nan:=gs_nan sp;
    gs_ah:=gs_ah sp;gs_ad:=gs_ad sp;gs_al:=gs_al sp;gs_bh:=gm_rna_propose at_ (o+7);gs_bd:=gs_bd sp;gs_bl:=gs_bl sp;
    gs_t1:=gs_t1 sp;gs_t2:=gs_t2 sp|}.
Definition gm_propose syntax : gm_ids :=
  let f:=gm_form_of syntax in
  let body:=wf_body syntax in let row:=wf_row_prefix syntax in
  let at_:=fun position=>nth position body (UnsupportedInstruction EmptyString) in
  let row_at:=fun position=>nth position row (UnsupportedInstruction EmptyString) in
  let rb:=if gf_batched f then 2 else 0 in
  let na:=gm_na f in let nl:=gm_na f+gm_nb f in
  let ra:=if gf_ab f then (if gf_at f then rb+2 else rb+3) else rb in   (* the A base *)
  let crow:=row_at (if gm_at_row f then rb else S ra) in
  {|gid_pitch:=if gf_at f then tc_operand (at_ 0) 1 else if gf_ab f then tc_operand (row_at (rb+2)) 1
     else tc_operand (row_at rb) 1;
    gid_columns:=tc_operand crow 1;
    gid_a:=tc_view (at_ nl);gid_b:=tc_view (at_ (S nl));
    gid_abase:=if gm_at_row f then tc_result (at_ 0) else tc_result (row_at ra);
    gid_cbase:=tc_result crow;
    gid_aidx:=tc_result (at_ (na-1));gid_bbase:=tc_result (at_ na);gid_bidx:=tc_result (at_ (nl-1));
    gid_av:=tc_result (at_ nl);gid_bv:=tc_result (at_ (S nl));
    gid_prod:=match gm_arith_of syntax with GtMulAdd=>tc_result (at_ (nl+2)) | _=>0 end;
    gid_next:=match gm_arith_of syntax with GtMulAdd=>tc_result (at_ (nl+3)) | GtFma=>tc_result (at_ (nl+2))
      | GtSplitTf32=>tc_result (at_ (nl+34)) | GtTf32=>tc_result (at_ (nl+16)) end;
    gid_cidx:=tc_result (nth (List.length (wf_tail syntax)-1) (wf_tail syntax) (UnsupportedInstruction EmptyString));
    gid_bpitch:=if gf_bt f then tc_operand (at_ na) 1 else 0;
    gid_brows:=if gf_batched f then tc_operand (row_at 0) 1 else 0;
    gid_bstride:=if gf_batched f then tc_operand (row_at 1) 1 else 0;
    gid_bq:=if gf_batched f then tc_result (row_at 0) else 0;
    gid_bbat:=if gf_batched f then tc_result (row_at 1) else 0;
    gid_binner:=if gf_batched f then tc_result (at_ (S na)) else 0;
    gid_keep:=tc_result (nth 0 (wf_tail syntax) (UnsupportedInstruction EmptyString));
    gid_dot:=nth 0 (wf_results syntax) 0;
    gid_ar:=if gf_ab f then tc_result (row_at rb) else 0;
    gid_abat:=if gf_ab f then tc_result (row_at (rb+1)) else 0;
    gid_arp:=if gf_ab f then (if gf_at f then tc_result (at_ 0) else tc_result (row_at (rb+2))) else 0;
    gid_astride:=if gf_ab f then tc_operand (row_at (rb+1)) 1 else 0;
    gid_split:=match gm_arith_of syntax with GtTf32=>gm_tf32_propose at_ (nl+2) | _=>gm_split_propose at_ (nl+2) end|}.

Definition gm_body_results f arith ids :=
  (if gf_at f then [gm_akp f ids] else [])++
  [gid_aidx ids;gid_bbase ids;gid_bidx ids;gid_av ids;gid_bv ids]++
  (match arith with GtMulAdd=>[gid_prod ids] | GtFma=>[]
   | GtSplitTf32=>let sp:=gid_split ids in
     gm_rna_results (gs_ah sp)++[gs_ad sp]++gm_rna_results (gs_al sp)++gm_rna_results (gs_bh sp)++[gs_bd sp]++
     gm_rna_results (gs_bl sp)++[gs_t1 sp;gs_t2 sp]
   | GtTf32=>let sp:=gid_split ids in gm_rna_results (gs_ah sp)++gm_rna_results (gs_bh sp) end)++[gid_next ids].
(** The five word constants of a split body. *)
Definition gm_split_constants sp := [gs_mag sp;gs_inf sp;gs_half sp;gs_keep sp;gs_nan sp].

(** The source's shape: the constant pitches, column count and batch. *)
Record gm_dims := {gmd_pitch:nat;gmd_columns:nat;gmd_bpitch:nat;gmd_brows:nat;gmd_bstride:nat;
  gmd_astride:nat}.   (* SA of a batched A (#425) *)
Definition gm_optional_constant (present:bool) root id :=
  if present then tc_root_constant root id Index else Some 0%Z.
Definition gm_source_dims f syntax ids : option gm_dims :=
  let root:=wf_root syntax in
  match tc_root_constant root (gid_pitch ids) Index,tc_root_constant root (gid_columns ids) Index,
    gm_optional_constant (gf_bt f) root (gid_bpitch ids),gm_optional_constant (gf_batched f) root (gid_brows ids),
    gm_optional_constant (gf_batched f) root (gid_bstride ids),gm_optional_constant (gf_ab f) root (gid_astride ids) with
  | Some pitch,Some columns,Some q,Some rb,Some sb,Some sa=>
    if (0<=?pitch)%Z && (0<?columns)%Z && (0<=?q)%Z && (0<=?rb)%Z && (0<=?sb)%Z && (0<=?sa)%Z then
      Some {|gmd_pitch:=Z.to_nat pitch;gmd_columns:=Z.to_nat columns;gmd_bpitch:=Z.to_nat q;
        gmd_brows:=Z.to_nat rb;gmd_bstride:=Z.to_nat sb;gmd_astride:=Z.to_nat sa|} else None
  | _,_,_,_,_,_=>None end.
(** The machine layout of a checked form. *)
Definition gm_layout f d : gt_layout :=
  {|gt_a_transposed:=gf_at f;gt_b_transposed:=gf_bt f;gt_b_pitch:=gmd_bpitch d;
    gt_batch_rows:=gmd_brows d;gt_batch_stride:=gmd_bstride d;gt_a_batched:=gf_ab f;gt_a_batch_stride:=gmd_astride d;gt_batch_shift:=false|}.

Definition gm_checked_ids f arith syntax ids :=
  [gid_pitch ids;gid_columns ids]++(if gm_at_row f then [] else [gid_abase ids])++[gid_cbase ids]++gm_body_results f arith ids++
  [gid_cidx ids;gid_a ids;gid_b ids;wf_view syntax;wf_row syntax;wf_column syntax;wf_induction syntax;
   nth 0 (wf_arguments syntax) 0;wf_value syntax;wf_rows syntax;wf_count syntax;wf_zero syntax;wf_one syntax]++
  (if gf_bt f then [gid_bpitch ids] else [])++
  (if gf_batched f then [gid_brows ids;gid_bstride ids;gid_bq ids;gid_bbat ids;gid_binner ids] else [])++
  (if gf_ab f then [gid_ar ids;gid_abat ids]++(if gf_at f then [] else [gid_arp ids])++[gid_astride ids] else [])++
  gm_mask_ids (gm_mask_of syntax) ids++
  (match arith with GtSplitTf32 | GtTf32=>gm_split_constants (gid_split ids) | _=>[] end).
(** The word constants of a rounded body (#433, #581), as in the Conv1d template. *)
Definition gm_split_checkb arith root ids :=
  match arith with
  | GtSplitTf32 | GtTf32=>let sp:=gid_split ids in
    tc_constant_is root (gs_mag sp) (Integer W32) 2147483647 &&
    tc_constant_is root (gs_inf sp) (Integer W32) 2139095040 &&
    tc_constant_is root (gs_half sp) (Integer W32) 4096 &&
    tc_constant_is root (gs_keep sp) (Integer W32) 4294959104 &&
    tc_constant_is root (gs_nan sp) (Integer W32) 2143289344
  | _=>true end.

(** The batch constants: present and positive rows per batch exactly when
    batched; a batched A (#425, transposed #457) only in a batched form. *)
Definition gm_astride_checkb f root ids d :=
  if gf_ab f then tc_constant_is root (gid_astride ids) Index (tc_fast_z (gmd_astride d))
  else Nat.eqb (gmd_astride d) 0.
Definition gm_batch_checkb f root ids d :=
  (if gf_batched f then tc_constant_is root (gid_brows ids) Index (tc_fast_z (gmd_brows d)) &&
    tc_constant_is root (gid_bstride ids) Index (tc_fast_z (gmd_bstride d)) && (0<?gmd_brows d)
  else Nat.eqb (gmd_brows d) 0 && Nat.eqb (gmd_bstride d) 0 && negb (gf_ab f)) && gm_astride_checkb f root ids d.
Definition gm_bpitch_checkb f root ids d :=
  if gf_bt f then tc_constant_is root (gid_bpitch ids) Index (tc_fast_z (gmd_bpitch d)) else Nat.eqb (gmd_bpitch d) 0.

Definition gm_source_checkb f arith syntax ids d :=
  let root:=wf_root syntax in
  tc_instructions_equalb (map tc_erase (wf_body syntax)) (gm_body_template f arith syntax ids) &&
  tc_instructions_equalb (map tc_erase (wf_row_prefix syntax)) (gm_row_template f syntax ids) &&
  tc_instructions_equalb (wf_column_prefix syntax) [] &&
  tc_instructions_equalb (map tc_erase (wf_tail syntax)) (gm_tail_template (gm_mask_of syntax) syntax ids) &&
  Nat.eqb (wf_index syntax) (gid_cidx ids) &&
  tc_nat_listb (wf_arguments syntax) [nth 0 (wf_arguments syntax) 0] &&
  tc_nat_listb (wf_yields syntax) [gid_next ids] &&
  tc_nat_listb (wf_results syntax) [gm_fold_result (gm_mask_of syntax) syntax ids] &&
  (match wf_types syntax with [FloatingType Binary32]=>true | _=>false end) &&
  (match wf_initial syntax with [init]=>tc_root_float_zero root init | _=>false end) &&
  tc_constant_is root (wf_zero syntax) Index 0 && tc_constant_is root (wf_one syntax) Index 1 &&
  tc_constant_is root (gid_pitch ids) Index (tc_fast_z (gmd_pitch d)) &&
  tc_constant_is root (gid_columns ids) Index (tc_fast_z (gmd_columns d)) &&
  gm_bpitch_checkb f root ids d && gm_batch_checkb f root ids d && gm_split_checkb arith root ids &&
  Nat.eqb (wf_columns syntax) (gid_columns ids) &&
  (0<?gmd_columns d) &&
  tc_distinctb (gm_checked_ids f arith syntax ids) &&
  tc_root_constantsb root.
