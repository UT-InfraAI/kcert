(** The accepted decoded pre-split split-TF32 GEMM source (#798, part B2).

    root constants (zero, one, Kp, N, LOA, LOB, the five tf32-rna/v1 word constants, +0.0);
    for r < rows {
      abase = r * Kp; cbase = r * N;
      for c < N {
        dot = for k < kact iter_args(acc = +0.0) {
          aidx = abase + k;
          bbase = c * Kp; bidx = bbase + k;
          alidx = aidx + LOA; blidx = bidx + LOB;
          ahv = A[aidx]; alv = A[alidx]; bhv = B[bidx]; blv = B[blidx];
          ah = rna(ahv); al = rna(alv); bh = rna(bhv); bl = rna(blv);
          t1 = fma(al, bh, acc); t2 = fma(ah, bl, t1); next = fma(ah, bh, t2) }
        cidx = cbase + c; C[cidx] = dot } }

    A batched source (L1 #3) has the batched B index of the ordered GEMM
    template (#425): the row prefix starts with [bq = r / RB; bbat = bq * SB]
    and the B index is [bidx = bbat + (c*Kp + k)] ([binner = bbase + k]); so
    row [r] reads the B workspace of batch [r / RB], [SB] words per batch.
    Its rows, and so the A workspace and C, are flattened over the batches.

    [rows] and [kact] are caller scalars; [Kp], [N], [LOA] and [LOB] are
    constants, and one [Kp] value is the pitch of both workspaces (the same
    SSA constant). The workspaces are those the pre-split stage writes
    (bench/problems/kernelbench_tf32_wgmma/presplit.py): A holds the hi plane
    of row [r] at [r*Kp + k] and its lo plane [LOA] words on; B, K-major,
    the same per column [c] with [LOB]. [rna] is the seven-instruction
    [tf32-rna/v1] graph of Tf32SourceTemplate.v; the three FMAs are those of
    the split body (#433) in its order. The row prefix, the A and B index
    parts and the tail are those of the ordered GEMM template
    (GemmSourceTemplate.v) for a row-major A and a transposed B without
    batches or mask ([gps_form]), so this module reuses them through the
    template's identities ([gpi_core]). It proposes the identities and checks
    every instruction exactly (scalar properties are erased). The machine
    meaning is [gps_chain] (spec/machine/PresplitTf32Gemm.v). *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes RuntimeBinding StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import OrderedTileGemm PresplitTf32Gemm.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate.
Import ListNotations.
Open Scope nat_scope.
Open Scope list_scope.

(** The ordered GEMM form of the shared parts: a row-major A, a K-major
    (transposed) B, no batch. *)
Definition gps_bform (batched:bool) : gm_form := {|gf_at:=false;gf_bt:=true;gf_batched:=batched;gf_ab:=false|}.
Definition gps_form : gm_form := gps_bform false.

(** The identities: those of the ordered GEMM template for the shared parts
    ([gid_av] and [gid_bv] are the loaded hi words, [gid_bpitch] is
    [gid_pitch], the split identities name the four roundings and the inner
    FMAs), and the lo plane offsets, indices and words. *)
Record gps_ids := {
  gpi_batched:bool;
  gpi_core:gm_ids;
  gpi_alo:nat;gpi_blo:nat;
  gpi_alidx:nat;gpi_blidx:nat;
  gpi_alv:nat;gpi_blv:nat}.

(** The fold body: 40 instructions, 41 batched. *)
Definition gps_index_template ids :=
  let c:=gpi_core ids in
  [ScalarInstruction (gpi_alidx ids) (tc_index_op Add) [gid_aidx c;gpi_alo ids];
   ScalarInstruction (gpi_blidx ids) (tc_index_op Add) [gid_bidx c;gpi_blo ids]].
Definition gps_loads_template ids :=
  let c:=gpi_core ids in
  [LoadInstruction (gid_av c) (gid_a c) [gid_aidx c];
   LoadInstruction (gpi_alv ids) (gid_a c) [gpi_alidx ids];
   LoadInstruction (gid_bv c) (gid_b c) [gid_bidx c];
   LoadInstruction (gpi_blv ids) (gid_b c) [gpi_blidx ids]].
Definition gps_arith_template syntax ids :=
  let c:=gpi_core ids in let sp:=gid_split c in
  gm_rna_template sp (gid_av c) (gs_ah sp)++gm_rna_template sp (gpi_alv ids) (gs_al sp)++
  gm_rna_template sp (gid_bv c) (gs_bh sp)++gm_rna_template sp (gpi_blv ids) (gs_bl sp)++
  [FloatingInstruction (gs_t1 sp) (FloatFMA Binary32 NearestEven) [gr_r (gs_al sp);gr_r (gs_bh sp);nth 0 (wf_arguments syntax) 0];
   FloatingInstruction (gs_t2 sp) (FloatFMA Binary32 NearestEven) [gr_r (gs_ah sp);gr_r (gs_bl sp);gs_t1 sp];
   FloatingInstruction (gid_next c) (FloatFMA Binary32 NearestEven) [gr_r (gs_ah sp);gr_r (gs_bh sp);gs_t2 sp]].
Definition gps_body_template syntax ids :=
  gm_a_template (gps_bform (gpi_batched ids)) syntax (gpi_core ids)++gm_b_template (gps_bform (gpi_batched ids)) syntax (gpi_core ids)++
  gps_index_template ids++gps_loads_template ids++gps_arith_template syntax ids.

(** Proposal by position: a batched source's row prefix starts with an
    unsigned division ([gm_divu_head]), and its body has one more B index
    instruction ([binner]) before the B index. *)
Definition gps_propose syntax : gps_ids :=
  let body:=wf_body syntax in let row:=wf_row_prefix syntax in
  let batched:=gm_divu_head row in
  let o:=if batched then 1 else 0 in let rb:=if batched then 2 else 0 in
  let at_:=fun position=>nth position body (UnsupportedInstruction EmptyString) in
  let row_at:=fun position=>nth position row (UnsupportedInstruction EmptyString) in
  let sp:={|gs_mag:=tc_operand (at_ (10+o)) 1;gs_inf:=tc_operand (at_ (11+o)) 1;gs_half:=tc_operand (at_ (12+o)) 1;
    gs_keep:=tc_operand (at_ (13+o)) 1;gs_nan:=tc_operand (at_ (14+o)) 1;
    gs_ah:=gm_rna_propose at_ (9+o);gs_ad:=0;gs_al:=gm_rna_propose at_ (16+o);gs_bh:=gm_rna_propose at_ (23+o);gs_bd:=0;
    gs_bl:=gm_rna_propose at_ (30+o);gs_t1:=tc_result (at_ (37+o));gs_t2:=tc_result (at_ (38+o))|} in
  {|gpi_batched:=batched;
    gpi_core:={|gid_pitch:=tc_operand (row_at rb) 1;gid_columns:=tc_operand (row_at (rb+1)) 1;
      gid_a:=tc_view (at_ (5+o));gid_b:=tc_view (at_ (7+o));
      gid_abase:=tc_result (row_at rb);gid_cbase:=tc_result (row_at (rb+1));
      gid_aidx:=tc_result (at_ 0);gid_bbase:=tc_result (at_ 1);gid_bidx:=tc_result (at_ (2+o));
      gid_av:=tc_result (at_ (5+o));gid_bv:=tc_result (at_ (7+o));gid_prod:=0;gid_next:=tc_result (at_ (39+o));
      gid_cidx:=tc_result (nth (List.length (wf_tail syntax)-1) (wf_tail syntax) (UnsupportedInstruction EmptyString));
      gid_bpitch:=tc_operand (at_ 1) 1;
      gid_brows:=if batched then tc_operand (row_at 0) 1 else 0;
      gid_bstride:=if batched then tc_operand (row_at 1) 1 else 0;
      gid_bq:=if batched then tc_result (row_at 0) else 0;
      gid_bbat:=if batched then tc_result (row_at 1) else 0;
      gid_binner:=if batched then tc_result (at_ 2) else 0;
      gid_keep:=0;gid_dot:=0;gid_ar:=0;gid_abat:=0;gid_arp:=0;gid_astride:=0;gid_split:=sp|};
    gpi_alo:=tc_operand (at_ (3+o)) 1;gpi_blo:=tc_operand (at_ (4+o)) 1;
    gpi_alidx:=tc_result (at_ (3+o));gpi_blidx:=tc_result (at_ (4+o));
    gpi_alv:=tc_result (at_ (6+o));gpi_blv:=tc_result (at_ (8+o))|}.

(** The source's constants; a batched source also has [RB > 0] and [SB]. *)
Record gps_dims := {gpd_pitch:nat;gpd_columns:nat;gpd_a_lo:nat;gpd_b_lo:nat;gpd_batch_rows:nat;gpd_batch_stride:nat}.
Definition gps_source_dims syntax ids : option gps_dims :=
  let root:=wf_root syntax in let c:=gpi_core ids in
  match tc_root_constant root (gid_pitch c) Index,tc_root_constant root (gid_columns c) Index,
    tc_root_constant root (gpi_alo ids) Index,tc_root_constant root (gpi_blo ids) Index,
    (if gpi_batched ids then tc_root_constant root (gid_brows c) Index else Some 0%Z),
    (if gpi_batched ids then tc_root_constant root (gid_bstride c) Index else Some 0%Z) with
  | Some pitch,Some columns,Some alo,Some blo,Some rb,Some sb=>
    if (0<=?pitch)%Z && (0<?columns)%Z && (0<=?alo)%Z && (0<=?blo)%Z && (0<=?rb)%Z && (0<=?sb)%Z then
      Some {|gpd_pitch:=Z.to_nat pitch;gpd_columns:=Z.to_nat columns;gpd_a_lo:=Z.to_nat alo;gpd_b_lo:=Z.to_nat blo;
        gpd_batch_rows:=Z.to_nat rb;gpd_batch_stride:=Z.to_nat sb|}
    else None
  | _,_,_,_,_,_=>None end.
(** The machine constants of a checked source with [rows_cap] rows. *)
Definition gps_machine_shape (d:gps_dims) rows_cap : gps_shape :=
  {|gps_rows_cap:=rows_cap;gps_columns:=gpd_columns d;gps_pitch:=gpd_pitch d;gps_a_lo:=gpd_a_lo d;gps_b_lo:=gpd_b_lo d;
    gps_batch_rows:=gpd_batch_rows d;gps_batch_stride:=gpd_batch_stride d|}.

Definition gps_body_results ids :=
  let c:=gpi_core ids in let sp:=gid_split c in
  [gid_aidx c;gid_bbase c;gid_bidx c;gpi_alidx ids;gpi_blidx ids;gid_av c;gpi_alv ids;gid_bv c;gpi_blv ids]++
  (if gpi_batched ids then [gid_binner c] else [])++
  gm_rna_results (gs_ah sp)++gm_rna_results (gs_al sp)++gm_rna_results (gs_bh sp)++gm_rna_results (gs_bl sp)++
  [gs_t1 sp;gs_t2 sp;gid_next c].
Definition gps_checked_ids syntax ids :=
  let c:=gpi_core ids in
  [gid_pitch c;gid_columns c;gpi_alo ids;gpi_blo ids;gid_abase c;gid_cbase c]++gps_body_results ids++
  [gid_cidx c;gid_a c;gid_b c;wf_view syntax;wf_row syntax;wf_column syntax;wf_induction syntax;
   nth 0 (wf_arguments syntax) 0;wf_value syntax;wf_rows syntax;wf_count syntax;wf_zero syntax;wf_one syntax]++
  (if gpi_batched ids then [gid_brows c;gid_bstride c;gid_bq c;gid_bbat c] else [])++
  gm_split_constants (gid_split c).
(** The batch constants: present, with [RB > 0], exactly when batched. *)
Definition gps_batch_checkb root ids d :=
  if gpi_batched ids then
    tc_constant_is root (gid_brows (gpi_core ids)) Index (tc_fast_z (gpd_batch_rows d)) &&
    tc_constant_is root (gid_bstride (gpi_core ids)) Index (tc_fast_z (gpd_batch_stride d)) && (0<?gpd_batch_rows d)
  else Nat.eqb (gpd_batch_rows d) 0 && Nat.eqb (gpd_batch_stride d) 0.

Definition gps_source_checkb syntax ids d :=
  let root:=wf_root syntax in let c:=gpi_core ids in
  tc_instructions_equalb (map tc_erase (wf_body syntax)) (gps_body_template syntax ids) &&
  tc_instructions_equalb (map tc_erase (wf_row_prefix syntax)) (gm_row_template (gps_bform (gpi_batched ids)) syntax c) &&
  tc_instructions_equalb (wf_column_prefix syntax) [] &&
  tc_instructions_equalb (map tc_erase (wf_tail syntax)) (gm_tail_template GtMaskNone syntax c) &&
  Nat.eqb (wf_index syntax) (gid_cidx c) &&
  tc_nat_listb (wf_arguments syntax) [nth 0 (wf_arguments syntax) 0] &&
  tc_nat_listb (wf_yields syntax) [gid_next c] &&
  tc_nat_listb (wf_results syntax) [wf_value syntax] &&
  (match wf_types syntax with [FloatingType Binary32]=>true | _=>false end) &&
  (match wf_initial syntax with [init]=>tc_root_float_zero root init | _=>false end) &&
  tc_constant_is root (wf_zero syntax) Index 0 && tc_constant_is root (wf_one syntax) Index 1 &&
  tc_constant_is root (gid_pitch c) Index (tc_fast_z (gpd_pitch d)) &&
  tc_constant_is root (gid_columns c) Index (tc_fast_z (gpd_columns d)) &&
  tc_constant_is root (gpi_alo ids) Index (tc_fast_z (gpd_a_lo d)) &&
  tc_constant_is root (gpi_blo ids) Index (tc_fast_z (gpd_b_lo d)) &&
  Nat.eqb (gid_bpitch c) (gid_pitch c) &&
  gps_batch_checkb root ids d &&
  gm_split_checkb GtSplitTf32 root c &&
  Nat.eqb (wf_columns syntax) (gid_columns c) &&
  (0<?gpd_columns d) &&
  tc_distinctb (gps_checked_ids syntax ids) &&
  tc_root_constantsb root.

(** ** Structural facts of a checked source *)
Record gps_source_facts syntax ids d : Prop := {
  gpf_body:map tc_erase (wf_body syntax)=gps_body_template syntax ids;
  gpf_row:map tc_erase (wf_row_prefix syntax)=gm_row_template (gps_bform (gpi_batched ids)) syntax (gpi_core ids);
  gpf_column:wf_column_prefix syntax=[];
  gpf_tail:map tc_erase (wf_tail syntax)=gm_tail_template GtMaskNone syntax (gpi_core ids);
  gpf_index:wf_index syntax=gid_cidx (gpi_core ids);
  gpf_arguments:wf_arguments syntax=[nth 0 (wf_arguments syntax) 0];
  gpf_yields:wf_yields syntax=[gid_next (gpi_core ids)];
  gpf_results:wf_results syntax=[wf_value syntax];
  gpf_types:wf_types syntax=[FloatingType Binary32];
  gpf_initial:exists init,wf_initial syntax=[init] /\ tc_root_float_zero (wf_root syntax) init=true;
  gpf_zero:tc_constant_is (wf_root syntax) (wf_zero syntax) Index 0=true;
  gpf_one:tc_constant_is (wf_root syntax) (wf_one syntax) Index 1=true;
  gpf_pitch:tc_constant_is (wf_root syntax) (gid_pitch (gpi_core ids)) Index (Z.of_nat (gpd_pitch d))=true;
  gpf_columns_constant:tc_constant_is (wf_root syntax) (gid_columns (gpi_core ids)) Index (Z.of_nat (gpd_columns d))=true;
  gpf_a_lo:tc_constant_is (wf_root syntax) (gpi_alo ids) Index (Z.of_nat (gpd_a_lo d))=true;
  gpf_b_lo:tc_constant_is (wf_root syntax) (gpi_blo ids) Index (Z.of_nat (gpd_b_lo d))=true;
  gpf_bpitch:gid_bpitch (gpi_core ids)=gid_pitch (gpi_core ids);
  gpf_batch:if gpi_batched ids then
      tc_constant_is (wf_root syntax) (gid_brows (gpi_core ids)) Index (Z.of_nat (gpd_batch_rows d))=true /\
      tc_constant_is (wf_root syntax) (gid_bstride (gpi_core ids)) Index (Z.of_nat (gpd_batch_stride d))=true /\
      0<gpd_batch_rows d
    else gpd_batch_rows d=0 /\ gpd_batch_stride d=0;
  gpf_split:gm_split_checkb GtSplitTf32 (wf_root syntax) (gpi_core ids)=true;
  gpf_columns:wf_columns syntax=gid_columns (gpi_core ids);
  gpf_columns_positive:0<gpd_columns d;
  gpf_distinct:tc_distinctb (gps_checked_ids syntax ids)=true;
  gpf_root:tc_root_constantsb (wf_root syntax)=true}.

Theorem gps_source_checkb_sound : forall syntax ids d,gps_source_checkb syntax ids d=true -> gps_source_facts syntax ids d.
Proof.
  intros syntax ids d Checked;unfold gps_source_checkb in Checked;rewrite !tc_fast_z_spec in Checked.
  repeat rewrite Bool.andb_true_iff in Checked.
  destruct Checked as [[[[[[[[[[[[[[[[[[[[[[Body Row] Column] Tail] Index] Arguments] Yields] Results] Types] Initial]
    Zero] One] Pitch] Columns] ALo] BLo] BPitch] Batch] Split] ColumnsId] ColumnsPositive] Distinct] Root].
  apply tc_instructions_equalb_spec in Body,Row,Column,Tail.
  unfold tc_nat_listb in Arguments,Yields,Results.
  destruct (list_eq_dec Nat.eq_dec _ _) as [A|];[|discriminate].
  destruct (list_eq_dec Nat.eq_dec (wf_yields syntax) _) as [Y|];[|discriminate].
  destruct (list_eq_dec Nat.eq_dec (wf_results syntax) _) as [Rs|];[|discriminate].
  apply Nat.eqb_eq in Index,ColumnsId,BPitch;apply Nat.ltb_lt in ColumnsPositive.
  constructor;try assumption.
  - destruct (wf_types syntax) as [|ty [|]];try discriminate;destruct ty;try discriminate;
    match goal with f:floating_format |- _=>destruct f end;try discriminate;reflexivity.
  - destruct (wf_initial syntax) as [|init [|]];try discriminate;exists init;split;[reflexivity|exact Initial].
  - unfold gps_batch_checkb in Batch;rewrite ?tc_fast_z_spec in Batch;destruct (gpi_batched ids);repeat rewrite Bool.andb_true_iff in Batch.
    + destruct Batch as [[R S] P];apply Nat.ltb_lt in P;repeat split;assumption.
    + destruct Batch as [R S];apply Nat.eqb_eq in R,S;split;assumption.
Qed.

(** The pre-split fold body has 40 instructions (41 batched); an ordered GEMM
    fold body of GemmSourceTemplate.v of a row-major A has at most 39 (the
    batched split body), so no source satisfies both templates. *)
Lemma gps_body_length : forall syntax ids,
  List.length (gps_body_template syntax ids)=40+(if gpi_batched ids then 1 else 0).
Proof. intros syntax ids;unfold gps_body_template;destruct (gpi_batched ids);reflexivity. Qed.
