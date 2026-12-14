(** Source check for a proposal to visit the columns of a strided reduction
    leaf in increasing source order. The checked scalar word program
    sits between a load from the producer and the carried FP32 add. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes RuntimeBinding StructuredIR
  FloatingBits FloatingValue FloatingOps.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.epilogue Require Import ScalarEpilogue ScalarEpilogueWord.
Import ListNotations.
Open Scope nat_scope.

Record sr_leaf := {
  sr_syntax:warp_fold_syntax;
  sr_input:nat;
  sr_dot:nat;
  sr_index:nat;
  sr_column:option nat;
  sr_instructions:list structured_instruction;
  sr_value:nat
}.

Definition sr_mul root instruction x scale :=
  match instruction with
  | ScalarInstruction result _ [_;factor] =>
    tc_instructions_equalb [tc_erase instruction] [ScalarInstruction result (tc_index_op Mul) [x;factor]] &&
    tc_constant_is root factor Index (tc_fast_z scale)
  | _=>false end.

Definition sr_add instruction x y :=
  tc_instructions_equalb [tc_erase instruction] [ScalarInstruction (tc_result instruction) (tc_index_op Add) [x;y]].

(** The scalar evaluator's supplied index is the unreduced GEMM column.
    Other memref reads must use that exact modulo-derived source index. *)
Definition sr_scalar_instructionb column instruction := match instruction with
  | LoadInstruction _ _ [index] => match column with Some c=>Nat.eqb index c | None=>false end
  | FloatingInstruction _ (FloatSoftwareUnary _) _=>false
  | FloatingInstruction _ (FloatHardwareUnary _) _
  | FloatingInstruction _ (FloatHardwareBinary _) _=>false
  | FloatingInstruction _ _ _=>true
  | _=>false end.

Definition sr_scalar_check syntax input dot column value instructions :=
  (Nat.eqb value dot || tc_wf_inb value (ep_tail_results instructions)) &&
  forallb (sr_scalar_instructionb column) instructions &&
  (match ep_tail_scope (wf_root syntax) 0 0
      (match column with Some c=>[c] | None=>[] end)
      {|eps_floats:=[dot];eps_conditions:=[];eps_indices:=[]|} instructions with
  | Some scope=>ep_floatb (wf_root syntax) scope value
  | None=>false end) &&
  negb (tc_wf_inb input (ep_tail_views instructions)) &&
  negb (tc_wf_inb (wf_view syntax) (ep_tail_views instructions)).

Definition sr_decode_body width syntax input address dot carry body : option sr_leaf :=
  let root:=wf_root syntax in
  let '(column,rest):=match body with
  | (ScalarInstruction id _ [_;divisor] as op)::tail =>
    if tc_instructions_equalb [tc_erase op] [ScalarInstruction id (tc_index_op RemU) [address;divisor]] &&
       tc_constant_is root divisor Index (tc_fast_z width)
    then (Some id,tail) else (None,body)
  | _=>(None,body) end in
  match rev rest,wf_yields syntax with
  | FloatingInstruction next (FloatBinary Binary32 NearestEven ComputeAdd) [old;value]::rev_leaf,[result] =>
    let instructions:=rev rev_leaf in
    if Nat.eqb next result && Nat.eqb old carry &&
       sr_scalar_check syntax input dot column value instructions
    then Some {|sr_syntax:=syntax;sr_input:=input;sr_dot:=dot;sr_index:=address;
                sr_column:=column;sr_instructions:=instructions;sr_value:=value|}
    else None
  | _,_=>None end.

Definition sr_check_syntax (width leaves:nat) (steps:list nat) syntax :=
  let root:=wf_root syntax in
  match wf_row_prefix syntax,wf_column_prefix syntax,wf_body syntax,wf_tail syntax,
        wf_arguments syntax,wf_initial syntax,wf_results syntax,wf_types syntax with
  | [base;outbase],[offset;first],koffset::element::LoadInstruction dot input [address]::body,[out],
    [carry],[seed],[sum],[FloatingType Binary32] =>
    if tc_root_constantsb root && tc_constant_is root (wf_zero syntax) Index 0%Z &&
       tc_constant_is root (wf_one syntax) Index 1%Z &&
       tc_constant_is root (wf_columns syntax) Index (tc_fast_z leaves) &&
       tc_constant_is root (wf_count syntax) Index (tc_fast_z (length steps)) &&
       tc_root_float_zero root seed &&
       sr_mul root base (wf_row syntax) width && sr_mul root outbase (wf_row syntax) leaves &&
       sr_mul root offset (wf_column syntax) 1 && sr_add first (tc_result base) (tc_result offset) &&
       sr_mul root koffset (wf_induction syntax) leaves &&
       sr_add element (tc_result first) (tc_result koffset) &&
       Nat.eqb address (tc_result element) &&
       sr_add out (tc_result outbase) (wf_column syntax) &&
       Nat.eqb (wf_index syntax) (tc_result out) && Nat.eqb (wf_value syntax) sum &&
       negb (Nat.eqb input (wf_view syntax))
    then sr_decode_body width syntax input address dot carry body else None
  | _,_,_,_,_,_,_,_=>None end.

Definition sr_proposalb (width leaves:nat) (steps:list nat) :=
  (0<?leaves) && Nat.eqb (leaves mod 128) 0 &&
  (2<=?length steps) && (length steps<=?32) &&
  Nat.eqb width (leaves*length steps) &&
  tc_nat_listb steps (seq 0 (length steps)).

Definition sr_decode width leaves steps body :=
  if sr_proposalb width leaves steps then
    match wf_describe body with Some syntax=>sr_check_syntax width leaves steps syntax | None=>None end
  else None.

Lemma sr_proposal_order : forall width leaves steps,sr_proposalb width leaves steps=true ->
  steps=seq 0 (length steps) /\ width=leaves*length steps /\
  0<leaves /\ leaves mod 128=0 /\ 2<=length steps<=32.
Proof.
  intros width leaves steps Check. unfold sr_proposalb in Check.
  repeat rewrite andb_true_iff in Check.
  destruct Check as [[[[[Positive Tile] Min] Max] Complete] Order].
  unfold tc_nat_listb in Order. destruct (list_eq_dec Nat.eq_dec steps (seq 0 (length steps)));try discriminate.
  rewrite Nat.ltb_lt in Positive. apply Nat.eqb_eq in Tile,Complete. apply Nat.leb_le in Min,Max.
  repeat split;assumption.
Qed.

Lemma sr_leaf_column : forall width leaves steps trip j,
  sr_proposalb width leaves steps=true -> trip<length steps -> j<leaves ->
  j+trip*leaves<width /\ (j+trip*leaves) mod width=j+trip*leaves.
Proof.
  intros width leaves steps trip j Check Trip Index.
  destruct (sr_proposal_order _ _ _ Check) as [_ [-> _]].
  assert (j+trip*leaves<leaves*length steps) by nia.
  split;[assumption|apply Nat.mod_small;assumption].
Qed.

Definition sr_scalar_word hw (leaf:sr_leaf) load column dot :=
  let root:=ep_root_environment (wf_root (sr_syntax leaf)) in
  let env:=match sr_column leaf with Some id=>ep_update root id (ep_index_binding column) | None=>root end in
  match ep_run hw load column (ep_update env (sr_dot leaf) (ep_word_binding dot)) (sr_instructions leaf) with
  | Some result=>match result (sr_value leaf) with Some (FloatingBinding (FloatBits Binary32 word))=>word | _=>dot end
  | None=>dot end.

From Kcert.Analyses.warpfold Require Import WarpFoldValues.
Local Open Scope nat_scope.

(** The fused publisher holds one carry per lane/output register. For each
    proposed trip it applies precisely one nearest-even add, even at trip 0.
    The source trace is addressed by the original flattened input view. *)
Definition sr_source_fold hw leaf load matrix width leaves row column count :=
  fold_left (fun carry k=>
    let index:=row*width+column+k*leaves in
    warp_fold_add carry (sr_scalar_word hw leaf load (index mod width) (matrix index)))
    (seq 0 count) 0%Z.
Definition sr_schedule_fold hw leaf load matrix width leaves row column (order:list nat) :=
  fold_left (fun carry k=>
    let source_column:=column+k*leaves in
    warp_fold_add carry (sr_scalar_word hw leaf load source_column (matrix (row*width+source_column))))
    order 0%Z.

Theorem sr_schedule_preserves_source_fold : forall hw leaf load matrix width leaves row column order,
  sr_proposalb width leaves order=true -> column<leaves ->
  sr_schedule_fold hw leaf load matrix width leaves row column order=
  sr_source_fold hw leaf load matrix width leaves row column (length order).
Proof.
  intros hw leaf load matrix width leaves row column order Check Live.
  destruct (sr_proposal_order _ _ _ Check) as [Order [Wide [Nonempty [_ Count]]]].
  unfold sr_schedule_fold,sr_source_fold.
  assert (Same:forall n items seed,
    Forall (fun k=>k<length order) items ->
    fold_left (fun carry k=>let c:=column+k*leaves in
      warp_fold_add carry (sr_scalar_word hw leaf load c (matrix (n*width+c)))) items seed=
    fold_left (fun carry k=>let index:=n*width+column+k*leaves in
      warp_fold_add carry (sr_scalar_word hw leaf load (index mod width) (matrix index))) items seed).
  { intros n items;induction items as [|head rest IH];intros seed Bound;[reflexivity|].
    pose proof (Forall_inv Bound) as Head.
    pose proof (Forall_inv_tail Bound) as Tail.
    cbn [fold_left].
    pose proof (proj1 (sr_leaf_column _ _ _ _ _ Check Head Live)) as Fits.
    replace (n*width+column+head*leaves) with (column+head*leaves+n*width) by lia.
    rewrite Nat.Div0.mod_add,Nat.mod_small by assumption.
    replace (column+head*leaves+n*width) with (n*width+(column+head*leaves)) by lia.
    apply IH;assumption. }
  rewrite Order at 1. apply Same.
  apply Forall_forall;intros k Member;apply in_seq in Member;lia.
Qed.

(** One tile-owner pair for each consecutive 128 columns of the leaf.
    A trip changes the GEMM column, while retaining this owner. *)
Theorem sr_leaf_tiles_cover : forall leaves column,
  leaves mod 128=0 -> column<leaves ->
  exists tile local,tile<leaves/128 /\ local<128 /\ column=tile*128+local.
Proof.
  intros leaves column Packed Live. exists (column/128),(column mod 128).
  pose proof (Nat.div_mod leaves 128 ltac:(lia)) as Capacity;rewrite Packed in Capacity.
  split;[apply Nat.Div0.div_lt_upper_bound;lia|].
  split;[apply Nat.mod_upper_bound;lia|].
  pose proof (Nat.div_mod column 128 ltac:(lia));lia.
Qed.

From Kcert.Analyses.execution Require Import StructuredEquality.

Theorem sr_decoded_source : forall width leaves order body leaf,
  sr_decode width leaves order body=Some leaf ->
  sr_proposalb width leaves order=true /\
  exists syntax,body=wf_kernel syntax /\ sr_check_syntax width leaves order syntax=Some leaf.
Proof.
  intros width leaves order body leaf Checked;unfold sr_decode in Checked.
  destruct (sr_proposalb width leaves order) eqn:Order;[|discriminate].
  destruct (wf_describe body) as [syntax|] eqn:Described;[|discriminate].
  split;[reflexivity|]. exists syntax;split;[|exact Checked].
  unfold wf_describe in Described.
  destruct (wf_parse body) as [parsed|];[|discriminate].
  destruct (structured_region_equalb body (wf_kernel parsed)) eqn:Reconstructed;[|discriminate].
  injection Described as <-. now apply structured_region_equalb_spec.
Qed.

Theorem sr_term_partition : forall width leaves order input_column,
  sr_proposalb width leaves order=true -> input_column<width ->
  exists leaf step,leaf<leaves /\ step<length order /\ input_column=leaf+step*leaves.
Proof.
  intros width leaves order input_column Check Column.
  destruct (sr_proposal_order _ _ _ Check) as [_ [Width [Nonempty _]]].
  exists (input_column mod leaves),(input_column/leaves).
  split;[apply Nat.mod_upper_bound;lia|].
  split;[apply Nat.Div0.div_lt_upper_bound;nia|].
  pose proof (Nat.div_mod input_column leaves ltac:(lia));nia.
Qed.

Lemma sr_tile_source_extent : forall width leaves order step tile,
  sr_proposalb width leaves order=true -> step<length order -> tile<leaves/128 ->
  tile*128+128<=leaves /\ tile*128+step*leaves+128<=width.
Proof.
  intros width leaves order step tile Check Trip Tile.
  destruct (sr_proposal_order _ _ _ Check) as [_ [Width [_ [Packed _]]]].
  pose proof (Nat.div_mod leaves 128 ltac:(lia)) as Capacity.
  rewrite Packed in Capacity.
  assert (Within:tile*128+128<=leaves) by lia.
  split;[exact Within|nia].
Qed.
