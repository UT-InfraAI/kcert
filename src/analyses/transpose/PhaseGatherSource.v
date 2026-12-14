(** Recognition of the decoded phase_krsc_source loop, before loop.parallelize.
    SSA names and constant sharing are immaterial. Every load address is
    reconstructed from its operands and compared with the requested phase. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Strings.String Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics RuntimeBinding StructuredIR.
From Kcert.Analyses.mapping Require Import SerialElementwiseForm.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.transpose Require Import PhaseGatherIndex TransposeSource.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

Definition pg_table := nat -> option pg_expr.
Definition pg_set (t:pg_table) id e : pg_table :=
  fun key => if Nat.eqb key id then Some e else t key.

Definition pg_initial root iv : pg_table := pg_set (fun id =>
  match tc_root_constant root id Index with
  | Some z => if (0 <=? z) && (z <? scalar_half Index64 Index) then Some (PgConst z) else None
  | None => None end) iv PgIndex.

Definition pg_binary op x y := match op with
  | Add => Some (PgAdd x y) | Mul => Some (PgMul x y)
  | DivU => match y with PgConst d => if 0 <? d then Some (PgDiv x d) else None | _ => None end
  | RemU => match y with PgConst d => if 0 <? d then Some (PgRem x d) else None | _ => None end
  | _ => None end.

Definition pg_index_step last (t:pg_table) ins := match ins with
  | ScalarInstruction id op [a;b] =>
    match scalar_instruction op, scalar_result op, t a, t b with
    | Binary code, Index, Some x, Some y =>
      match pg_binary code x y with Some e =>
        if pg_bound last e <? scalar_half Index64 Index then Some (pg_set t id e) else None
      | None => None end
    | _,_,_,_ => None end
  | _ => None end.

Fixpoint pg_indices last t ins := match ins with
  | [] => Some t
  | head::tail => match pg_index_step last t head with
                  | Some next => pg_indices last next tail | None => None end end.

Fixpoint pg_split (n:nat) body := match n,body with
  | S m,RegionDo ins tail => let '(prefix,rest) := pg_split m tail in (ins::prefix,rest)
  | _,_ => ([],body) end.
Lemma pg_split_sound : forall n body, body=fold_right RegionDo (snd (pg_split n body)) (fst (pg_split n body)).
Proof.
  induction n; intros [kind args|ins body]; try reflexivity. cbn [pg_split].
  specialize (IHn body); destruct (pg_split n body); cbn in *; congruence.
Qed.

Definition pg_at (ins:list structured_instruction) n := nth n ins (UnsupportedInstruction EmptyString).
(** Only the five constant fields of the existing RNA template are read. *)
Definition pg_rna_ids ins :=
  {| tid_mag:=tc_operand (pg_at ins 2) 1; tid_inf:=tc_operand (pg_at ins 3) 1;
     tid_half:=tc_operand (pg_at ins 4) 1; tid_keep:=tc_operand (pg_at ins 5) 1;
     tid_nan:=tc_operand (pg_at ins 6) 1;
     tid_oc:=0;tid_len:=0;tid_bstride:=0;tid_lout:=0;tid_terms:=0;tid_kw:=0;tid_input:=0;tid_weight:=0;
     tid_batch:=0;tid_channel:=0;tid_base:=0;tid_wbase:=0;tid_obase:=0;tid_ic:=0;tid_tap:=0;tid_rowv:=0;
     tid_col:=0;tid_local:=0;tid_addr:=0;tid_x:=0;tid_widx:=0;tid_w:=0;tid_wb:=0;tid_wm:=0;tid_wn:=0;
     tid_wa:=0;tid_wk:=0;tid_ws:=0;tid_wr:=0;tid_xb:=0;tid_xm:=0;tid_xn:=0;tid_xa:=0;tid_xk:=0;
     tid_xs:=0;tid_xr:=0;tid_next:=0;tid_outidx:=0 |}%nat.
Definition pg_chunk_template ids input addr output iv (r:nat->nat) :=
  [LoadInstruction (r 0%nat) input [addr]] ++
  tc_rna_template ids (r 0%nat) (r 1%nat) (r 2%nat) (r 3%nat) (r 4%nat) (r 5%nat) (r 6%nat) (r 7%nat) ++
  [StoreInstruction output (r 7%nat) [iv]].

Definition pg_copy_template input addr output iv result :=
  [LoadInstruction result input [addr]; StoreInstruction output result [iv]].
Definition pg_chunk_size g := if pg_rounded g then 9%nat else 2%nat.

Definition pg_chunk_ok root g p input output iv (t:pg_table) ins :=
  let addr := tc_operand (pg_at ins 0) 0 in let ids := pg_rna_ids ins in
  match t addr with
  | Some e => if pg_expr_eq_dec e (pg_address_expr g p) then
    if pg_rounded g then tt_rna_constantsb root ids &&
    tc_instructions_equalb (map tc_erase ins)
      (pg_chunk_template ids input addr output iv (fun j=>tc_result (pg_at ins j)))
    else tc_instructions_equalb (map tc_erase ins)
      (pg_copy_template input addr output iv (tc_result (pg_at ins 0)))
    else false
  | None => false end.

Fixpoint pg_groups_ok root g n iv input (group:list (nat*pg_phase)) first t body :=
  match group with
  | [] => match body with RegionEnd YieldExit [] => true | _ => false end
  | (output,p)::tail =>
    let '(prefix,after) := pg_split (pg_index_ops first p) body in
    let '(chunk,rest) := pg_split (pg_chunk_size g) after in
    match pg_indices (n-1) t prefix with
    | Some next => pg_phase_validb g n p && pg_chunk_ok root g p input output iv next chunk &&
                   pg_groups_ok root g n iv input tail false next rest
    | None => false end end.

Definition pg_source_check g input group kernel :=
  match describe_serial_elementwise kernel,group with
  | Some d,(_,p)::_ =>
    let root:=elementwise_prefix d in let n:=pg_count g p in let iv:=elementwise_induction d in
    (0 <? n) && (n <? scalar_half Index64 Index) && tc_root_constantsb root &&
    tc_constant_is root (elementwise_lower d) Index 0 &&
    tc_constant_is root (elementwise_step d) Index 1 &&
    (match pg_upper_parameter g with
     | Some id => Nat.eqb (elementwise_upper d) id
     | None => tc_constant_is root (elementwise_upper d) Index n end) &&
    pg_groups_ok root g n iv input group true (pg_initial root iv) (elementwise_body d)
  | _,_ => false end.

Lemma pg_groups_valid : forall group root g n iv input first t body, pg_groups_ok root g n iv input group first t body=true ->
  forall id p, In (id,p) group -> pg_phase_validb g n p=true.
Proof.
  induction group as [|[output phase] tail IH];intros * Checked id p Member;[contradiction|].
  cbn [pg_groups_ok] in Checked.
  destruct (pg_split (pg_index_ops first phase) body) as [prefix after].
  destruct (pg_split (pg_chunk_size g) after) as [chunk rest].
  destruct (pg_indices (n-1) t prefix);[|discriminate].
  apply andb_true_iff in Checked as [Head Tail];apply andb_true_iff in Head as [Valid _].
  destruct Member as [Eq|There];[injection Eq as <- <-;exact Valid|eapply IH;eassumption].
Qed.

Lemma pg_checked_index_range : forall g input output first tail kernel id p i,
  pg_source_check g input ((output,first)::tail) kernel=true ->
  In (id,p) ((output,first)::tail) -> 0<=i<pg_count g first ->
  0<=pg_source_index g p i<pg_input_words g.
Proof.
  intros * Checked Member Range;unfold pg_source_check in Checked.
  destruct (describe_serial_elementwise kernel);[|discriminate].
  apply andb_true_iff in Checked as [_ Checked].
  eapply pg_source_index_range;[eapply pg_groups_valid;[exact Checked|exact Member]|exact Range].
Qed.
