(** * Trainium 2D SBUF & PSUM Tile Lifecycle Specification.
    Pure executable checker for 2D axis-aligned [SBUF] allocation disjointness,
    [PSUM] bank overwrite/accumulate/drain state transitions, end-of-trace PSUM
    drain completeness, bank-rotation anti-stall, and stage alternation.
    Pure definitions only; proofs live in [Kcert.Analyses.trainium.TrnLifecycleTheory]. *)

From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat.
From Kcert.Spec.target Require Import TrnScratchpad.
Import ListNotations.
Open Scope Z_scope.

Definition sbuf_rect_disjointb (r1 r2 : trn_sbuf_rect) : bool :=
  (sbuf_p_start r1 + sbuf_p_len r1 <=? sbuf_p_start r2) ||
  (sbuf_p_start r2 + sbuf_p_len r2 <=? sbuf_p_start r1) ||
  (sbuf_f_byte_start r1 + sbuf_f_byte_len r1 <=? sbuf_f_byte_start r2) ||
  (sbuf_f_byte_start r2 + sbuf_f_byte_len r2 <=? sbuf_f_byte_start r1).

Inductive trn_psum_bank_state : Type :=
| PsumEmpty
| PsumValid (k_acc : nat).

Inductive trn_lifecycle_op : Type :=
| OpSbufAlloc (id : nat) (r : trn_sbuf_rect) (zeroed : bool)
| OpSbufZero (id : nat)
| OpSbufFree (id : nat)
| OpPsumOverwrite (b : Z)
| OpPsumAccum (b : Z)
| OpPsumDrain (b : Z) (eng : trn_engine) (op : trn_port_op).

Record trn_lifecycle_state : Type := {
  tls_sbuf_live : list (nat * trn_sbuf_rect * bool);
  tls_psum_banks : Z -> trn_psum_bank_state;
  tls_last_psum_bank : option Z
}.

Definition trn_lifecycle_init : trn_lifecycle_state :=
  {| tls_sbuf_live := [];
     tls_psum_banks := fun _ => PsumEmpty;
     tls_last_psum_bank := None |}.

Definition sbuf_id_liveb (id : nat) (live : list (nat * trn_sbuf_rect * bool)) : bool :=
  existsb (fun entry => match entry with (i, _, _) => Nat.eqb i id end) live.

Definition sbuf_disjoint_allb (r : trn_sbuf_rect) (live : list (nat * trn_sbuf_rect * bool)) : bool :=
  forallb (fun entry => match entry with (_, r', _) => sbuf_rect_disjointb r r' end) live.

Definition sbuf_mark_zeroed (id : nat) (live : list (nat * trn_sbuf_rect * bool)) :=
  map (fun entry => match entry with (i, r, z) => (i, r, if Nat.eqb i id then true else z) end) live.

Definition sbuf_remove_id (id : nat) (live : list (nat * trn_sbuf_rect * bool)) :=
  filter (fun entry => match entry with (i, _, _) => negb (Nat.eqb i id) end) live.

Definition psum_bank_update (banks : Z -> trn_psum_bank_state) (b : Z) (v : trn_psum_bank_state) :=
  fun b' => if Z.eqb b' b then v else banks b'.

Definition trn_op_reads_psumb (pop : trn_port_op) : bool :=
  match pop with
  | TrnOpTensorCopy => true
  | TrnOpTensorScalar src _ | TrnOpTensorReduce src _ | TrnOpActivation src _ =>
      trn_mem_is_psumb src
  | TrnOpTensorTensor src1 src2 _ =>
      trn_mem_is_psumb src1 || trn_mem_is_psumb src2
  | TrnOpDmaLoad | TrnOpDmaStore | TrnOpMatmul | TrnOpTranspose _ | TrnOpMemset => false
  end.

Definition trn_lifecycle_stepb (gen : trn_nc_gen) (sbuf_part_bytes : Z)
    (st : trn_lifecycle_state) (op : trn_lifecycle_op) : option trn_lifecycle_state :=
  match op with
  | OpSbufAlloc id r zeroed =>
      if trn_sbuf_rect_validb sbuf_part_bytes r &&
         negb (sbuf_id_liveb id (tls_sbuf_live st)) &&
         sbuf_disjoint_allb r (tls_sbuf_live st) then
        Some {| tls_sbuf_live := (id, r, zeroed) :: tls_sbuf_live st;
                tls_psum_banks := tls_psum_banks st;
                tls_last_psum_bank := tls_last_psum_bank st |}
      else None
  | OpSbufZero id =>
      if sbuf_id_liveb id (tls_sbuf_live st) then
        Some {| tls_sbuf_live := sbuf_mark_zeroed id (tls_sbuf_live st);
                tls_psum_banks := tls_psum_banks st;
                tls_last_psum_bank := tls_last_psum_bank st |}
      else None
  | OpSbufFree id =>
      if sbuf_id_liveb id (tls_sbuf_live st) then
        Some {| tls_sbuf_live := sbuf_remove_id id (tls_sbuf_live st);
                tls_psum_banks := tls_psum_banks st;
                tls_last_psum_bank := tls_last_psum_bank st |}
      else None
  | OpPsumOverwrite b =>
      if trn_psum_bank_validb b then
        match tls_psum_banks st b with
        | PsumEmpty =>
            Some {| tls_sbuf_live := tls_sbuf_live st;
                    tls_psum_banks := psum_bank_update (tls_psum_banks st) b (PsumValid 1%nat);
                    tls_last_psum_bank := Some b |}
        | PsumValid _ => None
        end
      else None
  | OpPsumAccum b =>
      if trn_psum_bank_validb b then
        match tls_psum_banks st b with
        | PsumValid k =>
            Some {| tls_sbuf_live := tls_sbuf_live st;
                    tls_psum_banks := psum_bank_update (tls_psum_banks st) b (PsumValid (S k));
                    tls_last_psum_bank := Some b |}
        | PsumEmpty => None
        end
      else None
  | OpPsumDrain b eng pop =>
      if trn_psum_bank_validb b && trn_op_reads_psumb pop && trn_port_legalb gen eng pop then
        match tls_psum_banks st b with
        | PsumValid _ =>
            Some {| tls_sbuf_live := tls_sbuf_live st;
                    tls_psum_banks := psum_bank_update (tls_psum_banks st) b PsumEmpty;
                    tls_last_psum_bank := Some b |}
        | PsumEmpty => None
        end
      else None
  end.

Fixpoint trn_lifecycle_run (gen : trn_nc_gen) (sbuf_part_bytes : Z)
    (st : trn_lifecycle_state) (ops : list trn_lifecycle_op) : option trn_lifecycle_state :=
  match ops with
  | [] => Some st
  | op :: rest =>
      match trn_lifecycle_stepb gen sbuf_part_bytes st op with
      | Some st' => trn_lifecycle_run gen sbuf_part_bytes st' rest
      | None => None
      end
  end.

Definition trn_psum_all_emptyb (banks : Z -> trn_psum_bank_state) : bool :=
  forallb (fun b => match banks b with PsumEmpty => true | _ => false end)
    [0; 1; 2; 3; 4; 5; 6; 7].

Definition trn_lifecycle_checkb (gen : trn_nc_gen) (sbuf_part_bytes : Z)
    (st : trn_lifecycle_state) (ops : list trn_lifecycle_op) : bool :=
  match trn_lifecycle_run gen sbuf_part_bytes st ops with
  | Some st' => trn_psum_all_emptyb (tls_psum_banks st')
  | None => false
  end.

Fixpoint trn_bank_rotation_anti_stallb (banks : list Z) : bool :=
  match banks with
  | [] => true
  | [b] => trn_psum_bank_validb b
  | b1 :: ((b2 :: _) as rest) =>
      trn_psum_bank_validb b1 && negb (Z.eqb b1 b2) && trn_bank_rotation_anti_stallb rest
  end.

Fixpoint trn_stage_alternatesb (stages : list Z) : bool :=
  match stages with
  | [] | [_] => true
  | s1 :: ((s2 :: _) as rest) => negb (Z.eqb s1 s2) && trn_stage_alternatesb rest
  end.
