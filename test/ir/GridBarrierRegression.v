(** The printed grid barrier is byte for byte the text that the November 2026 A100 and GH200 runs validated. *)
From Stdlib Require Import Lists.List Strings.String.
From Kcert.Emit Require Import GridBarrierPrinter.
Open Scope string_scope.

(** test/native/check_a100_grid_barrier.py reads this literal. *)
Definition grid_barrier_asm :=
  "{ .reg .pred %kgp, %kgq; .reg .u32 %kgt, %kgb, %kgn, %kgi, %kgo, %kgc; " ++
  "bar.sync 0; mov.u32 %kgt, %tid.x; setp.ne.u32 %kgp, %kgt, 0; @%kgp bra KGRID_DONE; " ++
  "mov.u32 %kgb, %ctaid.x; mov.u32 %kgn, %nctaid.x; setp.eq.u32 %kgq, %kgb, 0; " ++
  "sub.u32 %kgi, 0x80000001, %kgn; selp.u32 %kgi, %kgi, 1, %kgq; " ++
  "atom.add.release.gpu.global.u32 %kgo, [$0], %kgi; " ++
  "KGRID_WAIT: ld.acquire.gpu.global.u32 %kgc, [$0]; xor.b32 %kgc, %kgc, %kgo; and.b32 %kgc, %kgc, 0x80000000; " ++
  "setp.eq.u32 %kgq, %kgc, 0; @%kgq bra KGRID_WAIT; " ++
  "KGRID_DONE: bar.sync 0; }".

Example printed_is_validated_text : GridBarrierPrinter.grid_barrier_asm = grid_barrier_asm.
Proof. vm_compute. reflexivity. Qed.

(** ** Malformed barriers *)
From Stdlib Require Import ZArith.ZArith NArith.NArith Lia.
From Kcert.Spec.ir Require Import NormalizedPrimitive NormalizedStructured.
From Kcert.Spec.target Require Import GridBarrierTerm.
From Kcert.Analyses Require Import grid.GridBarrierProtocol.
From Kcert.Forms.rnn_persistent Require Import RnnNormalized.
Import ListNotations.

(** The printer refuses a grid barrier that has a region, and accepts the plain one. *)
Example malformed_barrier_refused :
  grid_print_instruction (NormalizedPrimitiveInstruction (nprim "kcert.grid_barrier" [] [] [] 1 4%N)) = None.
Proof. vm_compute. reflexivity. Qed.
Example barrier_printed :
  grid_print_instruction (NormalizedPrimitiveInstruction (nprim "kcert.grid_barrier" [] [] [] 0 4%N)) = Some grid_barrier_text.
Proof. vm_compute. reflexivity. Qed.

(** Without the branch back to the wait loop, block 0 leaves round 1 before block 1 has entered it: the safety
    statement is false for that program. *)
Definition no_wait_term := (firstn 14 grid_barrier_term ++ skipn 15 grid_barrier_term)%list.
Definition start := mk_gb_state 0 (fun _ _ => mk_gb_thread 15 (fun _ => 0%Z) (fun _ => false) 0).
(** One step of the only thread of block 0. *)
Definition step_alone program (s : gb_state) : gb_state :=
  let x := gb_threads s 0 0 in
  match nth_error program (gb_pc x) with
  | Some (_, GbBarSync _) => mk_gb_state (gb_counter s) (gb_advance_block (gb_threads s) 0)
  | _ => match gb_execute program 2 0 0 (gb_counter s) x with
    | Some (c, y) => mk_gb_state c (gb_update (gb_threads s) 0 0 y)
    | None => if Nat.eqb (gb_pc x) (List.length program)
        then mk_gb_state (gb_counter s) (gb_update (gb_threads s) 0 0 (gb_enter x)) else s end end.
Lemma run_alone : forall program k, gb_run program 2 1 (fun _ => True) start (Nat.iter k (step_alone program) start).
Proof.
  intros program k; induction k as [|k IH]; [apply gb_run_refl|]. cbn [Nat.iter nat_rect].
  change (nat_rect _ _ _ k) with (Nat.iter k (step_alone program) start).
  revert IH; generalize (Nat.iter k (step_alone program) start); intros s IH. unfold step_alone.
  destruct (gb_execute program 2 0 0 (gb_counter s) (gb_threads s 0 0)) as [[c y]|] eqn:Run.
  - assert (Go : gb_run program 2 1 (fun _ => True) start (mk_gb_state c (gb_update (gb_threads s) 0 0 y)))
      by (eapply gb_run_step; [exact IH|apply gb_step_execute; [lia|lia|exact I|exact Run]]).
    unfold gb_execute in Run. destruct (nth_error program _) as [[l []]|]; first [discriminate|exact Go].
  - assert (Go : gb_run program 2 1 (fun _ => True) start (if Nat.eqb (gb_pc (gb_threads s 0 0)) (List.length program)
        then mk_gb_state (gb_counter s) (gb_update (gb_threads s) 0 0 (gb_enter (gb_threads s 0 0))) else s)).
    { destruct (Nat.eqb_spec (gb_pc (gb_threads s 0 0)) (List.length program)) as [E|_]; [|exact IH].
      eapply gb_run_step; [exact IH|apply gb_step_enter; [lia|lia|exact I|exact E]]. }
    destruct (nth_error program (gb_pc (gb_threads s 0 0))) as [[l []]|] eqn:At; try exact Go.
    eapply gb_run_step; [exact IH|]. eapply gb_step_release; [lia|exact I|].
    intros [|t] Ht; [exists l; exact At|lia].
Qed.
Example no_wait_term_unsafe : exists s, gb_launch no_wait_term 0 start /\ gb_run no_wait_term 2 1 (fun _ => True) start s /\
  gb_left no_wait_term 1 (gb_threads s 0 0) /\ gb_round (gb_threads s 1 0) = 0.
Proof.
  exists (Nat.iter 16 (step_alone no_wait_term) start). split; [split; [reflexivity|intros; split; reflexivity]|].
  split; [apply run_alone|]. split; [right; split|]; vm_compute; reflexivity.
Qed.

Print Assumptions grid_barrier_term_launch.
Print Assumptions grid_barrier_term_needs_co_residency.
Print Assumptions grid_barrier_launch_checkb_contract.
Print Assumptions grid_barrier_term_premise.
Print Assumptions bar_sync_releases_block.
