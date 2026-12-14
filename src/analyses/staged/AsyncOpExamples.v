(** * Printed examples of the vote and im2col ops, and their rejections (KCert #1702)

    Small programs for the ops of AsyncVoteFlag.v and AsyncIm2col.v. test/nvvm_print_mlir_opt parses their text. They
    are examples, not certified instances, and the emit gate (emit/AsyncCompositePrinter.v) does not print them. *)
From Stdlib Require Import Strings.String NArith.NArith Lists.List Arith.PeanoNat Bool.Bool.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncProjection AsyncOpConsistency.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(** Each role's list is settled between its threads ([thread_settled], #1703) when every loop runs [n] iterations and
    every branch goes [b]: the check of the composite gate, for one case. *)
Definition settled_at_count (rs : ring_spec) (threads : role_id -> nat) (prog : async_mlir_stmt) (b : bool) (n : nat) : bool :=
  role_pcs_settledb (stmt_role_pcs threads (fun _ => b) (fun _ => n) (ring_spec_cfg rs) (rs_roles rs) (rs_roles rs) false 0 prog).

(** A printed example: two 128-thread roles vote in a double-buffered bank each, with one block barrier per
    iteration, and both branch on the conjunction of the eight words. *)
Module VoteExample.
  Local Open Scope string_scope.
  Definition threads (_ : role_id) : nat := 128.
  Definition spec : ring_spec :=
    mk_ring_spec [0; 1]%nat 2 (fun _ => 2) (fun b => b * 2)%nat 1 false (fun _ => false) (fun _ => 1).
  Definition vote : async_mlir_stmt :=
    AsyncRoleIf "%is_r0" [0%nat] false
      (AsyncNvvm (NvvmVoteStore "%va" (mk_smem_slot_ref 0 0) 4 "%guard_a"))
      (Some (AsyncNvvm (NvvmVoteStore "%vb" (mk_smem_slot_ref 1 0) 4 "%guard_b"))).
  Definition read : async_mlir_stmt :=
    AsyncNvvm (NvvmVoteRead "%pass" [(mk_smem_slot_ref 0 0, 4%nat); (mk_smem_slot_ref 1 0, 4%nat)]).
  Definition act (c : string) : async_mlir_stmt :=
    AsyncBranchIf c (AsyncNvvm NvvmCpAsyncCommitGroup) None.
  Definition body : async_mlir_stmt := async_seq [vote; AsyncBarrier 0%N; read; act "%pass"].
  Definition loop (b : async_mlir_stmt) : async_mlir_stmt := AsyncFor "%k" "%c0" "%n" "%c1" [] b.
  Definition body_no_barrier : async_mlir_stmt := async_seq [vote; read; act "%pass"].
  (** The barrier is there, but the branch uses [c], a value [NvvmVoteStore] prints on the way. *)
  Definition body_branch_on (c : string) : async_mlir_stmt :=
    async_seq [AsyncNvvm (NvvmVoteStore "%va" (mk_smem_slot_ref 0 0) 4 "%guard_a"); AsyncBarrier 0%N; act c].

  Definition accepts (b : async_mlir_stmt) (iters : nat) : bool :=
    match fold_left (fun o it => match o with
                       | Some sts => check_all (async_check (ring_spec_cfg spec) [0; 1]%nat false it b) sts
                       | None => None
                       end) (seq 0 iters) (Some [init_epoch_state 2 4 threads]) with
    | Some _ => true
    | None => false
    end.

  Theorem vote_example_accepted :
    async_cfg_consistent spec threads ["%pass"] (loop body) = true /\ accepts body 5 = true.
  Proof. split; vm_compute; reflexivity. Qed.

  Theorem cex_vote_example_no_barrier : accepts body_no_barrier 1 = false.
  Proof. vm_compute. reflexivity. Qed.

  (** A finite check, 0 to 8 iterations. A composite that uses the vote needs its own lemma for every trip count. *)
  Theorem vote_example_settled :
    forallb (fun n => settled_at_count spec threads (loop body) true n && settled_at_count spec threads (loop body) false n)
      (seq 0 9) = true.
  Proof. vm_compute. reflexivity. Qed.
  Theorem cex_vote_example_unsettled : settled_at_count spec threads (loop body_no_barrier) true 1 = false.
  Proof. vm_compute. reflexivity. Qed.

  (** Declaring the warp vote or the lane-0 test uniform does not help: the validator knows where they come from. With
      an unrelated declared condition the same program is accepted. *)
  Theorem cex_warp_vote_branch_rejected :
    map (fun c => async_cfg_consistent spec threads [c] (loop (body_branch_on c))) ["%va_v"; "%va_l0"; "%uniform"] =
    [false; false; true].
  Proof. vm_compute. reflexivity. Qed.

  Definition text : string := print_async_kernel "vote_example" spec threads (loop body).
End VoteExample.

(** Two im2col loads on one mbarrier, and wrong totals. *)
Module Im2colExample.
  Local Open Scope string_scope.
  Definition threads (_ : role_id) : nat := 128.
  (** [tokens] loads are expected on the mbarrier. *)
  Definition spec (tokens : nat) : ring_spec :=
    mk_ring_spec [0; 1]%nat 1 (fun _ => 1) (fun b => b) 1 false (fun _ => false) (fun _ => tokens).
  Definition a4 := mk_smem_slot_ref 0 0.
  Definition a5 := mk_smem_slot_ref 1 0.
  (** One thread of role 0 issues a rank-4 load of 64 pixels and a rank-5 load of 128 on one mbarrier; role 1 waits
      and reads both. [bytes] is the expect_tx total. *)
  Definition prog (bytes : nat) : async_mlir_stmt :=
    async_seq
      [ AsyncRoleIf "%lead" [0%nat] true
          (async_seq [AsyncNvvm (NvvmMbarInit (mk_mbar_ref 0) "%one" 1); AsyncNvvm NvvmFenceMbarInit]) None;
        AsyncBarrier 0%N;
        AsyncRoleIf "%lead" [0%nat] true
          (async_seq
            [ AsyncNvvm (NvvmMbarArriveExpectTx (mk_mbar_ref 0) "%tx" bytes);
              AsyncNvvm (NvvmTmaIm2colLoad a4 "%map4" (mk_mbar_ref 0) ["%c"; "%w"; "%h"; "%n"] ["%ow"; "%oh"] 64);
              AsyncNvvm (NvvmTmaIm2colLoad a5 "%map5" (mk_mbar_ref 0) ["%c"; "%w"; "%h"; "%d"; "%n"]
                           ["%ow"; "%oh"; "%od"] 128) ]) None ].
  Definition bytes : nat := 64 * 128 + 128 * 128.

  (** The printed total is the two derived boxes; 128 bytes more or less, or a token count that is not the number of
      loads, is refused. *)
  Theorem im2col_example_consistent :
    map (fun c => async_cfg_consistent (spec (fst c)) threads [] (prog (snd c)))
      [(2, bytes); (2, bytes + 128); (2, bytes - 128); (1, bytes); (3, bytes)]%nat = [true; false; false; false; false].
  Proof. vm_compute. reflexivity. Qed.

  (** The machine itself, without the validator: the program, then as many completions as it allows, then role 1's
      wait and reads of both slots. *)
  Definition im2col_run_ok (tokens completions : nat) : bool :=
    match async_check (ring_spec_cfg (spec tokens)) [0; 1]%nat false 0 (prog bytes) (init_epoch_state 2 2 threads) with
    | Some [st] =>
        match run_actions st (repeat (ActMbarTmaComplete 0) completions ++
                              [ActMbarTryWait 1 0 false false; ActGenericRead 1 0; ActGenericRead 1 1]) with
        | Some _ => true
        | None => false
        end
    | _ => false
    end.

  Theorem im2col_example_settled : settled_at_count (spec 2) threads (prog bytes) true 0 = true.
  Proof. vm_compute. reflexivity. Qed.

  Theorem im2col_example_completes : im2col_run_ok 2 2 = true.
  Proof. vm_compute. reflexivity. Qed.
  (** One load not accounted for: the phase completes while a box is in flight, and no run gets through. Three tokens
      for two loads: the phase never completes. *)
  Theorem cex_im2col_wrong_tokens :
    map (im2col_run_ok 1) [0; 1; 2]%nat = [false; false; false] /\
    map (im2col_run_ok 3) [0; 1; 2; 3]%nat = [false; false; false; false].
  Proof. split; vm_compute; reflexivity. Qed.

  Definition text : string := print_async_kernel "im2col_example" (spec 2) threads (prog bytes).
End Im2colExample.

(** Cluster ops the machine does not model yet (#1702 Part 2).  The lowering treats a remote arrive as an arrival on the
    local mbarrier of the same id, and drops a multicast mask, so the validator refuses both. *)
Module ClusterRefusals.
  Local Open Scope string_scope.
  Definition threads (_ : role_id) : nat := 128.
  Definition spec : ring_spec :=
    mk_ring_spec [0; 1]%nat 1 (fun _ => 1) (fun b => b) 1 false (fun _ => false) (fun _ => 1).
  (** Role 0's thread 0 initialises an mbarrier for 128 arrivals; every thread of role 1 arrives on it, locally or
      through [mapa] on the other CTA; role 0's thread 0 waits for the phase. *)
  Definition arrive_prog (arrive : nvvm_op) : async_mlir_stmt :=
    async_seq
      [ AsyncRoleIf "%lead" [0%nat] true
          (async_seq [AsyncNvvm (NvvmMbarInit (mk_mbar_ref 0) "%cnt" 128); AsyncNvvm NvvmFenceMbarInit]) None;
        AsyncBarrier 0%N;
        AsyncRoleIf "%is_r1" [1%nat] false (AsyncNvvm arrive) None;
        AsyncRoleIf "%lead" [0%nat] true (AsyncNvvm (NvvmMbarTryWaitParity (mk_mbar_ref 0) "%ph" "%ticks")) None ].
  Definition local := NvvmMbarArrive "%tok" (mk_mbar_ref 0) None.
  Definition remote := NvvmMbarArriveRemote (mk_mbar_peer_ref 0) None.
  Definition monitor_accepts (p : async_mlir_stmt) : bool :=
    match async_check (ring_spec_cfg spec) [0; 1]%nat false 0 p (init_epoch_state 2 1 threads) with
    | Some _ => true
    | None => false
    end.

  (** The monitor accepts both forms, and in both the wait passes on the local mbarrier.  On a device the remote
      arrivals reach the other CTA's mbarrier, so the local wait would not pass. *)
  Theorem cex_remote_arrive_counted_locally :
    monitor_accepts (arrive_prog local) = true /\ monitor_accepts (arrive_prog remote) = true.
  Proof. split; vm_compute; reflexivity. Qed.

  Theorem remote_arrive_refused :
    map (fun a => async_cfg_consistent spec threads [] (arrive_prog a)) [local; remote] = [true; false].
  Proof. vm_compute. reflexivity. Qed.

  (** One TMA load of 64 bytes, with and without a multicast mask. *)
  Definition load_prog (mask : option string) : async_mlir_stmt :=
    async_seq
      [ AsyncRoleIf "%lead" [0%nat] true
          (async_seq [AsyncNvvm (NvvmMbarInit (mk_mbar_ref 0) "%one" 1); AsyncNvvm NvvmFenceMbarInit]) None;
        AsyncBarrier 0%N;
        AsyncRoleIf "%lead" [0%nat] true
          (async_seq
            [ AsyncNvvm (NvvmMbarArriveExpectTx (mk_mbar_ref 0) "%tx" 64);
              AsyncNvvm (NvvmCpAsyncBulkTensorLoad (mk_smem_slot_ref 0 0) "%tmap" (mk_mbar_ref 0) ["%x"] mask 64) ])
          None ].

  Theorem multicast_load_refused :
    map (fun m => async_cfg_consistent spec threads [] (load_prog m)) [None; Some "%mask"] = [true; false].
  Proof. vm_compute. reflexivity. Qed.
End ClusterRefusals.
