(** * The [wgmma] accumulator carry: print lemma, an accepted loop and refusals (KCert #1697, review 041 D1)

    [LaWgAcc arg init next out n group] carries the [!llvm.struct<(f32 x n/2)>] accumulator of a [wgmma] in
    register group [group] through a loop; [NvvmWgmmaAccZero] defines its zero and [NvvmWgmmaAccRead] reads it out.
    This file states
    - [la_wg_print]: the loop prints the declared names and the type [wg_acc_type n], the type a [wgmma] of
      [n] prints ([wgmma_acc_type_print]), and the two ops print as declared ([acc_zero_print],
      [acc_read_print]);
    - [wg_accepted]: a loop of one [wgmma] on the carry, its zero before the loop and its read after
      [wgmma.wait_group 0], accepted by [async_ext_consistent];
    - [wg_refused]: refused when the yielded value is not a [wgmma] result on the group, when a [wgmma] on the
      carry uses another group, when the read uses another group (two groups on one carry), when [n] differs, and
      when the read has the wrong number of values;
    - [cex_acc_read_in_flight]: the monitor refuses a read of the accumulator before [wgmma.wait_group 0]
      ([ok_acc_read_after_wait]: accepted after it). *)
From Stdlib Require Import Strings.String Lists.List Arith.PeanoNat ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Analyses.staged Require Import NvvmOps AsyncProtocolChecker AsyncOpConsistency AsyncKernelExt.
Import ListNotations.
Local Open Scope string_scope.

(** ** Printing *)
Theorem la_wg_print : forall (tyr : normalized_type -> string) arg init nx out n g,
  let a := LaWgAcc arg init nx out n g in
  la_arg a = arg /\ la_init a = init /\ la_result a = out /\ la_type tyr a = wg_acc_type n /\
  acc_yields [a] = [nx] /\ is_acc a = true /\ la_acc_defs [a] = [arg; out].
Proof. intros. repeat split. Qed.

Theorem wg_acc_type_struct : forall n, 2 <= n / 2 ->
  wg_acc_type n = "!llvm.struct<(" ++ nvvm_join ", " (repeat "f32" (n / 2)) ++ ")>".
Proof.
  intros n H. unfold wg_acc_type, nvvm_repeat_type. destruct (n / 2) as [|[|m]]; [inversion H|inversion H; inversion H1|reflexivity].
Qed.

(** A [wgmma] of [n] prints its accumulator with the carry's type. *)
Theorem wgmma_acc_type_print : forall sp spc mp acc da db m n k sd sa sb,
  exists pre, print_nvvm_op_at sp spc mp (NvvmWgmmaMmaAsync acc da db m n k sd sa sb) =
              pre ++ wg_acc_type n ++ " -> " ++ wg_acc_type n.
Proof.
  intros. exists (arr_dst_ssa acc ++ " = nvvm.wgmma.mma_async " ++ sp da ++ ", " ++ sp db ++ ", " ++ arr_acc_ssa acc ++
    ", #nvvm.shape<m = " ++ nvvm_nat m ++ ", n = " ++ nvvm_nat n ++ ", k = " ++ nvvm_nat k ++
    ">, D [<f32>, #nvvm.wgmma_scale_out<" ++ nvvm_wgmma_scale_out sd ++ ">], A [<tf32>, #nvvm.wgmma_scale_in<" ++
    nvvm_wgmma_scale_in sa ++ ">, <row>], B [<tf32>, #nvvm.wgmma_scale_in<" ++ nvvm_wgmma_scale_in sb ++ ">, <col>] : ").
  cbn [print_nvvm_op_at]. unfold wg_acc_type. rewrite !nvvm_append_assoc. reflexivity.
Qed.

Theorem acc_zero_print : forall sp spc mp d n g,
  print_nvvm_op_at sp spc mp (NvvmWgmmaAccZero d n g) = d ++ " = llvm.mlir.zero : " ++ wg_acc_type n.
Proof. reflexivity. Qed.

Theorem acc_read_print : forall sp spc mp src n g d0 ds,
  print_nvvm_op_at sp spc mp (NvvmWgmmaAccRead src n g d0 ds) =
  nvvm_join nvvm_newline (map (print_acc_value src n) (combine (seq 0 (List.length (d0 :: ds))) (d0 :: ds))).
Proof. reflexivity. Qed.

(** ** An accepted loop and refusals *)
Module WgAccExample.
  Definition spec : ring_spec :=
    mk_ring_spec [0] 2 (fun _ => 2) (fun b => b * 2) 2 false (fun _ => false) (fun _ => 0).
  Definition threads (_ : role_id) : nat := 128.
  Definition sig : list (string * string) := [("%K", "index")].
  Definition plan : smem_plan := mk_smem_plan [mk_smem_region 0 0 1024; mk_smem_region 1 2048 1024] 4096 8192.
  Definition ok (p : async_mlir_stmt) : bool := async_ext_consistent spec threads [] sig plan p.

  Definition mma (dst acc : string) (n g : nat) : async_mlir_stmt :=
    AsyncNvvm (NvvmWgmmaMmaAsync (mk_acc_reg_ref_raw dst acc g) (mk_wgmma_desc_ref 0 0) (mk_wgmma_desc_ref 1 0)
                 64 n 8 1%Z 1%Z 1%Z).
  Definition body (dst : string) (n g : nat) : async_mlir_stmt :=
    async_seq [AsyncNvvm NvvmWgmmaFenceAligned; mma dst "%acca" n g; AsyncNvvm NvvmWgmmaCommitGroup;
               AsyncNvvm (NvvmWgmmaWaitGroup 0)].
  Definition read (n g : nat) (k : nat) : async_mlir_stmt := AsyncNvvm (NvvmWgmmaAccRead "%acco" n g 100 (seq 101 k)).
  Definition prog' (la : loop_arg) (b r : async_mlir_stmt) : async_mlir_stmt :=
    async_seq [AsyncNvvm (NvvmWgmmaAccZero "%acc0" 128 7); AsyncFor "%i" "%c0" "%K" "%c1" [la] b; r].
  Definition la : loop_arg := LaWgAcc "%acca" "%acc0" "%accn" "%acco" 128 7.
  Definition prog : async_mlir_stmt := prog' la (body "%accn" 128 7) (read 128 7 63).

  Example wg_accepted : ok prog = true.
  Proof. vm_compute. reflexivity. Qed.

  Example wg_refused :
    [ (* the yielded value is the zero, not a [wgmma] result of the body *)
      ok (prog' (LaWgAcc "%acca" "%acc0" "%acc0" "%acco" 128 7) (body "%accn" 128 7) (read 128 7 63));
      (* the body's [wgmma] on the carry is in group 8 *)
      ok (prog' la (body "%accn" 128 8) (read 128 7 63));
      (* the read is in group 8: two groups on one carry *)
      ok (prog' la (body "%accn" 128 7) (read 128 8 63));
      (* the [wgmma]'s [n] is not the carry's *)
      ok (prog' la (body "%accn" 64 7) (read 128 7 63));
      (* 63 values read from a 64-value accumulator *)
      ok (prog' la (body "%accn" 128 7) (read 128 7 62)) ] = repeat false 5.
  Proof. vm_compute. reflexivity. Qed.

  (** ** The monitor: no read of the accumulator while a [wgmma] on its group is in flight *)
  Definition cfg : async_check_cfg := mk_static_cfg 4 [0] (fun _ => 1) (fun _ => false).
  Definition st0 : epoch_state := init_epoch_state 1 4 threads.
  Definition s0 : smem_slot_ref := mk_smem_slot_ref 0 0.
  Definition issue : list async_mlir_stmt :=
    [ AsyncSmemStore "%v" "%p" s0 16; AsyncNvvm (NvvmFenceProxyAsync "cta");
      AsyncNvvm (NvvmWgmmaAccZero "%acc0" 128 7); AsyncNvvm NvvmWgmmaFenceAligned;
      AsyncNvvm (NvvmWgmmaMmaAsync (mk_acc_reg_ref_raw "%accn" "%acc0" 7) s0 s0 64 128 8 1%Z 1%Z 1%Z);
      AsyncNvvm NvvmWgmmaCommitGroup ].

  Theorem cex_acc_read_in_flight :
    async_check cfg [0] false 0 (async_seq (issue ++ [AsyncNvvm (NvvmWgmmaAccRead "%accn" 128 7 100 [])])) st0 = None.
  Proof. vm_compute. reflexivity. Qed.

  Theorem ok_acc_read_after_wait :
    exists st', async_check cfg [0] false 0
      (async_seq (issue ++ [AsyncNvvm (NvvmWgmmaWaitGroup 0); AsyncNvvm (NvvmWgmmaAccRead "%accn" 128 7 100 [])])) st0 =
    Some st'.
  Proof. vm_compute. eexists. reflexivity. Qed.
End WgAccExample.
