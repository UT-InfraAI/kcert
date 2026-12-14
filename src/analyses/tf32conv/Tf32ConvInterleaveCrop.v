(** A cropped NCHW store after the ordinary dense interleave.  Splitting
    the dense index back into (channel row, height, width) also handles a
    packed tile that crosses a channel, image, or padding boundary. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding StructuredIR.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate.
Import ListNotations.

Record tgi_crop := { crop_ops : list structured_instruction;
  crop_full_h : Z; crop_full_w : Z; crop_h : Z; crop_w : Z; crop_capacity : Z }.

Definition crop_op ops n := nth n ops (UnsupportedInstruction EmptyString).
Definition crop_id ops n := tc_result (crop_op ops n).
Definition crop_arg ops n k := tc_operand (crop_op ops n) k.

Definition crop_finish syntax (c : tgi_crop) :=
  let ops := crop_ops c in
  let stop := RegionEnd YieldExit [] in
  fold_right RegionDo
    (RegionDo (IfInstruction (crop_id ops 6) [] []
      (RegionDo (StoreInstruction (wf_view syntax) (wf_value syntax) [crop_id ops 11]) stop) stop) stop) ops.

Definition tgi_finish syntax (crop : option tgi_crop) :=
  match crop with
  | None => RegionDo (wf_store syntax) (RegionEnd YieldExit [])
  | Some c => crop_finish syntax c end.
Definition tgi_column crop syntax := wf_column_with syntax (wf_after_fold_with syntax (tgi_finish syntax crop)).

Definition crop_parse_tail body :=
  let '(all, rest) := wf_take_straight body in
  match rest with
  | RegionDo (IfInstruction _ [] [] (RegionDo (StoreInstruction view value [_]) (RegionEnd YieldExit []))
      (RegionEnd YieldExit [])) (RegionEnd YieldExit []) =>
    let k := (List.length all - 12)%nat in
    let tail := firstn k all in let ops := skipn k all in
    Some (tail, view, value, crop_arg ops 0 0, ops)
  | _ => None end.

Definition crop_index id op a b := ScalarInstruction id (tc_index_op op) [a;b].
Definition crop_cmp id a b := ScalarInstruction id (tc_op (Compare ULt) [Index;Index] (Integer W1)) [a;b].
Definition crop_pattern syntax ops :=
  let v := crop_id ops in let arg := crop_arg ops in let a := wf_index syntax in
  [crop_index (v 0) DivU a (arg 0 1);                   (* dense row *)
   crop_index (v 1) DivU (v 0) (arg 1 1);               (* channel row *)
   crop_index (v 2) RemU (v 0) (arg 1 1);               (* h *)
   crop_index (v 3) RemU a (arg 0 1);                   (* w *)
   crop_cmp (v 4) (v 2) (arg 4 1); crop_cmp (v 5) (v 3) (arg 5 1);
   ScalarInstruction (v 6) (tc_op (Binary And) [Integer W1;Integer W1] (Integer W1)) [v 4;v 5];
   crop_index (v 7) Mul (v 1) (arg 4 1); crop_index (v 8) Add (v 7) (v 2);
   crop_index (v 9) Mul (v 8) (arg 5 1); crop_index (v 10) Add (v 9) (v 3);
   crop_index (v 11) RemU (v 10) (arg 11 1)].

Definition crop_of syntax ops :=
  let root := wf_root syntax in let literal n := tg_root_index root (crop_arg ops n 1) in
  match literal 1, literal 0, literal 4, literal 5, literal 11 with
  | Some ph, Some pw, Some h, Some w, Some cap =>
    Some {|crop_ops:=ops;crop_full_h:=ph;crop_full_w:=pw;crop_h:=h;crop_w:=w;crop_capacity:=cap|}
  | _,_,_,_,_ => None end.

Definition tgi_describe body : option (warp_fold_syntax * option tgi_crop) :=
  match wf_describe body with
  | Some syntax => Some (syntax,None)
  | None => match wf_parse_with crop_parse_tail body with
    | Some (syntax, ops) => match crop_of syntax ops with
      | Some c =>
        if tc_instructions_equalb (map tc_erase ops) (crop_pattern syntax ops) &&
           structured_region_equalb body (wf_kernel_with syntax (tgi_column (Some c) syntax))
        then Some (syntax,Some c) else None
      | None => None end
    | None => None end end.

Definition crop_address (c : tgi_crop) (a : Z) : option Z :=
  let row := (a / crop_full_w c)%Z in let n := (row / crop_full_h c)%Z in
  let h := (row mod crop_full_h c)%Z in let w := (a mod crop_full_w c)%Z in
  if (h <? crop_h c)%Z && (w <? crop_w c)%Z then Some (((n * crop_h c + h) * crop_w c + w)%Z)
  else None.
Definition tgi_store_address crop a := match crop with
  | None => Some a | Some c => crop_address c a end.

Lemma tgi_describe_sound : forall body syntax crop, tgi_describe body = Some (syntax,crop) ->
  body = wf_kernel_with syntax (tgi_column crop syntax) /\
  match crop with None => True | Some c =>
    crop_of syntax (crop_ops c) = Some c /\ map tc_erase (crop_ops c) = crop_pattern syntax (crop_ops c) end.
Proof.
  intros body syntax crop. unfold tgi_describe, wf_describe.
  destruct (wf_parse body) as [plain|].
  1: destruct (structured_region_equalb body (wf_kernel plain)) eqn:Plain.
  1: intros H; injection H as <- <-; split; [apply structured_region_equalb_spec; exact Plain | exact I].
  all: destruct (wf_parse_with crop_parse_tail body) as [[parsed ops]|]; [|discriminate];
    destruct (crop_of parsed ops) as [c|] eqn:C; [|discriminate];
    destruct (_ && _) eqn:Checks; [|discriminate];
    intros H; injection H as <- <-; apply andb_true_iff in Checks as [Pattern Kernel];
    split; [apply structured_region_equalb_spec; exact Kernel |];
    assert (crop_ops c = ops) as Ops by
      (unfold crop_of in C; repeat match type of C with context [tg_root_index ?root ?id] =>
        destruct (tg_root_index root id); try discriminate end; injection C as <-; reflexivity);
    rewrite Ops; split; [exact C | apply tc_instructions_equalb_spec; exact Pattern].
Qed.
