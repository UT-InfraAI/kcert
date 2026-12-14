(** Construct the #466 scalar IR using its positional programs. The source
    envelope, argument identities, types and kernel selector are retained. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar StructuredIR FloatingOps FloatingBits FloatingCompute
  NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import WinogradConv.
From Kcert.Analyses.rewrite Require Import NormalizedBodyEdit NormalizedSourceRewrite.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.winograd Require Import WinogradBlock WinogradPrograms WinogradTemplate.
From Kcert.Forms.rnn_persistent Require Import RnnNormalized.
From Kcert.Forms.reassociate_fma_carries Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Open Scope nat_scope.

Definition winograd_float_primitive (id:nat) (op:floating_operation) (args:list nat) :=
  let binary name := Some (nprim name (map (fun a=>(a,nf32)) args) [(id,nf32)] [] 0 0) in
  match op,args with
  | FloatBinary Binary32 NearestEven ComputeMultiply,_ => binary "arith.mulf"
  | FloatBinary Binary32 NearestEven ComputeSubtract,_ => binary "arith.subf"
  | FloatSelect Binary32,[flag;yes;no] => Some (nprim "arith.select"
      [(flag,ni1);(yes,nf32);(no,nf32)] [(id,nf32)] [] 0 0)
  | _,_ => None end.

Definition winograd_block view_type inputs results program :=
  options (map (enc_instruction_with view_type winograd_float_primitive)
    (wb_instructions inputs results program)).

Definition winograd_for zero upper one iv init carries results body :=
  NormalizedForInstruction
    (nprim "scf.for" ([(zero,nix);(upper,nix);(one,nix)]++fma_floats init)
      (fma_floats results) [] 1 0)
    (region_of ((iv,nix)::fma_floats carries) body).

Definition winograd_body (s:wg_shape) (positions:nat*nat*nat*nat) (fn:normalized_function) :=
  let '(xpos,wpos,ypos,rpos):=positions in
  let param n := nth n (function_parameters fn) (0,nix) in
  let view_type view := if view =? fst (param xpos) then snd (param xpos) else snd (param wpos) in
  let ph:=wg_pad_h s in let pw:=wg_pad_w s in let h:=wg_height s in let w:=wg_width s in
  let values := nodup Nat.eq_dec (seq 0 10 ++ [wg_oc s; wg_ic s; wg_ic s*wg_plane s;
    wg_out_plane s; wg_out_w s; ph; h+ph-1; wg_shift ph h; h; w; pw; w+pw-1; wg_shift pw w;
    wg_plane s; wg_oc s*9]) in
  let fresh := normalized_rewrite_fresh_base fn in
  let constants := combine values (seq fresh (List.length values)) in
  let c value := snd (hd (0,0) (filter (fun pair=>Nat.eqb (fst pair) value) constants)) in
  let zf:=fresh+List.length values in let half:=S zf in let row:=S half in
  let pos:=S row in let ic:=S pos in let carries:=seq (S ic) 16 in let results:=seq (S ic+16) 16 in
  let row_base:=S ic+32 in let prefix_base:=row_base+List.length wg_row_program in
  let body_base:=prefix_base+List.length wg_prefix_program in let tail_base:=body_base+List.length wg_body_program in
  let rr:=seq row_base (List.length wg_row_program) in let pr:=seq prefix_base (List.length wg_prefix_program) in
  let br:=seq body_base (List.length wg_body_program) in let tr:=seq tail_base (List.length wg_tail_program) in
  let ids base offsets:=map (Nat.add base) offsets in
  let root:=map (fun pair=>fma_constant (snd pair) nix (tc_fast_z (fst pair))) constants in
  match enc_floating_with winograd_float_primitive zf (FloatConstant Binary32 0) [],
        enc_floating_with winograd_float_primitive half (FloatConstant Binary32 1056964608) [],
        winograd_block view_type [row;c (wg_oc s);c (wg_ic s*wg_plane s);c 9;c (wg_out_plane s)] rr wg_row_program,
        winograd_block view_type (pos::map c [wg_out_w s;0;1;2;3;ph;h+ph-1;wg_shift ph h;h;w;
          pw;w+pw-1;wg_shift pw w;w]) pr wg_prefix_program,
        winograd_block view_type ([ic;c (wg_plane s);row_base+2;c (wg_oc s*9);row_base+3;zf;half;
          fst (param xpos);fst (param wpos)] ++ map c (seq 0 9) ++ carries ++
          ids prefix_base wg_prefix_inside_positions ++ ids prefix_base wg_prefix_offset_positions) br wg_body_program,
        winograd_block view_type (results ++ [prefix_base+wg_prefix_oh_position;prefix_base+wg_prefix_ow_position;
          c 2;c 0;row_base+4;pos]) tr wg_tail_program with
  | Some zero_f,Some half_f,Some row_ops,Some prefix,Some inner,Some tail =>
    let fold := winograd_for (c 0) (c (wg_ic s)) (c 1) ic (repeat zf 16) carries results
      (fma_chain_body inner (fma_yield (fma_floats (ids body_base wg_body_yield_positions)))) in
    let store := NormalizedPrimitiveInstruction (nprim "memref.store" [(tail_base+wg_tail_value_position,nf32);
      param ypos;(tail_base+wg_tail_index_position,nix)] [] [] 0 0) in
    let columns := winograd_for (c 0) (c (wg_out_plane s)) (c 1) pos [] [] []
      (fma_chain_body (prefix ++ [fold] ++ tail ++ [store]) (fma_yield [])) in
    let rows := winograd_for (c 0) (fst (param rpos)) (c 1) row [] [] []
      (fma_chain_body (row_ops++[columns]) (fma_yield [])) in
    Some (fma_chain_body (root++[NormalizedPrimitiveInstruction zero_f;NormalizedPrimitiveInstruction half_f;rows])
                         (NormalizedEnd (nprim "gpu.return" [] [] [] 0 0)))
  | _,_,_,_,_,_ => None end.

Definition winograd_rewrite_source s positions :=
  normalized_edit_source (fun fn _=>winograd_body s positions fn) [0].
