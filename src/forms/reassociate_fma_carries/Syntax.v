(** * Decoded shape of a serial FP32 FMA output fold.
    The kernel body is a root prefix, a void outer loop, a void row loop, and a
    row body that computes one FP32 fold and stores it:
<<
    P0; for o { S1; for r { S2; %res = for b (acc=%init) { B; %sum = for s (a=acc) { T; %next = fma %x %y %a; yield %next }; yield %sum }; S3; store %res, %out[..]; yield }; yield }; return
>>
    [describe_fma_source] recovers these pieces and [render_fma_source] rebuilds
    the body exactly; every later proof is stated over the rendered body. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingMode FloatingOps RuntimeBinding StructuredIR.
From Kcert.Analyses.execution Require Import StructuredEquality.
Import ListNotations.

Fixpoint fma_region_spine (region:structured_region) : list structured_instruction*region_exit*list nat :=
  match region with
  | RegionEnd kind ids=>([],kind,ids)
  | RegionDo instruction following=>let '(instructions,kind,ids):=fma_region_spine following in (instruction::instructions,kind,ids) end.
Definition fma_region_of instructions kind ids := fold_right RegionDo (RegionEnd kind ids) instructions.
Theorem fma_region_spine_sound : forall region instructions kind ids,
  fma_region_spine region=(instructions,kind,ids) -> region=fma_region_of instructions kind ids.
Proof.
  induction region as [kind ids|instruction following IH];intros instructions kind' ids' Spine;cbn in Spine.
  - inversion Spine;reflexivity.
  - destruct (fma_region_spine following) as [[rest k] i] eqn:E;inversion Spine;subst.
    cbn;f_equal;apply IH;reflexivity.
Qed.
(** The last instruction of a list, with the rest. *)
Fixpoint fma_split_last (instructions:list structured_instruction) : option (list structured_instruction*structured_instruction) :=
  match instructions with
  | []=>None
  | [last]=>Some ([],last)
  | head::rest=>match fma_split_last rest with Some (before,last)=>Some (head::before,last) | None=>None end end.
Theorem fma_split_last_sound : forall instructions before last,
  fma_split_last instructions=Some (before,last) -> instructions=before++[last].
Proof.
  induction instructions as [|head rest IH];intros before last Split;cbn in Split;[discriminate|].
  destruct rest as [|next tail].
  - inversion Split;reflexivity.
  - destruct (fma_split_last (next::tail)) as [[b l]|] eqn:E;[|discriminate].
    inversion Split;subst;cbn;f_equal;apply IH;reflexivity.
Qed.

Record fma_loop_header := {
  loop_lower:nat; loop_upper:nat; loop_step:nat; loop_induction:nat
}.
Record fma_source_shape := {
  shape_prefix:list structured_instruction;
  shape_outer:fma_loop_header;
  shape_outer_setup:list structured_instruction;
  shape_row:fma_loop_header;
  shape_row_setup:list structured_instruction;
  shape_fold:fma_loop_header;
  shape_fold_carry:nat;
  shape_fold_initial:nat;
  shape_fold_result:nat;
  shape_block_prefix:list structured_instruction;
  shape_sub:fma_loop_header;
  shape_sub_carry:nat;
  shape_sub_result:nat;
  shape_term_prefix:list structured_instruction;
  shape_term_fmas:list (nat*nat*nat);
  shape_row_post:list structured_instruction;
  shape_store_view:nat;
  shape_store_indices:list nat
}.
Definition fma_f32 := FloatingType Binary32.
Definition fma_fma := FloatFMA Binary32 NearestEven.
Fixpoint render_fma_chain (carry:nat) (fmas:list (nat*nat*nat)) : list structured_instruction :=
  match fmas with
  | []=>[]
  | (next,l,r)::rest=>
      FloatingInstruction next fma_fma [l;r;carry]::render_fma_chain next rest
  end.
Fixpoint fma_chain_last (carry:nat) (fmas:list (nat*nat*nat)) : nat :=
  match fmas with
  | []=>carry
  | (next,_,_)::rest=>fma_chain_last next rest
  end.
Definition render_fma_term_region (shape:fma_source_shape) :=
  fma_region_of (shape_term_prefix shape++render_fma_chain (shape_sub_carry shape) (shape_term_fmas shape))
    YieldExit [fma_chain_last (shape_sub_carry shape) (shape_term_fmas shape)].
Definition render_fma_sub (shape:fma_source_shape) :=
  ForInstruction (loop_lower (shape_sub shape)) (loop_upper (shape_sub shape)) (loop_step (shape_sub shape))
    (loop_induction (shape_sub shape)) [shape_sub_carry shape] [shape_fold_carry shape] [shape_sub_result shape] [fma_f32]
    (render_fma_term_region shape).
Definition render_fma_block (shape:fma_source_shape) :=
  fma_region_of (shape_block_prefix shape++[render_fma_sub shape]) YieldExit [shape_sub_result shape].
Definition render_fma_fold (shape:fma_source_shape) :=
  ForInstruction (loop_lower (shape_fold shape)) (loop_upper (shape_fold shape)) (loop_step (shape_fold shape))
    (loop_induction (shape_fold shape)) [shape_fold_carry shape] [shape_fold_initial shape] [shape_fold_result shape] [fma_f32]
    (render_fma_block shape).
Definition render_fma_row_body (shape:fma_source_shape) (fold:list structured_instruction) :=
  fma_region_of (shape_row_setup shape++fold++shape_row_post shape++
    [StoreInstruction (shape_store_view shape) (shape_fold_result shape) (shape_store_indices shape)]) YieldExit [].
Definition render_void_loop (header:fma_loop_header) body :=
  ForInstruction (loop_lower header) (loop_upper header) (loop_step header) (loop_induction header) [] [] [] [] body.
Definition render_fma_outer_body (shape:fma_source_shape) (fold:list structured_instruction) :=
  fma_region_of (shape_outer_setup shape++[render_void_loop (shape_row shape) (render_fma_row_body shape fold)]) YieldExit [].
Definition render_fma_kernel (shape:fma_source_shape) (extra:list structured_instruction) (fold:list structured_instruction) :=
  fma_region_of (shape_prefix shape++extra++[render_void_loop (shape_outer shape) (render_fma_outer_body shape fold)]) ReturnExit [].
Definition render_fma_source (shape:fma_source_shape) := render_fma_kernel shape [] [render_fma_fold shape].

Definition fma_void_loop instruction :=
  match instruction with
  | ForInstruction lower upper step induction [] [] [] [] body=>
    Some ({|loop_lower:=lower;loop_upper:=upper;loop_step:=step;loop_induction:=induction|},body)
  | _=>None end.
Definition fma_carried_loop instruction :=
  match instruction with
  | ForInstruction lower upper step induction [carry] [initial] [result] [FloatingType Binary32] body=>
    Some ({|loop_lower:=lower;loop_upper:=upper;loop_step:=step;loop_induction:=induction|},carry,initial,result,body)
  | _=>None end.
Definition fma_term instruction :=
  match instruction with
  | FloatingInstruction next (FloatFMA Binary32 NearestEven) [first;second;carry]=>Some (next,first,second,carry)
  | _=>None end.
(** The single instruction of a row body that is a carried FP32 loop. *)
Fixpoint fma_split_fold (instructions:list structured_instruction)
  : option (list structured_instruction*structured_instruction*list structured_instruction) :=
  match instructions with
  | []=>None
  | instruction::rest=>match fma_carried_loop instruction with
    | Some _=>Some ([],instruction,rest)
    | None=>match fma_split_fold rest with Some (before,fold,after)=>Some (instruction::before,fold,after) | None=>None end end end.
Theorem fma_split_fold_sound : forall instructions before fold after,
  fma_split_fold instructions=Some (before,fold,after) -> instructions=before++fold::after.
Proof.
  induction instructions as [|instruction rest IH];intros before fold after Split;cbn in Split;[discriminate|].
  destruct (fma_carried_loop instruction) as [found|].
  - inversion Split;reflexivity.
  - destruct (fma_split_fold rest) as [[[b f] a]|] eqn:E;[|discriminate].
    inversion Split;subst;cbn;f_equal;apply IH;reflexivity.
Qed.

Fixpoint fma_peel_rev (rev_instrs:list structured_instruction) (expected_out:nat)
  : list structured_instruction * list (nat*nat*nat) :=
  match rev_instrs with
  | instr::rest=>match fma_term instr with
    | Some (next,l,r,carry)=>
        if Nat.eqb next expected_out then
          let '(prefix_rev,fmas):=fma_peel_rev rest carry in
          (prefix_rev,fmas++[(next,l,r)])
        else (rev_instrs,[])
    | None=>(rev_instrs,[]) end
  | []=>([],[]) end.
Definition fma_split_trailing_fmas (instrs:list structured_instruction) (yielded:nat)
  : option (list structured_instruction * list (nat*nat*nat)) :=
  let '(prefix_rev,fmas):=fma_peel_rev (rev instrs) yielded in
  match fmas with
  | []=>None
  | _::_=>Some (rev prefix_rev,fmas) end.

Definition propose_fma_source (body:structured_region) : option fma_source_shape :=
  match fma_region_spine body with
  | (root,ReturnExit,[])=>match fma_split_last root with
    | Some (prefix,outer_loop)=>match fma_void_loop outer_loop with
      | Some (outer,outer_body)=>match fma_region_spine outer_body with
        | (outer_instructions,YieldExit,[])=>match fma_split_last outer_instructions with
          | Some (outer_setup,row_loop)=>match fma_void_loop row_loop with
            | Some (row,row_body)=>match fma_region_spine row_body with
              | (row_instructions,YieldExit,[])=>match fma_split_last row_instructions with
                | Some (row_before,StoreInstruction view stored indices)=>match fma_split_fold row_before with
                  | Some (row_setup,fold_loop,row_post)=>match fma_carried_loop fold_loop with
                    | Some (fold,carry,initial,result,block)=>match fma_region_spine block with
                      | (block_instructions,YieldExit,[block_result])=>match fma_split_last block_instructions with
                        | Some (block_prefix,sub_loop)=>match fma_carried_loop sub_loop with
                          | Some (sub,sub_carry,sub_initial,sub_result,term_body)=>match fma_region_spine term_body with
                            | (term_instructions,YieldExit,[yielded])=>match fma_split_trailing_fmas term_instructions yielded with
                              | Some (term_prefix,term_fmas)=>
                                  let shape:={|shape_prefix:=prefix;shape_outer:=outer;shape_outer_setup:=outer_setup;
                                    shape_row:=row;shape_row_setup:=row_setup;shape_fold:=fold;shape_fold_carry:=carry;
                                    shape_fold_initial:=initial;shape_fold_result:=result;shape_block_prefix:=block_prefix;
                                    shape_sub:=sub;shape_sub_carry:=sub_carry;shape_sub_result:=sub_result;
                                    shape_term_prefix:=term_prefix;shape_term_fmas:=term_fmas;
                                    shape_row_post:=row_post;shape_store_view:=view;
                                    shape_store_indices:=indices|} in
                                  Some shape
                              | None=>None end
                            | _=>None end
                          | None=>None end
                        | None=>None end
                      | _=>None end
                    | None=>None end
                  | None=>None end
                | _=>None end
              | _=>None end
            | None=>None end
          | None=>None end
        | _=>None end
      | None=>None end
    | None=>None end
  | _=>None end.
(** The proposal is accepted only when it renders the actual body. *)
Definition describe_fma_source (body:structured_region) : option fma_source_shape :=
  match propose_fma_source body with
  | Some shape=>if structured_region_equalb (render_fma_source shape) body then Some shape else None
  | None=>None end.
Theorem describe_fma_source_sound : forall body shape,
  describe_fma_source body=Some shape -> body=render_fma_source shape.
Proof.
  intros body shape Described;unfold describe_fma_source in Described.
  destruct (propose_fma_source body) as [proposed|];[|discriminate].
  destruct (structured_region_equalb (render_fma_source proposed) body) eqn:Same;[|discriminate].
  injection Described as <-;apply structured_region_equalb_spec in Same;symmetry;exact Same.
Qed.
