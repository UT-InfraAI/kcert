(** The shifted row source has a checked readonly anchor prefix before the
    first carried fold. Parsing only proposes; source certificates separately
    check the exact prefix, both folds, trees and tail. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue FloatingOps RuntimeBinding RuntimeTypes StructuredIR StaticStructured.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.warpfold Require Import WarpFoldComponent WarpFoldSyntax.
From Kcert.Analyses.warprow Require Import WarpRowSingleSyntax.
Import ListNotations.
Open Scope nat_scope.

Definition rlnh_parse kernel:option(warp_fold_syntax*warp_fold_syntax*list structured_instruction*list structured_instruction):=
 let '(root,tail):=wf_take_straight kernel in match tail with
 | RegionDo(ForInstruction zero rows one row[][][][]rowbody)(RegionEnd ReturnExit[])=>
   let '(rowprefix,rowtail):=wf_take_straight rowbody in match rowtail with
   | RegionDo(ForInstruction _ columns _ column[][][][]columnbody)(RegionEnd YieldExit[])=>
     let '(anchor_prefix,column_tail):=wf_take_straight columnbody in match column_tail with
     | RegionDo(ForInstruction _ count1 _ induction1 arguments1 initial1 results1 types1 foldbody1)columnrest=>
       let '(mid,midtail):=wf_take_straight columnrest in match midtail with
       | RegionDo(ForInstruction _ count _ induction arguments initial results types foldbody)after=>
         match wf_parse_fold foldbody1,wf_parse_fold foldbody,wf_parse_tail after with
         | Some(body1,yields1),Some(body,yields),Some(tail,view,value,index)=>
           let base:=wrs_syntax_of root zero one rows row rowprefix columns column[]count induction arguments initial results types
             body yields tail view value index in
           let first:=wrs_first_of base count1 induction1 arguments1 initial1 results1 types1 body1 yields1 in
           Some(wrs_syntax_of root zero one rows row rowprefix columns column(anchor_prefix++wf_fold_instruction first::mid)
             count induction arguments initial results types body yields tail view value index,first,anchor_prefix,mid)
         | _,_,_=>None end
       | _=>None end
     | _=>None end
   | _=>None end
 | _=>None end.
Definition rlnh_describe kernel:=match rlnh_parse kernel with
 | Some(main,first,anchor_prefix,mid)=>if structured_region_equalb kernel(wf_kernel main)then Some(main,first,anchor_prefix,mid)else None
 | None=>None end.
Theorem rlnh_describe_sound:forall kernel main first anchor_prefix mid,
 rlnh_describe kernel=Some(main,first,anchor_prefix,mid)->kernel=wf_kernel main.
Proof.
 intros kernel main first anchor_prefix mid Checked;unfold rlnh_describe in Checked.
 destruct(rlnh_parse kernel)as[[[[parsed parsed_first]prefix]parsed_mid]|];[|discriminate].
 destruct(structured_region_equalb kernel(wf_kernel parsed))eqn:Equal;[|discriminate].
 injection Checked as <- _ _ _;apply structured_region_equalb_spec;exact Equal.
Qed.
