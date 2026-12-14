(** The accepted decoded source form of the [single] order of
    [loop.warp_row_softmax]:

    root constants; for row < rows { row prefix; for column < C {
      m = for k < K iter_args(seeds) { shared; component_0; ...; yield };
      the maximum tree over m giving M;
      s = for k < K iter_args(seeds) { shared; component_0; ...; yield };
      the sum tree over s giving S; the row finish; the element code;
      out[out_base + column] = value } }.

    The main description is a [warp_fold_syntax] whose fold is the second
    fold and whose column prefix is the first fold followed by the maximum
    tree, so the kernel-level event decomposition of [WarpFoldSourceEvents]
    applies unchanged. The first fold is a second [warp_fold_syntax] that
    shares every non-fold field. Parsing only proposes; every structural
    fact is a separate check. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue FloatingOps RuntimeBinding RuntimeTypes StructuredIR StaticStructured.
From Kcert.Analyses.execution Require Import StructuredEquality.
From Kcert.Analyses.warpfold Require Import WarpFoldComponent WarpFoldSyntax.
Import ListNotations.
Open Scope nat_scope.

Definition wrs_syntax_of root zero one rows row row_prefix columns column column_prefix count induction arguments initial results types
 body yields tail view value index:warp_fold_syntax:=
 {|wf_root:=root;wf_zero:=zero;wf_one:=one;wf_rows:=rows;wf_row:=row;wf_row_prefix:=row_prefix;
   wf_columns:=columns;wf_column:=column;wf_column_prefix:=column_prefix;wf_count:=count;wf_induction:=induction;
   wf_arguments:=arguments;wf_initial:=initial;wf_results:=results;wf_types:=types;
   wf_body:=body;wf_yields:=yields;wf_tail:=tail;wf_view:=view;wf_value:=value;wf_index:=index|}.
(** The first fold: the main syntax with another fold. *)
Definition wrs_first_of(main:warp_fold_syntax)count induction arguments initial results types body yields:=
 wrs_syntax_of(wf_root main)(wf_zero main)(wf_one main)(wf_rows main)(wf_row main)(wf_row_prefix main)
  (wf_columns main)(wf_column main)[]count induction arguments initial results types body yields[]
  (wf_view main)(wf_value main)(wf_index main).

Definition wrs_parse kernel:option(warp_fold_syntax*warp_fold_syntax*list structured_instruction):=
 let '(root,tail):=wf_take_straight kernel in match tail with
 | RegionDo(ForInstruction zero rows one row[][][][]rowbody)(RegionEnd ReturnExit[])=>
   let '(rowprefix,rowtail):=wf_take_straight rowbody in match rowtail with
   | RegionDo(ForInstruction _ columns _ column[][][][]columnbody)(RegionEnd YieldExit[])=>
     match columnbody with
     | RegionDo(ForInstruction _ count1 _ induction1 arguments1 initial1 results1 types1 foldbody1)columnrest=>
       let '(mid,midtail):=wf_take_straight columnrest in match midtail with
       | RegionDo(ForInstruction _ count _ induction arguments initial results types foldbody)after=>
         match wf_parse_fold foldbody1,wf_parse_fold foldbody,wf_parse_tail after with
         | Some(body1,yields1),Some(body,yields),Some(tail,view,value,index)=>
           let base:=wrs_syntax_of root zero one rows row rowprefix columns column[]count induction arguments initial results types
             body yields tail view value index in
           let first:=wrs_first_of base count1 induction1 arguments1 initial1 results1 types1 body1 yields1 in
           Some(wrs_syntax_of root zero one rows row rowprefix columns column(wf_fold_instruction first::mid)count induction
             arguments initial results types body yields tail view value index,first,mid)
         | _,_,_=>None end
       | _=>None end
     | _=>None end
   | _=>None end
 | _=>None end.
Definition wrs_describe kernel:=match wrs_parse kernel with
 | Some(main,first,mid)=>if structured_region_equalb kernel(wf_kernel main)then Some(main,first,mid)else None
 | None=>None end.
