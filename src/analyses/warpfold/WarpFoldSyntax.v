(** The accepted decoded source form of an ordered warp fold.

    root constants; for row < rows { row prefix; for column < C { column
    prefix; c[0..32F) = for k < K iter_args(seeds) { shared; segment_0; ...;
    segment_31; yield }; F explicit trees; lane-uniform epilogue;
    out[out_base + column] = value } }.

    Parsing only proposes the decomposition. Every structural fact used by
    the proofs is a separate boolean check over the actual decoded body. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue RuntimeBinding StructuredIR StaticStructured NormalizedOrderedTree.
From Kcert.Analyses.rewrite Require Import BodyCorrespondence.
From Kcert.Analyses.vector Require Import VectorScalarRenaming.
From Kcert.Analyses.execution Require Import StructuredEquality RuntimeResultReadFrames ScopedStructuredRenaming.
From Kcert.Analyses.base Require Import ScopedRenamingInference.
From Kcert.Analyses.warpfold Require Import WarpFoldComponent.
Import ListNotations.
Open Scope nat_scope.

Record warp_fold_syntax:={
 wf_root:list structured_instruction;
 wf_zero:nat;wf_one:nat;wf_rows:nat;wf_row:nat;
 wf_row_prefix:list structured_instruction;
 wf_columns:nat;wf_column:nat;wf_column_prefix:list structured_instruction;
 wf_count:nat;wf_induction:nat;
 wf_arguments:list nat;wf_initial:list nat;wf_results:list nat;wf_types:list runtime_type;
 wf_body:list structured_instruction;wf_yields:list nat;
 wf_tail:list structured_instruction;
 wf_view:nat;wf_value:nat;wf_index:nat}.

Definition wf_fold_region syntax:=fold_right RegionDo(RegionEnd YieldExit(wf_yields syntax))(wf_body syntax).
Definition wf_fold_instruction syntax:=ForInstruction(wf_zero syntax)(wf_count syntax)(wf_one syntax)(wf_induction syntax)
 (wf_arguments syntax)(wf_initial syntax)(wf_results syntax)(wf_types syntax)(wf_fold_region syntax).
Definition wf_store syntax:=StoreInstruction(wf_view syntax)(wf_value syntax)[wf_index syntax].
Definition wf_after_fold_with syntax finish := fold_right RegionDo finish (wf_tail syntax).
Definition wf_after_fold syntax:=fold_right RegionDo(RegionDo(wf_store syntax)(RegionEnd YieldExit[]))(wf_tail syntax).
Definition wf_column_with syntax after := fold_right RegionDo
 (RegionDo (wf_fold_instruction syntax) after) (wf_column_prefix syntax).
Definition wf_column_region syntax:=fold_right RegionDo
 (RegionDo(wf_fold_instruction syntax)(wf_after_fold syntax))(wf_column_prefix syntax).
Definition wf_row_with syntax column := fold_right RegionDo
 (RegionDo (ForInstruction (wf_zero syntax) (wf_columns syntax) (wf_one syntax) (wf_column syntax)
  [] [] [] [] column) (RegionEnd YieldExit [])) (wf_row_prefix syntax).
Definition wf_row_region syntax:=fold_right RegionDo
 (RegionDo(ForInstruction(wf_zero syntax)(wf_columns syntax)(wf_one syntax)(wf_column syntax)[][][][](wf_column_region syntax))
  (RegionEnd YieldExit[]))(wf_row_prefix syntax).
Definition wf_kernel_with syntax column := fold_right RegionDo
 (RegionDo (ForInstruction (wf_zero syntax) (wf_rows syntax) (wf_one syntax) (wf_row syntax)
  [] [] [] [] (wf_row_with syntax column)) (RegionEnd ReturnExit [])) (wf_root syntax).
Definition wf_kernel syntax:=fold_right RegionDo
 (RegionDo(ForInstruction(wf_zero syntax)(wf_rows syntax)(wf_one syntax)(wf_row syntax)[][][][](wf_row_region syntax))
  (RegionEnd ReturnExit[]))(wf_root syntax).

(** Parsing. *)
Fixpoint wf_take_straight body:=match body with
 | RegionDo instruction following=>if warp_fold_straightb instruction then
   let '(prefix,rest):=wf_take_straight following in(instruction::prefix,rest)else([],body)
 | _=>([],body)end.
Definition wf_parse_tail body:=let '(tail,rest):=wf_take_straight body in match rest with
 | RegionDo(StoreInstruction view value[index])(RegionEnd YieldExit[])=>Some(tail,view,value,index)
 | _=>None end.
Definition wf_parse_fold body:=let '(instructions,rest):=wf_take_straight body in match rest with
 | RegionEnd YieldExit yields=>Some(instructions,yields)|_=>None end.
Definition wf_parse_with {A} (parse_tail : structured_region -> option (list structured_instruction * nat * nat * nat * A)) kernel : option (warp_fold_syntax * A) :=
 let '(root,tail):=wf_take_straight kernel in match tail with
 | RegionDo(ForInstruction zero rows one row[][][][]rowbody)(RegionEnd ReturnExit[])=>
   let '(rowprefix,rowtail):=wf_take_straight rowbody in match rowtail with
   | RegionDo(ForInstruction _ columns _ column[][][][]columnbody)(RegionEnd YieldExit[])=>
     let '(columnprefix,columntail):=wf_take_straight columnbody in match columntail with
     | RegionDo(ForInstruction _ count _ induction arguments initial results types foldbody)after=>
       match wf_parse_fold foldbody,parse_tail after with
       | Some(body,yields),Some(tail,view,value,index,extra)=>Some({|
         wf_root:=root;wf_zero:=zero;wf_one:=one;wf_rows:=rows;wf_row:=row;wf_row_prefix:=rowprefix;
         wf_columns:=columns;wf_column:=column;wf_column_prefix:=columnprefix;wf_count:=count;wf_induction:=induction;
         wf_arguments:=arguments;wf_initial:=initial;wf_results:=results;wf_types:=types;
         wf_body:=body;wf_yields:=yields;wf_tail:=tail;wf_view:=view;wf_value:=value;wf_index:=index|},extra)
       | _,_=>None end
     | _=>None end
   | _=>None end
 | _=>None end.
Definition wf_parse kernel := option_map fst (wf_parse_with (fun body =>
 option_map (fun tail => (tail, tt)) (wf_parse_tail body)) kernel).
Definition wf_describe kernel:=match wf_parse kernel with
 | Some syntax=>if structured_region_equalb kernel(wf_kernel syntax)then Some syntax else None
 | None=>None end.

(** Families, components and segments. Component [j] of family [f] is
    carry position [32*f+j]. *)
Definition wf_lanes:=32.
Definition wf_families syntax:=List.length(wf_arguments syntax)/wf_lanes.
Definition wf_positions families lane:=map(fun family=>wf_lanes*family+lane)(seq 0 families).
Definition wf_component_ids(ids:list nat)families lane:=map(fun position=>nth position ids 0)(wf_positions families lane).
Fixpoint wf_index_of(id:nat)(instructions:list structured_instruction)(position:nat):option nat:=match instructions with
 | []=>None
 | instruction::rest=>if existsb(Nat.eqb id)(instruction_result_ids instruction)then Some position
   else wf_index_of id rest(S position) end.
Definition wf_segment_end syntax lane:=fold_right(fun id best=>match wf_index_of id(wf_body syntax)0,best with
 | Some position,Some other=>Some(Nat.max position other)
 | Some position,None=>Some position
 | None,_=>None end)None(wf_component_ids(wf_yields syntax)(wf_families syntax)lane).
(** The proposed split: shared length and segment length. *)
Definition wf_split syntax:option(nat*nat):=match wf_segment_end syntax 0,wf_segment_end syntax 1 with
 | Some first,Some second=>if Nat.ltb first second then
   let size:=second-first in if Nat.leb size(S first)then Some(S first-size,size)else None else None
 | _,_=>None end.
Definition wf_shared syntax shared:=firstn shared(wf_body syntax).
Definition wf_segment syntax shared size lane:=firstn size(skipn(shared+size*lane)(wf_body syntax)).
Definition wf_segment_names segment:=flat_map(fun instruction=>match elementwise_instruction_ids instruction with
 | Some ids=>ids|None=>[]end)segment.
Definition wf_component_support syntax shared size lane:=
 nodup Nat.eq_dec(wf_segment_names(wf_segment syntax shared size lane)++
  wf_component_ids(wf_yields syntax)(wf_families syntax)lane).
Definition wf_component_rename syntax shared size lane:=inferred_name_map(combine
 (wf_segment_names(wf_segment syntax shared size lane)++wf_component_ids(wf_yields syntax)(wf_families syntax)lane)
 (wf_segment_names(wf_segment syntax shared size 0)++wf_component_ids(wf_yields syntax)(wf_families syntax)0)).
