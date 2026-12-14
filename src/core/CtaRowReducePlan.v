(** Zero-synchronization binding, schedule, geometry, and caller checks of the
    block-cooperative row reduction (#1687, #1701 Wave 5).
    Verified kernel emission lives in [core/CtaRowReduceNwpEmission.v]. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lists.List Strings.String ZArith.ZArith Lia.
From Kcert.Spec.ir Require Import Scalar RuntimeTypes RuntimeBinding PipelineProgram.
From Kcert.Spec.machine Require Import ByteMemory FiniteMemory Memref.
From Kcert.Framework Require Import SourceApi SourcePipeline.
From Kcert.Core Require Import WgmmaRnaGroupNormSource CtaRowReduceSyntax.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.

(** ** Plans *)

Record rr_request := {
  rrq_warps:nat;        (* warps per row *)
  rrq_vector:nat;       (* consecutive columns per access: 1 or 4 *)
  rrq_rows_per_block:nat
}.
Record rr_plan := {
  rrl_columns:nat;
  rrl_capacity:nat;                    (* an upper bound of the active rows *)
  rrl_rows:option nat*Z;               (* active rows as a symbol *)
  rrl_phases:list (rr_phase*bool);     (* phase, stored *)
  rrl_request:rr_request
}.

Definition rr_threads plan := 32*rrq_warps (rrl_request plan).
Definition rr_block plan := rr_threads plan*rrq_rows_per_block (rrl_request plan).
Definition rr_grid plan := (rrl_capacity plan-1)/rrq_rows_per_block (rrl_request plan)+1.
Definition rr_fused plan := Nat.ltb 1 (List.length (rrl_phases plan)).
(** The columns a thread owns when the threads divide the row. *)
Definition rr_cells plan := rrl_columns plan/rr_threads plan.
Definition rr_cell_limit := 64.

Definition rr_foldb phase := match rrp_kind phase with RrFold _ _=>true | RrMap=>false end.

Definition rr_scheduleb columns (fused:bool) request :=
  let w:=rrq_warps request in let v:=rrq_vector request in let q:=rrq_rows_per_block request in
  ((1<=?w) && (1<=?q) && (32*w*q<=?1024) && ((w=?1) || (q=?1)) &&
  ((v=?1) || ((v=?4) && (columns mod 4=?0))) && (1<=?columns) &&
  (negb fused || ((columns mod (32*w*v)=?0) && (columns/(32*w)<=?rr_cell_limit))))%nat.

(** Every phase output is separate from every other phase output and from
    every caller word the slice reads, for the whole program contract. *)
Fixpoint rr_pairwiseb (related:nat->nat->bool) values := match values with
  | []=>true
  | head::rest=>forallb (related head) rest && rr_pairwiseb related rest end.
Definition rr_reads phases := nodup Nat.eq_dec (map (fun load=>fst (fst load)) (flat_map rr_phase_loads phases)).
Definition rr_outputs phases := map rrp_output phases.
Definition rr_separateb prog phases :=
  rr_pairwiseb (buffers_disjointb prog) (rr_outputs phases) &&
  forallb (fun output=>forallb (buffers_disjointb prog output) (rr_reads phases)) (rr_outputs phases).

(** The rows every phase output can hold. *)
Definition rr_phase_rows columns phase := match rrp_kind phase with
  | RrFold _ _=>rrp_extent phase | RrMap=>(rrp_extent phase/columns)%Z end.
Definition rr_capacity columns phases := match map (rr_phase_rows columns) phases with
  | []=>0%Z | first::rest=>fold_left Z.min rest first end.

(** Every caller load stays inside its buffer for every row below [rows]. *)
Definition rr_load_inboundsb columns rows (load:nat*Z*rr_index) :=
  rr_index_nonnegativeb (snd load) &&
  (rr_index_upper {|rrs_groups:=rows;rrs_subs:=1;rrs_columns:=columns|} (snd load)<?snd (fst load))%Z.

(** [dead] decides that no retained stage and no caller observes a buffer. *)
Definition rr_bind target (prog:pipeline_program) (dead:nat->bool) scaled
    (slice:list (source_pipeline_component target)) request : option rr_plan :=
  match flat_map (fun stage=>match rr_fold_columns target stage with Some c=>[c] | None=>[] end) slice with
  | columns::_=>
    match rr_all (rr_decode_stage target columns) slice with
    | Some stages=>
      match rr_all (rr_stage_rows scaled columns) stages,rr_link columns [] (map rrg_phase stages) with
      | Some (rows::others),Some phases=>
        let width:=Z.to_nat columns in let capacity:=rr_capacity columns phases in
        let marked:=map (fun phase=>(phase,negb (dead (rrp_output phase)))) phases in
        if forallb (rr_symbol_eqb rows) others && rr_separateb prog phases && existsb snd marked &&
           rr_scheduleb width (Nat.ltb 1 (List.length phases)) request && (0<?capacity)%Z &&
           forallb (rr_load_inboundsb columns capacity) (flat_map rr_phase_loads phases)
        then Some {|rrl_columns:=width;rrl_capacity:=Z.to_nat capacity;rrl_rows:=rows;
                    rrl_phases:=marked;rrl_request:=request|}
        else None
      | _,_=>None end
    | None=>None end
  | []=>None end.

Definition rr_written plan := map (fun entry=>rrp_output (fst entry)) (filter snd (rrl_phases plan)).
Definition rr_discarded plan := map (fun entry=>rrp_output (fst entry)) (filter (fun entry=>negb (snd entry)) (rrl_phases plan)).

(** Kernel buffers with their extents: the words read, then the stored outputs. *)
Definition rr_plan_loads plan := nodup rr_load_eq_dec (flat_map (fun entry=>rr_phase_loads (fst entry)) (rrl_phases plan)).
Definition rr_buffer_eq_dec : forall a b:nat*Z,{a=b}+{a<>b}.
Proof. decide equality;[apply Z.eq_dec|apply Nat.eq_dec]. Defined.
Definition rr_read_layout plan := nodup rr_buffer_eq_dec (map fst (rr_plan_loads plan)).
Definition rr_write_layout plan :=
  map (fun entry=>(rrp_output (fst entry),rrp_extent (fst entry))) (filter snd (rrl_phases plan)).
Definition rr_layout plan := (rr_read_layout plan++rr_write_layout plan)%list.
Definition rr_count_argument plan := match fst (rrl_rows plan) with
  | Some slot=>PipelineArgument slot | None=>PipelineIndex 1 end.
Definition rr_arguments plan :=
  (map (fun entry=>PipelineArgument (fst entry)) (rr_layout plan)++[rr_count_argument plan])%list.

(** The deployment check: the active rows fit, every bound view is a whole
    16-byte aligned unit-stride view, and the stored views are separate from
    each other and from the words read. *)
Definition rr_view_ranges entries values layout :=
  wgn_pointer_ranges entries values (map fst layout) (map (fun entry=>Z.to_nat (snd entry)) layout).
Definition rr_caller_check plan values entries :=
  match rr_symbol_value values (rrl_rows plan),
        rr_view_ranges entries values (rr_write_layout plan),rr_view_ranges entries values (rr_read_layout plan) with
  | Some rows,Some writes,Some reads=>
    ((0<=?rows) && (rows<=?normalized_natural_integer (rrl_capacity plan)))%Z && wgn_ranges_disjoint writes &&
    forallb (fun view=>forallb (wgn_ranges_separate view) reads) writes
  | _,_,_=>false end.

Definition rr_entry := "cta_row_reduce".

(** Forms [4*x] free of the column, and [4*x + column]. *)
Fixpoint rr_multiple4b (e:rr_index) : bool := match e with
  | RrLinear g s c k=>(Z.eqb (g mod 4) 0 && Z.eqb (s mod 4) 0 && Z.eqb c 0 && Z.eqb (k mod 4) 0)%Z
  | RrPlus a b=>rr_multiple4b a && rr_multiple4b b
  | RrTimes a m=>negb (rr_index_uses_column a) && (Z.eqb (m mod 4) 0 || rr_multiple4b a)
  | _=>false end.
Fixpoint rr_quadb (e:rr_index) : bool := match e with
  | RrLinear g s c k=>(Z.eqb (g mod 4) 0 && Z.eqb (s mod 4) 0 && Z.eqb c 1 && Z.eqb (k mod 4) 0)%Z
  | RrPlus a b=>(rr_quadb a && rr_multiple4b b) || (rr_multiple4b a && rr_quadb b)
  | _=>false end.

Definition rr_position {A} (same:A->bool) (values:list A) : option nat :=
  option_map fst (find (fun entry=>same (snd entry)) (combine (seq 0 (List.length values)) values)).
Definition rr_load_eqb a b := if rr_load_eq_dec a b then true else false.
Definition rr_load_position plan load := rr_position (rr_load_eqb load) (rr_plan_loads plan).

Definition rr_vector plan := rrq_vector (rrl_request plan).
Definition rr_chunks plan cells := seq 0 (cells/rr_vector plan).
Definition rr_merge_op op := match op with RrFma=>RrAdd false | _=>op end.
Definition rr_shuffle_offsets := [16;8;4;2;1].

Definition rr_folds_before plan phase := List.length (filter (fun entry=>rr_foldb (fst entry)) (firstn phase (rrl_phases plan))).
Definition rr_shared_words plan :=
  if Nat.eqb (rrq_warps (rrl_request plan)) 1 then 0 else rrq_warps (rrl_request plan)*rr_folds_before plan (List.length (rrl_phases plan)).
Definition rr_shared_bytes plan := 4*rr_shared_words plan.

(** The caller loads a phase prints: those no earlier phase has printed. *)
Definition rr_new_loads plan phase :=
  let earlier:=flat_map (fun entry=>rr_phase_loads (fst entry)) (firstn phase (rrl_phases plan)) in
  filter (fun load=>negb (existsb (rr_load_eqb load) earlier))
    (nodup rr_load_eq_dec (match nth_error (rrl_phases plan) phase with Some (p,_)=>rr_phase_loads p | None=>[] end)).
Definition rr_column_loads plan phase := filter (fun load=>rr_index_uses_column (snd load)) (rr_new_loads plan phase).
