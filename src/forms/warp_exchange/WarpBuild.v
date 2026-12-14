(** * Helpers that build warp programs from a list of steps
    A builder has no theorem. The symbolic check decides if a program is emitted. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations
  NormalizedTernaryDot NormalizedVector NormalizedPacket NormalizedMacro WarpProgram.
From Kcert.Forms.warp_exchange Require Import SubgroupProgram.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Open Scope nat_scope.

Inductive wb_step := WbItem (item:wp_item) | WbExchange (exchange:wp_exchange).
Fixpoint wb_segments steps pending : list (list wp_item*wp_exchange)*list wp_item := match steps with
  | []=>([],rev pending)
  | WbItem item::steps=>wb_segments steps (item::pending)
  | WbExchange exchange::steps=>let '(segments,tail):=wb_segments steps [] in ((rev pending,exchange)::segments,tail) end.
Definition wb_program source steps : warp_program :=
  let '(segments,tail):=wb_segments steps [] in {|wp_shell:=source;wp_segments:=segments;wp_tail:=tail|}.

Definition wb_f32 := NormalizedFloating Binary32.
Definition wb_do operation := WpInstruction (NormalizedPrimitiveInstruction operation).
Definition wb_bitcast source from result to := wb_do (wp_primitive "arith.bitcast" [(source,from)] [(result,to)] [] 0).
Definition wb_float name result left right := wb_do (wp_primitive name [(left,wb_f32);(right,wb_f32)] [(result,wb_f32)] [] 0).
Definition wb_index_constant result value := wb_do (dot_constant result NormalizedIndex value).
Definition wb_if condition results yes yields no defaults := WpInstruction (NormalizedIfInstruction
  (wp_primitive "scf.if" [(condition,wsg_i1)] results [] 2) (wsg_region yes yields) (wsg_region no defaults)).

(** The head: group [block*groups+thread/width]. *)
Record wb_head := { wbh_width:nat; wbh_groups:nat; wbh_block:nat; wbh_thread:nat; wbh_group:nat; wbh_lane:nat; wbh_base:nat; wbh_output:nat }.
Definition wb_head_names base := {|wbh_width:=base;wbh_groups:=base+1;wbh_block:=base+2;wbh_thread:=base+3;wbh_group:=base+4;wbh_lane:=base+5;
  wbh_base:=base+6;wbh_output:=base+7|}.
Definition wb_head_items head width groups output := [
  wb_index_constant (wbh_width head) (Z.of_nat width);wb_index_constant (wbh_groups head) (Z.of_nat groups);
  wsg_query "gpu.block_id" (wbh_block head);wsg_query "gpu.thread_id" (wbh_thread head);
  wsg_index "arith.divui" (wbh_group head) (wbh_thread head) (wbh_width head);
  wsg_index "arith.remui" (wbh_lane head) (wbh_thread head) (wbh_width head);
  wsg_index "arith.muli" (wbh_base head) (wbh_block head) (wbh_groups head);
  wsg_index "arith.addi" output (wbh_base head) (wbh_group head)].
