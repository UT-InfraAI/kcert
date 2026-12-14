(** * Nested warp-exchange programs with checked constants and dynamic SMEM (#1701 G1/G2/G3)

    Unlike [WarpProgram.v], a [nested_warp_program] allows butterfly shuffle
    placeholders at arbitrary nesting depth inside [scf.if] and [scf.for],
    supports both [i32] ([WpxI32]) and [f32] ([WpxF32]) payloads, supports
    both full-warp ([WpxFull]) and partial-warp ([WpxPartial k], [1 <= k <= 4])
    blocks, and pairs with an optional checked [dynamic_smem_arena] (G3).

    Typing placeholders:
    - [WpxI32]: [arith.ori w, w : i32] (decodes to [ScalarInstruction])
    - [WpxF32]: [arith.addf w, w : f32] (decodes to [FloatingInstruction])
    Neither placeholder is executed by [WarpExchange.v] or printed by
    [NestedWarpProgramPrinter.v]; both exist solely so [decode_normalized_module]
    checks the surrounding body's SSA types and scopes.

    Soundness checks enforced by [nwp_checkb]:
    1. Distinct exchange result IDs ([NoDup]), each placeholder occurring
       exactly once in the body with no other definition of its result ID.
    2. Top-level [arith.constant : i32] definitions for [mask_id], [delta_id],
       and [clamp_id] dominating each exchange with exact values ([-1] or
       [0xffffffff] for full, [shfl_partial_mask k] for partial; [delta]; [31])
       and zero rebinding/shadowing anywhere in the function.
    3. Block-size declaration matching scope ([known_block_size] positive
       multiple of 32 for [WpxFull], or exact [2^k] for [WpxPartial k]).
    4. Checked [dynamic_smem_arena] (G3) whose view IDs are fresh with respect
       to the function's own definitions and parameters. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith NArith.NArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar FloatingValue NormalizedTypes NormalizedPrimitive
  NormalizedStructured NormalizedDeclarations NormalizedVector NormalizedPacket NormalizedMacro
  NormalizedPackedHalf NormalizedBFloatFma NormalizedInt4Pair NormalizedInt4RawPair
  NormalizedFp16LoadRun NormalizedTernaryDot NormalizedConstantLookup NormalizedPackedDot4
  NormalizedOrderedJoin NormalizedReadonlyCache PipelineProgram WarpProgram DynamicSmem.
From Kcert.Spec.target Require Import PtxShflSync.
Import ListNotations.
Open Scope nat_scope.
Open Scope string_scope.

Inductive wpx_kind := WpxI32 | WpxF32.
Inductive wpx_scope := WpxFull | WpxPartial (k : nat).

Record nwp_exchange := {
  nwpx_result : nat;
  nwpx_word : nat;
  nwpx_delta : nat;
  nwpx_kind : wpx_kind;
  nwpx_scope : wpx_scope;
  nwpx_mask_id : nat;
  nwpx_delta_id : nat;
  nwpx_clamp_id : nat;
}.

Record nested_warp_program := {
  nwp_shell : normalized_module;
  nwp_exchanges : list nwp_exchange;
  nwp_dynamic_smem : dynamic_smem_arena;
}.

Definition nwp_f32 : normalized_type := NormalizedFloating Binary32.

Definition nwp_placeholder (ex : nwp_exchange) : normalized_primitive :=
  match nwpx_kind ex with
  | WpxI32 => wp_primitive "arith.ori" [(nwpx_word ex, wp_i32); (nwpx_word ex, wp_i32)]
      [(nwpx_result ex, wp_i32)] [] 0
  | WpxF32 => wp_primitive "arith.addf" [(nwpx_word ex, nwp_f32); (nwpx_word ex, nwp_f32)]
      [(nwpx_result ex, nwp_f32)] [] 0
  end.

Definition nwp_type_eqb (a b : normalized_type) : bool :=
  match a, b with
  | NormalizedInteger w1 Signless, NormalizedInteger w2 Signless => Nat.eqb w1 w2
  | NormalizedFloating Binary32, NormalizedFloating Binary32 => true
  | _, _ => false
  end.

Definition nwp_binding_eqb (a b : nat * normalized_type) : bool :=
  Nat.eqb (fst a) (fst b) && nwp_type_eqb (snd a) (snd b).

Definition nwp_placeholder_matchesb (ex : nwp_exchange) (p : normalized_primitive) : bool :=
  let expected := nwp_placeholder ex in
  String.eqb (primitive_name p) (primitive_name expected) &&
  Nat.eqb (primitive_region_count p) 0 &&
  match primitive_attributes p with [] => true | _ => false end &&
  match primitive_operands p, primitive_operands expected with
  | [o1; o2], [e1; e2] => nwp_binding_eqb o1 e1 && nwp_binding_eqb o2 e2
  | _, _ => false
  end &&
  match primitive_results p, primitive_results expected with
  | [r1], [er1] => nwp_binding_eqb r1 er1
  | _, _ => false
  end.

Lemma nwp_placeholder_matches_self : forall ex,
  nwp_placeholder_matchesb ex (nwp_placeholder ex) = true.
Proof.
  intros ex; unfold nwp_placeholder_matchesb, nwp_placeholder, nwp_binding_eqb, wp_primitive, wp_i32, nwp_f32.
  destruct (nwpx_kind ex); cbn; rewrite !Nat.eqb_refl; reflexivity.
Qed.

Lemma nwp_placeholder_matches_result : forall ex p,
  nwp_placeholder_matchesb ex p = true ->
  primitive_results p = [(nwpx_result ex, match nwpx_kind ex with WpxI32 => wp_i32 | WpxF32 => nwp_f32 end)] /\
  primitive_operands p = [(nwpx_word ex, match nwpx_kind ex with WpxI32 => wp_i32 | WpxF32 => nwp_f32 end);
                          (nwpx_word ex, match nwpx_kind ex with WpxI32 => wp_i32 | WpxF32 => nwp_f32 end)] /\
  primitive_name p = match nwpx_kind ex with WpxI32 => "arith.ori" | WpxF32 => "arith.addf" end /\
  primitive_attributes p = [] /\
  primitive_region_count p = 0%nat.
Proof.
  intros ex [pname pops pres pattrs preg psite] H; unfold nwp_placeholder_matchesb, nwp_placeholder in H; cbn in *.
  repeat rewrite Bool.andb_true_iff in H; destruct H as [[[[Hname Hreg] Hattr] Hops] Hres].
  destruct pattrs; [|discriminate].
  apply String.eqb_eq in Hname; apply Nat.eqb_eq in Hreg.
  destruct (nwpx_kind ex); cbn in Hname, Hops, Hres.
  - destruct pops as [|[o1 t1] [|[o2 t2] [|? ?]]]; try discriminate.
    destruct pres as [|[r1 rt1] [|? ?]]; try discriminate.
    apply Bool.andb_true_iff in Hops as [Hops1 Hops2].
    unfold nwp_binding_eqb, nwp_type_eqb, wp_i32 in Hops1, Hops2, Hres; cbn in Hops1, Hops2, Hres.
    apply Bool.andb_true_iff in Hops1 as [Ho1 Ht1].
    apply Bool.andb_true_iff in Hops2 as [Ho2 Ht2].
    apply Bool.andb_true_iff in Hres as [Hr1 Hrt1].
    destruct t1 as [w1 []| | |[]| |]; cbn in Ht1; try discriminate.
    destruct t2 as [w2 []| | |[]| |]; cbn in Ht2; try discriminate.
    destruct rt1 as [wr []| | |[]| |]; cbn in Hrt1; try discriminate.
    apply Nat.eqb_eq in Ho1, Ht1, Ho2, Ht2, Hr1, Hrt1; subst; repeat split; reflexivity.
  - destruct pops as [|[o1 t1] [|[o2 t2] [|? ?]]]; try discriminate.
    destruct pres as [|[r1 rt1] [|? ?]]; try discriminate.
    apply Bool.andb_true_iff in Hops as [Hops1 Hops2].
    unfold nwp_binding_eqb, nwp_type_eqb, nwp_f32 in Hops1, Hops2, Hres; cbn in Hops1, Hops2, Hres.
    apply Bool.andb_true_iff in Hops1 as [Ho1 Ht1].
    apply Bool.andb_true_iff in Hops2 as [Ho2 Ht2].
    apply Bool.andb_true_iff in Hres as [Hr1 Hrt1].
    destruct t1 as [w1 []| | |[]| |]; cbn in Ht1; try discriminate.
    destruct t2 as [w2 []| | |[]| |]; cbn in Ht2; try discriminate.
    destruct rt1 as [wr []| | |[]| |]; cbn in Hrt1; try discriminate.
    apply Nat.eqb_eq in Ho1, Ho2, Hr1; subst; repeat split; reflexivity.
Qed.

(** Collect every SSA identifier defined anywhere in a normalized body/region/function. *)
Definition nwp_vector_defined_ids (t : normalized_vector_transport) : list nat :=
  flat_map (fun p => map fst (primitive_results p)) (normalized_vector_expansion t).

Definition nwp_packet_defined_ids (pk : normalized_fp16_packet) : list nat :=
  flat_map (fun p => map fst (primitive_results p)) (fp16_packet_expansion pk).

Definition nwp_macro_defined_ids (m : normalized_macro) : list nat :=
  flat_map (fun p => map fst (primitive_results p)) (normalized_macro_expansion m).

Fixpoint nwp_region_defined_ids (r : normalized_region) {struct r} : list nat :=
  match r with
  | NormalizedRegion header body =>
      map fst (normalized_block_arguments header) ++ nwp_body_defined_ids body
  end
with nwp_body_defined_ids (b : normalized_body) {struct b} : list nat :=
  match b with
  | NormalizedEnd op => map fst (primitive_results op)
  | NormalizedDo instr next => nwp_instruction_defined_ids instr ++ nwp_body_defined_ids next
  | NormalizedVectorDo t next => nwp_vector_defined_ids t ++ nwp_body_defined_ids next
  | NormalizedPacketDo pk next => nwp_packet_defined_ids pk ++ nwp_body_defined_ids next
  | NormalizedMacroDo m next => nwp_macro_defined_ids m ++ nwp_body_defined_ids next
  end
with nwp_instruction_defined_ids (i : normalized_instruction) {struct i} : list nat :=
  match i with
  | NormalizedPrimitiveInstruction op => map fst (primitive_results op)
  | NormalizedIfInstruction op yes no =>
      map fst (primitive_results op) ++ nwp_region_defined_ids yes ++ nwp_region_defined_ids no
  | NormalizedForInstruction op body =>
      map fst (primitive_results op) ++ nwp_region_defined_ids body
  | UnsupportedStructuredInstruction _ => []
  end.

Definition nwp_function_defined_ids (fn : normalized_function) : list nat :=
  map fst (function_parameters fn) ++
  map fst (function_workgroup fn) ++
  map fst (function_private fn) ++
  match function_body fn with
  | NormalizedRegion _ body => nwp_body_defined_ids body
  end.

Fixpoint nwp_count_nat (target : nat) (xs : list nat) : nat :=
  match xs with
  | [] => 0
  | x :: rest => (if Nat.eqb x target then 1 else 0) + nwp_count_nat target rest
  end.

Lemma nwp_count_nat_app : forall target a b,
  nwp_count_nat target (a ++ b) = nwp_count_nat target a + nwp_count_nat target b.
Proof.
  intros target a; induction a as [|x xs IH]; intros b; cbn; [reflexivity|].
  rewrite IH; destruct (Nat.eqb x target); lia.
Qed.

Lemma nwp_count_nat_zero_iff : forall target xs,
  nwp_count_nat target xs = 0%nat <-> ~ In target xs.
Proof.
  intros target xs; induction xs as [|x rest IH]; cbn; [tauto|].
  destruct (Nat.eqb_spec x target) as [-> | Hne]; cbn.
  - split; [lia | intros H; exfalso; apply H; left; reflexivity].
  - rewrite IH; split; [intros Hnot [-> | Hin]; auto | intros Hnot; intro Hin; apply Hnot; right; exact Hin].
Qed.

Lemma nwp_count_nat_pos_in : forall target xs,
  (1 <= nwp_count_nat target xs)%nat -> In target xs.
Proof.
  intros target xs; induction xs as [|x rest IH]; cbn; [lia|].
  destruct (Nat.eqb_spec x target) as [-> | Hne]; [intros _; left; reflexivity | intros H; right; apply IH; lia].
Qed.

(** Count matching placeholder instructions for [ex] at any depth in a region/body. *)
Fixpoint nwp_count_region_placeholders (ex : nwp_exchange) (r : normalized_region) {struct r} : nat :=
  match r with NormalizedRegion _ body => nwp_count_body_placeholders ex body end
with nwp_count_body_placeholders (ex : nwp_exchange) (b : normalized_body) {struct b} : nat :=
  match b with
  | NormalizedEnd _ => 0
  | NormalizedDo instr next =>
      nwp_count_instr_placeholders ex instr + nwp_count_body_placeholders ex next
  | NormalizedVectorDo _ next | NormalizedPacketDo _ next | NormalizedMacroDo _ next =>
      nwp_count_body_placeholders ex next
  end
with nwp_count_instr_placeholders (ex : nwp_exchange) (i : normalized_instruction) {struct i} : nat :=
  match i with
  | NormalizedPrimitiveInstruction op => if nwp_placeholder_matchesb ex op then 1 else 0
  | NormalizedIfInstruction _ yes no =>
      nwp_count_region_placeholders ex yes + nwp_count_region_placeholders ex no
  | NormalizedForInstruction _ body => nwp_count_region_placeholders ex body
  | UnsupportedStructuredInstruction _ => 0
  end.

(** Top-level [arith.constant : i32] extraction and dominance check (Review 049 Fix #4). *)
Definition nwp_top_i32_const (op : normalized_primitive) : option (nat * Z) :=
  if String.eqb (primitive_name op) "arith.constant" && Nat.eqb (primitive_region_count op) 0 then
    match primitive_operands op, primitive_results op, primitive_attributes op with
    | [], [(id, NormalizedInteger 32 Signless)], [("value", IntegerLiteral val (NormalizedInteger 32 Signless))] =>
        Some (id, val)
    | _, _, _ => None
    end
  else None.

Definition nwp_mask_literal_okb (scope : wpx_scope) (val : Z) : bool :=
  match scope with
  | WpxFull => Z.eqb val (-1)%Z || Z.eqb val 4294967295%Z
  | WpxPartial k => Z.eqb val (shfl_partial_mask k)
  end.

Lemma nwp_mask_literal_normalized : forall scope val,
  (match scope with WpxFull => True | WpxPartial k => 1 <= k <= 4 end) ->
  nwp_mask_literal_okb scope val = true ->
  normalize_bits Index64 (Integer W32) val =
    match scope with WpxFull => 4294967295%Z | WpxPartial k => shfl_partial_mask k end.
Proof.
  intros [|k] val Hk Hok; cbn in Hok.
  - apply Bool.orb_true_iff in Hok as [E | E]; apply Z.eqb_eq in E; subst val; vm_compute; reflexivity.
  - apply Z.eqb_eq in Hok; subst val.
    assert (Kin : k = 1%nat \/ k = 2%nat \/ k = 3%nat \/ k = 4%nat) by lia.
    destruct Kin as [-> | [-> | [-> | ->]]]; vm_compute; reflexivity.
Qed.

(** Verify that top-level [arith.constant : i32] [cid] with value satisfying [pred]
    appears along the top-level spine strictly before the top-level item that contains [ex]. *)
Fixpoint nwp_const_before_exchangeb (ex : nwp_exchange) (cid : nat) (pred : Z -> bool)
    (body : normalized_body) : bool :=
  match body with
  | NormalizedEnd _ => false
  | NormalizedDo instr next =>
      if negb (Nat.eqb (nwp_count_instr_placeholders ex instr) 0) then false
      else
        match instr with
        | NormalizedPrimitiveInstruction op =>
            match nwp_top_i32_const op with
            | Some (id, val) =>
                if Nat.eqb id cid then pred val else nwp_const_before_exchangeb ex cid pred next
            | None => nwp_const_before_exchangeb ex cid pred next
            end
        | _ => nwp_const_before_exchangeb ex cid pred next
        end
  | NormalizedVectorDo _ next | NormalizedPacketDo _ next | NormalizedMacroDo _ next =>
      nwp_const_before_exchangeb ex cid pred next
  end.

(** Partial-warp block size check (Review 049 Fix #3 / G2): exact 1D block of [2^k] threads. *)
Definition wp_partial_warpb (k : nat) (fn : normalized_function) : bool :=
  Nat.leb 1 k && Nat.leb k 4 &&
  match lookup_declaration (function_attributes fn) "known_block_size" with
  | Some (I32DimensionsDeclaration [x; y; z]) =>
      (Z.eqb x (Z.of_nat (Nat.pow 2 k)) && Z.eqb y 1 && Z.eqb z 1)%Z
  | _ => false
  end.

Definition nwp_exchange_scope_validb (fn : normalized_function) (ex : nwp_exchange) : bool :=
  match nwpx_scope ex with
  | WpxFull => existsb (Nat.eqb (nwpx_delta ex)) shfl_deltas && wp_whole_warpsb fn
  | WpxPartial k =>
      Nat.leb 1 k && Nat.leb k 4 &&
      existsb (Nat.eqb (nwpx_delta ex)) (shfl_partial_deltas k) &&
      wp_partial_warpb k fn
  end.

Definition nwp_const_unique_and_freshb (all_defs : list nat) (exchanges : list nwp_exchange) (cid : nat) : bool :=
  Nat.eqb (nwp_count_nat cid all_defs) 1 &&
  negb (existsb (fun e => Nat.eqb (nwpx_result e) cid) exchanges).

Definition nwp_exchange_checkb (fn : normalized_function) (all_defs : list nat)
    (exchanges : list nwp_exchange) (body : normalized_body) (ex : nwp_exchange) : bool :=
  nwp_exchange_scope_validb fn ex &&
  Nat.eqb (nwp_count_body_placeholders ex body) 1 &&
  Nat.eqb (nwp_count_nat (nwpx_result ex) all_defs) 1 &&
  nwp_const_unique_and_freshb all_defs exchanges (nwpx_mask_id ex) &&
  nwp_const_unique_and_freshb all_defs exchanges (nwpx_delta_id ex) &&
  nwp_const_unique_and_freshb all_defs exchanges (nwpx_clamp_id ex) &&
  nwp_const_before_exchangeb ex (nwpx_mask_id ex) (nwp_mask_literal_okb (nwpx_scope ex)) body &&
  nwp_const_before_exchangeb ex (nwpx_delta_id ex) (Z.eqb (Z.of_nat (nwpx_delta ex))) body &&
  nwp_const_before_exchangeb ex (nwpx_clamp_id ex) (Z.eqb 31%Z) body.

Definition nwp_dynamic_smem_freshb (fn : normalized_function) (arena : dynamic_smem_arena) : bool :=
  let all_defs := nwp_function_defined_ids fn in
  forallb (fun v => Nat.eqb (nwp_count_nat (dsv_identity v) all_defs) 0) (dsa_views arena).

(** Typing module: appends G3 dynamic SMEM views as [WorkgroupAttribution]s (with [offset = 0])
    so [decode_normalized_module] type-checks the body against [StaticAttributions.v]. *)
Definition nwp_with_dynamic_workgroup (arena : dynamic_smem_arena) (fn : normalized_function)
    : normalized_function :=
  let extra := map dsv_workgroup_binding (dsa_views arena) in
  match function_body fn with
  | NormalizedRegion header body =>
      {| function_operation := function_operation fn;
         function_symbol := function_symbol fn;
         function_parameters := function_parameters fn;
         function_returns := function_returns fn;
         function_workgroup := function_workgroup fn ++ extra;
         function_private := function_private fn;
         function_attributes := function_attributes fn;
         function_region_count := function_region_count fn;
         function_extra_fields := function_extra_fields fn;
         function_operands := function_operands fn;
         function_results := function_results fn;
         function_body := NormalizedRegion
           {| normalized_block_count := normalized_block_count header;
              normalized_block_arguments := normalized_block_arguments header ++ extra;
              normalized_region_attributes := normalized_region_attributes header |} body |}
  end.

Definition nwp_typing_module (prog : nested_warp_program) : option normalized_module :=
  let shell := nwp_shell prog in
  match module_items shell with
  | [GpuModuleItem gpu] =>
      match gpu_module_functions gpu with
      | [fn] =>
          Some {| module_header := module_header shell;
                  module_symbol := module_symbol shell;
                  module_attributes := module_attributes shell;
                  module_items := [GpuModuleItem
                    {| gpu_module_header := gpu_module_header gpu;
                       gpu_module_symbol := gpu_module_symbol gpu;
                       gpu_module_attributes := gpu_module_attributes gpu;
                       gpu_module_functions := [nwp_with_dynamic_workgroup (nwp_dynamic_smem prog) fn] |}] |}
      | _ => None
      end
  | _ => None
  end.

Definition nwp_checkb (prog : nested_warp_program) : bool :=
  nodup_natb (map nwpx_result (nwp_exchanges prog)) &&
  check_dynamic_smem_arena (nwp_dynamic_smem prog) &&
  match module_items (nwp_shell prog) with
  | [GpuModuleItem gpu] =>
      match gpu_module_functions gpu with
      | [fn] =>
          match function_body fn with
          | NormalizedRegion _ body =>
              let all_defs := nwp_function_defined_ids fn in
              nwp_dynamic_smem_freshb fn (nwp_dynamic_smem prog) &&
              forallb (nwp_exchange_checkb fn all_defs (nwp_exchanges prog) body) (nwp_exchanges prog)
          end
      | _ => false
      end
  | _ => false
  end.

(** Soundness of [nwp_checkb]: extracts all 4 Review 049 G1 guarantees plus G3 arena validity. *)
Theorem nwp_checkb_sound : forall prog,
  nwp_checkb prog = true ->
  NoDup (map nwpx_result (nwp_exchanges prog)) /\
  dynamic_smem_arena_valid (nwp_dynamic_smem prog) /\
  exists gpu fn header body,
    module_items (nwp_shell prog) = [GpuModuleItem gpu] /\
    gpu_module_functions gpu = [fn] /\
    function_body fn = NormalizedRegion header body /\
    Forall (fun v => ~ In (dsv_identity v) (nwp_function_defined_ids fn)) (dsa_views (nwp_dynamic_smem prog)) /\
    Forall (fun ex =>
      nwp_exchange_scope_validb fn ex = true /\
      nwp_count_body_placeholders ex body = 1%nat /\
      nwp_count_nat (nwpx_result ex) (nwp_function_defined_ids fn) = 1%nat /\
      nwp_count_nat (nwpx_mask_id ex) (nwp_function_defined_ids fn) = 1%nat /\
      nwp_count_nat (nwpx_delta_id ex) (nwp_function_defined_ids fn) = 1%nat /\
      nwp_count_nat (nwpx_clamp_id ex) (nwp_function_defined_ids fn) = 1%nat /\
      nwp_const_before_exchangeb ex (nwpx_mask_id ex) (nwp_mask_literal_okb (nwpx_scope ex)) body = true /\
      nwp_const_before_exchangeb ex (nwpx_delta_id ex) (Z.eqb (Z.of_nat (nwpx_delta ex))) body = true /\
      nwp_const_before_exchangeb ex (nwpx_clamp_id ex) (Z.eqb 31%Z) body = true) (nwp_exchanges prog).
Proof.
  intros prog H; unfold nwp_checkb in H.
  repeat rewrite Bool.andb_true_iff in H; destruct H as [[Hnd Hsmem] Hshell].
  split; [apply nodup_natb_sound; exact Hnd|].
  split; [apply check_dynamic_smem_arena_spec; exact Hsmem|].
  destruct (module_items (nwp_shell prog)) as [|[|gpu|] [|? ?]] eqn:Eitems; try discriminate.
  destruct (gpu_module_functions gpu) as [|fn [|? ?]] eqn:Efns; try discriminate.
  destruct (function_body fn) as [header body] eqn:Ebody.
  apply Bool.andb_true_iff in Hshell as [Hfresh Hexs].
  exists gpu, fn, header, body; repeat split; try assumption; try reflexivity.
  - apply Forall_forall; intros v Hv; unfold nwp_dynamic_smem_freshb in Hfresh.
    rewrite forallb_forall in Hfresh; specialize (Hfresh v Hv); apply Nat.eqb_eq in Hfresh.
    apply nwp_count_nat_zero_iff; exact Hfresh.
  - apply Forall_forall; intros ex Hex; rewrite forallb_forall in Hexs; specialize (Hexs ex Hex).
    unfold nwp_exchange_checkb, nwp_const_unique_and_freshb in Hexs.
    repeat rewrite Bool.andb_true_iff in Hexs.
    destruct Hexs as [[[[[[[[Hsc Hcnt] Hres] [Hmc _]] [Hdc _]] [Hcc _]] Hmb] Hdb] Hcb].
    apply Nat.eqb_eq in Hcnt, Hres, Hmc, Hdc, Hcc; repeat split; assumption.
Qed.
