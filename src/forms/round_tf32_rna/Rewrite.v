(** * [floating.round_tf32_rna/v1]: wrap both multiplicands of one FP32 FMA in the [tf32-rna/v1] graph.

    The request names one [math.fma] (its scalar-expansion path, as for [floating.pack_half2]). The pass

    - checks that the instruction is a strict FP32 [math.fma] with empty fast-math flags;
    - inserts, before it, the seven-instruction integer graph of [tf32-rna/v1]
      ([bitcast], [andi magnitude], [cmpi ugt infinity], [addi half], [andi keep], [select canonical], [bitcast])
      for each of its first two operands, and makes the FMA read the two rounded words;
    - prepends the five [i32] word constants of the graph to the function body.

    Every generated identity is fresh above the function's identity scan
    ([normalized_rewrite_fresh_base]); the parameters, launch and other instructions are kept. The result is the
    single-TF32 body that [contraction.tf32_mma_gemm] and the other [contraction.tf32_*] templates accept
    (analyses/tf32mma/Tf32SourceTemplate.v, analyses/ordered_gemm/GemmSourceTemplate.v).

    This module is syntax only. The rewrite changes values: Refinement.v bounds the change per output. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat NArith.NArith.
From Kcert.Spec.ir Require Import ScalarOps FloatingBits NormalizedTypes NormalizedPrimitive NormalizedFloating
  NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite rewrite.NormalizedBodyEdit.
Import ListNotations.
Open Scope string_scope.

Definition rt_i32 := NormalizedInteger 32 Signless.
Definition rt_i1 := NormalizedInteger 1 Signless.
Definition rt_f32 := NormalizedFloating Binary32.

Definition rt_primitive name operands results attributes (site:nat) : normalized_instruction :=
  NormalizedPrimitiveInstruction {|primitive_name:=name;primitive_operands:=operands;primitive_results:=results;
    primitive_attributes:=attributes;primitive_region_count:=0;primitive_static_site:=N.of_nat site|}.

(** The five word constants, at identities [base .. base+4]. *)
Definition rt_magnitude_id (base:nat) := base.
Definition rt_infinity_id base := S base.
Definition rt_half_id base := (base+2)%nat.
Definition rt_keep_id base := (base+3)%nat.
Definition rt_canonical_id base := (base+4)%nat.
Definition rt_constant id (value:Z) :=
  rt_primitive "arith.constant" [] [(id,rt_i32)] [("value",IntegerLiteral value rt_i32)] id.
Definition rt_constants base : list normalized_instruction :=
  [rt_constant (rt_magnitude_id base) 2147483647;
   rt_constant (rt_infinity_id base) 2139095040;
   rt_constant (rt_half_id base) 4096;
   rt_constant (rt_keep_id base) (-8192);
   rt_constant (rt_canonical_id base) 2143289344].

(** One [tf32-rna/v1] graph of [loaded], with results [o .. o+6]; [o+6] is the rounded FP32 word. *)
Definition rt_graph base loaded o : list normalized_instruction :=
  [rt_primitive "arith.bitcast" [(loaded,rt_f32)] [(o,rt_i32)] [] o;
   rt_primitive "arith.andi" [(o,rt_i32);(rt_magnitude_id base,rt_i32)] [(S o,rt_i32)] [] (S o);
   rt_primitive "arith.cmpi" [(S o,rt_i32);(rt_infinity_id base,rt_i32)] [((o+2)%nat,rt_i1)]
     [("predicate",ComparisonPredicate UGt)] (o+2);
   rt_primitive "arith.addi" [(o,rt_i32);(rt_half_id base,rt_i32)] [((o+3)%nat,rt_i32)]
     [("overflowFlags",IntegerOverflowFlags false false)] (o+3);
   rt_primitive "arith.andi" [((o+3)%nat,rt_i32);(rt_keep_id base,rt_i32)] [((o+4)%nat,rt_i32)] [] (o+4);
   rt_primitive "arith.select" [((o+2)%nat,rt_i1);(rt_canonical_id base,rt_i32);((o+4)%nat,rt_i32)]
     [((o+5)%nat,rt_i32)] [] (o+5);
   rt_primitive "arith.bitcast" [((o+5)%nat,rt_i32)] [((o+6)%nat,rt_f32)] [] (o+6)].
Definition rt_first_graph base := (base+5)%nat.
Definition rt_second_graph base := (base+12)%nat.
Definition rt_rounded o := (o+6)%nat.
(** The number of identities the rewrite generates. *)
Definition rt_generated := 19%nat.

(** The selected instruction: a strict FP32 [math.fma] with empty fast-math flags. *)
Definition rt_decode_fma (operation:normalized_primitive) : option (nat*nat*nat*nat) :=
  match primitive_operands operation,primitive_results operation,primitive_attributes operation with
  | [(a,NormalizedFloating Binary32);(b,NormalizedFloating Binary32);(c,NormalizedFloating Binary32)],
    [(r,NormalizedFloating Binary32)],[("fastmath",FloatingAttribute (FloatingFastMath []))]=>
      if String.eqb (primitive_name operation) "math.fma" && Nat.eqb (primitive_region_count operation) 0
      then Some (a,b,c,r) else None
  | _,_,_=>None end.
Definition rt_rounded_fma (operation:normalized_primitive) base c r : normalized_instruction :=
  NormalizedPrimitiveInstruction {|primitive_name:="math.fma";
    primitive_operands:=[(rt_rounded (rt_first_graph base),rt_f32);(rt_rounded (rt_second_graph base),rt_f32);(c,rt_f32)];
    primitive_results:=[(r,rt_f32)];primitive_attributes:=primitive_attributes operation;
    primitive_region_count:=0;primitive_static_site:=primitive_static_site operation|}.

Fixpoint rt_prepend (instructions:list normalized_instruction) (body:normalized_body) : normalized_body :=
  match instructions with []=>body | instruction::rest=>NormalizedDo instruction (rt_prepend rest body) end.

(** The edit at the FMA. *)
Definition rt_fma_edit base (body:normalized_body) : option normalized_body :=
  match body with
  | NormalizedDo (NormalizedPrimitiveInstruction operation) following=>
    match rt_decode_fma operation with
    | Some (a,b,c,r)=>Some (rt_prepend (rt_graph base a (rt_first_graph base)++rt_graph base b (rt_second_graph base))
        (NormalizedDo (rt_rounded_fma operation base c r) following))
    | None=>None end
  | _=>None end.
(** The edit at the function's first instruction: the word constants. *)
Definition rt_root_edit base (body:normalized_body) : option normalized_body := Some (rt_prepend (rt_constants base) body).

(** The fresh base of the single function of the module. *)
Definition rt_source_base (source:normalized_module) : option nat :=
  match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with
    | [function]=>Some (normalized_rewrite_fresh_base function) | _=>None end
  | _=>None end.

(** Every path of a strict FP32 FMA in the function body, in the path scheme of [normalized_edit_region]: a body
    path [[k]] edits the body starting at the [k]-th instruction; [0::rest] at a [for] descends into its region and
    [0::rest] / [1::rest] at an [if] into its branches. Bodies after a vector, packet or macro instruction are not
    searched. The search is untrusted: [rna_prepare] checks whatever path it returns. *)
Definition rt_shift (path:list nat) := match path with k::rest=>S k::rest | []=>[] end.
Fixpoint rt_region_paths (region:normalized_region) {struct region} : list (list nat) :=
  match region with NormalizedRegion _ body=>rt_body_paths body end
with rt_body_paths (body:normalized_body) {struct body} : list (list nat) :=
  match body with
  | NormalizedDo instruction following=>
    (match instruction with
     | NormalizedPrimitiveInstruction operation=>match rt_decode_fma operation with Some _=>[[0%nat]] | None=>[] end
     | _=>[] end)++map (cons 0%nat) (rt_instruction_paths instruction)++map rt_shift (rt_body_paths following)
  | _=>[] end
with rt_instruction_paths (instruction:normalized_instruction) {struct instruction} : list (list nat) :=
  match instruction with
  | NormalizedForInstruction _ body=>rt_region_paths body
  | NormalizedIfInstruction _ yes no=>map (cons 0%nat) (rt_region_paths yes)++map (cons 1%nat) (rt_region_paths no)
  | _=>[] end.
Definition rt_source_paths (source:normalized_module) : list (list nat) :=
  match module_items source with
  | [GpuModuleItem gpu]=>match gpu_module_functions gpu with
    | [function]=>rt_region_paths (function_body function) | _=>[] end
  | _=>[] end.

(** The request: one site (the FMA path), no integers or strings. *)
Definition rt_requestb (parameters:pass_parameters) :=
  match parameter_sites parameters,parameter_integers parameters,parameter_strings parameters with
  | _::_,[],[]=>true | _,_,_=>false end.
Definition round_tf32_rna_source (parameters:pass_parameters) (source:normalized_module) : option normalized_module :=
  if rt_requestb parameters then
    match rt_source_base source with
    | Some base=>match normalized_edit_source (fun _=>rt_fma_edit base) (parameter_sites parameters) source with
      | Some edited=>normalized_edit_source (fun _=>rt_root_edit base) [0%nat] edited
      | None=>None end
    | None=>None end
  else None.

Theorem round_tf32_rna_refuses_malformed : forall parameters source,
  rt_requestb parameters=false -> round_tf32_rna_source parameters source=None.
Proof. intros parameters source Malformed;unfold round_tf32_rna_source;rewrite Malformed;reflexivity. Qed.
Theorem rt_fma_edit_requires_fma : forall base body next,
  rt_fma_edit base body=Some next -> exists operation following a b c r,
    body=NormalizedDo (NormalizedPrimitiveInstruction operation) following /\ rt_decode_fma operation=Some (a,b,c,r).
Proof.
  intros base body next Edit;unfold rt_fma_edit in Edit.
  destruct body as [|[operation| | |] following| | |];try discriminate.
  destruct (rt_decode_fma operation) as [[[[a b] c] r]|] eqn:Decoded;[|discriminate].
  exists operation,following,a,b,c,r;split;[reflexivity|exact Decoded].
Qed.
