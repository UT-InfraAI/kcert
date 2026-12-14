(** * Advisory LLVM loop hints: retain the entire normalized loop unchanged.
    The hint has no operational meaning. It requests downstream optimization;
    source admission and decoded equivalence are still checked in the extension. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.ir Require Import StaticTypes NormalizedPrimitive NormalizedVector NormalizedPacket NormalizedMacro NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.problem Require Import PassInterface.
From Kcert.Forms.integer_operands Require Import Rewrite.
Import ListNotations.
Open Scope string_scope.
Definition unroll_hint_operation count operation :=
  {|primitive_name:=primitive_name operation;primitive_operands:=primitive_operands operation;
    primitive_results:=primitive_results operation;primitive_attributes:=[("loop_annotation",LoopUnrollCount count)];
    primitive_region_count:=primitive_region_count operation;primitive_static_site:=primitive_static_site operation|}.
Lemma unroll_hint_header_identical : forall count operation iw env,
  loop_unroll_count_validb count=true -> primitive_name operation="scf.for" -> primitive_attributes operation=[] ->
  decode_structured_header iw env "scf.for" 1 (unroll_hint_operation count operation)=
  decode_structured_header iw env "scf.for" 1 operation.
Proof.
  intros count operation iw env Count Name Attrs.
  assert (Hint:structured_attributes_validb "scf.for" [("loop_annotation",LoopUnrollCount count)]=true).
  { change (loop_unroll_count_validb count=true);exact Count. }
  unfold decode_structured_header,unroll_hint_operation.
  cbn -[structured_attributes_validb loop_unroll_count_validb decode_annotations operand_typesb String.eqb Nat.eqb].
  rewrite Name,Attrs,Hint;reflexivity.
Qed.
Theorem unroll_hint_instruction_identical : forall count operation body iw env,
  loop_unroll_count_validb count=true -> primitive_name operation="scf.for" -> primitive_attributes operation=[] ->
  decode_normalized_instruction iw env (NormalizedForInstruction (unroll_hint_operation count operation) body)=
  decode_normalized_instruction iw env (NormalizedForInstruction operation body).
Proof.
  intros;cbn -[decode_structured_header decode_normalized_region finish_decoded_instruction].
  rewrite (unroll_hint_header_identical count operation iw env H H0 H1).
  reflexivity.
Qed.
Fixpoint unroll_hint_region (count:Z) (path:list nat) (region:normalized_region) {struct region} : option normalized_region :=
  match region with NormalizedRegion header body=>match unroll_hint_body count path body with
    | Some next=>Some (NormalizedRegion header next) | None=>None end end
with unroll_hint_body (count:Z) (path:list nat) (body:normalized_body) {struct body} : option normalized_body :=
  match body,path with
  | NormalizedDo instruction following,0%nat::rest=>match unroll_hint_instruction count rest instruction with
      | Some next=>Some (NormalizedDo next following) | None=>None end
  | NormalizedDo instruction following,S position::rest=>match unroll_hint_body count (position::rest) following with
      | Some next=>Some (NormalizedDo instruction next) | None=>None end
  | NormalizedVectorDo transport following,position::rest=>
      let width:=List.length (normalized_vector_expansion transport) in
      if Nat.leb width position then match unroll_hint_body count ((position-width)%nat::rest) following with
      | Some next=>Some (NormalizedVectorDo transport next)|None=>None end else None
  | NormalizedPacketDo packet following,position::rest=>
      let width:=List.length (fp16_packet_expansion packet) in
      if Nat.leb width position then match unroll_hint_body count ((position-width)%nat::rest) following with
      | Some next=>Some (NormalizedPacketDo packet next)|None=>None end else None
  | NormalizedMacroDo macro following,position::rest=>
      let width:=List.length (normalized_macro_expansion macro) in
      if Nat.leb width position then match unroll_hint_body count ((position-width)%nat::rest) following with
      | Some next=>Some (NormalizedMacroDo macro next)|None=>None end else None
  | _,_=>None end
with unroll_hint_instruction (count:Z) (path:list nat) (instruction:normalized_instruction) {struct instruction} : option normalized_instruction :=
  match instruction,path with
  | NormalizedForInstruction operation body,[]=>
      if String.eqb (primitive_name operation) "scf.for" && Nat.eqb (primitive_region_count operation) 1 &&
          no_attributes (primitive_attributes operation) && loop_unroll_count_validb count
      then Some (NormalizedForInstruction (unroll_hint_operation count operation) body) else None
  | NormalizedForInstruction operation body,_::_=>match unroll_hint_region count path body with
      | Some next=>Some (NormalizedForInstruction operation next) | None=>None end
  | NormalizedIfInstruction operation yes no,0%nat::rest=>match unroll_hint_region count rest yes with
      | Some next=>Some (NormalizedIfInstruction operation next no) | None=>None end
  | NormalizedIfInstruction operation yes no,1%nat::rest=>match unroll_hint_region count rest no with
      | Some next=>Some (NormalizedIfInstruction operation yes next) | None=>None end
  | _,_=>None end.
Definition unroll_hint_source parameters source :=
  match parameter_integers parameters,parameter_strings parameters,module_items source with
  | [count],[],[GpuModuleItem gpu]=>match gpu_module_functions gpu with [function]=>
      match unroll_hint_region count (parameter_sites parameters) (function_body function) with
      | Some body=>Some {|module_header:=module_header source;module_symbol:=module_symbol source;
          module_attributes:=module_attributes source;module_items:=[GpuModuleItem
            {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
              gpu_module_attributes:=gpu_module_attributes gpu;
              gpu_module_functions:=[operand_function_body function body]|}]|}
      | None=>None end | _=>None end
  | _,_,_=>None end.
Theorem unroll_hint_selected_body_retained : forall count operation body next,
  unroll_hint_instruction count [] (NormalizedForInstruction operation body)=Some next ->
  next=NormalizedForInstruction (unroll_hint_operation count operation) body /\
  loop_unroll_count_validb count=true /\ primitive_name operation="scf.for" /\ primitive_attributes operation=[].
Proof.
  intros count operation body next Checked;cbn [unroll_hint_instruction] in Checked.
  destruct (_ && _ && _ && _)%bool eqn:Valid;[|discriminate].
  inversion Checked;subst;repeat rewrite Bool.andb_true_iff in Valid.
  destruct Valid as [[[Name Regions] Attrs] Count].
  apply String.eqb_eq in Name;apply no_attributes_spec in Attrs.
  repeat split;assumption || reflexivity.
Qed.
