(** * [loop.map_group_pipeline] (#1639 part B): the normalized candidate and its structured expectation.
    The candidate is written in normalized IR from the source stage's own normalized body (as
    [row_scan_stage] writes [staged_module]); the pass later decodes it and compares the decoded body with
    [gp_expected] ([structured_region_equalb]), so this builder needs no proof. One workgroup runs one group
    [(r, d)]; [T] threads stride the copy and both phase loops (design 6.1.c, SK variant):
<<
    prefix
    bid = gpu.block_id x; tid = gpu.thread_id x; cD = D; cT = T
    r = bid / cD; d = bid mod cD; active = r < rows; zero = 0         (r and d reuse the source inductions)
    setup; X                                                         (the source's, unchanged)
    base_e = CR_e * r + CD_e * d                                     (one per staged view e)
    cSZ = SZ_z; zhi = active ? cSZ : zero
    for e in [tid, zhi) step cT { g = base_z + e; v = z[g]; W_z[e] = v }
    gpu.barrier
    lo1' = lo1 + tid; hi1' = active ? hi1 : lo1
    for i1 in [lo1', hi1') step cT { A' }                            (A' = A with z loads from W_z, T stores duplicated)
    gpu.barrier
    lo2' = lo2 + tid; hi2' = active ? hi2 : lo2
    for i2 in [lo2', hi2') step cT { B' }                            (B' = B with z and T loads from workgroup copies)
    gpu.return
>>
    Inactive blocks ([r >= rows], the grid is sized from the row bound) run empty loops, so both barriers stay
    top-level and block-uniform. The workgroup copies are function workgroup attributions, one per staged
    view, FP32, [SZ_e] words each. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat NArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingBits RuntimeBinding RuntimeTypes StructuredIR NormalizedTypes
  NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import ByteEncoding ByteMemory Memref LaunchContext StaticAttributions.
From Kcert.Spec.target Require Import Launch Barrier.
From Kcert.Analyses Require Import rewrite.NormalizedSourceRewrite.
From Kcert.Analyses.samefusion Require Import SameGroupKeepForm.
From Kcert.Analyses.groupmap Require Import GroupRedirect.
From Kcert.Forms.loop_map_group_pipeline Require Import Form.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.
Open Scope Z_scope.

(** ** Normalized helpers. *)
Definition gn_prim name operands results attributes regions site :=
  {|primitive_name:=name;primitive_operands:=operands;primitive_results:=results;
    primitive_attributes:=attributes;primitive_region_count:=regions;primitive_static_site:=site|}.
Definition gn_ix := NormalizedIndex.
Definition gn_op id name operands results attributes :=
  NormalizedPrimitiveInstruction (gn_prim name operands results attributes 0 (N.of_nat id)).
Definition gn_const id value := gn_op id "arith.constant" [] [(id,gn_ix)] [("value",IntegerLiteral value gn_ix)].
Definition gn_bin id name left right := gn_op id name [(left,gn_ix);(right,gn_ix)] [(id,gn_ix)] [].
Definition gn_below id left right :=
  gn_op id "arith.cmpi" [(left,gn_ix);(right,gn_ix)] [(id,NormalizedInteger 1 Signless)] [("predicate",ComparisonPredicate ULt)].
Definition gn_select id condition yes no :=
  gn_op id "arith.select" [(condition,NormalizedInteger 1 Signless);(yes,gn_ix);(no,gn_ix)] [(id,gn_ix)] [].
Definition gn_query id name := gn_op id name [] [(id,gn_ix)] [("dimension",DimensionAttribute AxisX)].
Definition gn_barrier (site:N) := NormalizedPrimitiveInstruction (gn_prim "gpu.barrier" [] [] [] 0 site).
Definition gn_region arguments body :=
  NormalizedRegion {|normalized_block_count:=1;normalized_block_arguments:=arguments;normalized_region_attributes:=[]|} body.
Definition gn_sequence items body := fold_right NormalizedDo body items.
Definition gn_f32 := NormalizedFloating Binary32.
Definition gn_wtype (e:gr_entry) := NormalizedFloatingMemref Binary32 WorkgroupSpace [Some (ge_sz e)] NormalizedIdentity.

(** ** Load and store redirection on normalized bodies; the temporaries are numbered as [gr_redirect] numbers them. *)
Definition gn_find (entries:list gr_entry) v := find (fun e => Nat.eqb (ge_view e) v) entries.

Definition gn_sub next idx base := gn_bin next "arith.subi" idx base.

Definition gn_primitive (find dfind:nat -> option gr_entry) next (p:normalized_primitive)
    : option (list normalized_instruction * nat) :=
  if String.eqb (primitive_name p) "memref.load" then
    match primitive_operands p with
    | [(v,_);(idx,NormalizedIndex)] =>
        match find v with
        | Some e => Some ([gn_sub next idx (ge_base e);
            NormalizedPrimitiveInstruction (gn_prim "memref.load" [(ge_wview e,gn_wtype e);(next,gn_ix)]
              (primitive_results p) (primitive_attributes p) 0 (primitive_static_site p))], S next)
        | None => None end
    | _ => None end
  else if String.eqb (primitive_name p) "memref.store" then
    match primitive_operands p with
    | [(x,xt);(v,_);(idx,NormalizedIndex)] =>
        match dfind v with
        | Some e => Some ([NormalizedPrimitiveInstruction p; gn_sub next idx (ge_base e);
            NormalizedPrimitiveInstruction (gn_prim "memref.store" [(x,xt);(ge_wview e,gn_wtype e);(next,gn_ix)]
              [] (primitive_attributes p) 0 (primitive_static_site p))], S next)
        | None => None end
    | _ => None end
  else None.

Fixpoint gn_redirect_region (find dfind:nat -> option gr_entry) (next:nat) (r:normalized_region) {struct r}
    : normalized_region * nat :=
  match r with
  | NormalizedRegion h b => let '(b', n) := gn_redirect_body find dfind next b in (NormalizedRegion h b', n)
  end
with gn_redirect_body (find dfind:nat -> option gr_entry) (next:nat) (b:normalized_body) {struct b}
    : normalized_body * nat :=
  match b with
  | NormalizedEnd p => (NormalizedEnd p, next)
  | NormalizedDo (NormalizedPrimitiveInstruction p) rest =>
      match gn_primitive find dfind next p with
      | Some (items, next') =>
          let '(rest', n) := gn_redirect_body find dfind next' rest in (gn_sequence items rest', n)
      | None =>
          let '(rest', n) := gn_redirect_body find dfind next rest in
          (NormalizedDo (NormalizedPrimitiveInstruction p) rest', n)
      end
  | NormalizedDo (NormalizedIfInstruction p yes no) rest =>
      let '(yes', n1) := gn_redirect_region find dfind next yes in
      let '(no', n2) := gn_redirect_region find dfind n1 no in
      let '(rest', n3) := gn_redirect_body find dfind n2 rest in
      (NormalizedDo (NormalizedIfInstruction p yes' no') rest', n3)
  | NormalizedDo (NormalizedForInstruction p body) rest =>
      let '(body', n1) := gn_redirect_region find dfind next body in
      let '(rest', n2) := gn_redirect_body find dfind n1 rest in
      (NormalizedDo (NormalizedForInstruction p body') rest', n2)
  | NormalizedDo i rest => let '(rest', n) := gn_redirect_body find dfind next rest in (NormalizedDo i rest', n)
  | NormalizedVectorDo t rest => let '(rest', n) := gn_redirect_body find dfind next rest in (NormalizedVectorDo t rest', n)
  | NormalizedPacketDo t rest => let '(rest', n) := gn_redirect_body find dfind next rest in (NormalizedPacketDo t rest', n)
  | NormalizedMacroDo t rest => let '(rest', n) := gn_redirect_body find dfind next rest in (NormalizedMacroDo t rest', n)
  end.

(** ** Splitting the source's normalized body at its loops. *)
Fixpoint gn_until_for (b:normalized_body)
    : option (list normalized_instruction * normalized_primitive * normalized_region * normalized_body) :=
  match b with
  | NormalizedDo (NormalizedForInstruction p r) rest => Some ([], p, r, rest)
  | NormalizedDo i rest =>
      match gn_until_for rest with Some (l, p, r, t) => Some (i :: l, p, r, t) | None => None end
  | _ => None end.

Record gn_source := {
  gs_prefix : list normalized_instruction; gs_end : normalized_primitive;
  gs_setup : list normalized_instruction; gs_X : list normalized_instruction;
  gs_aop : normalized_primitive; gs_aregion : normalized_region;
  gs_bop : normalized_primitive; gs_bregion : normalized_region;
}.

Definition gn_split (body:normalized_body) : option gn_source :=
  match gn_until_for body with
  | Some (prefix, _, NormalizedRegion _ rowbody, NormalizedEnd ret) =>
      match gn_until_for rowbody with
      | Some (setup, _, NormalizedRegion _ dbody, NormalizedEnd _) =>
          match gn_until_for dbody with
          | Some (X, aop, aregion, NormalizedDo (NormalizedForInstruction bop bregion) (NormalizedEnd _)) =>
              Some {| gs_prefix := prefix; gs_end := ret; gs_setup := setup; gs_X := X;
                      gs_aop := aop; gs_aregion := aregion; gs_bop := bop; gs_bregion := bregion |}
          | _ => None end
      | _ => None end
  | _ => None end.

(** ** Identifier layout above the plan's last identifier [N := gpp_next plan]. *)
Section Layout.
Variable N : nat.
Definition gk_bid := N. Definition gk_tid := (N+1)%nat. Definition gk_cD := (N+2)%nat. Definition gk_cT := (N+3)%nat.
Definition gk_active := (N+4)%nat. Definition gk_zero := (N+5)%nat. Definition gk_cSZ := (N+6)%nat.
Definition gk_zhi := (N+7)%nat. Definition gk_e := (N+8)%nat. Definition gk_g := (N+9)%nat. Definition gk_v := (N+10)%nat.
Definition gk_lo1 := (N+11)%nat. Definition gk_hi1 := (N+12)%nat. Definition gk_lo2 := (N+13)%nat.
Definition gk_hi2 := (N+14)%nat.
Definition gk_temp (i k:nat) := (N+16+4*i+k)%nat.
Definition gk_site_copy := N.of_nat (N+15). Definition gk_site_phase := N.of_nat (N+16).
End Layout.

Fixpoint gk_number {A} (i:nat) (l:list A) : list (nat * A) :=
  match l with [] => [] | x :: rest => (i, x) :: gk_number (S i) rest end.

(** ** The normalized kernel. *)
Section Kernel.
Variables (plan:group_pipeline_plan) (threads:Z) (zt:normalized_type) (src:gn_source).
Let F := gpp_F plan.
Let N := gpp_next plan.
Let ez := match gpp_entriesB plan with e :: _ => e | [] => {| ge_view := 0; ge_wview := 0; ge_base := 0;
  ge_cr := 0; ge_cd := 0; ge_sz := 0 |} end.

Definition gn_base (p:nat * gr_entry) :=
  let '(i, e) := p in
  [gn_const (gk_temp N i 0) (ge_cr e); gn_bin (gk_temp N i 1) "arith.muli" (gkf_row F) (gk_temp N i 0);
   gn_const (gk_temp N i 2) (ge_cd e); gn_bin (gk_temp N i 3) "arith.muli" (gkf_d F) (gk_temp N i 2);
   gn_bin (ge_base e) "arith.addi" (gk_temp N i 1) (gk_temp N i 3)].

Definition gn_copy :=
  NormalizedForInstruction (gn_prim "scf.for" [(gk_tid N,gn_ix);(gk_zhi N,gn_ix);(gk_cT N,gn_ix)] [] [] 1 0)
    (gn_region [(gk_e N,gn_ix)] (gn_sequence
       [gn_bin (gk_g N) "arith.addi" (ge_base ez) (gk_e N);
        gn_op (gk_v N) "memref.load" [(gpp_z plan,zt);(gk_g N,gn_ix)] [(gk_v N,gn_f32)] [];
        NormalizedPrimitiveInstruction (gn_prim "memref.store" [(gk_v N,gn_f32);(ge_wview ez,gn_wtype ez);(gk_e N,gn_ix)]
          [] [] 0 (N.of_nat (gk_v N)))]
       (NormalizedEnd (gn_prim "scf.yield" [] [] [] 0 0)))).

Definition gn_phase (source:normalized_primitive) lower upper region :=
  NormalizedForInstruction (gn_prim "scf.for" [(lower,gn_ix);(upper,gn_ix);(gk_cT N,gn_ix)] []
    (primitive_attributes source) 1 (primitive_static_site source)) region.

Definition gn_kernel_body : normalized_body :=
  let '(aregion, n1) := gn_redirect_region (gn_find (gpp_entriesA plan)) (gn_find (gpp_dupsA plan)) (gpp_tmp plan)
                          (gs_aregion src) in
  let '(bregion, _) := gn_redirect_region (gn_find (gpp_entriesB plan)) (fun _ => None) n1 (gs_bregion src) in
  gn_sequence (gs_prefix src ++
    [gn_query (gk_bid N) "gpu.block_id"; gn_query (gk_tid N) "gpu.thread_id";
     gn_const (gk_cD N) (gpp_D plan); gn_const (gk_cT N) threads;
     gn_bin (gkf_row F) "arith.divui" (gk_bid N) (gk_cD N); gn_bin (gkf_d F) "arith.remui" (gk_bid N) (gk_cD N);
     gn_below (gk_active N) (gkf_row F) (gkf_upper F); gn_const (gk_zero N) 0] ++
    gs_setup src ++ gs_X src ++ flat_map gn_base (gk_number 0 (gpp_entriesB plan)) ++
    [gn_const (gk_cSZ N) (ge_sz ez); gn_select (gk_zhi N) (gk_active N) (gk_cSZ N) (gk_zero N); gn_copy;
     gn_barrier (gk_site_copy N);
     gn_bin (gk_lo1 N) "arith.addi" (gkf_lo1 F) (gk_tid N); gn_select (gk_hi1 N) (gk_active N) (gkf_hi1 F) (gkf_lo1 F);
     gn_phase (gs_aop src) (gk_lo1 N) (gk_hi1 N) aregion;
     gn_barrier (gk_site_phase N);
     gn_bin (gk_lo2 N) "arith.addi" (gkf_lo2 F) (gk_tid N); gn_select (gk_hi2 N) (gk_active N) (gkf_hi2 F) (gkf_lo2 F);
     gn_phase (gs_bop src) (gk_lo2 N) (gk_hi2 N) bregion])
    (NormalizedEnd (gs_end src)).

Definition gn_workgroup := map (fun e => (ge_wview e, gn_wtype e)) (gpp_entriesB plan).

Definition gn_kernel_function (source:normalized_function) (shape:launch_shape) : normalized_function :=
  {|function_operation:=function_operation source;function_symbol:=function_symbol source;
    function_parameters:=function_parameters source;function_returns:=function_returns source;
    function_workgroup:=gn_workgroup;function_private:=[];
    function_attributes:=normalized_rewrite_launch_attributes shape (function_attributes source);
    function_region_count:=function_region_count source;function_extra_fields:=function_extra_fields source;
    function_operands:=function_operands source;function_results:=function_results source;
    function_body:=gn_region (function_parameters source ++ gn_workgroup) gn_kernel_body|}.

(** ** The structured expectation: what the decoder must return for [gn_kernel_body]. *)
Definition sk_const iw id value :=
  ScalarInstruction id (scalar_declaration (Constant (normalize_bits iw Index value)) [] Index []) [].
Definition sk_bin id opcode left right :=
  ScalarInstruction id (scalar_declaration (Binary opcode) [Index;Index] Index []) [left;right].
Definition sk_below id left right :=
  ScalarInstruction id (scalar_declaration (Compare ULt) [Index;Index] (Integer W1) []) [left;right].
Definition sk_select id condition yes no :=
  ScalarInstruction id (scalar_declaration Select [Integer W1;Index;Index] Index []) [condition;yes;no].
Definition sk_query id kind :=
  GpuIdentityInstruction id {|identity_kind:=kind;identity_axis:=AxisX;identity_result:=Index;identity_operands:=[];
    identity_properties:=[]|} [].
Definition sk_barrier site :=
  BarrierInstruction {|barrier_site:=site;barrier_operand_types:=[];barrier_result_types:=[];barrier_properties:=[]|} [].
Definition sk_for lower upper step induction body := ForInstruction lower upper step induction [] [] [] [] body.

Definition sk_base iw (p:nat * gr_entry) :=
  let '(i, e) := p in
  [sk_const iw (gk_temp N i 0) (ge_cr e); sk_bin (gk_temp N i 1) Mul (gkf_row F) (gk_temp N i 0);
   sk_const iw (gk_temp N i 2) (ge_cd e); sk_bin (gk_temp N i 3) Mul (gkf_d F) (gk_temp N i 2);
   sk_bin (ge_base e) Add (gk_temp N i 1) (gk_temp N i 3)].

Definition sk_copy :=
  sk_for (gk_tid N) (gk_zhi N) (gk_cT N) (gk_e N)
    (RegionDo (sk_bin (gk_g N) Add (ge_base ez) (gk_e N))
    (RegionDo (LoadInstruction (gk_v N) (gpp_z plan) [gk_g N])
    (RegionDo (StoreInstruction (ge_wview ez) (gk_v N) [gk_e N]) (RegionEnd YieldExit [])))).

(** The kernel's instructions before its terminator. *)
Definition gp_kernel_instructions iw : list structured_instruction :=
  gkf_prefix F ++
  [sk_query (gk_bid N) GpuBlockId; sk_query (gk_tid N) GpuThreadId;
   sk_const iw (gk_cD N) (gpp_D plan); sk_const iw (gk_cT N) threads;
   sk_bin (gkf_row F) DivU (gk_bid N) (gk_cD N); sk_bin (gkf_d F) RemU (gk_bid N) (gk_cD N);
   sk_below (gk_active N) (gkf_row F) (gkf_upper F); sk_const iw (gk_zero N) 0] ++
  gkf_setup F ++ gkf_X F ++ flat_map (sk_base iw) (gk_number 0 (gpp_entriesB plan)) ++
  [sk_const iw (gk_cSZ N) (ge_sz ez); sk_select (gk_zhi N) (gk_active N) (gk_cSZ N) (gk_zero N); sk_copy;
   sk_barrier (gk_site_copy N);
   sk_bin (gk_lo1 N) Add (gkf_lo1 F) (gk_tid N); sk_select (gk_hi1 N) (gk_active N) (gkf_hi1 F) (gkf_lo1 F);
   sk_for (gk_lo1 N) (gk_hi1 N) (gk_cT N) (gkf_i1 F) (gpp_bodyA plan);
   sk_barrier (gk_site_phase N);
   sk_bin (gk_lo2 N) Add (gkf_lo2 F) (gk_tid N); sk_select (gk_hi2 N) (gk_active N) (gkf_hi2 F) (gkf_lo2 F);
   sk_for (gk_lo2 N) (gk_hi2 N) (gk_cT N) (gkf_i2 F) (gpp_bodyB plan)].

Definition gp_expected iw : structured_region :=
  fold_right RegionDo (RegionEnd ReturnExit []) (gp_kernel_instructions iw).
End Kernel.

(** ** The candidate module. *)
Definition gp_shape grid threads : launch_shape :=
  {|launch_grid:={|dim_x:=grid;dim_y:=1;dim_z:=1|};launch_block:={|dim_x:=threads;dim_y:=1;dim_z:=1|}|}.

(** The launch: [grid] workgroups ([Rm * D], one per group) of [threads] lanes. *)
Definition gp_launch grid threads : launch_shape := gp_shape grid threads.

(** The workgroup attributions the decoder returns for [gn_workgroup]: one dense FP32 word array of [SZ_e]
    words per staged view (compared by the pass, as [row_scan_stage]'s [staged_declarations]). *)
Definition gp_declaration (e:gr_entry) : static_attribution :=
  {|attribution_identity:=ge_wview e;attribution_kind_id:=WorkgroupAttribution;attribution_element:=Store32;
    attribution_format:=Some Binary32;attribution_offset:=0;attribution_extents:=[ge_sz e];attribution_strides:=[1]|}.
Definition gp_declarations (plan:group_pipeline_plan) : list static_attribution := map gp_declaration (gpp_entriesB plan).

Definition gp_param_type (function:normalized_function) v : option normalized_type :=
  match find (fun p => Nat.eqb (fst p) v) (function_parameters function) with Some p => Some (snd p) | None => None end.

Definition gp_candidate_module (plan:group_pipeline_plan) threads grid (source:normalized_module) : option normalized_module :=
  match module_items source with
  | [GpuModuleItem gpu] => match gpu_module_functions gpu with
    | [function] =>
        match function_body function, gp_param_type function (gpp_z plan) with
        | NormalizedRegion _ body, Some zt =>
            match gn_split body with
            | Some src => Some {|module_header:=module_header source;module_symbol:=module_symbol source;
                module_attributes:=module_attributes source;module_items:=[GpuModuleItem
                  {|gpu_module_header:=gpu_module_header gpu;gpu_module_symbol:=gpu_module_symbol gpu;
                    gpu_module_attributes:=gpu_module_attributes gpu;
                    gpu_module_functions:=[gn_kernel_function plan threads zt src function (gp_shape grid threads)]|}]|}
            | None => None end
        | _, _ => None end
    | _ => None end
  | _ => None end.
