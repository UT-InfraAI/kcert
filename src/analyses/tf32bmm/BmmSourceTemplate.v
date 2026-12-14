(** The accepted decoded source of a batched matrix product (#1688, [contraction.tf32_mma_bmm]).

    for b < batches { for pn < M*N { [m = pn / N; n = pn mod N]           (flattened, three loops)
    for b < batches { for m < M { for n < N {                             (four loops)
      dot = for k < K iter_args(acc = +0.0) {
        av = A[b*SA + m*P + k]  |  A[b*SA + k*P + m]                      (a transposed A)
        bv = B[(b/g)*SB + k*N + n]  |  B[(b/g)*SB + n*Q + k]              (a transposed B)
        next = fma(av, bv, acc)  |  fma(rna av, rna bv, acc) }            (the single-TF32 body, #581)
      C[b*SC + m*N + n] = dot

    [batches] is a caller scalar or a root constant; every other size is a root constant; [g >= 1] (one B slice is
    shared by [g] consecutive batches).

    The index arithmetic is not matched by position. Every index instruction is evaluated symbolically as an integer
    combination of [b], [b/g], [m], [n], [k] and 1 ([bl]); the value an SSA name holds is that combination modulo
    [2^64], so only the final load and store indices need bounds. An instruction the evaluation does not follow
    leaves its result unknown, and an unknown load or store index is refused. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeTypes RuntimeBinding StructuredIR FloatingBits FloatingCompute FloatingValue FloatingOps.
From Kcert.Spec.machine Require Import Memref OrderedTileGemm.
From Kcert.Analyses.execution Require Import StructuredEquality IterationFootprints.
From Kcert.Analyses.integer Require Import SubgroupCallerViews SubgroupInputPositions.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax WarpFoldNormalized.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(** ** Symbolic index values *)
Record bl := {bl_b:Z;bl_q:Z;bl_m:Z;bl_n:Z;bl_k:Z;bl_c:Z}.
Definition bl_const c := {|bl_b:=0;bl_q:=0;bl_m:=0;bl_n:=0;bl_k:=0;bl_c:=c|}.
Definition bl_add x y := {|bl_b:=bl_b x+bl_b y;bl_q:=bl_q x+bl_q y;bl_m:=bl_m x+bl_m y;bl_n:=bl_n x+bl_n y;
  bl_k:=bl_k x+bl_k y;bl_c:=bl_c x+bl_c y|}.
Definition bl_scale c x := {|bl_b:=c*bl_b x;bl_q:=c*bl_q x;bl_m:=c*bl_m x;bl_n:=c*bl_n x;bl_k:=c*bl_k x;bl_c:=c*bl_c x|}.
Definition bl_eqb x y := (bl_b x=?bl_b y) && (bl_q x=?bl_q y) && (bl_m x=?bl_m y) && (bl_n x=?bl_n y) &&
  (bl_k x=?bl_k y) && (bl_c x=?bl_c y).
Definition bl_batch := {|bl_b:=1;bl_q:=0;bl_m:=0;bl_n:=0;bl_k:=0;bl_c:=0|}.
Definition bl_group := {|bl_b:=0;bl_q:=1;bl_m:=0;bl_n:=0;bl_k:=0;bl_c:=0|}.
Definition bl_row := {|bl_b:=0;bl_q:=0;bl_m:=1;bl_n:=0;bl_k:=0;bl_c:=0|}.
Definition bl_col := {|bl_b:=0;bl_q:=0;bl_m:=0;bl_n:=1;bl_k:=0;bl_c:=0|}.
Definition bl_depth := {|bl_b:=0;bl_q:=0;bl_m:=0;bl_n:=0;bl_k:=1;bl_c:=0|}.
(** The flattened output column [m*N + n]. *)
Definition bl_flat n := {|bl_b:=0;bl_q:=0;bl_m:=n;bl_n:=1;bl_k:=0;bl_c:=0|}.
Definition bl_value g x b m n k := bl_b x*b+bl_q x*(b/g)+bl_m x*m+bl_n x*n+bl_k x*k+bl_c x.
Definition bl_constant x := if bl_eqb x (bl_const (bl_c x)) then Some (bl_c x) else None.

Definition bs_env := list (nat*bl).
Fixpoint bs_find (syms:bs_env) id : option bl := match syms with
  | []=>None | (name,value)::rest=>if Nat.eqb name id then Some value else bs_find rest id end.
(** One pure instruction. [cols]: the declared N; [g]: the batch group. The quotient and remainder are followed only
    for [b / g] and for the flattened column by N. *)
Definition bs_step cols g (syms:bs_env) instruction : bs_env := match instruction with
  | ScalarInstruction result operation operands=>match scalar_result operation with
    | Index=>match scalar_instruction operation,operands with
      | Constant value,[]=>(result,bl_const value)::syms
      | Binary opcode,[x;y]=>match bs_find syms x,bs_find syms y with
        | Some fx,Some fy=>match opcode with
          | Add=>(result,bl_add fx fy)::syms
          | Mul=>match bl_constant fy,bl_constant fx with
            | Some c,_=>(result,bl_scale c fx)::syms
            | None,Some c=>(result,bl_scale c fy)::syms
            | None,None=>syms end
          | DivU=>if bl_eqb fx bl_batch && bl_eqb fy (bl_const g) then (result,if g=?1 then bl_batch else bl_group)::syms
            else if bl_eqb fx (bl_flat cols) && bl_eqb fy (bl_const cols) then (result,bl_row)::syms else syms
          | RemU=>if bl_eqb fx (bl_flat cols) && bl_eqb fy (bl_const cols) then (result,bl_col)::syms else syms
          | _=>syms end
        | _,_=>syms end
      | _,_=>syms end
    | _=>syms end
  | _=>syms end.
Definition bs_run cols g syms prefix := fold_left (bs_step cols g) prefix syms.

(** Values known before a loop do not mention its index. *)
Definition bs_frozenb (keep:bl->bool) (syms:bs_env) := forallb (fun entry=>keep (snd entry)) syms.
Definition bl_rootb x := bl_eqb x (bl_const (bl_c x)).
Definition bl_batchb x := (bl_m x=?0) && (bl_n x=?0) && (bl_k x=?0).
Definition bl_rowb x := (bl_n x=?0) && (bl_k x=?0).
Definition bl_outputb x := bl_k x=?0.

(** ** The loop nest
    [bn_syntax]: the batch loop ([wf_row]), the next loop ([wf_column]: the flattened column, or the row of the
    four-loop form) and the fold with its tail and store. [bn_inner]: the column loop of the four-loop form. *)
Record bm_inner := {bi_prefix:list structured_instruction;bi_columns:nat;bi_column:nat}.
Record bm_nest := {bn_syntax:warp_fold_syntax;bn_inner:option bm_inner}.
Definition bm_output_region inner syntax := match inner with
  | None=>wf_column_region syntax
  | Some i=>fold_right RegionDo (RegionDo (ForInstruction (wf_zero syntax) (bi_columns i) (wf_one syntax) (bi_column i)
      [] [] [] [] (wf_column_region syntax)) (RegionEnd YieldExit [])) (bi_prefix i) end.
Definition bm_kernel nest := wf_kernel_with (bn_syntax nest) (bm_output_region (bn_inner nest) (bn_syntax nest)).

(** Parsing proposes; [bm_describe] compares the reconstruction with the actual body. *)
Definition bm_parse_leaf body := let '(prefix,tail):=wf_take_straight body in match tail with
  | RegionDo (ForInstruction _ count _ induction ((_::_) as arguments) initial results types foldbody) after=>
    match wf_parse_fold foldbody,wf_parse_tail after with
    | Some (instructions,yields),Some (tail,view,value,index)=>
      Some (prefix,count,induction,arguments,initial,results,types,instructions,yields,(tail,view,value,index))
    | _,_=>None end
  | _=>None end.
Definition bm_parse kernel : option bm_nest :=
  let '(root,tail):=wf_take_straight kernel in match tail with
  | RegionDo (ForInstruction zero rows one row [] [] [] [] rowbody) (RegionEnd ReturnExit [])=>
    let '(rowprefix,rowtail):=wf_take_straight rowbody in match rowtail with
    | RegionDo (ForInstruction _ columns _ column [] [] [] [] columnbody) (RegionEnd YieldExit [])=>
      let build inner body := match bm_parse_leaf body with
        | Some (prefix,count,induction,arguments,initial,results,types,instructions,yields,(tail,view,value,index))=>
          Some {|bn_inner:=inner;bn_syntax:={|
            wf_root:=root;wf_zero:=zero;wf_one:=one;wf_rows:=rows;wf_row:=row;wf_row_prefix:=rowprefix;
            wf_columns:=columns;wf_column:=column;wf_column_prefix:=prefix;wf_count:=count;wf_induction:=induction;
            wf_arguments:=arguments;wf_initial:=initial;wf_results:=results;wf_types:=types;
            wf_body:=instructions;wf_yields:=yields;wf_tail:=tail;wf_view:=view;wf_value:=value;wf_index:=index|}|}
        | None=>None end in
      let '(middle,rest):=wf_take_straight columnbody in match rest with
      | RegionDo (ForInstruction _ inner_columns _ inner_column [] [] [] [] body) (RegionEnd YieldExit [])=>
        build (Some {|bi_prefix:=middle;bi_columns:=inner_columns;bi_column:=inner_column|}) body
      | _=>build None columnbody end
    | _=>None end
  | _=>None end.
Definition bm_describe kernel := match bm_parse kernel with
  | Some nest=>if structured_region_equalb kernel (bm_kernel nest) then Some nest else None
  | None=>None end.
Theorem bm_describe_sound : forall kernel nest,bm_describe kernel=Some nest -> kernel=bm_kernel nest.
Proof.
  intros kernel nest Described;unfold bm_describe in Described.
  destruct (bm_parse kernel) as [found|];[|discriminate].
  destruct (structured_region_equalb kernel (bm_kernel found)) eqn:Same;[|discriminate];injection Described as <-.
  apply structured_region_equalb_spec;exact Same.
Qed.

(** ** Proposals: the batch group and the flattened column count *)
Definition bm_constant root id := match tc_root_constant root id Index with Some value=>value | None=>0 end.
(** The divisor of the first [divui] of [id]. *)
Fixpoint bm_divisor root id (prefix:list structured_instruction) : option Z := match prefix with
  | ScalarInstruction _ operation [x;y]::rest=>match scalar_instruction operation with
    | Binary DivU=>if Nat.eqb x id then Some (bm_constant root y) else bm_divisor root id rest
    | _=>bm_divisor root id rest end
  | _::rest=>bm_divisor root id rest
  | []=>None end.
Definition bm_first (first second:option Z) other := match first,second with
  | Some value,_=>value | None,Some value=>value | None,None=>other end.

(** ** The fold body: index code, the A load, index code, the B load, the arithmetic *)
Fixpoint bm_take_scalars (body:list structured_instruction) := match body with
  | ScalarInstruction r o a::rest=>let '(prefix,tail):=bm_take_scalars rest in (ScalarInstruction r o a::prefix,tail)
  | _=>([],body) end.
Record bm_body := {bb_first:list structured_instruction;bb_av:nat;bb_a:nat;bb_aidx:nat;
  bb_second:list structured_instruction;bb_bv:nat;bb_b:nat;bb_bidx:nat;bb_arith:list structured_instruction}.
Definition bm_body_list t := bb_first t++LoadInstruction (bb_av t) (bb_a t) [bb_aidx t]::
  bb_second t++LoadInstruction (bb_bv t) (bb_b t) [bb_bidx t]::bb_arith t.
Definition bm_split_body body : option bm_body := let '(first,rest):=bm_take_scalars body in match rest with
  | LoadInstruction av a [aidx]::rest=>let '(second,rest):=bm_take_scalars rest in match rest with
    | LoadInstruction bv b [bidx]::arith=>Some {|bb_first:=first;bb_av:=av;bb_a:=a;bb_aidx:=aidx;bb_second:=second;
        bb_bv:=bv;bb_b:=b;bb_bidx:=bidx;bb_arith:=arith|}
    | _=>None end
  | _=>None end.
(** The arithmetic after the loads, as the GEMM template states it: 15 instructions for the single-TF32 body. *)
Definition bm_arith_of (arith:list structured_instruction) := if Nat.eqb (List.length arith) 15 then GtTf32 else GtFma.
Definition bm_arith_ids (t:bm_body) : gm_ids :=
  let at_:=fun position=>nth position (bb_arith t) (UnsupportedInstruction EmptyString) in
  {|gid_pitch:=0;gid_columns:=0;gid_a:=bb_a t;gid_b:=bb_b t;gid_abase:=0;gid_cbase:=0;gid_aidx:=bb_aidx t;gid_bbase:=0;
    gid_bidx:=bb_bidx t;gid_av:=bb_av t;gid_bv:=bb_bv t;gid_prod:=0;
    gid_next:=tc_result (at_ (List.length (bb_arith t)-1)%nat);
    gid_cidx:=0;gid_bpitch:=0;gid_brows:=0;gid_bstride:=0;gid_bq:=0;gid_bbat:=0;gid_binner:=0;gid_keep:=0;gid_dot:=0;
    gid_ar:=0;gid_abat:=0;gid_arp:=0;gid_astride:=0;gid_split:=gm_tf32_propose at_ 0|}.

(** ** The declared product *)
Record bm_dims := {bd_m:Z;bd_n:Z;bd_k:Z;bd_g:Z;
  bd_at:bool;bd_sa:Z;bd_p:Z;       (* A[b*SA + m*P + k], transposed A[b*SA + k*P + m] *)
  bd_bt:bool;bd_sb:Z;bd_q:Z;       (* B[(b/g)*SB + k*N + n], transposed B[(b/g)*SB + n*Q + k] *)
  bd_sc:Z}.                        (* C[b*SC + m*N + n] *)
Definition bd_a_inner d m k := if bd_at d then k*bd_p d+m else m*bd_p d+k.
Definition bd_b_inner d n k := if bd_bt d then n*bd_q d+k else k*bd_n d+n.
Definition bd_a_index d b m k := b*bd_sa d+bd_a_inner d m k.
Definition bd_b_index d b n k := b/bd_g d*bd_sb d+bd_b_inner d n k.
Definition bd_c_index d b m n := b*bd_sc d+(m*bd_n d+n).
Definition bd_a_form d := {|bl_b:=bd_sa d;bl_q:=0;bl_m:=if bd_at d then 1 else bd_p d;bl_n:=0;
  bl_k:=if bd_at d then bd_p d else 1;bl_c:=0|}.
Definition bd_b_form d := {|bl_b:=if bd_g d=?1 then bd_sb d else 0;bl_q:=if bd_g d=?1 then 0 else bd_sb d;bl_m:=0;
  bl_n:=if bd_bt d then bd_q d else 1;bl_k:=if bd_bt d then 1 else bd_n d;bl_c:=0|}.
Definition bd_c_form d := {|bl_b:=bd_sc d;bl_q:=0;bl_m:=bd_n d;bl_n:=1;bl_k:=0;bl_c:=0|}.
(** The words of one A, B and C slice. *)
Definition bd_a_words d := bd_a_inner d (bd_m d-1) (bd_k d-1)+1.
Definition bd_b_words d := bd_b_inner d (bd_n d-1) (bd_k d-1)+1.
Definition bd_limit := 4611686018427387904.
(** Sizes: positive M, N, K and g; nonnegative strides; B slices and C slices that do not overlap; every index of the
    [cap >= 1] admitted batches inside its view, and views below [2^62] words. The strides have their own bound: with one
    batch, one B slice or [K = 1] no view extent limits them, and the plan converts them to machine naturals. *)
Definition bd_sizesb d cap ea eb ec :=
  (0<?bd_m d) && (0<?bd_n d) && (0<?bd_k d) && (1<=?bd_g d) && (0<=?bd_sa d) && (0<=?bd_p d) && (0<=?bd_q d) && (1<=?cap) &&
  (bd_b_words d<=?bd_sb d) && (bd_m d*bd_n d<=?bd_sc d) &&
  ((cap-1)*bd_sa d+bd_a_words d<=?ea) && ((cap-1)/bd_g d*bd_sb d+bd_b_words d<=?eb) &&
  ((cap-1)*bd_sc d+bd_m d*bd_n d<=?ec) &&
  (ea<?bd_limit) && (eb<?bd_limit) && (ec<?bd_limit) && (cap<?bd_limit) && (bd_k d<?bd_limit) && (bd_g d<?bd_limit) &&
  (bd_sa d<?bd_limit) && (bd_sb d<?bd_limit) && (bd_sc d<?bd_limit) && (bd_p d<?bd_limit) && (bd_q d<?bd_limit).

(** The strides and layouts of three index values. *)
Definition bm_read_dims m n k g fa fb fc :=
  let at_:=negb (bl_k fa=?1) in let bt:=negb ((bl_k fb=?n) && (bl_n fb=?1)) in
  {|bd_m:=m;bd_n:=n;bd_k:=k;bd_g:=g;bd_at:=at_;bd_sa:=bl_b fa;bd_p:=if at_ then bl_k fa else bl_m fa;
    bd_bt:=bt;bd_sb:=if g=?1 then bl_b fb else bl_q fb;bd_q:=if bt then bl_n fb else 0;bd_sc:=bl_b fc|}.

Record bm_recipe := {br_nest:bm_nest;br_body:bm_body;br_arith:gt_arithmetic;br_dims:bm_dims}.
Definition br_ids r := bm_arith_ids (br_body r).

(** The symbolic environments of the nest. *)
Section Symbols.
Variable nest:bm_nest.
Variable cols g:Z.
Let s:=bn_syntax nest.
Definition bm_root_syms := bs_run cols g [] (wf_root s).
Definition bm_row_syms := bs_run cols g ((wf_row s,bl_batch)::bm_root_syms) (wf_row_prefix s).
(** Before the leaf: the flattened column, or the row, its prefix and the column. *)
Definition bm_column_syms := (wf_column s,match bn_inner nest with None=>bl_flat cols | Some _=>bl_row end)::bm_row_syms.
Definition bm_entry_syms := match bn_inner nest with
  | None=>bm_column_syms
  | Some i=>(bi_column i,bl_col)::bs_run cols g bm_column_syms (bi_prefix i) end.
Definition bm_leaf_syms := bs_run cols g bm_entry_syms (wf_column_prefix s).
Definition bm_first_syms body := bs_run cols g ((wf_induction s,bl_depth)::bm_leaf_syms) (bb_first body).
Definition bm_second_syms body := bs_run cols g (bm_first_syms body) (bb_second body).
Definition bm_tail_syms := bs_run cols g bm_leaf_syms (wf_tail s).
End Symbols.
Definition bs_is syms id form := match bs_find syms id with Some found=>bl_eqb found form | None=>false end.
Definition bm_scalarsb (prefix:list structured_instruction) :=
  forallb (fun instruction=>match instruction with ScalarInstruction _ _ _=>true | _=>false end) prefix.

Definition bm_source_checkb nest body arith d :=
  let s:=bn_syntax nest in let cols:=bd_n d in let g:=bd_g d in
  let root:=bm_root_syms nest cols g in
  tc_root_constantsb (wf_root s) && bm_scalarsb (wf_row_prefix s) && bm_scalarsb (wf_column_prefix s) &&
  bm_scalarsb (wf_tail s) && bm_scalarsb (bb_first body) && bm_scalarsb (bb_second body) &&
  (match bn_inner nest with
   | None=>bs_is root (wf_columns s) (bl_const (bd_m d*cols))
   | Some i=>bm_scalarsb (bi_prefix i) && bs_is root (wf_columns s) (bl_const (bd_m d)) &&
     bs_is root (bi_columns i) (bl_const cols) && bs_frozenb bl_rowb (bs_run cols g (bm_column_syms nest cols g) (bi_prefix i)) end) &&
  bs_is root (wf_zero s) (bl_const 0) && bs_is root (wf_one s) (bl_const 1) && bs_is root (wf_count s) (bl_const (bd_k d)) &&
  bs_frozenb bl_rootb root && bs_frozenb bl_batchb (bm_row_syms nest cols g) &&
  bs_frozenb bl_outputb (bm_leaf_syms nest cols g) &&
  tc_instructions_equalb (wf_body s) (bm_body_list body) &&
  tc_instructions_equalb (map tc_erase (bb_arith body)) (gm_arith_template arith s (bm_arith_ids body)) &&
  (match arith with GtFma | GtTf32=>true | _=>false end) &&
  gm_split_checkb arith (wf_root s) (bm_arith_ids body) &&
  tc_nat_listb (wf_arguments s) [nth 0 (wf_arguments s) 0%nat] &&
  tc_nat_listb (wf_yields s) [gid_next (bm_arith_ids body)] &&
  tc_nat_listb (wf_results s) [wf_value s] &&
  (match wf_initial s with [init]=>tc_root_float_zero (wf_root s) init | _=>false end) &&
  bs_is (bm_first_syms nest cols g body) (bb_aidx body) (bd_a_form d) &&
  bs_is (bm_second_syms nest cols g body) (bb_bidx body) (bd_b_form d) &&
  bs_is (bm_tail_syms nest cols g) (wf_index s) (bd_c_form d).

Definition bm_recognize kernel : option bm_recipe := match bm_describe kernel with
  | Some nest=>let s:=bn_syntax nest in let root:=wf_root s in
    match bm_split_body (wf_body s) with
    | Some body=>
      let g:=match bm_divisor root (wf_row s) (wf_row_prefix s) with Some v=>v | None=>1 end in
      let cols:=match bn_inner nest with
        | Some i=>bm_constant root (bi_columns i)
        | None=>bm_first (bm_divisor root (wf_column s) (wf_column_prefix s)) (bm_divisor root (wf_column s) (wf_body s)) 0 end in
      let m:=match bn_inner nest with Some _=>bm_constant root (wf_columns s) | None=>bm_constant root (wf_columns s)/cols end in
      match bs_find (bm_first_syms nest cols g body) (bb_aidx body),bs_find (bm_second_syms nest cols g body) (bb_bidx body),
        bs_find (bm_tail_syms nest cols g) (wf_index s) with
      | Some fa,Some fb,Some fc=>
        let d:=bm_read_dims m cols (bm_constant root (wf_count s)) g fa fb fc in
        let arith:=bm_arith_of (bb_arith body) in
        if bm_source_checkb nest body arith d then Some {|br_nest:=nest;br_body:=body;br_arith:=arith;br_dims:=d|} else None
      | _,_,_=>None end
    | None=>None end
  | None=>None end.
Theorem bm_recognize_sound : forall kernel r,bm_recognize kernel=Some r ->
  kernel=bm_kernel (br_nest r) /\ bm_source_checkb (br_nest r) (br_body r) (br_arith r) (br_dims r)=true.
Proof.
  intros kernel r Found;unfold bm_recognize in Found.
  destruct (bm_describe kernel) as [nest|] eqn:Described;[|discriminate].
  destruct (bm_split_body _) as [body|];[|discriminate].
  cbv zeta in Found.
  destruct (bs_find _ (bb_aidx body)) as [fa|];[|discriminate].
  destruct (bs_find _ (bb_bidx body)) as [fb|];[|discriminate].
  destruct (bs_find _ (wf_index _)) as [fc|];[|discriminate].
  match type of Found with (if ?c then _ else _)=_=>destruct c eqn:Checked;[|discriminate] end.
  injection Found as <-;split;[exact (bm_describe_sound _ _ Described)|exact Checked].
Qed.

(** The caller views: unit-stride FP32 A, B and C with static extents, and the read views apart from C. *)
Record bm_views := {bv_a:nat;bv_ea:Z;bv_b:nat;bv_eb:Z;bv_c:nat;bv_ec:Z}.
Definition bm_views_of (parameters:list (nat*runtime_type)) r : option bm_views :=
  let a:=bb_a (br_body r) in let b:=bb_b (br_body r) in let c:=wf_view (bn_syntax (br_nest r)) in
  match find_iteration_view parameters a,find_iteration_view parameters b,find_iteration_view parameters c with
  | Some (pa,_,ea),Some (pb,_,eb),Some (pc,_,ec)=>
    if subgroup_caller_fp32_viewb parameters a && subgroup_caller_fp32_viewb parameters b &&
      subgroup_caller_fp32_viewb parameters c && subgroup_parameter_read_views_checkb parameters pc [a;b]
    then Some {|bv_a:=pa;bv_ea:=ea;bv_b:=pb;bv_eb:=eb;bv_c:=pc;bv_ec:=ec|} else None
  | _,_,_=>None end.
