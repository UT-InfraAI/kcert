From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From Kcert.Spec.ir Require Import Scalar ScalarOps FloatingValue NormalizedTypes NormalizedPrimitive
 NormalizedFloating NormalizedTernaryDot NormalizedMacro NormalizedOrderedJoin NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.machine Require Import Memref LaunchContext OrderedSubgroup.
From Kcert.Analyses.reduction Require Import OrderedSourcePattern OrderedUniformity.
Import ListNotations.
Open Scope string_scope.
Open Scope nat_scope.
Open Scope list_scope.
Definition i1:=NormalizedInteger 1 Signless.
Definition f32:=NormalizedFloating Binary32.
Definition header:normalized_block_header:={|normalized_block_count:=1;normalized_block_arguments:=[];normalized_region_attributes:=[]|}.
Definition prims operations tail:=fold_right(fun operation next=>NormalizedDo(NormalizedPrimitiveInstruction operation)next)tail operations.
Definition finish:=NormalizedEnd(dot_primitive "scf.yield"[][][]).
Definition compare result a b predicate:=dot_primitive "arith.cmpi"[(a,NormalizedIndex);(b,NormalizedIndex)][(result,i1)][("predicate",ComparisonPredicate predicate)].
Definition fpadd result a b:=dot_primitive "arith.addf"[(a,f32);(b,f32)][(result,f32)][].
Fixpoint tree_code tree fresh:nat*list normalized_primitive*nat:=match tree with
 |OrderedWordLeaf _ lane=>(1003+4*lane,[],fresh)
 |OrderedWordNode first second=>let '(a,one,middle):=tree_code first fresh in
 let '(b,two,last):=tree_code second middle in(last,one++two++[fpadd last a b],S last)end.
Definition leaf_code groups lane:=let base:=1000+4*lane in[
 dot_constant base NormalizedIndex(Z.of_nat lane);
 dot_binary "arith.muli" NormalizedIndex base 1(base+1);
 dot_binary "arith.addi" NormalizedIndex(base+1)3(base+2);
 dot_primitive "memref.load"[(10,NormalizedFloatingMemref Binary32 WorkgroupSpace[Some(Z.of_nat(32*groups))]NormalizedIdentity);(base+2,NormalizedIndex)][(base+3,f32)][]].
Definition test_function groups (divergent wrong_row wrong_tree:bool):=
 let prefix:=[dot_constant 0 NormalizedIndex 0;dot_constant 1 NormalizedIndex(Z.of_nat groups);
 dot_primitive "gpu.thread_id"[][(2,NormalizedIndex)][("dimension",DimensionAttribute AxisX)];
 dot_binary(if wrong_row then "arith.addi"else "arith.remui")NormalizedIndex 2(if wrong_row then 0 else 1)3;
 dot_binary "arith.divui"NormalizedIndex 2 1 4;
 dot_constant 5 NormalizedIndex 3;
 dot_primitive "gpu.block_id"[][(6,NormalizedIndex)][("dimension",DimensionAttribute AxisX)];
 dot_binary "arith.muli"NormalizedIndex 6 1 7;dot_binary "arith.addi"NormalizedIndex 7 3 8;
 dot_primitive "gpu.block_id"[][(12,NormalizedIndex)][("dimension",DimensionAttribute AxisY)]]in
 let guards:=[compare 40 4 0 Eq;compare 41(if divergent then 2 else 12)9 ULt;
 compare 42 8 5 ULt;dot_binary "arith.andi"i1 40 41 43;dot_binary "arith.andi"i1 43 42 44]in
 let '(root,adds,_):=tree_code(ordered_source_tree 5 0 0)2000 in
 let adds:=if wrong_tree then match rev adds with
 |last::rest=>match primitive_operands last with
 |[a;b]=>rev rest++[{|primitive_name:=primitive_name last;primitive_operands:=[b;a];primitive_results:=primitive_results last;
 primitive_attributes:=primitive_attributes last;primitive_region_count:=primitive_region_count last;primitive_static_site:=primitive_static_site last|}]
 |_=>adds end|_=>adds end else adds in
 let tail:=prims[dot_binary "arith.addi"NormalizedIndex 0 8 3000;
 dot_primitive "memref.store"[(root,f32);(11,NormalizedFloatingMemref Binary32 GlobalSpace[Some 3%Z]NormalizedIdentity);(3000,NormalizedIndex)][][]]finish in
 let yes:=NormalizedRegion header(prims(flat_map(leaf_code groups)(seq 0 32)++adds)tail)in
 let ifop:={|primitive_name:="scf.if";primitive_operands:=[(44,i1)];primitive_results:=[];
 primitive_attributes:=[];primitive_region_count:=2;primitive_static_site:=0%N|}in
 let body:=prims(prefix++[dot_primitive "gpu.barrier"[][][]]++guards)
 (NormalizedDo(NormalizedIfInstruction ifop yes(NormalizedRegion header finish))(NormalizedEnd(dot_primitive "gpu.return"[][][])))in
 {|function_operation:="gpu.func";function_symbol:="join";function_parameters:=[(9,NormalizedIndex);(11,NormalizedFloatingMemref Binary32 GlobalSpace[Some 3%Z]NormalizedIdentity)];
 function_returns:=[];function_workgroup:=[(10,NormalizedFloatingMemref Binary32 WorkgroupSpace[Some(Z.of_nat(32*groups))]NormalizedIdentity)];
 function_private:=[];function_attributes:=[("known_block_size",I32DimensionsDeclaration[Z.of_nat(32*groups);1%Z;1%Z])];
 function_region_count:=1;function_extra_fields:=[];function_operands:=[];function_results:=[];
 function_body:=NormalizedRegion{|normalized_block_count:=1;normalized_block_arguments:=[(9,NormalizedIndex)];normalized_region_attributes:=[]|}body|}.
Definition has_plan function:=match ordered_function_plan function with Some _=>true|None=>false end.
Example accepts_exact_source:has_plan(test_function 4 false false false)=true.
Proof. vm_compute;reflexivity. Qed.
Example refuses_divergent_guard:has_plan(test_function 4 true false false)=false.
Proof. vm_compute;reflexivity. Qed.
Example refuses_wrong_row:has_plan(test_function 4 false true false)=false.
Proof. vm_compute;reflexivity. Qed.
Example refuses_reversed_tree:has_plan(test_function 4 false false true)=false.
Proof. vm_compute;reflexivity. Qed.
Example accepts_all_layouts:forallb(fun groups=>has_plan(test_function groups false false false))[1;2;4;8;16;32]=true.
Proof. vm_compute;reflexivity. Qed.
Example annotated_context_rechecks:match ordered_function_plan(test_function 4 false false false)with
 |Some plan=>ordered_function_checkedb(ordered_annotation_function(test_function 4 false false false)plan)|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
Example refuses_partial_warp_block:has_plan
 (let function:=test_function 4 false false false in
 {|function_operation:=function_operation function;function_symbol:=function_symbol function;
 function_parameters:=function_parameters function;function_returns:=function_returns function;
 function_workgroup:=function_workgroup function;function_private:=function_private function;
 function_attributes:=[("known_block_size",I32DimensionsDeclaration[16%Z;1%Z;1%Z])];function_region_count:=function_region_count function;
 function_extra_fields:=function_extra_fields function;function_operands:=function_operands function;
 function_results:=function_results function;function_body:=function_body function|})=false.
Proof. vm_compute;reflexivity. Qed.
Example refuses_stale_native_pair:match ordered_function_plan(test_function 4 false false false)with
 |Some plan=>ordered_function_checkedb(ordered_annotation_function(test_function 4 false false false)(fresh_ordered_join OrderedJoinProducer 9999 plan))
 |None=>true end=false.
Proof. vm_compute;reflexivity. Qed.

Example scalar_parameters_exclude_pointer_bindings:
 ordered_parameter_expressions[(9,NormalizedIndex);(11,NormalizedFloatingMemref Binary32 GlobalSpace[Some 3%Z]NormalizedIdentity);
 (10,NormalizedFloatingMemref Binary32 WorkgroupSpace[Some 128%Z]NormalizedIdentity)]=[(9,OrderedUniformValue 9)].
Proof. reflexivity. Qed.

(** Wide joins and coarsened participant copies. Original thread
    [o = physical * coarsen + copy] has row [o mod groups] and tree lane
    [o / groups]; each copy is wrapped in an always-true conditional. *)
Definition wide_leaf_code words groups lane:=let base:=1000+4*lane in[
 dot_constant base NormalizedIndex(Z.of_nat lane);
 dot_binary "arith.muli" NormalizedIndex base 1(base+1);
 dot_binary "arith.addi" NormalizedIndex(base+1)3(base+2);
 dot_primitive "memref.load"[(10,NormalizedFloatingMemref Binary32 WorkgroupSpace[Some(Z.of_nat(words*groups))]NormalizedIdentity);(base+2,NormalizedIndex)][(base+3,f32)][]].
Definition true_wrapper body:=
 NormalizedIfInstruction{|primitive_name:="scf.if";primitive_operands:=[(50,i1)];primitive_results:=[];
 primitive_attributes:=[];primitive_region_count:=2;primitive_static_site:=0%N|}(NormalizedRegion header body)(NormalizedRegion header finish).
Definition copy_body words groups coarsen copy(memory_prefix wrong_tree:bool):=
 let prefix:=[dot_constant 51 NormalizedIndex(Z.of_nat coarsen);dot_constant 52 NormalizedIndex(Z.of_nat copy);
 dot_primitive "gpu.thread_id"[][(53,NormalizedIndex)][("dimension",DimensionAttribute AxisX)];
 dot_binary "arith.muli"NormalizedIndex 53 51 54;dot_binary "arith.addi"NormalizedIndex 54 52 2;
 dot_constant 0 NormalizedIndex 0;dot_constant 1 NormalizedIndex(Z.of_nat groups);
 dot_binary "arith.remui"NormalizedIndex 2 1 3;dot_binary "arith.divui"NormalizedIndex 2 1 4;
 dot_constant 5 NormalizedIndex 3;
 dot_primitive "gpu.block_id"[][(6,NormalizedIndex)][("dimension",DimensionAttribute AxisX)];
 dot_binary "arith.muli"NormalizedIndex 6 1 7;dot_binary "arith.addi"NormalizedIndex 7 3 8;
 dot_primitive "gpu.block_id"[][(12,NormalizedIndex)][("dimension",DimensionAttribute AxisY)]]++
 (if memory_prefix then[dot_primitive "memref.load"[(10,NormalizedFloatingMemref Binary32 WorkgroupSpace[Some(Z.of_nat(words*groups))]NormalizedIdentity);(0,NormalizedIndex)][(55,f32)][]]else[])in
 let guards:=[compare 40 4 0 Eq;compare 41 12 9 ULt;
 compare 42 8 5 ULt;dot_binary "arith.andi"i1 40 41 43;dot_binary "arith.andi"i1 43 42 44]in
 let '(root,adds,_):=tree_code(if Nat.eqb words 64 then ordered_wide_source_tree 6 0 0 else ordered_source_tree 5 0 0)2000 in
 let adds:=if wrong_tree then match rev adds with
 |last::rest=>match primitive_operands last with
 |[a;b]=>rev rest++[{|primitive_name:=primitive_name last;primitive_operands:=[b;a];primitive_results:=primitive_results last;
 primitive_attributes:=primitive_attributes last;primitive_region_count:=primitive_region_count last;primitive_static_site:=primitive_static_site last|}]
 |_=>adds end|_=>adds end else adds in
 let tail:=prims[dot_binary "arith.addi"NormalizedIndex 0 8 3000;
 dot_primitive "memref.store"[(root,f32);(11,NormalizedFloatingMemref Binary32 GlobalSpace[Some 3%Z]NormalizedIdentity);(3000,NormalizedIndex)][][]]finish in
 let yes:=NormalizedRegion header(prims(flat_map(wide_leaf_code words groups)(seq 0 words)++adds)tail)in
 let ifop:={|primitive_name:="scf.if";primitive_operands:=[(44,i1)];primitive_results:=[];
 primitive_attributes:=[];primitive_region_count:=2;primitive_static_site:=0%N|}in
 prims(prefix++guards)(NormalizedDo(NormalizedIfInstruction ifop yes(NormalizedRegion header finish))finish).
Definition coarse_function words groups coarsen(bad_copy:option nat)(memory_prefix:bool):=
 let copies:=fold_right(fun copy rest=>NormalizedDo(true_wrapper(copy_body words groups coarsen copy memory_prefix
  (match bad_copy with Some bad=>Nat.eqb bad copy|None=>false end)))rest)
  (NormalizedEnd(dot_primitive "gpu.return"[][][]))(seq 0 coarsen)in
 let body:=prims[dot_constant 50 i1 1;dot_primitive "gpu.barrier"[][][]]copies in
 let block:=Z.of_nat(words*groups/coarsen)in
 {|function_operation:="gpu.func";function_symbol:="join";function_parameters:=[(9,NormalizedIndex);(11,NormalizedFloatingMemref Binary32 GlobalSpace[Some 3%Z]NormalizedIdentity)];
 function_returns:=[];function_workgroup:=[(10,NormalizedFloatingMemref Binary32 WorkgroupSpace[Some(Z.of_nat(words*groups))]NormalizedIdentity)];
 function_private:=[];function_attributes:=[("known_block_size",I32DimensionsDeclaration[block;1%Z;1%Z])];
 function_region_count:=1;function_extra_fields:=[];function_operands:=[];function_results:=[];
 function_body:=NormalizedRegion{|normalized_block_count:=1;normalized_block_arguments:=[(9,NormalizedIndex)];normalized_region_attributes:=[]|}body|}.
Definition plan_shape function:=match ordered_function_plan function with
 |Some plan=>Some(ordered_join_words plan,ordered_join_groups plan,ordered_join_stride plan,ordered_join_block plan)|None=>None end.
Example accepts_single_wrapped_copy:plan_shape(coarse_function 32 4 1 None false)=Some(32,4,4,128).
Proof. vm_compute;reflexivity. Qed.
Example accepts_coarsened_copies:plan_shape(coarse_function 32 8 2 None false)=Some(32,4,8,128).
Proof. vm_compute;reflexivity. Qed.
Example accepts_four_copies:plan_shape(coarse_function 32 16 4 None false)=Some(32,4,16,128).
Proof. vm_compute;reflexivity. Qed.
Example accepts_wide_layouts:forallb(fun groups=>has_plan(coarse_function 64 groups 1 None false))[1;2;4;8;16]=true.
Proof. vm_compute;reflexivity. Qed.
Example accepts_wide_coarsened_copies:plan_shape(coarse_function 64 8 4 None false)=Some(64,2,8,128).
Proof. vm_compute;reflexivity. Qed.
Example refuses_one_reversed_copy:has_plan(coarse_function 64 8 4(Some 2)false)=false.
Proof. vm_compute;reflexivity. Qed.
Example refuses_memory_before_guards:has_plan(coarse_function 32 8 2 None true)=false.
Proof. vm_compute;reflexivity. Qed.
Example coarsened_annotations_recheck:match ordered_function_plan(coarse_function 64 8 4 None false)with
 |Some plan=>ordered_function_checkedb(ordered_annotation_function(coarse_function 64 8 4 None false)plan)|None=>false end=true.
Proof. vm_compute;reflexivity. Qed.
