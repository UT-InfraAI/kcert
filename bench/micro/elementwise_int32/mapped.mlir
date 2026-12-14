// Transformed elementwise kernel: Thread mapped with guarded tail (WP1.3, WP1.6)
"builtin.module"() ({
  "gpu.module"() <{sym_name = "elementwise_gpu", targets = [#nvvm.target<chip = "sm_80">]}> ({
    "gpu.func"() <{function_type = (memref<?xi32>, memref<?xi32>, memref<?xi32>, i32, index) -> ()}> ({
    ^bb0(%A: memref<?xi32>, %B: memref<?xi32>, %C: memref<?xi32>, %s: i32, %N: index):
      %tx = "gpu.thread_id"() <{dimension = #gpu<dim x>}> : () -> index
      %bx = "gpu.block_id"() <{dimension = #gpu<dim x>}> : () -> index
      %bd = "gpu.block_dim"() <{dimension = #gpu<dim x>}> : () -> index
      
      // Global thread index: idx = bx * bd + tx
      %tmp = "arith.muli"(%bx, %bd) : (index, index) -> index
      %idx = "arith.addi"(%tmp, %tx) : (index, index) -> index
      
      // Guarded tail: if (idx < N)
      %in_bounds = "arith.cmpi"(%idx, %N) <{predicate = 2 : i64}> : (index, index) -> i1 // slt
      "scf.if"(%in_bounds) ({
        %a_val = "memref.load"(%A, %idx) : (memref<?xi32>, index) -> i32
        %b_val = "memref.load"(%B, %idx) : (memref<?xi32>, index) -> i32
        %scaled = "arith.muli"(%a_val, %s) : (i32, i32) -> i32
        %res = "arith.addi"(%scaled, %b_val) : (i32, i32) -> i32
        "memref.store"(%res, %C, %idx) : (i32, memref<?xi32>, index) -> ()
        "scf.yield"() : () -> ()
      }, {
        "scf.yield"() : () -> ()
      }) : (i1) -> ()
      
      "gpu.return"() : () -> ()
    }) {gpu.kernel, nvvm.maxnreg = 32 : i32, sym_name = "elementwise_kernel", workgroup_attributions = 0 : i64} : () -> ()
  }) : () -> ()
}) : () -> ()
