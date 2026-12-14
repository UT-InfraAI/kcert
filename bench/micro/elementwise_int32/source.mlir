"func.func"() <{sym_name = "elementwise_int32", function_type = (memref<1024xi32>, memref<1024xi32>, memref<1024xi32>, i32, index) -> ()}> ({
  ^bb0(%1: memref<1024xi32>, %2: memref<1024xi32>, %3: memref<1024xi32>, %4: i32, %5: index):
    %6 = "arith.constant"() <{value = 0 : index}> : () -> (index)
    %7 = "arith.constant"() <{value = 1 : index}> : () -> (index)
    "scf.for"(%6, %5, %7) ({
  ^bb0(%8: index):
    %9 = "memref.load"(%1, %8) : (memref<1024xi32>, index) -> (i32)
    %10 = "memref.load"(%2, %8) : (memref<1024xi32>, index) -> (i32)
    %11 = "arith.muli"(%9, %4) : (i32, i32) -> (i32)
    %12 = "arith.addi"(%11, %10) : (i32, i32) -> (i32)
    "memref.store"(%12, %3, %8) : (i32, memref<1024xi32>, index) -> ()
    "scf.yield"() : () -> ()
  }) : (index, index, index) -> ()
    "func.return"() : () -> ()
  }) : () -> ()
