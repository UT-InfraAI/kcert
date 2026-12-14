module attributes {kcert.schema = "kcert.program/v1"} {
  func.func @pipeline(%codes: memref<19xi32>, %output: memref<19xf32>, %count: index) {
    func.call @lookup(%codes, %output, %count) {kcert.stage = "lookup"} : (memref<19xi32>, memref<19xf32>, index) -> ()
    return
  }

  func.func @lookup(%codes: memref<19xi32>, %output: memref<19xf32>, %count: index) attributes {known_grid_size = array<i32: 1, 1, 1>, known_block_size = array<i32: 1, 1, 1>} {
    %zero = arith.constant 0 : index
    %one = arith.constant 1 : index
    %key0 = arith.constant 0 : i32
    %word0 = arith.constant 0xBF800000 : f32
    %key1 = arith.constant 1 : i32
    %word1 = arith.constant 0xBF3239B1 : f32
    %key2 = arith.constant 2 : i32
    %word2 = arith.constant 0xBF066B30 : f32
    %key3 = arith.constant 3 : i32
    %word3 = arith.constant 0xBECA32A0 : f32
    %key4 = arith.constant 4 : i32
    %word4 = arith.constant 0xBE91A24D : f32
    %key5 = arith.constant 5 : i32
    %word5 = arith.constant 0xBE3D353F : f32
    %key6 = arith.constant 6 : i32
    %word6 = arith.constant 0xBDBA7871 : f32
    %key7 = arith.constant 7 : i32
    %word7 = arith.constant 0x00000000 : f32
    %key8 = arith.constant 8 : i32
    %word8 = arith.constant 0x3DA2FAFF : f32
    %key9 = arith.constant 9 : i32
    %word9 = arith.constant 0x3E24CAE3 : f32
    %key10 = arith.constant 10 : i32
    %word10 = arith.constant 0x3E7C04DD : f32
    %key11 = arith.constant 11 : i32
    %word11 = arith.constant 0x3EAD033A : f32
    %key12 = arith.constant 12 : i32
    %word12 = arith.constant 0x3EE1A4B8 : f32
    %key13 = arith.constant 13 : i32
    %word13 = arith.constant 0x3F1007AB : f32
    %key14 = arith.constant 14 : i32
    %word14 = arith.constant 0x3F3913B3 : f32
    %key15 = arith.constant 15 : i32
    %word15 = arith.constant 0x3F800000 : f32
    scf.for %i = %zero to %count step %one {
    %index = memref.load %codes[%i] : memref<19xi32>
    %test14 = arith.cmpi eq, %index, %key14 : i32
    %value14 = arith.select %test14, %word14, %word15 : f32
    %test13 = arith.cmpi eq, %index, %key13 : i32
    %value13 = arith.select %test13, %word13, %value14 : f32
    %test12 = arith.cmpi eq, %index, %key12 : i32
    %value12 = arith.select %test12, %word12, %value13 : f32
    %test11 = arith.cmpi eq, %index, %key11 : i32
    %value11 = arith.select %test11, %word11, %value12 : f32
    %test10 = arith.cmpi eq, %index, %key10 : i32
    %value10 = arith.select %test10, %word10, %value11 : f32
    %test9 = arith.cmpi eq, %index, %key9 : i32
    %value9 = arith.select %test9, %word9, %value10 : f32
    %test8 = arith.cmpi eq, %index, %key8 : i32
    %value8 = arith.select %test8, %word8, %value9 : f32
    %test7 = arith.cmpi eq, %index, %key7 : i32
    %value7 = arith.select %test7, %word7, %value8 : f32
    %test6 = arith.cmpi eq, %index, %key6 : i32
    %value6 = arith.select %test6, %word6, %value7 : f32
    %test5 = arith.cmpi eq, %index, %key5 : i32
    %value5 = arith.select %test5, %word5, %value6 : f32
    %test4 = arith.cmpi eq, %index, %key4 : i32
    %value4 = arith.select %test4, %word4, %value5 : f32
    %test3 = arith.cmpi eq, %index, %key3 : i32
    %value3 = arith.select %test3, %word3, %value4 : f32
    %test2 = arith.cmpi eq, %index, %key2 : i32
    %value2 = arith.select %test2, %word2, %value3 : f32
    %test1 = arith.cmpi eq, %index, %key1 : i32
    %value1 = arith.select %test1, %word1, %value2 : f32
    %test0 = arith.cmpi eq, %index, %key0 : i32
    %value0 = arith.select %test0, %word0, %value1 : f32
    memref.store %value0, %output[%i] : memref<19xf32>
    } {kcert.id = "elem"}
    return
  }
}
