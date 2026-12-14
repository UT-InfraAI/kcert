"""Helpers for packed ternary dot source checks."""
from bench.quant.bitnet_ternary.suite import source


def integer_consumer_source():
    text = source(16, 16).decode().replace('memref<16xf32>', 'memref<16xi32>')
    text = text.replace('%izero = arith.constant 0 : i32', '%izero = arith.constant 2147483647 : i32')
    text = text.replace('scf.yield %sum15 : i32', '%combined = arith.addi %sum15, %sum0 : i32\n            scf.yield %combined : i32')
    text = text.replace('memref.store %result, %output[%oi] : memref<16xi32>',
                        'memref.store %sum, %output[%oi] : memref<16xi32>')
    return text.encode()
