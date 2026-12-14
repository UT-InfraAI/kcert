"""A distinct readonly i32-load fold for subgroup execution and remainder checks."""
from bench.quant.bitnet_ternary.suite import caller, contract, source


def sum_source(n=20, columns=5, words=33, initial=-1):
    if n <= 0 or n % 4 or columns <= 0 or n % columns or words < 0:
        raise ValueError('positive divisible output geometry and nonnegative word count required')
    base_words = max(1, words)
    text = source(16, 16*base_words).decode()
    start = text.index('            %ai =')
    end = text.index('            scf.yield %sum15 : i32') + len('            scf.yield %sum15 : i32')
    text = text[:start] + ('            %next = arith.addi %acc, %packed : i32\n'
                           '            scf.yield %next : i32') + text[end:]
    text = text.replace(f'memref<{16*base_words}xi32>', f'memref<{n*words}xi32>')
    text = text.replace('memref<16xf32>', f'memref<{n}xf32>')
    text = text.replace('%columns = arith.constant 16 : index', f'%columns = arith.constant {columns} : index')
    text = text.replace(f'%words = arith.constant {base_words} : index', f'%words = arith.constant {words} : index')
    text = text.replace(f'%pitch = arith.constant {16*base_words} : index', f'%pitch = arith.constant {columns*words} : index')
    return text.replace('%izero = arith.constant 0 : i32', f'%izero = arith.constant {initial} : i32').encode()


def sum_contract(n=20, columns=5, words=33):
    domain = contract(n, 16*max(1, words))
    domain['scalars'][0]['upper'] = n//columns
    domain['buffers'][1]['initialized'][0]['length'] = ['constant', n*words*4]
    return domain


def sum_caller(n=20, columns=5, words=33, *, groups=None, case=0):
    return caller(n, 16*max(1, words), groups=n//columns if groups is None else groups, case=case)
