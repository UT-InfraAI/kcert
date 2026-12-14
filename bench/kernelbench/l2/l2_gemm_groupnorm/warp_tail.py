"""One checked warp-row kernel for the registered GroupNorm prologue and affine map."""
from bench.kernelbench.l2.common.pipeline import Stage, buffer_contract
from bench.kernelbench.l2.gemm import problems, stages
from bench.kernelbench.l2.l2_gemm_groupnorm.workload import POST, PRE
from bench.kernelbench.l2.l2_layernorm_transposed.fused_tail import PASS, row_source


class ElementEmitter(stages.Emitter):
    def fresh(self, base):
        return super().fresh(f'elem_{base}')


class Element:
    """Element program used identically by both reductions and the output."""
    def __init__(self, geometry, hardware_swish, problem=37):
        self.geometry = geometry
        self.emitter = ElementEmitter()
        self.constants = {'channels': geometry.n}
        self.emitter.index_constants[geometry.n] = '%k_channels'
        for value in (0.0, 1.0, -1.0):
            self.emitter.f32(value)
        if problem == 94:
            for value in (2.0, -2.0):
                self.emitter.f32(value)
        self.views = stages.Views([('gemm', geometry.outputs), ('bias', geometry.n), ('extra', geometry.n)], [])
        self.chain = problems.linear() + list(PRE[problem])
        self.hardware_swish = hardware_swish

    def inputs(self):
        return {'gemm': f'memref<{self.geometry.outputs}xf32>', 'extra': f'memref<{self.geometry.n}xf32>'}

    @property
    def floats(self):
        return [(name[1:], f'0x{bits:08X}') for bits, name in self.emitter.float_constants.items()]

    def lines(self, tag, index, views):
        code = []
        value = stages.emit_chain(self.emitter, self.views, self.chain, index, self.geometry.n, code,
                                  hardware_swish=self.hardware_swish)
        return code, value

    def post88(self, value, column):
        code = []
        chain = (('given', value), *POST[88])
        result = stages.emit_chain(self.emitter, self.views, chain, '%index', self.geometry.n, code,
                                   cache={'column': column})
        return code, result


def stage(geometry, warps, lanes, *, reciprocal=False, hardware_swish=False, problem=37, fuse_post=False):
    if not 1 <= warps <= 32:
        raise ValueError('warp epilogue requires 1 through 32 warps per block')
    if lanes not in (8, 16, 32):
        raise ValueError('warp epilogue requires 8, 16, or 32 lanes per group')
    if fuse_post and problem != 88:
        raise ValueError('the warp post-affine continuation requires problem 88')
    g = geometry
    element = Element(g, hardware_swish, problem)
    source, rows = row_source(g.group, g.outputs, g.n, g.n, element, lanes, 'warp_norm',
                              reciprocal=reciprocal, continuation=element.post88 if fuse_post else None)
    contract = buffer_contract([(g.outputs, False), (g.n, False), (g.n, False), (g.n, False),
                                (g.n, False), (g.outputs, True)], rows)
    output = 'affine' if problem == 88 and not fuse_post else 'out'
    return Stage('warp_norm', source, contract, ['gemm', 'extra', 'bias', 'gamma', 'beta', output,
                                                  ('scalar', 'norm_rows')], [(PASS, [], [lanes, warps], [])],
                 marker=b'nvvm.shfl.sync bfly')
