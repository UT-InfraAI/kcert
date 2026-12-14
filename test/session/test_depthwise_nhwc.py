"""Run the public depthwise pass and compare every output with an independent NCHW convolution."""
import math
from pathlib import Path
import struct
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'bench/kernelbench/l3'))
from bench.export.l1 import apply_stage_hints, export_l1_kernel
import family_conv
from kcert import Rejected
from kcert.session import DEFAULT_CORE


def execute_stage(kernel, storage):
    program = export_l1_kernel(kernel.source, kernel.contract, steps=kernel.steps)
    serial = program.open_session(target='h100@v0', device='depthwise-regression')
    scheduled = apply_stage_hints(serial, program)
    sizes = {entry['argument']:entry for entry in kernel.contract['buffers']}
    allocations, arguments = [], []
    for i, arg in enumerate(kernel.arguments):
        if arg[0] == 'integer':
            arguments.append({'integer':arg[1]})
            continue
        values = storage[arg[1]]
        raw = struct.pack(f'<{len(values)}f', *values)
        addr = (i + 1) * 65536
        allocations.append({'identity':i, 'size':len(raw), 'base':addr, 'virtual_base':addr,
                            'readable':True, 'writable':sizes[i]['writable'], 'live':True, 'bytes':list(raw)})
        arguments.append({'allocation':i, 'offset':0, 'extent':len(values), 'stride':1})
    caller = {'arguments':arguments, 'allocations':allocations}
    expected = serial.execute(caller, original=True)['allocations']
    actual = scheduled.execute(caller)['allocations']
    assert expected == actual
    for slot, alloc in enumerate(actual):
        if sizes[slot]['writable']:
            name = kernel.arguments[slot][1]
            storage[name] = list(struct.unpack(f'<{len(storage[name])}f', bytes(alloc['bytes'])))
    return serial


class DepthwiseNhwc(unittest.TestCase):
    @unittest.skipUnless(DEFAULT_CORE.is_file(), 'requires extracted public compiler')
    def test_layouts_tails_and_padding(self):
        for c, h, w, k, stride, ph, pw, tail in [(4, 2, 3, 3, 1, 1, 1, 'relu'),
                                                   (3, 2, 3, 5, 2, 2, 3, 'hardtanh:0.0:6.0'),
                                                   (4, 1, 1, 3, 1, 2, 2, 'silu')]:
            with self.subTest(channels=c, kernel=k):
                g = family_conv.Geometry(1, c, c, (h,w), (k,k), (stride,stride), (ph,pw), (1,1), c, True)
                info = {**g.notes(), 'a':('x',0), 'b':('w',0), 'bias':('b',0)}
                stages, ws = family_conv.kernels(info, {'kind':'conv_depthwise_nhwc', 'block':4},
                                                  [tail], ('y',0))
                x = [float(i % 7 - 3) for i in range(g.inputs)]
                weight = [float(i % 5 - 2) for i in range(g.weights)]
                bias = [float(i - 1) for i in range(c)]
                mem = {'x':x, 'w':weight, 'b':bias, 'y':[float('nan')] * g.outputs}
                mem.update({name:[-123.0]*n for name,n in ws.items()})
                for stage in stages:
                    execute_stage(stage, mem)
                expected = []
                for ch in range(c):
                    for oy in range(g.out[0]):
                        for ox in range(g.out[1]):
                            total = bias[ch]
                            for ky in range(k):
                                for kx in range(k):
                                    iy, ix = oy*stride + ky - ph, ox*stride + kx - pw
                                    if 0 <= iy < h and 0 <= ix < w:
                                        total += x[(ch*h + iy)*w + ix] * weight[(ch*k + ky)*k + kx]
                            if tail == 'silu':
                                expected.append(total / (1.0 + math.exp(-total)))
                            elif tail == 'relu':
                                expected.append(max(0.0, total))
                            else:
                                expected.append(min(6.0, max(0.0, total)))
                for actual, wanted in zip(mem['y'], expected, strict=True):
                    self.assertAlmostEqual(actual, wanted, delta=2e-6)

    @unittest.skipUnless(DEFAULT_CORE.is_file(), 'requires extracted public compiler')
    def test_refuses_mismatched_weights_and_output_chains(self):
        g = family_conv.Geometry(1,4,4,(3,3),(3,3),(1,1),(1,1),(1,1),4,False)
        info = {**g.notes(), 'a':('x',0), 'b':('w',0), 'bias':None}
        stages, _ = family_conv.kernels(info, {'kind':'conv_depthwise_nhwc', 'block':4}, [], ('y',0))
        k = stages[1]
        for before, after in [
            (b'%sum1_1 = math.fma %t0_2, %w1,', b'%sum1_1 = math.fma %t0_2, %w0,'),
            (b'memref.store %sum1_8, %odd', b'memref.store %sum0_8, %odd'),
            (b'memref.store %sum0_8, %even', b'memref.store %sum0_7, %even'),
        ]:
            with self.subTest(mutation=after):
                self.assertEqual(k.source.count(before), 1)
                p = export_l1_kernel(k.source.replace(before, after), k.contract, steps=k.steps)
                serial = p.open_session(target='h100@v0', device='depthwise-regression')
                method, site, ints, strings = k.steps[0]
                with self.assertRaises(Rejected):
                    serial.lower(p.stage_hints[0].stage_id, method, at=site, integers=ints, strings=strings)
