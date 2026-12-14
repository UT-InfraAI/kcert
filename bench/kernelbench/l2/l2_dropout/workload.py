"""Checked FP32 zero fill for the bounded Level 2 #83 caller."""
from math import prod

from bench.kernelbench.l2.common.pipeline import Allocation, PipelineSpec
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage
from bench.kernelbench.l2.gemm import stages as G

INPUT_SHAPE = (128, 3, 16, 64, 64)
OUTPUT_SHAPE = (128, 16, 14, 62, 62)
WORDS = prod(OUTPUT_SHAPE)


def spec(words=WORDS):
    views = G.Views([('out', words)], ['count'])
    emitter = G.Emitter()
    body = [views.store('out', '%i', emitter.f32(0.0))]
    stage = flat_stage('zero', views, emitter, body, ['out'], 'count', words, 256, 4)
    return PipelineSpec([Allocation('out', words)], [('count', 0)], [stage])
