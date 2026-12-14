"""L2 #49: TF32 ConvTranspose3d, channel softmax, stable sigmoid (#498)."""
from bench.kernelbench.l1.conv.conv_transpose_common.workload import ConvTranspose
from bench.kernelbench.l2.l2_softmax_tf32 import stages

PROBLEM = 49
FILE = '49_ConvTranspose3d_Softmax_Sigmoid.py'
BATCH, IC, OC = 16, 32, 64
SPATIAL = (16, 32, 32)
KERNEL, STRIDE, PADDING, OUTPUT_PADDING = (3, 3, 3), (2, 2, 2), (1, 1, 1), (1, 1, 1)


def geometry(batch=BATCH, ic=IC, oc=OC, spatial=SPATIAL):
    return ConvTranspose(batch*oc, oc, ic, spatial, KERNEL, STRIDE, PADDING, OUTPUT_PADDING)


def spec(batch=BATCH, ic=IC, oc=OC, spatial=SPATIAL, **kwargs):
    return stages.spec(PROBLEM, geometry(batch, ic, oc, spatial), **kwargs)


activities = stages.activities
