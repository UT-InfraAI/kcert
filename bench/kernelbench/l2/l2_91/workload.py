"""L2 #91: TF32 ConvTranspose2d, channel softmax, bias, x2, sigmoid (#498)."""
from bench.kernelbench.l1.conv.conv_transpose_common.workload import ConvTranspose
from bench.kernelbench.l2.l2_softmax_tf32 import stages

PROBLEM = 91
FILE = '91_ConvTranspose2d_Softmax_BiasAdd_Scaling_Sigmoid.py'
BATCH, IC, OC = 128, 64, 128
SPATIAL = (64, 64)
KERNEL, STRIDE, PADDING, OUTPUT_PADDING = (4, 4), (2, 2), (1, 1), (1, 1)


def geometry(batch=BATCH, ic=IC, oc=OC, spatial=SPATIAL):
    return ConvTranspose(batch*oc, oc, ic, spatial, KERNEL, STRIDE, PADDING, OUTPUT_PADDING)


def spec(batch=BATCH, ic=IC, oc=OC, spatial=SPATIAL, **kwargs):
    return stages.spec(PROBLEM, geometry(batch, ic, oc, spatial), **kwargs)


activities = stages.activities
