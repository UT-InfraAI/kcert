"""L2 #4/#35/#46 using the existing checked NHWC convolution and activation passes."""
from math import prod
from bench.kernelbench.l1.conv.conv_standard import workload as C, nhwc
from bench.kernelbench.l2.common.pipeline import Allocation, Stage, PipelineSpec, buffer_contract
from bench.kernelbench.l2.common import sources as S
from bench.kernelbench.l2.gemm import stages as G

FILES = {4: '4_Conv2d_Mish_Mish.py', 35: '35_Conv2d_Subtract_HardSwish_MaxPool_Mish.py',
         46: '46_Conv2d_Subtract_Tanh_Subtract_AvgPool.py'}


def geometry(problem=46, batch=None, spatial=None, ic=64, oc=128):
    return C.Conv((batch or (64 if problem == 4 else 128))*oc, oc, ic,
                  spatial or ((256, 256) if problem == 4 else (128, 128)), (3, 3))


def hardware_mish(e, v, lines, count):
    """`count` rational mish (#47's form) with the declared hardware words fp32-exp-hw/v1 and fp32-div-hw/v1."""
    from bench.kernelbench.l2.l2_25_87.workload import emit_rational_mish
    from bench.kernelbench.l2.l2_conv_epilogue.fused import HW_DIV, HW_EXP
    for _ in range(count):
        start = len(lines)
        v = emit_rational_mish(e, v, lines)
        lines[start:] = [line.replace(' : f32', HW_DIV + ' : f32') if 'arith.divf ' in line
                         else line.replace(G.EXP, HW_EXP.strip()) for line in lines[start:]]
    return v


def pointwise(problem, g, block=256,vector=0,grouped_bias=False,words='software'):
    """words='hardware' (#4 only): the two mish as #47's rational mish with the declared hardware words."""
    chain = [('load', 'y'), ('add_channel', 'conv_bias', g.oc, g.out_plane)]
    if words != 'software' and (problem != 4 or words != 'hardware'):
        raise ValueError((problem, words))
    if problem == 4 and words == 'hardware':
        pass
    elif problem == 4:
        chain += [('mish',), ('mish',)]
    elif problem == 46:
        chain += [('sub', .5), ('tanh',), ('sub', float.fromhex('0x1.99999ap-3'))]
    else:
        chain += [('sub', .5)]
    output = 'out' if problem == 4 else 'activated'
    views = G.Views([('y', g.outputs), ('conv_bias', g.oc), (output, g.outputs)], ['count'])
    e, lines = G.Emitter(), []
    cache={}
    if grouped_bias and g.out_plane%4==0:
        quarter=e.fresh('quarter');row=e.fresh('row')
        lines += [f'{quarter} = arith.divui %i, {e.index(4)} : index',
                  f'{row} = arith.divui {quarter}, {e.index(g.out_plane//4)} : index']
        cache[('group',g.out_plane)]=row
    v = G.emit_chain(e, views, chain, '%i', g.out_plane, lines,cache)
    if problem == 4 and words == 'hardware':
        v = hardware_mish(e, v, lines, 2)
    if problem == 35:
        def op(kind, a, b):
            q=e.fresh('hs'); lines.append(f'{q} = arith.{kind} {a}, {b} : f32'); return q
        shifted=op('addf', v, e.f32(3.))
        p=e.fresh('hs'); lo=e.fresh('hs')
        lines += [f'{p} = arith.cmpf ogt, {e.f32(0.)}, {shifted} : f32',
                  f'{lo} = arith.select {p}, {e.f32(0.)}, {shifted} : f32']
        p=e.fresh('hs'); gate=e.fresh('hs')
        lines += [f'{p} = arith.cmpf ogt, {lo}, {e.f32(6.)} : f32',
                  f'{gate} = arith.select {p}, {e.f32(6.)}, {lo} : f32']
        v=op('divf',op('mulf',v,gate),e.f32(6.))
    lines.append(views.store(output, '%i', v))
    root=e.root()
    text=G.function('activation',views,root,'      scf.for %i = %zero to %count step %one {\n'+G.indent(lines,8)+'      }\n')
    steps=[('loop.parallelize',[len(root)],[min(65535,-(-g.outputs//block)),block],[])]
    if vector:steps.append(('loop.vectorize',[len(root)+7],[vector],[]))
    return Stage('activation',text,buffer_contract([(g.outputs,False),(g.oc,False),(g.outputs,True)],g.outputs),
                 ['y','conv_bias',output,('scalar','count')],
                 steps)


def pool_stage(problem,g,block=256,split=False):
    constants=[('zero',0.),('one',1.),('two',2.),('minus_two',-2.),('minus_one',-1.),
               ('half',.5),('fifth',float.fromhex('0x1.99999ap-3')),('three',3.),('six',6.)]
    prologue=[('addf','conv_bias'),('subf','half')]
    prologue += ([('hardswish',('zero','three','six'))] if problem==35 else
                 [('tanh',('zero','one','two','minus_two','minus_one')),('subf','fifth')])
    text,views,info=S.window_pool('pool',rows=g.rows,channels=g.oc,plane=g.out,window=(2,2),
                                  fold='max' if problem==35 else 'sum',divisor=4 if problem==46 else None,
                                  prologue=() if split else prologue,row_views=() if split else ('conv_bias',),
                                  constants=() if split else constants)
    text=text.replace(b'%input',b'%activated' if split else b'%y')
    if problem==35:
        e,lines=G.Emitter(),[]
        v=G.emit_mish(e,'%folded',lines)
        text=text.replace(b'      scf.for %r =',G.indent(e.root()[2:],6).encode()+b'      scf.for %r =',1)
        old=f'          memref.store %folded, %output[%out_index] : memref<{info["outputs"]}xf32>'
        new=G.indent(lines,10)+f'          memref.store {v}, %output[%out_index] : memref<{info["outputs"]}xf32>'
        if old.encode() not in text: raise AssertionError('pool output source changed')
        text=text.replace(old.encode(),new.encode())
        info['map_site']=[info['map_site'][0]+len(e.root())-2]
        info['fold_site'][0]=info['map_site'][0]
    steps=[('loop.unroll_hint',info['fold_site'],[4],[]),
           ('loop.map_output_folds_tiled',info['map_site'],[g.rows,block,-(-info['positions']//block)],['static_launch'])]
    bindings=['activated'] if split else ['y','conv_bias']
    return Stage('pool',text,buffer_contract(views,g.rows),bindings+['out',('scalar','rows')],steps),info


def spec(problem=46,batch=None,spatial=None,ic=64,oc=128,*,grid=216,block=256,pool_block=256,word_fixture=False,split=False,
         transpose_tile=128,vector=0,grouped_bias=False,wgmma=0,words='software'):
    """wgmma: a nonzero grid swaps the mma.sync NHWC prefix for the h100@v0 wgmma prefix at that grid
    (kernelbench_l2_common/wgmma_conv.py: the rounded transpose, the rounded KRSC gather, the wgmma conv)."""
    if problem not in FILES: raise ValueError(problem)
    if wgmma and word_fixture: raise ValueError('the wgmma prefix has no word fixture')
    g=geometry(problem,batch,spatial,ic,oc); gf=nhwc.flattened(g)
    tr=Stage('transpose',nhwc.transpose_source(g),nhwc.transpose_contract(g),['x','nhwc',('scalar','pixels')],
             [(nhwc.TRANSPOSE_PASS,[],[transpose_tile,min(65535,-(-nhwc.transpose_rows(g)//transpose_tile))],[])])
    wg=Stage('weight',nhwc.weight_source(g),nhwc.copy_contract(g.weights),['w','krsc'],
             [('loop.parallelize',[nhwc.weight_site(False)],[max(1,-(-g.weights//256)),256],[])])
    conv=Stage('conv',C.source(gf),C.premised_contract(gf),['nhwc','krsc','y',('scalar','rows')],
               [(C.PASS,[],[grid],[])],marker=b'%ktr_',policy=C.POLICY,
               producers=[{'stage':0},{'stage':1},None,None])
    if word_fixture:
        # Tiny modeled callers check the untransformed rounded source. Native mapping has its own supported fixture.
        conv.steps=[];conv.marker=None;conv.policy='exact';conv.producers=None
        conv.contract=C.contract(gf)
        tr.steps=[]
        wg.steps=[('loop.parallelize',[nhwc.weight_site(False)],[1,1],[])]
    if wgmma:
        from bench.kernelbench.l2.common import wgmma_conv as W
        tr,wg,conv=W.prefix(g,wgmma,transpose_tile)
    stages=[tr,wg,conv]+([pointwise(problem,g,block,vector,grouped_bias,words)] if problem==4 or split else [])
    allocations=[Allocation('x',g.inputs),Allocation('w',g.weights),Allocation('conv_bias',g.oc),
                 Allocation('nhwc',g.inputs),Allocation('krsc',g.weights),Allocation('y',g.outputs)]
    info={'outputs':g.outputs,'positions':g.out_plane}
    if problem!=4:
        if split:allocations.append(Allocation('activated',g.outputs))
        pool,info=pool_stage(problem,g,pool_block,split); stages.append(pool)
    allocations.append(Allocation('out',info['outputs']))
    scalars=[('rows',0),('pixels',0)]+([('count',0)] if problem==4 or split else [])
    s=PipelineSpec(allocations,scalars,stages)
    s.problem,s.geometry,s.flat_geometry,s.rows_capacity,s.pool=problem,g,gf,g.rows,info
    s.split=split
    s.wgmma=wgmma
    s.words=words
    s.full={'rows':g.rows,'pixels':g.batches*g.plane}
    if problem==4 or split:s.full['count']=g.outputs
    s.consistent=lambda v:v.get('count',v['rows']*g.out_plane)==v['rows']*g.out_plane and v['pixels']%g.plane==0 and \
        v['pixels']//g.plane>=-(-v['rows']//g.oc)
    return s


def activities(s):
    g=s.geometry
    partial={'rows':min(g.rows,g.oc+1),'pixels':min(g.batches,2)*g.plane}
    zero={'rows':0,'pixels':0}
    if 'count' in s.full:partial['count']=partial['rows']*g.out_plane;zero['count']=0
    return [dict(s.full),partial,zero]
