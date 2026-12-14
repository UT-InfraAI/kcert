"""L2 #44: the boundary-corrected global mean, with five exact registered stages.

Mean44Policy.v proves the real Model identity and the end-to-end FP32 bound.
The runner checks its premises and every stage word independently.
"""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[4]
if str(ROOT) not in sys.path:sys.path.insert(0,str(ROOT))
from bench.kernelbench.l2.common.pipeline import Allocation,Stage,PipelineSpec,buffer_contract
from bench.kernelbench.l2.common.sources import Text
from bench.kernelbench.l2.common import sources
from bench.kernelbench.l2.l2_tconv import workload,stages
from bench.kernelbench.l1.gemm.gemm_layouts.workload import LayoutShape


def module(name,args,root,row,col,fold,tail,columns):
    return f'''module attributes {{gpu.container_module}} {{
  gpu.module @device {{
    gpu.func @{name}({', '.join(args)}) kernel {{
{root.text()}      scf.for %r = %zero to %rows step %one {{
{row.text()}        scf.for %column = %zero to %{columns} step %one {{
{col.text()}          %folded = scf.for %h = %zero to %terms step %one iter_args(%acc = %initial) -> (f32) {{
{fold.text()}          }}
{tail.text()}        }}
      }}
      gpu.return
    }}
  }}
}}
'''.encode()


def partial_source(g):
    H,W=g.spatial
    rows=g.batches*4*g.ic
    root=Text(6)
    for name,value in [('zero',0),('one',1),('two',2),('three',3),('ic',g.ic),('groups',4*g.ic),('columns',W),('terms',H),('plane',H*W),('input_words',g.inputs)]:
        root.op(name,f'arith.constant {value} : index')
    root.op('initial','arith.constant 0.0 : f32')
    row=Text(8)
    row.op('batch','arith.divui %r, %groups : index')
    row.op('which0','arith.remui %r, %groups : index')
    row.op('which','arith.divui %which0, %ic : index')
    row.op('channel','arith.remui %r, %ic : index')
    row.op('br','arith.muli %batch, %ic : index')
    row.op('input_row','arith.addi %br, %channel : index')
    row.op('base','arith.muli %input_row, %plane : index')
    row.op('out_base','arith.muli %r, %columns : index')
    for i in (1,2,3):row.op(f'case{i}',f'arith.cmpi eq, %which, %{["zero","one","two","three"][i]} : index')
    row.op('first_h','arith.ori %case1, %case3 : i1')
    row.op('first_w','arith.ori %case2, %case3 : i1')
    col=Text(10)
    col.op('is_w0','arith.cmpi eq, %column, %zero : index')
    col.op('always','arith.constant true')
    col.op('take_w','arith.select %first_w, %is_w0, %always : i1')
    fold=Text(12)
    fold.op('is_h0','arith.cmpi eq, %h, %zero : index')
    fold.op('take_h','arith.select %first_h, %is_h0, %always : i1')
    fold.op('take','arith.andi %take_h, %take_w : i1')
    fold.op('hpart','arith.muli %h, %columns : index')
    fold.op('ij','arith.addi %hpart, %column : index')
    fold.op('ix','arith.addi %base, %ij : index')
    fold.op('bounded','arith.remui %ix, %input_words : index')
    fold.op('value',f'memref.load %x[%bounded] : memref<{g.inputs}xf32>')
    fold.op('term','arith.select %take, %value, %initial : f32')
    fold.op('next','arith.addf %acc, %term : f32')
    fold.raw('scf.yield %next : f32')
    tail=Text(10)
    tail.op('oi','arith.addi %out_base, %column : index')
    tail.raw(f'memref.store %folded, %output[%oi] : memref<{rows*W}xf32>')
    return module('mean44_partial',[f'%x: memref<{g.inputs}xf32>',f'%output: memref<{rows*W}xf32>','%rows: index'],root,row,col,fold,tail,'columns'),[(g.inputs,False),(rows*W,True)],{'map_site':[len(root.lines)],'fold_site':[len(root.lines),len(row.lines),len(col.lines)]}


def coefficient_source(g):
    K=4*g.ic
    root=Text(6)
    for name,value in [('zero',0),('one',1),('two',2),('three',3),('ic',g.ic),('oc',g.oc),('columns',K),('terms',9)]:
        root.op(name,f'arith.constant {value} : index')
    root.op('initial','arith.constant 0.0 : f32')
    row=Text(8)
    row.op('out_base','arith.muli %r, %columns : index')
    col=Text(10)
    col.op('which','arith.divui %column, %ic : index')
    col.op('channel','arith.remui %column, %ic : index')
    col.op('wr','arith.muli %channel, %oc : index')
    col.op('wc','arith.addi %wr, %r : index')
    col.op('base','arith.muli %wc, %terms : index')
    for i in (1,2,3):col.op(f'case{i}',f'arith.cmpi eq, %which, %{["zero","one","two","three"][i]} : index')
    col.op('first_h','arith.ori %case1, %case3 : i1')
    col.op('first_w','arith.ori %case2, %case3 : i1')
    col.op('negative','arith.ori %case1, %case2 : i1')
    col.op('always','arith.constant true')
    fold=Text(12)
    fold.op('kh','arith.divui %h, %three : index')
    fold.op('kw','arith.remui %h, %three : index')
    fold.op('is_h0','arith.cmpi eq, %kh, %zero : index')
    fold.op('is_w0','arith.cmpi eq, %kw, %zero : index')
    fold.op('take_h','arith.select %first_h, %is_h0, %always : i1')
    fold.op('take_w','arith.select %first_w, %is_w0, %always : i1')
    fold.op('take','arith.andi %take_h, %take_w : i1')
    fold.op('wi','arith.addi %base, %h : index')
    fold.op('value',f'memref.load %w[%wi] : memref<{g.weights}xf32>')
    fold.op('term','arith.select %take, %value, %initial : f32')
    fold.op('next','arith.addf %acc, %term : f32')
    fold.raw('scf.yield %next : f32')
    tail=Text(10)
    tail.op('neg','arith.subf %initial, %folded : f32')
    tail.op('signed','arith.select %negative, %neg, %folded : f32')
    tail.op('oi','arith.addi %out_base, %column : index')
    tail.raw(f'memref.store %signed, %output[%oi] : memref<{g.oc*K}xf32>')
    return module('mean44_coefficients',[f'%w: memref<{g.weights}xf32>',f'%output: memref<{g.oc*K}xf32>','%rows: index'],root,row,col,fold,tail,'columns'),[(g.weights,False),(g.oc*K,True)],{'map_site':[len(root.lines)],'fold_site':[len(root.lines),len(row.lines),len(col.lines)]}


def spec(batches=16,ic=64,oc=128,spatial=(128,128),tile=None,
         partial_block=128,total_block=32,coefficient_block=128):
    g=workload.geometry(44,batches,ic,oc,spatial)
    H,W=g.spatial
    K=4*g.ic
    planes=g.batches*K
    partial,views,info=partial_source(g)
    ps=Stage('partial',partial,buffer_contract(views,planes),['x','partial',('scalar','rows')],
             [('loop.unroll_hint',info['fold_site'],[min(8,H)],[]),('loop.map_output_folds',info['map_site'],[planes,partial_block],[])])
    total,views,info=sources.segment_fold('mean44_total',rows=planes,columns=1,count=W,pitch=1,row_stride=W)
    ts=Stage('total',total,buffer_contract(views,planes),['partial','S',('scalar','rows')],
             [('loop.unroll_hint',info['fold_site'],[min(16,W)],[]),('loop.map_output_folds',info['map_site'],[planes,total_block],[])])
    coeff,views,info=coefficient_source(g)
    ws=Stage('coefficients',coeff,buffer_contract(views,g.oc),['w','coeff',('scalar','weight_rows')],
             [('loop.unroll_hint',info['fold_site'],[9],[]),('loop.map_output_folds',info['map_site'],[g.oc,coefficient_block],[])])
    layout=LayoutShape(g.batches,g.oc,K,'mean44_dot',b_transposed=True)
    ds=Stage('dot',layout.source(),layout.contract(),['S','coeff','dot',('scalar','batches'),('index',g.oc),('index',K)],
             [('contraction.ordered_fp32_tiles',[],tile or [16,32,4,16,32,4,1],[])])
    text,views,site=stages.elementwise_source('mean44_finish',n=g.batches*g.oc,channels=g.oc,plane=1,row_views=('b0',),
        constants=[('divisor',float(g.out_plane)),('half',0.5),('identity',1.0)],
        ops=[('q','divf',('y','divisor')),('b','addf',('q','b0')),('s','mulf',('b','half')),('o','divf',('s','identity'))])
    fs=Stage('finish',text,buffer_contract(views,g.batches*g.oc),['dot','b0','out',('scalar','count')],
             [('loop.parallelize',[site],[-(-g.batches*g.oc//128),128],[])])
    allocations=[Allocation('x',g.inputs),Allocation('w',g.weights),Allocation('b0',g.oc),Allocation('partial',planes*W),
                 Allocation('S',planes),Allocation('coeff',g.oc*K),Allocation('dot',g.batches*g.oc),Allocation('out',g.batches*g.oc)]
    s=PipelineSpec(allocations,[('rows',0),('weight_rows',0),('batches',0),('count',0)],[ps,ts,ws,ds,fs])
    s.geometry,s.rows_capacity,s.layout=g,planes,layout
    s.full={'rows':planes,'weight_rows':g.oc,'batches':g.batches,'count':g.batches*g.oc}
    s.consistent=lambda v:v['rows']==v['batches']*K and v['count']==v['batches']*g.oc and v['weight_rows']==(g.oc if v['batches'] else 0)
    return s


def activities(s):
    g=s.geometry
    return [dict(s.full),{'rows':4*g.ic,'weight_rows':g.oc,'batches':1,'count':g.oc},{k:0 for k in s.full}]
