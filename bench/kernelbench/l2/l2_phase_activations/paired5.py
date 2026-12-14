"""#5: two checked OC=128 row runs pairing width residues.

For output (2*q+h,2*p+w), input row q+k-(1-h) reads height
tap 3-h-2*k. Both width residues share input column p+j-1,
reading tap 3+w-2*j when it is in [0,4). The common width
window therefore has three taps, one zero-weight endpoint per residue.

Two development splits of the predicated fused route (#1051, #1056) keep
everything else of this schedule:
- `predicated=True` drops the pad stage. Both row runs read the NHWC
  transpose through symmetric padding (`predicated_pairs`, the #1056 phase
  geometry with its zero taps) and publish phase planes for the unchanged
  `out` pass.
- `shifted=True` (with `predicated`) removes those zero taps: both row runs
  are the control's 2 x 3 window over the unpadded input with padding (1, 3)
  (`shifted_pair`), and the `out` pass reads each phase plane two columns (and
  for the odd phase one row) further on. The #1056 windows give odd plane
  widths (257, one-word stores); the shifted planes are 260 wide, like the
  control's, so the row runs keep four-word stores.
- `exact=True` sizes the padded phase planes to the 257 x 257 live crop
  instead of rounding them to 260. The fused interleave route uses it to
  select its coalesced store (interleave.packed5_spec).
"""
from bench.kernelbench.l1.conv.conv_standard import nhwc, workload as C
from bench.kernelbench.l2.l2_phase_activations import aligned as A, workload as W
from bench.kernelbench.l2.common.pipeline import Allocation,PipelineSpec,Stage,buffer_contract
from bench.kernelbench.l2.l2_conv_norm.workload import flat_stage,tiles
from bench.kernelbench.l2.gemm import stages as G


def pad(g,d,block,vector):
    h,w=g.spatial
    views=G.Views([('nhwc',g.inputs),('x0',d.inputs),('x1',d.inputs)],['count'])
    e=G.Emitter()
    body=[f'%pixel = arith.divui %i, {e.index(g.ic)} : index',
          f'%ic = arith.remui %i, {e.index(g.ic)} : index',
          f'%batch = arith.divui %pixel, {e.index(d.plane)} : index',
          f'%pos = arith.remui %pixel, {e.index(d.plane)} : index',
          f'%h = arith.divui %pos, {e.index(d.spatial[1])} : index',
          f'%w = arith.remui %pos, {e.index(d.spatial[1])} : index']
    for hp in (0,1):
        body += [f'%shift_h{hp} = arith.addi %h, {e.index(h-(1-hp))} : index',
                 f'%safe_h{hp} = arith.remui %shift_h{hp}, {e.index(h)} : index',
                 f'%shift_w{hp} = arith.addi %w, {e.index(w-1)} : index',
                 f'%safe_w{hp} = arith.remui %shift_w{hp}, {e.index(w)} : index',
                 f'%bbase{hp} = arith.muli %batch, {e.index(g.plane)} : index',
                 f'%hbase{hp} = arith.muli %safe_h{hp}, {e.index(w)} : index',
                 f'%p0_{hp} = arith.addi %bbase{hp}, %hbase{hp} : index',
                 f'%p1_{hp} = arith.addi %p0_{hp}, %safe_w{hp} : index',
                 f'%base{hp} = arith.muli %p1_{hp}, {e.index(g.ic)} : index',
                 f'%addr{hp} = arith.addi %base{hp}, %ic : index',
                 views.load('nhwc',f'%addr{hp}',f'%original{hp}'),
                 f'%hl{hp} = arith.cmpi uge, %h, {e.index(1-hp)} : index',
                 f'%hu{hp} = arith.cmpi ult, %h, {e.index(h+1-hp)} : index',
                 f'%wl{hp} = arith.cmpi uge, %w, %one : index',
                 f'%wu{hp} = arith.cmpi ult, %w, {e.index(w+1)} : index',
                 f'%hok{hp} = arith.andi %hl{hp}, %hu{hp} : i1',
                 f'%wok{hp} = arith.andi %wl{hp}, %wu{hp} : i1',
                 f'%ok{hp} = arith.andi %hok{hp}, %wok{hp} : i1',
                 f'%word{hp} = arith.select %ok{hp}, %original{hp}, {e.f32(0.)} : f32',
                 views.store(f'x{hp}','%i',f'%word{hp}')]
    s=flat_stage('pad',views,e,body,['nhwc','x0','x1'],'padded_count',d.inputs,block,vector)
    s.contract=buffer_contract([(g.inputs,False),(d.inputs,True),(d.inputs,True)],d.inputs)
    return s


def pack(g,d,hp,block):
    dest=f'w{hp}'
    views=G.Views([('w',g.weights),(dest,d.weights)],['count'])
    e=G.Emitter()
    body=[f'%ic = arith.remui %i, {e.index(g.ic)} : index',
          f'%q0 = arith.divui %i, {e.index(g.ic)} : index',
          f'%kw = arith.remui %q0, {e.index(3)} : index',
          f'%q1 = arith.divui %q0, {e.index(3)} : index',
          f'%kh = arith.remui %q1, {e.index(2)} : index',
          f'%channel = arith.divui %q1, {e.index(2)} : index',
          f'%oc = arith.remui %channel, {e.index(g.oc)} : index',
          f'%wp = arith.divui %channel, {e.index(g.oc)} : index',
          '%kh_next = arith.addi %kh, %one : index',
          f'%kh_flip = arith.remui %kh_next, {e.index(2)} : index',
          f'%th_delta = arith.muli %kh_flip, {e.index(2)} : index',
          f'%th = arith.addi %th_delta, {e.index(1-hp)} : index',
          f'%tw0 = arith.addi %wp, {e.index(3)} : index',
          f'%tw_delta = arith.muli %kw, {e.index(2)} : index',
          '%tw_shift = arith.addi %tw0, %tw_delta : index',
          f'%tw = arith.remui %tw_shift, {e.index(4)} : index',
          '%wp_end = arith.addi %wp, %one : index',
          '%wl = arith.cmpi uge, %kw, %wp : index',
          '%wu = arith.cmpi ule, %kw, %wp_end : index',
          '%inside = arith.andi %wl, %wu : i1',
          f'%icbase = arith.muli %ic, {e.index(g.oc)} : index',
          '%row = arith.addi %icbase, %oc : index',
          f'%hbase = arith.muli %row, {e.index(4)} : index',
          '%haddr = arith.addi %hbase, %th : index',
          f'%wbase = arith.muli %haddr, {e.index(4)} : index',
          '%addr = arith.addi %wbase, %tw : index',
          f'%safe = arith.remui %addr, {e.index(g.weights)} : index',
          views.load('w','%safe','%raw'),
          f'%word = arith.select %inside, %raw, {e.f32(0.)} : f32',
          views.store(dest,'%i','%word')]
    return flat_stage(f'pack{hp}',views,e,body,['w',dest],f'weight{hp}_count',d.weights,block,0)


def pack_predicated(g, d, hp, block):
    """Add a zero leading width tap and, for the odd height phase, a zero leading row."""
    dest = f'w{hp}'
    views = G.Views([('w', g.weights), (dest, d.weights)], ['count'])
    e = G.Emitter()
    kh, kw = d.kernel
    body = [
        f'%ic = arith.remui %i, {e.index(g.ic)} : index',
        f'%tap = arith.divui %i, {e.index(g.ic)} : index',
        f'%kw = arith.remui %tap, {e.index(kw)} : index',
        f'%tap_row = arith.divui %tap, {e.index(kw)} : index',
        f'%kh = arith.remui %tap_row, {e.index(kh)} : index',
        f'%channel = arith.divui %tap_row, {e.index(kh)} : index',
        f'%oc = arith.remui %channel, {e.index(g.oc)} : index',
        f'%wp = arith.divui %channel, {e.index(g.oc)} : index',
        '%kh_next = arith.addi %kh, %one : index',
        f'%kh_bit = arith.remui %kh_next, {e.index(2)} : index',
        f'%th_delta = arith.muli %kh_bit, {e.index(2)} : index',
        f'%th0 = arith.addi %th_delta, {e.index(1 + hp)} : index',
        f'%th = arith.remui %th0, {e.index(4)} : index',
        '%left = arith.addi %wp, %one : index',
        '%right = arith.addi %left, %one : index',
        f'%tw_delta = arith.muli %kw, {e.index(2)} : index',
        '%tw0 = arith.addi %left, %tw_delta : index',
        f'%tw = arith.remui %tw0, {e.index(4)} : index',
        f'%hin = arith.cmpi uge, %kh, {e.index(hp)} : index',
        '%wl = arith.cmpi uge, %kw, %left : index',
        '%wu = arith.cmpi ule, %kw, %right : index',
        '%win = arith.andi %wl, %wu : i1',
        '%live = arith.andi %hin, %win : i1',
        f'%icbase = arith.muli %ic, {e.index(g.oc)} : index',
        '%row = arith.addi %icbase, %oc : index',
        f'%hbase = arith.muli %row, {e.index(4)} : index',
        '%haddr = arith.addi %hbase, %th : index',
        f'%wbase = arith.muli %haddr, {e.index(4)} : index',
        '%addr = arith.addi %wbase, %tw : index',
        f'%safe = arith.remui %addr, {e.index(g.weights)} : index',
        views.load('w', '%safe', '%raw'),
        f'%word = arith.select %live, %raw, {e.f32(0.)} : f32',
        views.store(dest, '%i', '%word'),
    ]
    return flat_stage(f'pack{hp}', views, e, body, ['w', dest], f'weight{hp}_count', d.weights, block, 0)


def finish(g,d,block,vector,d1=None):
    """With `d1`, the phase planes have their own shapes, and each load uses its own plane address."""
    if d1 is not None and d1.out!=d.out:
        return finish_planes(g,d,d1,block,vector)
    bufs=[('y0',d.outputs),('y1',d.outputs),('b0',g.oc),('subtract',g.oc),('out',g.outputs)]
    views=G.Views(bufs,['count']);e=G.Emitter()
    body=[f'%row = arith.divui %i, {e.index(g.out_plane)} : index',
          f'%pos = arith.remui %i, {e.index(g.out_plane)} : index',
          f'%h = arith.divui %pos, {e.index(g.out[-1])} : index',
          f'%w = arith.remui %pos, {e.index(g.out[-1])} : index',
          f'%hp = arith.remui %h, {e.index(2)} : index',
          f'%wp = arith.remui %w, {e.index(2)} : index',
          f'%qh = arith.divui %h, {e.index(2)} : index',
          f'%qw = arith.divui %w, {e.index(2)} : index',
          f'%b = arith.divui %row, {e.index(g.oc)} : index',
          f'%c = arith.remui %row, {e.index(g.oc)} : index',
          f'%r0 = arith.muli %b, {e.index(2*g.oc)} : index',
          f'%r1 = arith.muli %wp, {e.index(g.oc)} : index',
          '%r2 = arith.addi %r0, %r1 : index',
          '%packed_row = arith.addi %r2, %c : index',
          f'%base = arith.muli %packed_row, {e.index(d.out_plane)} : index',
          f'%hbase = arith.muli %qh, {e.index(d.out[-1])} : index',
          '%local = arith.addi %hbase, %qw : index',
          '%addr = arith.addi %base, %local : index',
          views.load('y0','%addr','%v0'),views.load('y1','%addr','%v1'),
          '%even = arith.cmpi eq, %hp, %zero : index',
          '%conv = arith.select %even, %v0, %v1 : f32',
          views.load('b0','%c','%bias'),views.load('subtract','%c','%sub'),
          '%biased = arith.addf %conv, %bias : f32',
          '%shifted = arith.subf %biased, %sub : f32']
    result=G.emit_tanh(e,'%shifted',body)
    body.append(views.store('out','%i',result))
    return flat_stage('out',views,e,body,[n for n,_ in bufs],'count',g.outputs,block,vector)


def finish_planes(g,d0,d1,block,vector,shifts=((0,0),(0,0))):
    """`shifts[hp]` = (rows, columns) by which phase plane `hp` is offset: output (2qh+hp, 2qw+wp) is plane word
    (qh+rows, qw+columns)."""
    bufs=[('y0',d0.outputs),('y1',d1.outputs),('b0',g.oc),('subtract',g.oc),('out',g.outputs)]
    views=G.Views(bufs,['count']);e=G.Emitter()
    body=[f'%row = arith.divui %i, {e.index(g.out_plane)} : index',
          f'%pos = arith.remui %i, {e.index(g.out_plane)} : index',
          f'%h = arith.divui %pos, {e.index(g.out[-1])} : index',
          f'%w = arith.remui %pos, {e.index(g.out[-1])} : index',
          f'%hp = arith.remui %h, {e.index(2)} : index',
          f'%wp = arith.remui %w, {e.index(2)} : index',
          f'%qh = arith.divui %h, {e.index(2)} : index',
          f'%qw = arith.divui %w, {e.index(2)} : index',
          f'%b = arith.divui %row, {e.index(g.oc)} : index',
          f'%c = arith.remui %row, {e.index(g.oc)} : index',
          f'%r0 = arith.muli %b, {e.index(2*g.oc)} : index',
          f'%r1 = arith.muli %wp, {e.index(g.oc)} : index',
          '%r2 = arith.addi %r0, %r1 : index',
          '%packed_row = arith.addi %r2, %c : index']
    for hp,d in enumerate((d0,d1)):
        # The other phase's address can leave its plane, so it wraps; its word is not selected.
        qh,qw='%qh','%qw'
        if shifts[hp][0]:
            body.append(f'%qh{hp} = arith.addi %qh, {e.index(shifts[hp][0])} : index');qh=f'%qh{hp}'
        if shifts[hp][1]:
            body.append(f'%qw{hp} = arith.addi %qw, {e.index(shifts[hp][1])} : index');qw=f'%qw{hp}'
        body+=[f'%base{hp} = arith.muli %packed_row, {e.index(d.out_plane)} : index',
               f'%hbase{hp} = arith.muli {qh}, {e.index(d.out[-1])} : index',
               f'%local{hp} = arith.addi %hbase{hp}, {qw} : index',
               f'%raw{hp} = arith.addi %base{hp}, %local{hp} : index',
               f'%addr{hp} = arith.remui %raw{hp}, {e.index(d.outputs)} : index',
               views.load(f'y{hp}',f'%addr{hp}',f'%v{hp}')]
    body+=['%even = arith.cmpi eq, %hp, %zero : index',
           '%conv = arith.select %even, %v0, %v1 : f32',
           views.load('b0','%c','%bias'),views.load('subtract','%c','%sub'),
           '%biased = arith.addf %conv, %bias : f32',
           '%shifted = arith.subf %biased, %sub : f32']
    result=G.emit_tanh(e,'%shifted',body)
    body.append(views.store('out','%i',result))
    return flat_stage('out',views,e,body,[n for n,_ in bufs],'count',g.outputs,block,vector)


def predicated_pairs(g):
    """The #1056 phase convolutions of the unpadded NHWC input: symmetric padding (1, 2), a zero leading width
    tap, and for the odd height phase a zero leading row (pack_predicated)."""
    return [C.Conv(g.batches*2*g.oc,2*g.oc,g.ic,g.spatial,(2+hp,4),padding=(1,2)) for hp in (0,1)]


SHIFTS=((0,2),(1,2))  # (rows, columns) offsets of the shifted phase planes


def shifted_pair(g):
    """Both phases as one 2 x 3 window of the unpadded NHWC input with symmetric padding (1, 3): the control's
    taps and weight packs without zero-tap padding. Plane word (q', p') reads input (q'+kh-1, p'+kw-3), so output
    (2q+h, 2p+w) is plane word (q+h, p+2) (Paired5Policy.l2p5_shifted_coordinates); plane row 0 of the odd phase
    and plane columns 0, 1 and the last are not read. At the original shape the planes are 257 x 260."""
    return C.Conv(g.batches*2*g.oc,2*g.oc,g.ic,g.spatial,(2,3),padding=(1,3))


def predicated_spec(g,grid,block,vector,packed,word_fixture,shifted=False):
    """Predicated reads, unfused: no pad stage; the row runs read `nhwc` and publish y0, y1 for `out`.
    With `shifted`, both row runs use `shifted_pair` and the control packs."""
    pairs=[shifted_pair(g)]*2 if shifted else predicated_pairs(g)
    packer=pack if shifted else pack_predicated
    layout=C.Conv(g.rows,g.oc,g.ic,g.spatial,(1,1))
    steps=[] if word_fixture else [(nhwc.TRANSPOSE_PASS,[],[128,nhwc.transpose_grid(layout)],[])]
    if not word_fixture and (nhwc.transpose_rows(layout)<128 or g.ic<32):
        steps=[('loop.map_output_folds_tiled',[7],[nhwc.transpose_rows(layout),32,tiles(g.ic,32)],['static_launch'])]
    if word_fixture:vector=0
    stages=[Stage('transpose',nhwc.transpose_source(layout),nhwc.transpose_contract(layout),
                  ['x','nhwc',('scalar','pixels')],steps),
            packer(g,pairs[0],0,block),
            A.paired_conv(pairs[0],0,grid,1,word_fixture,input_name='nhwc',input_producer=0),
            packer(g,pairs[1],1,block),
            A.paired_conv(pairs[1],1,grid,3,word_fixture,input_name='nhwc',input_producer=0),
            finish_planes(g,pairs[0],pairs[1],block,vector,SHIFTS) if shifted else
            finish(g,pairs[0],block,vector,pairs[1])]
    if packed and not word_fixture:
        for stage in (stages[2],stages[4]):
            stage.steps=[('contraction.tf32_row_packed',[],[grid],[])]
    alloc=[Allocation('x',g.inputs),Allocation('w',g.weights),Allocation('b0',g.oc),Allocation('subtract',g.oc),
           Allocation('nhwc',g.inputs)]
    for hp,d in enumerate(pairs):alloc += [Allocation(f'w{hp}',d.weights),Allocation(f'y{hp}',d.outputs)]
    alloc.append(Allocation('out',g.outputs))
    scalars=('count','pixels','packed_rows','weight0_count','weight1_count')
    s=PipelineSpec(alloc,[(n,0) for n in scalars],stages)
    s.problem,s.geometry,s.pairs,s.rows_capacity=5,g,pairs,g.rows
    s.predicated,s.shifted=True,shifted
    if shifted:s.plane_shifts=SHIFTS
    s.full=active(s,g.rows,g.outputs)
    d=pairs[0]
    s.consistent=lambda v: v['packed_rows']%d.oc==0 and v['count']<=(v['packed_rows']//d.oc)*g.oc*g.out_plane and v==active(s,(v['packed_rows']//d.oc)*g.oc,v['count'])
    return s


def spec(problem=5,batch=None,spatial=None,ic=64,oc=64,*,grid=215,block=128,vector=4,dual=True,word_fixture=False,packed=True,
         predicated=False,exact=False,shifted=False):
    if problem!=5 or not dual:raise ValueError('this study is the paired #5 schedule')
    g=W.spec(5,batch=batch,spatial=spatial,ic=ic,oc=oc).geometry
    if predicated:
        if exact:raise ValueError('predicated reads already have exact phase planes')
        return predicated_spec(g,grid,block,vector,packed,word_fixture,shifted)
    if shifted:raise ValueError('shifted windows are a predicated-read schedule')
    live=tuple(-(-v//2) for v in g.out)
    out=live if exact else tuple(-(-v//4)*4 for v in live)
    dims=(out[0]+1,out[1]+2)
    d=C.Conv(g.batches*2*oc,2*oc,ic,dims,(2,3))
    layout=C.Conv(g.rows,g.oc,g.ic,g.spatial,(1,1))
    steps=[] if word_fixture else [(nhwc.TRANSPOSE_PASS,[],[128,nhwc.transpose_grid(layout)],[])]
    if not word_fixture and (nhwc.transpose_rows(layout)<128 or ic<32):
        steps=[('loop.map_output_folds_tiled',[7],[nhwc.transpose_rows(layout),32,tiles(ic,32)],['static_launch'])]
    if word_fixture:vector=0
    stages=[Stage('transpose',nhwc.transpose_source(layout),nhwc.transpose_contract(layout),
                  ['x','nhwc',('scalar','pixels')],steps),pad(g,d,block,vector),
            pack(g,d,0,block),A.paired_conv(d,0,grid,2,word_fixture),
            pack(g,d,1,block),A.paired_conv(d,1,grid,4,word_fixture),finish(g,d,block,vector)]
    if packed and not word_fixture:
        for stage in (stages[3],stages[5]):
            stage.steps=[('contraction.tf32_row_packed',[],[grid],[])]
    alloc=[Allocation('x',g.inputs),Allocation('w',g.weights),Allocation('b0',oc),Allocation('subtract',oc),
           Allocation('nhwc',g.inputs),Allocation('x0',d.inputs),Allocation('x1',d.inputs)]
    for hp in (0,1):alloc += [Allocation(f'w{hp}',d.weights),Allocation(f'y{hp}',d.outputs)]
    alloc.append(Allocation('out',g.outputs))
    scalars=('count','pixels','padded_count','packed_rows','weight0_count','weight1_count')
    s=PipelineSpec(alloc,[(n,0) for n in scalars],stages)
    s.problem,s.geometry,s.pairs,s.rows_capacity=5,g,[d,d],g.rows
    s.full=A.active(s,g.rows,g.outputs)
    s.consistent=lambda v: v['packed_rows']%d.oc==0 and v['count']<=(v['packed_rows']//d.oc)*g.oc*g.out_plane and v==A.active(s,(v['packed_rows']//d.oc)*g.oc,v['count'])
    return s


def active(s,rows,count):
    values=A.active(s,rows,count)
    if getattr(s,'predicated',False):
        del values['padded_count']
    return values


def activities(s):
    g=s.geometry
    rows=min(g.oc+1,g.rows)
    return [dict(s.full),active(s,rows,rows*g.out_plane-1),active(s,0,0)]


active_words=A.active_words
