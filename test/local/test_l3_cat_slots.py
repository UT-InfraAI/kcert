"""Level 3 tuner: convolutions stored into their slots of a channel cat (family_catslots, issue #1366).

CPU only, on #17's record (SqueezeNet Fire: squeeze conv + relu_, two expand convs + relu_, cat along channels):
the group is admitted over the two expand branches and the cat, each per-image launch writes exactly its slot of
the cat output (the slots tile the output once), and the group is refused when an intermediate is live or
returned, when a branch reads another branch's output or the cat output's storage, or when the shapes do not
match the cat. A saved group decodes with the search move off (KCERT_L3_CAT_SLOTS=0), and #18's identical Fire
modules share a beam signature (tied moves).
"""
import gzip
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TUNER = ROOT / 'bench/kernelbench/l3'
for path in (str(ROOT), str(TUNER)):
    if path not in sys.path:
        sys.path.insert(0, path)

import beam  # noqa: E402
import engine  # noqa: E402
import family_catslots  # noqa: E402
import lower  # noqa: E402
import plans  # noqa: E402
import runner as R  # noqa: E402

HAVE_RECORD = (R.CONSTRUCTIONS / 'models/17-sources.json.gz').exists() and (R.GRAPHS / '17-graph.json.gz').exists()


class Fake:
    """The parts of engine.Executor that cat_slots_info reads, from the record on the CPU."""
    cat_slots_info = engine.Executor.cat_slots_info
    cat_slots_joins = engine.Executor.cat_slots_joins
    whole_info = engine.Executor.whole_info
    group_info = engine.Executor.group_info
    node_stages = engine.Executor.node_stages

    def __init__(self, problem):
        record = json.load(gzip.open(R.CONSTRUCTIONS / f'models/{problem:02d}-sources.json.gz'))
        graph = json.loads(gzip.decompress((R.GRAPHS / f'{problem:02d}-graph.json.gz').read_bytes()))
        nodes = {n['index']: n for n in graph['nodes']}
        values = graph['values']
        lower.rewrite_record(record, nodes, values)
        self.sequence, parts = lower.stages(record['sequence'], nodes, values)
        self.nodes = [nodes[s['node']] for s in self.sequence]
        self.infos = [plans.stage_info(lower.lower(n, values, log={}, part=p)) for n, p in zip(self.nodes, parts)]
        self.protected = {values[v]['storage'] for v in R.refs(record['outputs'])}
        self.readers = {}
        for i, s in enumerate(self.sequence):
            for name in s['storages']:
                self.readers[name] = i

    def protected_storages(self):
        return self.protected

    def last_reader(self, storage):
        return self.readers.get(storage, -1)


@unittest.skipUnless(HAVE_RECORD, 'needs the #17 construction record and graph')
class CatSlots(unittest.TestCase):
    def setUp(self):
        self.ex = Fake(17)

    def test_admitted_span_and_slots(self):
        ex = self.ex
        self.assertIsNone(ex.cat_slots_info(4, 3))          # branch 0 missing
        wide = ex.cat_slots_info(0, 7)                      # the squeeze conv + relu_ as an other unit (#1408)
        self.assertEqual([(o['stage'], o['count']) for o in wide['others']], [(0, 2)])
        self.assertEqual(wide['order'], [['other', 0], ['branch', 0], ['branch', 1]])
        info = ex.cat_slots_info(2, 5)
        self.assertIsNotNone(info)
        self.assertEqual([b['stage'] for b in info['branches']], [2, 4])
        self.assertEqual([b['tail'] for b in info['branches']], [['relu'], ['relu']])
        self.assertEqual([b['lo'] for b in info['branches']], [0, 64])
        plan = family_catslots.baseline(info)
        kernels, _ = family_catslots.kernels(info, plan, [], info['out'])
        out_storage, out_offset = info['out']
        written = []
        for k in kernels:
            for argument, allocation in zip([a for a in k.arguments if a[0] == 'buffer'], k.witness['allocations']):
                if argument[1] == out_storage and allocation['writable']:
                    written.append(argument[2] - out_offset)
        words = 64 * 256 * 256
        slots = sorted(set(written))
        self.assertEqual(len(slots), 2 * 128)
        self.assertEqual(slots, sorted((b * 128 + lo) * 256 * 256 for b in range(128) for lo in (0, 64)))
        self.assertEqual(slots[-1] + words, info['out_elements'])      # the slots tile the output once
        for k in kernels:                                              # never the dropped conv outputs
            self.assertFalse({a[1] for a in k.arguments if a[0] == 'buffer'} & {'s8', 's9'})
        self.assertEqual(family_catslots.numerics(plan), 'ordered')

    def test_moves_change_one_branch(self):
        info = self.ex.cat_slots_info(2, 5)
        plan = family_catslots.baseline(info)
        for m in family_catslots.moves(info, plan, tf32=False):
            changed = sum(a != b for a, b in zip(m['branches'], plan['branches']))
            modes = sum(a != b for a, b in zip(m.get('modes') or ['image'] * 2, ['image'] * 2))
            self.assertEqual(changed + modes, 1)
            self.assertNotEqual(family_catslots.numerics(m), 'tf32')

    def test_refusals(self):
        ex = self.ex
        ex.readers['s8'] = 7                                 # a later reader of branch 0's output: live
        self.assertIsNone(ex.cat_slots_info(2, 5))
        ex.readers['s8'] = 6
        ex.protected = ex.protected | {'s9'}                 # returned by the model
        self.assertIsNone(ex.cat_slots_info(2, 5))
        ex.protected = ex.protected - {'s9'}
        conv = ex.infos[4]
        ex.infos[4] = dict(conv, a=('s8', 0))                # branch 1 reads branch 0's output
        self.assertIsNone(ex.cat_slots_info(2, 5))
        ex.infos[4] = dict(conv, oc=32)                      # width differs from the cat's
        self.assertIsNone(ex.cat_slots_info(2, 5))
        ex.infos[4] = dict(conv, bias=tuple(ex.infos[6]['out']))   # a branch reads the cat output's storage
        self.assertIsNone(ex.cat_slots_info(2, 5))
        ex.infos[4] = conv
        self.assertIsNotNone(ex.cat_slots_info(2, 5))

    def test_decoded_with_the_search_move_off(self):
        ex = self.ex
        config = [{'first': i, 'count': 1, 'plan': plans.baseline(info)} for i, info in enumerate(ex.infos)]
        saved = engine.CAT_SLOTS
        try:
            engine.CAT_SLOTS = True
            joins = ex.cat_slots_joins(config, 6)
            self.assertEqual(len(joins), 3)    # whole-batch (pitched or copied), current plans per image, baselines
            self.assertEqual([(g['first'], g['count']) for g in joins[0]], [(0, 1), (1, 1), (2, 5)])
            engine.CAT_SLOTS = False
            self.assertEqual(ex.cat_slots_joins(config, 6), [])          # no search move
            group = joins[0][-1]
            info = ex.group_info(group)                      # a saved group still decodes (--confirm-only)
            self.assertEqual(info['family'], family_catslots.FAMILY)
            self.assertTrue(plans.kernels(info, group['plan'], [], info['out'])[0])
        finally:
            engine.CAT_SLOTS = saved



@unittest.skipUnless((R.CONSTRUCTIONS / 'models/06-sources.json.gz').exists(), 'needs the #6 record')
class InceptionOthers(unittest.TestCase):
    """#6 (issue #1408): the reduce convolutions and the max pool between the branches are other units."""

    def test_span_order_and_slots(self):
        ex = Fake(6)
        info = ex.cat_slots_info(0, 8)
        self.assertIsNotNone(info)
        self.assertEqual([b['stage'] for b in info['branches']], [0, 2, 4, 6])
        self.assertEqual([o['stage'] for o in info['others']], [1, 3, 5])
        self.assertEqual(info['order'], [['branch', 0], ['other', 0], ['branch', 1], ['other', 1], ['branch', 2],
                                         ['other', 2], ['branch', 3]])
        plan = family_catslots.baseline(info)
        kernels, _ = family_catslots.kernels(info, plan, [], info['out'])
        out = info['out'][0]
        # launch order: an other unit's kernels come before the branch that reads its output
        reduce_out = info['others'][0]['info']['out'][0]
        first_write = next(i for i, k in enumerate(kernels) if any(a[0] == 'buffer' and a[1] == reduce_out
                                                                   for a in k.arguments))
        first_read = next(i for i, k in enumerate(kernels) if any(          # branch 1, image 0's slot
            a[0] == 'buffer' and a[1] == out and a[2] == info['out'][1] + 192 * 50176 for a in k.arguments))
        self.assertLess(first_write, first_read)
        dropped = {s for s, _ in ex.infos[7]['inputs']}
        for k in kernels:
            self.assertFalse({a[1] for a in k.arguments if a[0] == 'buffer'} & dropped)
        self.assertTrue(family_catslots.tiles(info, [(b * 512 * 50176 + lo * 50176, w * 50176)
                                                     for b in range(10) for lo, w in ((0, 192), (192, 208),
                                                                                      (400, 48), (448, 64))]))
        self.assertFalse(family_catslots.tiles(info, [(0, 192 * 50176)]))      # a gap: refused

    def test_other_unit_refusals(self):
        ex = Fake(6)
        pool = ex.sequence[5]
        ex.sequence[5] = dict(pool, storages=pool['storages'] + ['s13'])      # the pool reads branch 0's output
        self.assertIsNone(ex.cat_slots_info(0, 8))
        ex.sequence[5] = dict(pool, storages=pool['storages'] + [ex.infos[7]['out'][0]])   # ... or the cat output
        self.assertIsNone(ex.cat_slots_info(0, 8))
        ex.sequence[5] = pool
        reduce = ex.infos[1]
        ex.infos[1] = dict(reduce, out=('s15', 0))           # a non-branch unit writing a cat input
        self.assertIsNone(ex.cat_slots_info(0, 8))
        ex.infos[1] = reduce
        self.assertIsNotNone(ex.cat_slots_info(0, 8))


@unittest.skipUnless((R.CONSTRUCTIONS / 'models/06-sources.json.gz').exists(), 'needs the #6 record')
class BranchModes(unittest.TestCase):
    """#6 TF32 (issue #1408): a branch stored at the cat's pitch by its own per-image copy-back ('pitched'), or
    copied into its slot ('copy'); a plan that stores the whole batch at once is not pitched."""
    TF32 = {0: {'kind': 'conv_1x1_tf32', 'grid': 7840, 'block': 256, 'fold': True},
            2: {'kind': 'conv_tf32', 'pass': 'contraction.tf32_window_prerounded', 'grid': 864, 'block': 256,
                'chunk': 192},
            4: {'kind': 'conv_tf32', 'pass': 'contraction.tf32_mma', 'grid': 216, 'block': 128, 'chunk': 48},
            6: {'kind': 'conv_tf32', 'pass': 'contraction.tf32_mma', 'grid': 216, 'block': 256, 'chunk': 64}}

    def setUp(self):
        self.ex = Fake(6)
        self.info = self.ex.cat_slots_info(0, 8)

    def test_pitched_only_where_each_image_is_stored_alone(self):
        info = self.info
        ok = [family_catslots.pitched_ok(info, br, self.TF32[br['stage']]) for br in info['branches']]
        self.assertEqual(ok, [False, True, False, False])     # 3x3 192+16: one copy-back per (image, chunk)

    def test_whole_batch_join_and_tiling(self):
        info = self.info
        plan = {'kind': 'cat_slots', 'branches': [self.TF32[b['stage']] for b in info['branches']],
                'others': [plans.baseline(o['info']) for o in info['others']],
                'modes': ['copy', 'pitched', 'copy', 'copy']}
        kernels, _ = family_catslots.kernels(info, plan, [], info['out'])
        self.assertEqual(family_catslots.numerics(plan), 'tf32')
        # the 3x3's output buffer is never written: its copy-back stores at the cat's pitch
        self.assertFalse(any(a[0] == 'buffer' and a[1] == 's15' for k in kernels for a in k.arguments))
        self.assertEqual(sum(k.family == 'cat_copy' for k in kernels), 3 * 10)
        with self.assertRaises(ValueError):                  # the 1x1 fold stores all ten images at once
            family_catslots.kernels(info, dict(plan, modes=['pitched', 'pitched', 'copy', 'copy']), [], info['out'])

    def test_branch_slots_refuses_cross_slot_store(self):
        info, branch = self.info, self.info['branches'][1]
        first = family_catslots.slot(info, branch, 0)[1]
        with self.assertRaises(ValueError):                  # spills into branch 2's slot
            family_catslots.branch_slots(info, branch, [(first, branch['out_words'] + 1)])
        with self.assertRaises(ValueError):                  # image 9's slot left unwritten
            family_catslots.branch_slots(info, branch, [(family_catslots.slot(info, branch, b)[1], branch['out_words'])
                                                          for b in range(9)])

    def test_join_offers_the_whole_batch_candidate(self):
        ex = self.ex
        config = [{'first': i, 'count': 1, 'plan': self.TF32.get(i) or plans.baseline(info)}
                  for i, info in enumerate(ex.infos)]
        saved = engine.CAT_SLOTS
        try:
            engine.CAT_SLOTS = True
            joins = ex.cat_slots_joins(config, 7)
        finally:
            engine.CAT_SLOTS = saved
        self.assertEqual(joins[0][0]['plan']['modes'], ['copy', 'pitched', 'copy', 'copy'])


@unittest.skipUnless((R.CONSTRUCTIONS / 'models/18-sources.json.gz').exists(), 'needs the #18 record')
class SharedSignature(unittest.TestCase):
    def test_identical_fire_modules(self):
        ex = Fake(18)
        plan = None
        keys = []
        for first, count in ((5, 5), (12, 5), (19, 5)):       # fire2 and fire3 match; fire4 is wider
            info = ex.cat_slots_info(first, count)
            self.assertIsNotNone(info)
            plan = plan or family_catslots.baseline(info)
            keys.append(beam.signature(ex, {'first': first, 'count': count, 'plan': plan}))
        self.assertEqual(keys[0], keys[1])
        self.assertNotEqual(keys[0], keys[2])


if __name__ == '__main__':
    unittest.main()
