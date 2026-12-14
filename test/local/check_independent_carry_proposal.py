"""Generate a Rocq admission check from actual normalized AWQ source.

This checks an unregistered proposal, not execution refinement or performance.
The generated source and normalization receipt remain beside the Rocq check.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from bench.quant.torque_awq.suite import Shape
from kcert._mlir_parser import normalize_source


def sequence(values):
    return '[' + ';'.join(values) + ']'


def text(value):
    return '"' + value.replace('"', '""') + '"'


def ty(value):
    if value == 'index':
        return 'NormalizedIndex'
    if value in ('f16', 'f32'):
        return '(NormalizedFloating Binary' + value[1:] + ')'
    if re.fullmatch(r'i[0-9]+', value):
        return f'(NormalizedInteger {value[1:]}%nat Signless)'
    match = re.fullmatch(r'memref<([0-9]+)x(i[0-9]+|f16|f32)>', value)
    if not match:
        raise ValueError(value)
    extent, element = match.groups()
    ctor = 'NormalizedFloatingMemref Binary' + element[1:] if element[0] == 'f' else 'NormalizedMemref ' + element[1:] + '%nat'
    return f'({ctor} GlobalSpace [Some {extent}%Z] NormalizedIdentity)'


def bindings(values):
    return sequence(f'({identity}%nat,{ty(kind)})' for identity, kind in values)


def attribute(key, value):
    kind = value['kind']
    if kind == 'integer' and key == 'value':
        content = f"IntegerLiteral ({value['value']})%Z {ty(value['type'])}"
    elif kind == 'integer' and key == 'predicate':
        content = 'ComparisonPredicate ' + ['Eq', 'Ne', 'SLt', 'SLe', 'SGt', 'SGe', 'ULt', 'ULe', 'UGt', 'UGe'][value['value']]
    elif kind == 'floating_predicate' and key == 'predicate':
        predicate = {2: 'FloatOrderedGreater', 5: 'FloatOrderedLessEqual', 14: 'FloatUnordered'}[value['value']]
        content = f"FloatingAttribute (FloatingPredicate {predicate})"
    elif kind == 'string' and key == 'kcert.arithmetic':
        content = f"FloatingAttribute (FloatingSoftwareProfile {text(value['value'])})"
    elif kind == 'floating':
        content = f"FloatingAttribute (FloatingLiteral {value['raw']}%Z {ty(value['type'])})"
    elif kind == 'fastmath' and not value['flags']:
        content = 'FloatingAttribute (FloatingFastMath [])'
    elif kind == 'overflow':
        content = f"IntegerOverflowFlags {str(value['nsw']).lower()} {str(value['nuw']).lower()}"
    else:
        raise ValueError((key, value))
    return f'({text(key)},{content})'


def primitive(operation):
    attributes = sequence(attribute(key, value) for key, value in operation['attributes'].items())
    return f"(pd_primitive {operation['site']}%nat {text(operation['name'])} {bindings(operation['operands'])} {bindings(operation['results'])} {attributes} {len(operation['regions'])}%nat)"


def region(value):
    operations = value['operations']
    result = '(NormalizedEnd ' + primitive(operations[-1]) + ')'
    for operation in reversed(operations[:-1]):
        nested = operation['regions']
        if not nested:
            instruction = '(NormalizedPrimitiveInstruction ' + primitive(operation) + ')'
        elif operation['name'] == 'scf.for' and len(nested) == 1:
            instruction = '(NormalizedForInstruction ' + primitive(operation) + ' ' + region(nested[0]) + ')'
        elif operation['name'] == 'scf.if' and len(nested) == 2:
            instruction = '(NormalizedIfInstruction ' + primitive(operation) + ' ' + region(nested[0]) + ' ' + region(nested[1]) + ')'
        else:
            raise ValueError(operation['name'])
        result = '(NormalizedDo ' + instruction + ' ' + result + ')'
    return '(pd_region ' + bindings(value['arguments']) + ' ' + result + ')'


def normalized_module(name, normalized):
    params = normalized['parameters']
    return f"""
Module {name}.
Definition src : normalized_function := {{|
  function_operation:="gpu.func";function_symbol:={text(normalized['kernel_symbol'])};
  function_parameters:={bindings(params)};function_returns:=[];function_workgroup:=[];function_private:=[];
  function_attributes:=[("gpu.kernel",UnitDeclaration)];function_region_count:=1;function_extra_fields:=[];
  function_operands:=[];function_results:=[];function_body:={region(normalized['body'])}|}}.
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--k', type=int, default=1152)
    parser.add_argument('--columns', type=int, default=7)
    parser.add_argument('--generate-only', action='store_true')
    parser.add_argument('--reuse-source-check', action='store_true')
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    shape = Shape(args.k, args.columns)
    source = shape.source()
    normalized, receipt = normalize_source(source)
    (args.output / 'source.mlir').write_bytes(source)
    (args.output / 'normalized.json').write_text(json.dumps(normalized, indent=2) + '\n')
    (args.output / 'normalization-receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
    outer_index, outer = next((i, op) for i, op in enumerate(normalized['body']['operations']) if op['name'] == 'scf.for')
    row_index, columns = next((i, op) for i, op in enumerate(outer['regions'][0]['operations']) if op['name'] == 'scf.for')
    fold_index, fold = next((i, op) for i, op in enumerate(columns['regions'][0]['operations']) if op['name'] == 'scf.for' and len(op['results']) == 32)
    component = fold['regions'][0]['operations']
    assert component[4]['name'] == 'arith.shrui' and component[9]['name'] == 'arith.addi'
    group = component[9]['operands'][1][0]
    shift = component[4]['operands'][1][0]
    declarations = sequence((f'({text(key)},UnitDeclaration)' if value['kind'] == 'unit' else
                            f'({text(key)},I32DimensionsDeclaration {sequence(str(x)+"%Z" for x in value["value"])})')
                           for key, value in normalized['declarations'].items())
    contract = shape.contract()
    buffers = sequence(f"{{|buffer_argument:={item['argument']}%nat;buffer_alignment:={item['alignment']}%Z;buffer_readable:={str(item['readable']).lower()};buffer_writable:={str(item['writable']).lower()};buffer_initialized:=" +
                       sequence(f"{{|initialized_start:=ContractViewOffset {item['argument']}%nat;initialized_length:=ContractConstant {init['length'][1]}%Z|}}" for init in item['initialized']) + '|}' for item in contract['buffers'])
    template = (ROOT / 'test/ir/IndependentCarryProposalTemplate.v.in').read_text()
    replacements = {
        'BODY': region(normalized['body']), 'PARAMETERS': bindings(normalized['parameters']),
        'DECLARATIONS': declarations, 'GPU': text(normalized['gpu_symbol']), 'KERNEL': text(normalized['kernel_symbol']),
        'GROUPS': str(shape.k // 32), 'COLUMNS': str(shape.columns), 'GROUP_ID': str(group), 'SHIFT_ID': str(shift),
        'PATH': sequence(str(i) + '%nat' for i in (outer_index, row_index, fold_index)), 'BUFFERS': buffers,
        'INPUTS': sequence(str(item[0]) + '%nat' for item in normalized['parameters'][:4]),
        'ROOT_LENGTH': str(outer_index), 'ROW_SETUP_LENGTH': str(row_index), 'COLUMN_PREFIX_LENGTH': str(fold_index),
        'ROW_ID': str(outer['regions'][0]['arguments'][0][0]), 'ROW_UPPER_ID': str(outer['operands'][1][0]),
        'COLUMN_ID': str(columns['regions'][0]['arguments'][0][0]), 'COLUMN_UPPER_ID': str(columns['operands'][1][0]),
        'ZERO_ID': str(fold['operands'][0][0]), 'OUTPUT_ID': str(normalized['parameters'][4][0]),
    }
    store = columns['regions'][0]['operations'][-2]
    assert store['name'] == 'memref.store'
    index = store['operands'][2][0]
    index_operation = next(op for op in columns['regions'][0]['operations'] if op['results'] and op['results'][0][0] == index)
    assert index_operation['name'] == 'arith.addi'
    replacements.update({'OUTPUT_INDEX': str(index), 'OUTPUT_LEFT': str(index_operation['operands'][0][0]),
                         'OUTPUT_RIGHT': str(index_operation['operands'][1][0])})
    for key, value in replacements.items():
        template = template.replace('@' + key + '@', value)
    assert not re.search(r'@[A-Z_]+@', template)
    test = args.output / 'IndependentCarryProposal.v'
    if args.reuse_source_check:
        assert test.read_text() == template and test.with_suffix('.vo').exists()
    else:
        test.write_text(template)
    post_template = (ROOT / 'test/ir/IndependentCarryPostTemplate.v.in').read_text()
    for key, value in replacements.items():
        post_template = post_template.replace('@' + key + '@', value)
    assert not re.search(r'@[A-Z_]+@', post_template)
    post = args.output / 'IndependentCarryPost.v'
    post.write_text(post_template)
    print(json.dumps({'shape': [shape.k, shape.columns], 'path': [outer_index, row_index, fold_index], 'source_group_id': group, 'source_shift_id': shift}), flush=True)
    if not args.generate_only:
        mappings = [('src/spec', 'Spec'), ('src/analyses', 'Analyses'), ('src/core', 'Core'), ('src/forms', 'Forms'), ('src/emit', 'Emit'), ('src/policies', 'Policies')]
        command = ['rocq', 'compile']
        for path, logical in mappings:
            command += ['-Q', str(ROOT / path), 'Kcert.' + logical]
        if not args.reuse_source_check:
            subprocess.run(command + [str(test)], cwd=ROOT, check=True)
        subprocess.run(command + ['-Q', str(args.output), '', str(post)], cwd=ROOT, check=True)


if __name__ == '__main__':
    main()
