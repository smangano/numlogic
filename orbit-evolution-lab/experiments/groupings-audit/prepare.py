"""Reconstruct the registered champion slots without any historical pattern data."""
import gzip
import json
import sys
from hashlib import sha256
from pathlib import Path
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
LAB = HERE.parents[1]
sys.path[:0] = [str(LAB), str(HERE.parent / 'groupings-expanded')]
from expanded import identity, unpack
from oel.grouping_graph import score, verify
from oel.grouping_product import certify, product
from oel.grouping_reader import Joint
from oel.grouping_replay import emit_proof

REV = '30f545b8b468f676944a17d072cf49cd1e4672da'
DIGEST = '6012bf51272cc08b50cf61f4038bb3154df394194031e6c6552e09e5aacb3da6'


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(blob):
    return sha256(blob).hexdigest()


def manifest(study, tables):
    pilot = study == 'pilot'
    dataset = HERE.parent / ('groupings-1494' if pilot else 'groupings-expanded')
    verified, locked = dataset / 'verified', dataset / 'locked'
    files = ['locked/manifest.json', 'verified/replay.json', 'verified/comparison.json']
    if not pilot:
        files.append('verified/resume.json')
    hashes = {f: digest((dataset / f).read_bytes()) for f in files}
    cmp = json.loads((verified / 'comparison.json').read_bytes())
    replay = json.loads((verified / 'replay.json').read_bytes())
    resume = {} if pilot else json.loads((verified / 'resume.json').read_bytes())
    if pilot:
        require(cmp['complete'] and replay['complete'], 'pilot incomplete')
    else:
        require(resume['complete'] and resume['original_sha256'] == hashes['verified/replay.json']
                and cmp['manifest_sha256'] == hashes['locked/manifest.json'], 'expanded replay')
    proofs = {}
    for cert in replay['certificates']:
        require(cert['checked'] or cert['module'] in resume.get('checked', []), 'missing proof')
        for key in cert['keys']:
            require(key not in proofs, 'duplicate slot')
            proofs[key] = cert
    arms = ['random', 'neutral', 'evolution'] + ([] if pilot else ['structure'])
    expected = {f'{a}-{i}' for a in arms for i in range(8)} | {'uniform-0', 'directed-0'}
    rows = json.loads((locked / 'manifest.json').read_bytes())['runs']
    require({r['name'] for r in rows} == expected and len(rows) == len(expected), 'run roster')
    caps = [16, 32, 64] if pilot else [64, 128, 256]
    checked, slots = {}, []
    for row in sorted(rows, key=lambda r: r['name']):
        run = row['name']
        raw = gzip.decompress((locked / (run + '.json.gz')).read_bytes())
        require(digest(raw) == row['sha256'], 'ledger hash ' + run)
        data = json.loads(raw)
        require(data['code'] == 1494 and f"{data['arm']}-{data['seed']}" == run and
                data['winners'] == row['winners'] and sorted(map(int, data['winners'])) == caps,
                'winner manifest ' + run)
        if pilot:
            readers = {r['id']: r['reader'] for r in data['archive']}
        for cap in caps:
            key = f'{run}-{cap}'
            win = data['winners'][str(cap)]
            if pilot:
                r = readers[win]
                joint = Joint(tuple(map(tuple, r['step'])), tuple(r['label']), tuple(r['moves']))
                item = cmp['runs'][run]['champions'][str(cap)]
                uid = win
            else:
                record = data['log'][win['at']-1]
                require(record[3] == 'admitted', 'winning attempt ' + key)
                joint = unpack(record[6])
                item = cmp['champions'][key]
                uid = win['sha256']
                require(item['attempt'] == win['at'], 'attempt mismatch ' + key)
            require(uid == digest(identity(joint)) == item['id'] and
                    item['total'] == joint.states <= cap, 'reader identity ' + key)
            cert = proofs.pop(key)
            if uid not in checked:
                graph = product(1494, joint)
                pairs, cuts = certify(1494, joint, graph.witnesses, limit=4096)
                evidence = score(joint.moves, graph.edges)
                verify(joint.moves, graph.edges, evidence)
                result = SimpleNamespace(graph=graph, pairs=pairs, cuts=cuts, proof=evidence)
                source = emit_proof(1494, result, cert['words']).encode()
                require(digest(source) == cert['sha256'] and
                        source == (verified / (cert['module'] + '.lean')).read_bytes(),
                        'proof does not certify the locked table ' + key)
                checked[uid] = cert
                table = dict(json.loads(identity(joint)), edges=list(map(list, graph.edges)))
                require(tables.setdefault(uid, table) == table, 'inconsistent graph')
            require(checked[uid] == cert, 'inconsistent proof assignment')
            slots.append(dict(study=study, method=data['arm'], seed=data['seed'], cap=cap,
                              states=joint.states, reader=uid, proof=cert['module'],
                              proof_sha256=cert['sha256']))
    require(not proofs, 'extra proof assignments')
    return slots, hashes


def prepare():
    tables, slots, inputs = {}, [], {}
    for study in ['pilot', 'expanded']:
        records, inputs[study] = manifest(study, tables)
        slots.extend(records)
    require(len(slots) == 180 and len(tables) == 28, 'unexpected frozen roster')
    require((HERE.parent / 'groupings-1494/custody/SHA256').read_text().strip() == DIGEST,
            'custody commitment changed')
    return dict(revision=REV, fixture_digest=DIGEST, inputs=inputs, slots=slots, graphs=tables)


if __name__ == '__main__':
    print(json.dumps(prepare(), sort_keys=True, separators=(',', ':')))
