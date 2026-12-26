# usage: cc_check.py CUBE.cnf LOG.jsonl [FAMILY CFG CUBE]
# coverage check for a cube-and-conquer log: every leaf is UNSAT and the leaves cover the cube,
# i.e. F + (negation of every UNSAT leaf) is UNSAT (checked with kissat).
import sys, json, subprocess, os, tempfile
cnf_path, log_path = sys.argv[1], sys.argv[2]
recs = [json.loads(l) for l in open(log_path)]
assert not any(r['result'] == 'SAT' for r in recs), 'SAT leaf'
leaves = [r['cube'] for r in recs if r['result'] == 'UNSAT']
with open(cnf_path) as f:
    hdr = f.readline().split(); body = f.read()
nv, nc = int(hdr[2]), int(hdr[3])
fd, fn = tempfile.mkstemp(suffix='.cnf', dir='/tmp'); os.close(fd)
with open(fn, 'w') as f:
    f.write(f'p cnf {nv} {nc + len(leaves)}\n'); f.write(body)
    for c in leaves: f.write(' '.join(str(-l) for l in c) + ' 0\n')
code = subprocess.run(['/root/tools/kissat', '-q', fn], capture_output=True, timeout=int(os.environ.get('T', 3600))).returncode
os.remove(fn)
res = {20: 'OK', 10: 'GAP'}.get(code, 'UNKNOWN')
print(os.path.basename(log_path), 'leaves', len(leaves), 'cover', res)
# optional: record a verified cube for check_all.py:  cc_check.py CNF LOG FAMILY CFG CUBE
if len(sys.argv) > 5 and res == 'OK':
    import hashlib
    h = hashlib.sha256(open(cnf_path, 'rb').read()).hexdigest()
    root = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..')
    with open(os.path.join(root, 'runs/cc/verified.jsonl'), 'a') as f:
        f.write(json.dumps({'family': sys.argv[3], 'cfg': int(sys.argv[4]), 'cube': int(sys.argv[5]),
                            'log': os.path.basename(log_path), 'leaves': len(leaves), 'cover': 'OK', 'cnf_sha256': h}) + '\n')
