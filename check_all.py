"""Offline snapshot and mathematical checks. Python 3.10+."""
import hashlib
import json
import re
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parent

def check(ok, label):
    if not ok:
        raise ValueError(label)

def run(name, *args):
    cmd = [sys.executable, '-B', name, *args]
    return subprocess.run(cmd, cwd=root, capture_output=True, check=True).stdout.decode().splitlines()

def count(word, n):
    row = list(map(int, (word*2)[:n]))
    counts = [0]*6
    while row:
        for x in row:
            counts[x] += 1
        row = [(x+y)%6 for x,y in zip(row,row[1:])]
    return counts

def main():
    lines = (root/'SHA256SUMS').read_text(encoding='ascii').splitlines()
    for line in lines:
        expected, name = line.split('  ', 1)
        path = (root/name).resolve()
        check(path.is_relative_to(root) and hashlib.sha256(path.read_bytes()).hexdigest() == expected, name)
    print('Checksums OK:', len(lines), flush=True)
    print(run('paper/verify.py', '--source', 'paper/main.tex')[-1], flush=True)
    page = (root/'index.html').read_text(encoding='utf8')
    data = json.loads(re.search(r'const table=(\{[^\n]*\});', page)[1])
    check(sorted(map(int,data)) == [0,3,8,11,12,15,20,23], 'classes')
    for key,w in data.items():
        check(len(w)==24, key)
        row = list(map(int,w))
        tile = []
        for _ in range(24):
            tile.extend(row)
            row = [(x+y)%6 for x,y in zip(row,row[1:]+row[:1])]
        check(row==list(map(int,w)) and all(tile.count(x)==96 for x in range(6)), key)
        for r in ([0,12,23] if key=='12' else [int(key)]):
            for n in (r, r+24):
                check(count(w,n)==[n*(n+1)//12]*6,(key,n))
    check(count(data['15'],3)==[1,0,0,1,2,2], 'published prefix')
    print('Eight published rows and prefix comparison OK', flush=True)
    print(*run('classification/binary_cutoff.py'),sep='\n',flush=True)
    rows = run('classification/enumerate_rows.py','--csv')
    check(rows==(root/'classification/rows.csv').read_text(encoding='ascii').splitlines(), 'classification')
    records = [line.split(',') for line in rows[1:]]
    check(len(records)==52 and all(max(int(a),int(b))==4 and a!=b for _,_,a,b in records), 'cutoffs')
    check([sum(r in c.split('+') for _,c,_,_ in records) for r in ['0','3','8','11']]==[26,4,22,2], 'counts')
    check([c for _,c,_,_ in records if '+' in c]==['0+8','0+8'], 'shared classes')
    tail = run('classification/enumerate_rows.py','--csv','--tail')
    check(set(rows) <= set(tail) and len(tail)==57, 'progression tails')
    extra = [s.split(',') for s in set(tail)-set(rows)]
    check(sorted(w[:3] for w,c,a,b in extra)==['201','232','405','434'], 'new prefixes')
    check(all(c=='3' and max(int(a),int(b))==4 and a!=b and count(w,3)!=[1]*6
              for w,c,a,b in extra), 'tail exceptions')
    print('PASS: 52 full rows, 56 tail rows, 2 shared, exactly one cutoff 4. Run Lean separately.')

if __name__ == '__main__':
    main()
