"""Enumerate all labelled rows for separately eventual period 12 in both axes.
Python 3.10+, standard library. Run with --csv to print the complete table.
Add --tail to require balance only for all sufficiently large sizes in a class.
The finite reduction, including the transient bound, is in the companion note.
"""
from hashlib import sha256
from collections import defaultdict, Counter
from itertools import product
import sys

SIZES = {0: (12, 24), 3: (3, 15, 27), 8: (8, 20), 11: (11, 23)}
TAIL = '--tail' in sys.argv
if TAIL:
    SIZES[3] = (15, 27)
SQUARE = [(i,j) for i in range(4,16) for j in range(4,16)]
REGIONS = {0:SQUARE}
for ns in SIZES.values():
    for n in ns:
        REGIONS[n] = [(i,j) for i in range(n) for j in range(n-i)]

def require(cond):
    if not cond:
        raise ArithmeticError('consistency check failed')

def scan(p):
    """Generate a long enough triangle by actual sums. Filter each projection."""
    h,period = {2:(4,12), 3:(3,6)}[p]
    groups = defaultdict(list)
    for seed in product(range(p),repeat=h+period):
        first = (seed[:h] + seed[h:]*5)[:32]
        rows = [first]
        for _ in range(16):
            a = rows[-1]
            rows.append(tuple((x+y)%p for x,y in zip(a,a[1:])))
        require(rows[16] == rows[4][:16])
        tile = [rows[i][j] for i,j in SQUARE]
        if any(tile.count(x) != 144//p for x in range(1,p)):
            continue
        for _ in range(10):
            a = rows[-1]
            rows.append(tuple((x+y)%p for x,y in zip(a,a[1:])))
        for r,ns in SIZES.items():
            parts = [tile]
            for n in ns:
                cells = [rows[i][j] for i,j in REGIONS[n]]
                if any(cells.count(x)*p != len(cells) for x in range(1,p)):
                    break
                parts.append(cells)
            else:
                # One bit for each individual cell, preserving multiplicities.
                masks = [[sum(1<<i for i,x in enumerate(region) if x==v)
                          for v in range(1,p)] for region in parts]
                groups[r].append((first[:16],masks))
    return groups

def classify():
    binary,ternary = scan(2),scan(3)
    hits = defaultdict(list)
    for r,ns in SIZES.items():
        targets = [len(REGIONS[n])//6 for n in (0,)+ns]
        for x,A in binary[r]:
            for y,B in ternary[r]:
                # With uniform margins two cells determine the whole 2 by 3 table.
                if all((a[0]&b).bit_count()==k for a,bs,k in zip(A,B,targets) for b in bs):
                    word = ''.join(str((3*u+4*v)%6) for u,v in zip(x,y))
                    hits[word].append(r)
    return hits

def cutoffs(word,rs):
    # Each of the first 16 columns determines its own vertical translates.
    top = list(map(int,word+word[4:]*8))
    rows = [top]
    for _ in range(88):
        a = rows[-1]
        rows.append([(x+y)%6 for x,y in zip(a,a[1:])])
    a = min(j for j in range(5) if top[j:4]==top[j+12:16])
    b = min(i for i in range(5) if rows[i][:16]==rows[i+12][:16])
    # Sanity check using the reconstructed residue mod 6, independent of masks.
    require(Counter(rows[i][j] for i,j in SQUARE)=={x:24 for x in range(6)})
    for r in rs:
        for n in range(15 if TAIL and r==3 else r,88,12):
            hist=Counter(rows[i][j] for i in range(n) for j in range(n-i))
            require(all(hist[x]*12==n*(n+1) for x in range(6)))
    return a,b

if __name__=='__main__':
    hits=classify()
    coords={s:cutoffs(s,rs) for s,rs in hits.items()}
    if '--csv' in sys.argv:
        print('first16,residues,horizontal_start,vertical_start')
        for s in sorted(hits):
            print(s,'+'.join(map(str,hits[s])),*coords[s],sep=',')
    else:
        for r in SIZES:
            words=sorted(s for s,rs in hits.items() if r in rs)
            print(r,len(words),sha256(''.join(words).encode('ascii')).hexdigest(),
                  sorted(Counter(coords[s] for s in words).items()))
        print('Distinct',len(hits),'shared',[(s,rs) for s,rs in hits.items() if len(rs)>1])
