"""Binary obstruction to two cutoffs at most 3. Python 3.10+, no dependencies."""
from collections import Counter
from itertools import product

def main():
    returned=balanced=0
    keys={0:(12,24),3:(3,15,27),8:(8,20),11:(11,23)}
    hits=Counter({r:0 for r in keys})
    tests=Counter({r:0 for r in keys})
    for x in product((0,1),repeat=15):
        # A period-12 tail starting at index 3 gives 15 independent coordinates.
        top=x[:3]+x[3:]*3
        a=[top]
        for _ in range(26):
            v=a[-1]
            a.append(tuple(x^y for x,y in zip(v,v[1:])))
        if a[3][:15]!=a[15][:15]:
            continue
        returned+=1
        if sum(sum(v[3:15]) for v in a[3:15])!=72:
            continue
        balanced+=1
        def ok(n):
            return 4*sum(sum(a[i][:n-i]) for i in range(n))==n*(n+1)
        for r,ns in keys.items():
            tests[r]+=int(all(ok(n) for n in ns[-2:]))
            hits[r]+=int(all(ok(n) for n in ns))
    print('top, returned, balanced square:',2**15,returned,balanced)
    print('two large sizes:',dict(tests))
    print('including n=3:',dict(hits))
    if any(hits.values()) or balanced!=3840:
        raise ArithmeticError('unexpected count')

if __name__=='__main__':
    main()
