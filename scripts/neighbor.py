"""Two checkpoint visitors for the adaptive switch families.
Read the two positions at the end of the rise and replay the chosen
route under ordinary Collatz time.
"""
from collections import Counter
from functools import lru_cache
from pathlib import Path
import argparse
import json
import re

ROOT = Path(__file__).resolve().parents[1]


@lru_cache(maxsize=1)
def families():
    source=(ROOT/'CollatzMarks/Neighbor/Plans.lean').read_text(encoding='utf-8')
    rows=re.findall(r'⟨(\d+),(\d+),(\d+),"([F]+)","([EO]+)","([EO]+)"⟩',source)
    if len(rows)!=32:
        raise ValueError('unexpected plan inventory')
    return [(int(a),int(b),int(r),x,y,z) for a,b,r,x,y,z in rows]


def choose(n):
    if n%192==53:
        return (64,3,53,'FFFFF','EEO','EEO')
    return next((p for p in families() if n%(p[0]*p[1])==p[2]),None)


def endpoint(n,word):
    clock=0
    for c in word:
        if c=='F':
            if n%2:
                n=3*n+1
                clock+=1
            n//=2
        elif c=='E':
            n*=2
        elif c=='O':
            assert n%3==2
            n=(2*n-1)//3
            clock+=1
        else:
            raise ValueError(c)
        clock+=1
    return n,clock


def step(n,count):
    for _ in range(count):
        n=3*n+1 if n%2 else n//2
    return n


def witness(n,plan=None):
    if n<=0 or n%12!=5:
        raise ValueError('target must be a positive checkpoint')
    plan=plan or choose(n)
    if not plan:
        raise ValueError('no listed two-arm route for this target')
    a,b,base,stem,left,right=plan
    assert n%(a*b)==base
    x,prefix=endpoint(n,stem)
    assert x%2==1
    lo,lo_steps=endpoint(x//2,left)
    hi,hi_steps=endpoint(2*x+1,right)
    assert all(0<p<n and p%12==5 for p in (lo,hi))
    assert step(n,prefix)==x and step(lo,lo_steps)==x//2 and step(hi,hi_steps)==2*x+1
    r=((x+1)&-(x+1)).bit_length()-1
    end=3**r*((x+1)>>r)-1
    if end%4==0:
        p,i,j=lo,prefix+2*r+1,lo_steps+2*r
        branch='half'
    else:
        p,i,j=hi,prefix+2*r+2,hi_steps+2*r+3
        branch='double-plus-one'
    common=step(n,i)
    assert step(p,j)==common
    return dict(target=n,x=x,rise=r,exit_mod_four=end%4,branch=branch,
                choices=[lo,hi],visitor=p,target_ticks=i,visitor_ticks=j,common=common)


def selected(n):
    return n%2048==2037 or any(n%(b*t)==r for b,t,r,*_ in families())


def account():
    from seventh_tick import answers,arm,column,old_addresses,checked_covers,REMOVED
    old=checked_covers(old_addresses())[0]
    live=old-REMOVED
    data=dict(answers())
    residue={i:[xs[q::729].count(8) for q in range(729)] for i,xs in data.items()}
    out=Counter()
    for n in live:
        if not selected(n):
            continue
        got=witness(n)
        out['parents']+=1
        out['refinements']+=residue[arm(n)][column(n)%729]
        out['row2037']+=int(n%2048==2037)
        out[got['branch']]+=1
    return out


def checks():
    c=Counter()
    for plan in [(64,3,53,'FFFFF','EEO','EEO'),*families()]:
        a,b,base,*_=plan
        for i in [0,1,2,3,137,2**127+1]:
            res=witness(base+a*b*i,plan)
            c[res['branch']]+=1
    print('Upper examples and bases',dict(c))
    assert sum(c.values())==198 and len(c)==2
    report=account()
    assert report['parents']==1434 and report['row2037']==268
    assert report['refinements']==987841
    assert report['half']+report['double-plus-one']==report['parents']
    print('Live parents at the base and exclusions from the uniform test',dict(report))
    for k,high in [(0,True),(32,False)]:
        n=231413+4478976*(61+6561*k)
        row=witness(n)
        assert row['rise']==10 and (row['branch']=='double-plus-one')==high
        for j,p in enumerate(row['choices']):
            i,t=[(27,24),(28,27)][j]
            assert (step(n,i)==step(p,t))==(j==high)
        print('Matched pair',row)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target',type=int,default=231413)
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    if args.check:
        checks()
        return
    try:
        result=witness(args.target)
    except ValueError as e:
        parser.error(str(e))
    print(json.dumps(result,indent=2))


if __name__=='__main__':
    main()
