"""Count the surviving checkpoint refinements with all earlier scores retained.

Python 3.10+, standard library only. This implementation uses a sparse
histogram. The Lean proof packs its entire histogram into one integer.
"""
import argparse
import json
from collections import Counter
from decimal import Decimal, localcontext
from math import comb

from check_handoffs import checked_covers, old_addresses, PERIOD
from read_frontier import odds

HOME = 236201
KEY = 3130427236
EXPECTED = 111395287706903076764410211990661102010716169997206483694820507473608372042501531740627484602558444061788
EXTRA = 57355963397175228242439919355841807595220581237501587678210844933203842790087455398899530


def bar(bits):
    return (306*bits+2805)//485


def first_low(n,bits):
    """Return an actual shortcut step, or None through the stated horizon."""
    a = 0
    for t in range(1,12+bits):
        a += n%2
        n = (3*n+1)//2 if n%2 else n//2
        if t>=11 and 485*a+1045 < 306*t:
            return t
    return None


def grow(hist, first, end):
    work = Counter(hist)
    for d in range(first+1,end+1):
        line = bar(d)
        new = Counter()
        for score,count in work.items():
            if score>=line:
                new[score] += count
            if score+1>=line:
                new[score+1] += count
        work = new
    return sum(work.values())


def mass(addresses,bits):
    initial = Counter(odds(a,11) for a in addresses)
    assert min(initial)>=bar(0)
    before = grow(initial,0,bits)
    extra = 0
    if bits>=33 and HOME in addresses:
        site = HOME+PERIOD*KEY
        assert first_low(site,33) is None and odds(site,44)==26
        extra = grow({26:1},33,bits)
    final_only = sum(c*sum(comb(bits,j) for j in range(max(0,bar(bits)-s),bits+1))
                     for s,c in initial.items())
    result = {"new_final_minimum":bar(bits), "new_final_only":final_only,
              "parents":len(addresses), "extra_bits":bits, "last_shortcut":bits+11,
              "prefix_survivors":before,"additional_removed":extra, "remaining":before-extra}
    if bits%8==0:
        minimum = 5*(bits//8)+5
        old = sum(c*sum(comb(bits,j) for j in range(max(0,minimum-s),bits+1))
                  for s,c in initial.items())
        result["single_horizon_survivors"] = old
        with localcontext() as ctx:
            ctx.prec = 16
            result["percent_of_old_kept_by_prefixes"] = str(100*Decimal(before)/old)
    with localcontext() as ctx:
        ctx.prec = 16
        result["percent_of_new_final_kept_by_prefixes"] = str(100*Decimal(before)/final_only)
        result["remaining_in_parent_units"] = str(Decimal(before-extra)/2**bits)
    return result


def check(addresses):
    assert len(addresses)==44074 and HOME in addresses
    assert all(odds(a,11)==odds(a%2048,11) for a in addresses)
    for i in range(364):
        for s in range(i+1):
            if i>=11:
                assert (bar(i-11)<=s)==(306*i<=485*s+1045)
    for i in range(11,364):
        low = bar(i-11)-1
        assert 32*1048577**i*3**low < 3*2097152**i
    for d in [0,3,8,12]:
        for a in [HOME,3833,6137,765689]:
            actual = sum(first_low(a+PERIOD*k,d) is None for k in range(2**d))
            assert actual==mass({a},d)["remaining"]
    for d in [33,37,41]:
        survivors = sum(first_low(HOME+PERIOD*(KEY+(1<<33)*j),d) is None for j in range(2**(d-33)))
        assert survivors==mass({HOME},d)["additional_removed"]
    x,y = [HOME+PERIOD*k for k in [1339236,3436388]]
    assert odds(x,35)==odds(y,35)==20 and first_low(x,24)==34 and first_low(y,24) is None
    tally=mass(addresses,352)
    assert tally["new_final_only"] == 898972144370695274540599665894884383280937340178688112315940610464692541159923800446283326430642113973908
    assert tally["prefix_survivors"]==EXPECTED and tally["additional_removed"]==EXTRA
    print('Prefix counts. 16 direct grids, three branch checks, 353 cutoffs, 44,074 parents.')
    print(json.dumps(tally, indent=2))


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits',type=int,default=352)
    parser.add_argument('--address',type=int,help='Count a single old parent instead of all of them.')
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    if args.bits<0:
        parser.error('The number of extra bits must be nonnegative.')
    parents,_=checked_covers(old_addresses())
    if args.check:
        check(parents)
    else:
        if args.address is not None:
            if args.address not in parents:
                parser.error('This remainder is outside the earlier checkpoint screen.')
            parents={args.address}
        print(json.dumps(mass(parents,args.bits), indent=2))
