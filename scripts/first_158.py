"""Reproduce the step-415 calculation for the even half of 852989.

The lower bound, price and uniqueness use the Lean certificate.
The independent controls below use exact arithmetic and ordinary walks.
"""
from argparse import ArgumentParser
from math import isqrt
import json

from side_step import PERIOD, index, walk

LOW = 120006084531954131660119614915213350606802110633766363209560854340619285
INDEX = LOW+2**237
VISIT = 599081


def reading(t):
    if t<0 or t%2**237!=LOW:
        raise ValueError("index outside the certified pair of progressions")
    n = 852989 + PERIOD*t
    x, charge = walk(n,415)
    bit = t//2**237%2
    assert charge == 166 and x%2==1-bit
    result = dict(index=t, start=n, bit=bit, allowance=6, by_415=bool(bit),
                  excluded_through=415-bit, original_at_415=x)
    if bit:
        p = VISIT+6291456*t
        assert 0<p<n and p%12==5 and walk(p,430)==(x,172)
        result.update(first=415, checkpoint=p, checkpoint_steps=430,
                      odd_counts=[166,172], minimum_extra=6)
    return result


def certify_frontier(length, allowance):
    """Unscaled integer control. Bound the remaining offset by its
    contribution from the current numerator and all remaining updates.
    This uses a rounded square root in place of Lean's square inequality.
    """
    stack = [(length,1,0)]
    visits = 0
    while stack:
        d,c,h = stack.pop()
        visits += 1
        if c%3==0:
            continue
        assert 8**h * 4**d <= 4*allowance
        # Future j odds give 3^j * z <= c + 3^j * 2^(d-j).
        # Hence sqrt(8^j) * z <= c + sqrt(8^d).
        upper = (c+isqrt(8**d-1)+1)**2+8**d
        if 8**h * upper <= allowance:
            continue
        if d == 0:
            assert 8**h * (50 if c==7 else c*c) <= allowance
            continue
        stack.append((d-1,c,h))
        z,rest = divmod(c + 2**(d-1),3)
        if rest==0:
            stack.append((d-1,z,h+1))
    return visits


def mirrors(d, low, high):
    """Compute the small signed histories on the opposite map.
    Count odds again on the forced suffix of the positive map.
    """
    answers = []
    total = 0
    classes = set()
    for seed in range(1,high+1):
        if d==80 and (seed%2==0 or seed%3==0):
            continue
        c = seed
        odds = 0
        for length in range(166):
            if length>=low and c>1 and 0<=158-odds<=d:
                j = 158-odds
                x = (pow(3,-j,2**d)-c) % 2**d
                classes.add((j,c))
                other = 0
                for _ in range(d):
                    if x%2:
                        x = 3*x+1
                        other += 1
                    x //= 2
                total += 1
                if other == j:
                    answers.append((seed,length))
            if c%2:
                odds += 1
                c = 3*c-1
            c //= 2
    print("Suffix",d,"replayed",total,"comparisons over",len(classes),"distinct final cases")
    return answers


def incoming(n,x):
    """All possible smaller marked starts spending at most 14 odds.
    Each path stays strictly below 2*n*(3/2)^remaining on this search.
    """
    hits = []
    stack = [(x,0,0)]
    while stack:
        y,steps,used = stack.pop()
        remaining = 14-used
        if y%3 == 0 or y*2**remaining >= 2*n*3**remaining:
            continue
        if y<n and y%12==5:
            hits.append((y,steps,used))
        stack.append((2*y,steps+1,used))
        if remaining and y%6==4:
            stack.append((y//3,steps+1,used+1))
    return hits


def checks():
    assert index(158,6)%2**238==INDEX
    print("Independent branch counts",
          certify_frontier(78,4**78),certify_frontier(80,4**81))
    assert not mirrors(78,160,64)
    paths = mirrors(80,157,512)
    assert paths == [(7,161),(13,162),(47,164),(107,165)]
    print("Possible entry offsets and lengths",paths)
    cases = [0,1,137,2**240-1,2**512+137]
    for q in cases:
        both = [reading(LOW + 2**237*(2*q+b)) for b in (0,1)]
        a,b = [row["start"] for row in both]
        assert b-a==8957952*2**237 and a%2**249==b%2**249
        for _ in range(249):
            assert a%2 == b%2
            a = (3*a+1)//2 if a%2 else a//2
            b = (3*b+1)//2 if b%2 else b//2
        assert a%2!=b%2 and [a,b]==[row["original_at_415"] for row in both]
        assert not both[0]["by_415"] and both[1]["by_415"]
    for t in [0,1,137,index(158,6),INDEX,INDEX+2**238*137]:
        n = 852989+PERIOD*t
        x,_ = walk(n,20)
        for offset,length in paths:
            y = 2**(length-158)*(x+1)-offset
            expected = [(VISIT+6291456*t,32,14)] if offset==7 else []
            assert incoming(n,y)==expected
    print("Five opposite-bit pairs and 24 inverse entrance checks passed.")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--check",action="store_true")
    parser.add_argument("--index",type=int,help="supply t in 852989 + 8957952*t")
    args = parser.parse_args()
    if not __debug__:
        parser.error("the replay needs Python assertions enabled")
    if args.check:
        checks()
        return
    try:
        out = [reading(LOW),reading(INDEX)] if args.index is None else reading(args.index)
        print(json.dumps(out,indent=2))
    except ValueError as err:
        parser.error(str(err))


if __name__ == "__main__":
    main()
