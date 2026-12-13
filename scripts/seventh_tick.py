"""Seventh-tick replay on the same marked Collatz grid."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path

from moving_cut import SIZE, column, visit
from six_step import answers as through_six, checked_covers, first_six, forward_branches, old_addresses, REMOVED

ROWS = (1,9,17,49,125,2037)
# Each pair is (b, 2^b*5+c) for an entrance of the form 2^b n+c.
EXITS = {
    1: [(3,49),(5,197),(6,397),(5,203),(6,407)],
    125: [(6,433),(5,217),(7,869)],
    2037: [(1,17),(5,277),(7,1109),(2,35),(6,565)],
}


def arm(n):
    if n%8 == 1:
        if n%16 == 9:
            return 9
        if n%32 == 1:
            return 1
        return 17 if n%128 == 17 else 49
    if n%128 == 125:
        return 125
    if n%2048 == 2037:
        return 2037
    raise ValueError("outside the selected binary cases")


def first_seven(n):
    result = first_six(n)
    if result['original_tick'] is not None:
        return result
    return visit(n,7) or dict(target=n, original_tick=None, excluded_through=7, extra_odd=12)


def answers():
    """Code 8 leaves the answer open past tick seven."""
    prev = through_six()
    for r in ROWS:
        old = prev[1 if r in (17,49) else r]
        added = forward_branches(EXITS[r]) if r in EXITS else bytes([r==17])*SIZE
        yield r, bytes(t if t < 7 else 7 if new else 8 for t,new in zip(old,added))


def check(reverse=None):
    data = dict(answers())
    raw = b''.join(data.values())
    if reverse:
        test = Path(reverse).read_bytes()
        if raw != test:
            assert len(raw)==len(test)
            for i,(a,b) in enumerate(zip(raw,test)):
                if a!=b:
                    r,q = divmod(i,SIZE)
                    raise ValueError(f'row {ROWS[r]}, code {q}, forward {a}, reverse {b}')
        print('Matching representative inputs', len(raw))
    print('SHA256', sha256(raw).hexdigest())
    live = checked_covers(old_addresses())[0]-REMOVED
    pops = {r: [Counter(xs[q::729]) for q in range(729)] for r,xs in data.items()}
    counts, by_arm, gain, fresh, peak = (Counter() for _ in range(5))
    for n in sorted(live):
        r = arm(n)
        pop = pops[r][column(n)%729]
        counts.update(pop)
        by_arm[r] += pop[7]
        gain[r] += int(pop[7]>0)
        fresh[r] += int(0<pop[7]==729-pop[8])
        peak[n] = 729-pop[8]
    assert len(live)==44070
    assert counts=={0:786567,1:1184,3:94488,4:648630,5:135,6:56,7:7797,8:30588173}
    assert sum(gain.values())==603 and sum(fresh.values())==160
    assert by_arm=={1:2279,9:0,49:0,125:9,2037:5509}
    assert peak[231413]==max(peak.values())==715
    assert sum(t>0 for t in peak.values())==33823
    assert all(t<729 for t in peak.values())
    print('First tick (8 is later or unresolved)',sorted(counts.items()))
    print('Fresh cells by case', sorted(by_arm.items()))
    print('Parents with a gain',sorted(gain.items()))
    print('First contact for a parent',sorted(fresh.items()))
    print('Most covered',peak.most_common(5),'touched',sum(t>0 for t in peak.values()))
    for r,xs in data.items():
        print(r, sorted(Counter(xs).items()))
    survivors = [j for j in range(729) if data[2037][column(231413+4478976*j)]==8]
    assert survivors == [61,88,223,304,331,361,385,412,466,547,574,628,655,709]
    print('Unresolved indices at parent 231413',survivors)
    for n in [17,41,77,137,4541441,4876277,4986869,5233505,476661749,14949545,4742141]:
        result=first_seven(n)
        if n!=77:
            t=result['original_tick']
            assert data[arm(n)][column(n)]==(8 if t is None else t)
        print(n,result)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target',type=int,default=4541441)
    parser.add_argument('--check',action='store_true')
    parser.add_argument('--compare',metavar='BYTE_FILE')
    args=parser.parse_args()
    if args.check or args.compare:
        check(args.compare)
    elif args.target < 5 or args.target%12 != 5:
        parser.error('target must be a positive checkpoint congruent to 5 modulo 12')
    else:
        print(json.dumps(first_seven(args.target),indent=2))


if __name__=='__main__':
    main()
