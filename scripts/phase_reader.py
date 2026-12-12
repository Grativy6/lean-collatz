"""Follow one fixed Collatz quotient after its last input bit.

The ordinary clock, shortcut clock, and the number of possible
positions on a trace are different measurements.
"""

import argparse
import json


def move(x):
    return x // 2 if x % 2 == 0 else (3*x+1) // 2


def bits(x, length):
    out = []
    for _ in range(length):
        out.append(str(x % 2))
        x = move(x)
    return "".join(out)


def carry(k):
    start = x = 236201 + 4478976*k
    depth = 11 + k.bit_length()
    for _ in range(depth):
        x = move(x)
    return start, depth, x


def inspect(k, limit):
    start, depth, x = carry(k)
    states, seen = [], {}
    for i in range(limit+1):
        if x in seen:
            return states, dict(quotient=k, start=start, shortcut_offset=depth, carry=states[0],
                                first_repeated_position=i, previous_position=seen[x],
                                cycle_length=i-seen[x], minimum_labels=i, fixed_width_bits=(i-1).bit_length(),
                                one_at=seen.get(1))
        seen[x] = i
        states.append(x)
        x = move(x)
    return states, dict(quotient=k, start=start, shortcut_offset=depth, carry=states[0],
                        first_repeated_position=None, checked_through=limit,
                        labels_at_least=limit+1, one_at=seen.get(1))


def pair():
    states, _ = inspect(1, 162)
    a,b = states[65],states[133]
    if (a,b) != (3415,1367) or bits(a,11) != bits(b,11) or bits(a,12) == bits(b,12):
        raise RuntimeError("The 11-bit collision did not reproduce.")
    return {"questions":["parity-12","state"], "states":[
        {"id":str(position), "reading":bits(x,11), "answers":{
            "parity-12":"odd" if bits(x,12)[-1]=="1" else "even", "state":str(x)}}
        for position,x in [(65,a),(133,b)]]}


def phase_board():
    states, summary = inspect(1, 162)
    if summary["minimum_labels"] != 162 or summary["previous_position"] != 160:
        raise RuntimeError("The finite reader and the formal example disagree.")
    # Each answer is the index of an entire future stream. The same_iff
    # and all_same theorems justify using the exact state as its name.
    return {"questions":["future"], "states":[
        {"id":str(i), "reading":"quotient 1, remaining input all zero",
         "answers":{"future":str(x)}} for i,x in enumerate(states)]}


def check():
    states, summary = inspect(1,162)
    assert summary == dict(quotient=1,start=4715177,shortcut_offset=12,carry=67975240,
                           first_repeated_position=162,previous_position=160,
                           cycle_length=2,minimum_labels=162,fixed_width_bits=8,one_at=161)
    assert len(set(states)) == 162
    for length in range(1, 28):
        forward, backward = {}, {}
        for x in states:
            word, low = bits(x,length), x % (2**length)
            assert forward.setdefault(word,low) == low
            assert backward.setdefault(low,word) == word
    assert len(forward) == len(states)
    for x,y in zip(states,states[1:]+[states[160]]):
        assert move(x) == y
    assert inspect(1,161)[1]["first_repeated_position"] is None
    assert inspect(1,161)[1]["labels_at_least"] == 162
    assert len(pair()["states"]) == 2 and len(phase_board()["states"]) == 162
    return summary


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=int, default=1)
    parser.add_argument("--limit", type=int, default=2048)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--pair", action="store_true", help="print the two-position example as a reader board")
    group.add_argument("--board", action="store_true", help="print all 162 positions for k=1")
    group.add_argument("--check", action="store_true", help="replay the k=1 controls")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run without -O so the checks execute.")
    if min(args.index, args.limit) < 0:
        parser.error("Both quotient and observation limit must be nonnegative.")
    if (args.pair or args.board or args.check) and args.index != 1:
        parser.error("The supplied boards and regression checks refer to index 1.")
    if args.pair:
        result = pair()
    elif args.board:
        result = phase_board()
    elif args.check:
        result = check()
    else:
        result = inspect(args.index,args.limit)[1]
    print(json.dumps(result,indent=2))
