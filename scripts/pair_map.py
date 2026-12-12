#!/usr/bin/env python3
"""Build and replay affine meetings. Only exact, ordinary-step identities are certified."""
import argparse
import json
from itertools import product

W, P = 22581399132720201727, 16936049349540151295
M = 2**15 * 3**31


def shift(line, offset, step):
    a, x = line
    return a * step, x + a * offset


def core(a):
    if a <= 0:
        raise ValueError("slopes must be positive")
    for p in (2, 3):
        while a % p == 0:
            a //= p
    return a


def halve(a, x, clock):
    # One shortcut on an even-stride line. Return the *ordinary* clock.
    if x % 2:
        return 3*a//2, (3*x+1)//2, clock+2
    return a//2, x//2, clock+1


def reduce_line(line):
    a, x = line
    clock = 0
    while a % 2 == 0:
        a, x, clock = halve(a, x, clock)
    return a, x, clock


def endpoint(line, clock):
    """Independent replay of a whole progression without shortcuts."""
    a, x = line
    for _ in range(clock):
        if a % 2:
            raise ValueError("the next parity is not fixed on this progression")
        if x % 2:
            a, x = 3*a, 3*x+1
        else:
            a, x = a//2, x//2
    return a, x


def check(left, right, offset, step, i, j):
    if step <= 0 or min(offset, i, j) < 0:
        raise ValueError("invalid address or clock")
    end = endpoint(shift(left, offset, step), i)
    if end != endpoint(shift(right, offset, step), j):
        raise ValueError("the claimed affine endpoints differ")
    return end


def strip(left, right):
    """Select later bits of the shared parameter. No forward search limit."""
    if core(left[0]) != core(right[0]):
        return None
    a, x, i = reduce_line(left)
    b, y, j = reduce_line(right)
    offset, step = 0, 1
    while (a, x) != (b, y):
        if a == b:
            bit = min(x, y) % 2
        else:
            high = x if a > b else y
            # A multiple of three first takes an odd step to make it a unit.
            bit = (high + (high % 3 == 0)) % 2
        offset += bit * step
        step *= 2
        a, x, i = halve(2*a, x+a*bit, i)
        b, y, j = halve(2*b, y+b*bit, j)
    check(left, right, offset, step, i, j)
    return offset, step, i, j


def block(length, drop=1, modulus=1, residue=0, above=0):
    """Return [slope, constant] lines. The free parameter ranges over all naturals."""
    if min(length, drop, modulus) < 1 or min(residue, above) < 0:
        raise ValueError("positive length, drop and modulus and nonnegative residue and floor required")
    a = 12*modulus
    b = (1 << drop.bit_length())*a
    anchor = a, 5
    lines = [(b, residue+k) for k in range(length)]
    offset = max(0, (above-residue)//b+1, (5*drop-residue)//(b-drop*a)+1)
    step = 1
    clocks = []
    for line in lines:
        u, v, i, j = strip(shift(anchor, offset, step), shift(line, offset, step))
        offset, step = offset+u*step, v*step
        clocks.append((i, j))
    for line, (i, j) in zip(lines, clocks):
        check(anchor, line, offset, step, i, j)
    p, n = shift(anchor, offset, step), shift(lines[0], offset, step)
    if not (n[0] % modulus == (n[1]-residue) % modulus == 0 and n[1] > above
            and p[0] % 12 == 0 and p[1] % 12 == 5 and all(drop*x < y for x, y in zip(p, n))):
        raise ValueError("invalid checkpoint or address")
    shared = max(i for i, _ in clocks)
    return {"block_start": n, "checkpoint": p, "checkpoint_clock": shared,
            "position_clocks": [shared-i+j for i, j in clocks], "pair_clocks": clocks}


def line(bits=0, trits=0, residue=0):
    if min(bits, trits, residue) < 0:
        raise ValueError("negative address")
    step = 2**bits * 3**trits
    x, y = (4*M, W), (3*M, P)
    a, s, i, j = strip(shift(x, residue, step), shift(y, residue, step))
    q, stride = residue+step*a, step*s
    end = check(x, y, q, stride, i, j)
    return {"index": (stride, q), "clocks": (i, j), "meeting": end}


def walk(x, length):
    odds = 0
    for _ in range(length):
        odds += x % 2
        x = 3*x+1 if x % 2 else x//2
    return x, odds


def self_test():
    pairs = 0
    for a, b, x, y in product((1, 2, 3, 4, 5, 6, 9, 10, 15, 54), repeat=4):
        found = strip((a, x), (b, y))
        if (found is None) != ((a % 5 == 0) != (b % 5 == 0)):
            raise AssertionError("unexpected compatibility")
        if found is None:
            continue
        q, s, i, j = found
        for t in (q, q+s, q+11*s):
            if walk(a*t+x, i)[0] != walk(b*t+y, j)[0]:
                raise AssertionError("ordinary replay disagreed")
        pairs += 1
    if walk(W, 734) != (1, 259) or walk(P, 519) != (1, 176):
        raise AssertionError("origin")
    trials = 0
    for length, drop, modulus in product((1, 2, 7, 17), (1, 2, 13), (1, 5, 729)):
        data = block(length, drop, modulus, 37, 10000)
        if len(set(data["position_clocks"])) != 1:
            raise AssertionError("unequal position clocks")
        for t in (0, 1, 7):
            s, n = data["block_start"]
            u, p = data["checkpoint"]
            points = {walk(n+s*t+k, j) for k, j in enumerate(data["position_clocks"])}
            if len(points) != 1 or points.pop()[0] != walk(p+u*t, data["checkpoint_clock"])[0]:
                raise AssertionError("block replay disagreed")
            trials += 1
    for bits, trits in product(range(10), range(7)):
        data = line(bits, trits)
        if data["clocks"][0]-data["clocks"][1] != 3:
            raise AssertionError("partner skew")
    data = block(7)
    if data["block_start"] != (196608, 3360) or data["position_clocks"] != [22]*7:
        raise AssertionError("seven-start example changed")
    for x in range(3360, 3367):
        if walk(x, 22) != (38, 6) or walk(x, 43) != (1, 12) or any(
                walk(x, t)[0] == 1 for t in range(43)):
            raise AssertionError("incorrect first visit")
    if line(2, 1)["index"] != (768, 708):
        raise AssertionError("lost 708")
    try:
        check((4, 43), (3, 32), 0, 2**30, 29, 5)
    except ValueError as error:
        if "endpoints differ" not in str(error):
            raise
    else:
        raise AssertionError("the single meeting cannot certify its neighbours")
    return {"compatible_pairs": pairs, "sampled_blocks": trials, "partner_addresses": 70}


if __name__ == "__main__":
    arg = argparse.ArgumentParser(description=__doc__)
    mode = arg.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check", action="store_true")
    mode.add_argument("--block", type=int, metavar="L")
    mode.add_argument("--line", action="store_true")
    arg.add_argument("--residue", type=int, default=0)
    arg.add_argument("--bits", type=int, default=0, help="binary digits to keep on --line")
    arg.add_argument("--trits", type=int, default=0, help="ternary digits to keep on --line")
    arg.add_argument("--modulus", type=int, default=1, help="address modulus on --block")
    arg.add_argument("--drop", type=int, default=1, help="strict drop factor on --block")
    arg.add_argument("--above", type=int, default=0, help="strict floor on --block")
    args = arg.parse_args()
    if args.block is None and (args.modulus, args.drop, args.above) != (1, 1, 0):
        arg.error("--modulus, --drop and --above apply to --block")
    if not args.line and (args.bits or args.trits):
        arg.error("--bits and --trits apply to --line")
    if args.check and args.residue:
        arg.error("--residue applies to --block and --line")
    if min(args.bits, args.trits, args.residue, args.above) < 0:
        arg.error("use nonnegative parameters")
    try:
        if args.check:
            result = self_test()
        elif args.line:
            result = line(args.bits, args.trits, args.residue)
        else:
            result = block(args.block, args.drop, args.modulus, args.residue, args.above)
        print(json.dumps(result, indent=2))
    except ValueError as error:
        arg.error(str(error))
