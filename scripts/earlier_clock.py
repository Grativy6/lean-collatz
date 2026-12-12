"""Test for a cheaper offer in the six declared Collatz swap families.

Default: three readings showing open, improved and ruled out.
--depth counts swaps. Use --compare to replay the full finite tree.
--make D constructs an example first improving at depth D, for D >= 2.
"""
import argparse
import json
from random import Random

from exit_reader import ordinary, origin, require, split
from grouped_clock import jump, read
from swap_price import admissible


def parameter(n):
    e, u = split(n+1, 2)
    return (3**(e-2)*u-3)//4, e-2


def run(n):
    """Length and last source of the forced A prefix, in one calculation."""
    if n % 8 != 7:
        return 0, n
    value = 101*n-11
    k = max(0, (split(value, 3)[0]-1)//3)
    last = ((value//27**k << (7*k))+11)//101
    return k, last


def checkpoint(x):
    """Prepend a single odd update and between two and seven halvings."""
    offset = next(h for h in range(2, 8) if (x << h) % 36 == 16)
    p = (x << offset)//3
    require(p % 12 == 5 and ordinary(p, offset+1) == x, "bad checkpoint")
    return p, offset+1


def proof(n, r, k, winner):
    """Replay a direct ancestor on the ordinary clock, off the original path."""
    x = winner["minimum_offer"]
    last = "A" if k else winner["word"][-1]
    require(last in ("A", "D"), ("unexpected last letter", last))
    if k:
        remaining = winner["ordinary_steps"]+10*(k-1)
    else:
        remaining = winner["ordinary_steps"] - ((6 if last == "A" else 12)+2*r)
    advance = jump(3*winner["via"]+2)[1] if winner["origin_side"] else 2
    require(remaining >= advance, "offer not attached")
    steps = jump(x)[1] + remaining-advance + (1 if last == "A" else 7)
    require(x < n and x % 3 and ordinary(x, steps) == n, "ordinary replay failed")
    result = dict(ancestor=str(x), steps_to_start=steps,
                  swaps=winner["swaps"]+k, earlier_word=winner["word"],
                  final_A_count=k)
    p, cost = checkpoint(x)
    if p < n:
        require(ordinary(p, cost+steps) == n, "failed to extend")
        result["smaller_five_mod_twelve"] = dict(start=str(p), steps_to_start=cost+steps)
    return result


def observe(n, depth, compare=False):
    if depth < 0:
        raise ValueError("Depth must be nonnegative.")
    if not admissible(n):
        return dict(start=str(n), depth=depth, status="outside", cheaper=None)
    q, r = parameter(n)
    k, m = run(n)
    info = dict(start=str(n), depth=depth, forced_A_prefix=k)
    if n % 8 == 7 and m % 9 == 7:
        info.update(status="ruled out", cheaper=False, end_source=str(m),
                    scope="all depths in the six swap families")
    else:
        win = None
        if depth >= k:
            w = (9*m-39)//64 if k else q
            require(origin(w) == (m, 2 if k else r), "skip origin mismatch")
            win = read(w, k % 2, depth-k, frontier=True)
        if win and win["minimum_offer"] < n:
            info.update(status="improved", cheaper=True, **proof(n, r, k, win))
        elif win and win["exhausted"]:
            info.update(status="ruled out", cheaper=False,
                        scope="all depths in the six swap families", empty_level=depth+1)
        else:
            info.update(status="open", cheaper=None, checked_through=depth)
    if compare:
        ref = read(q, 0, depth)
        require(ref["minimum_offer"] == int(info.get("ancestor", n)), ("mismatch", n, depth))
        info["full_tree_nodes"] = ref["visited"]
        if info["status"] == "ruled out":
            end = read(q, 0, max(depth, k+1), frontier=True)
            require(end["minimum_offer"] == n and end["exhausted"], "stop test")
    return info


def build(depth, c=0):
    """A numerical lift of the same congruence used in APath.force.

    Only the input congruences are imposed here. We never infer that a
    particular output of this generator converges from an existence theorem.
    """
    if depth < 2 or c < 0:
        raise ValueError("Use a first improvement depth of at least 2 and a nonnegative power.")
    k = depth-1
    width = 4*(k+c)+12
    z = (3**width-1)//(2 if k % 2 == 0 else 8)
    modulus = 3**(3*k+width)
    n = (pow(128, -k, modulus)*27**k*(101*z-11)+11)*pow(101, -1, modulus) % modulus
    n += modulus*((3175-n)*pow(modulus, -1, 4096) % 4096)
    if n <= 4478976:
        n += modulus*4096
    return n


def constructed(depth, c=0, compare=False):
    n = build(depth, c)
    before = observe(n, depth-1, compare)
    after = observe(n, depth, compare)
    require(before["status"] == "open" and after["status"] == "improved", "wrong boundary")
    require(5**c*(int(after["ancestor"])+1) < n, "saving too small")
    return dict(previous=before, result=after)


def controls():
    require(observe(7, 2)["status"] == "outside", "scope")
    require(observe(7498855, 2, True)["status"] == "ruled out", "closed")
    require(observe(69359963239, 2, True)["status"] == "open", "open")
    require(observe(69359963239, 3, True)["steps_to_start"] == 41, "third")
    for d in range(2, 65):
        for c in (0, 3, 6):
            x = constructed(d, c, True)
            if c >= 3:
                require("smaller_five_mod_twelve" in x["result"], "checkpoint absent")
    rng = Random(236201)
    size = 0
    counts = {"open": 0, "ruled out": 0, "improved": 0}
    for _ in range(40000):
        n = rng.getrandbits(74)
        if admissible(n):
            row = observe(n, 8, True)
            counts[row["status"]] += 1
            size += 1
    return dict(constructed_pairs=189, through_depth=64, random_admitted=size, random_status=counts)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("start", nargs="?", type=int)
    ap.add_argument("--depth", type=int, help="Maximum inverse swap count")
    ap.add_argument("--make", type=int, metavar="D", help="Construct a first improvement at D")
    ap.add_argument("--power", type=int, default=0, help="Saving exceeds a factor of 5 to this power")
    ap.add_argument("--compare", action="store_true", help="Cross-check against full enumeration")
    ap.add_argument("--check", action="store_true", help="Run finite controls")
    a = ap.parse_args()
    try:
        if a.check:
            if a.start is not None or a.make is not None or a.depth is not None or a.power or a.compare:
                ap.error("Use --check on its own.")
            data = controls()
        elif a.make is not None:
            if a.start is not None or a.depth is not None:
                ap.error("Supply either a start or --make D.")
            data = constructed(a.make, a.power, a.compare)
        elif a.power:
            ap.error("--power belongs with --make.")
        elif a.start is None:
            if a.depth is not None:
                ap.error("Give a start for --depth.")
            data = [observe(n, d, a.compare) for n, d in
                    [(69359963239, 2), (69359963239, 3), (7498855, 2)]]
        else:
            data = observe(a.start, 3 if a.depth is None else a.depth, a.compare)
    except ValueError as exc:
        ap.error(str(exc))
    print(json.dumps(data, indent=2))


if __name__ == "__main__":
    main()
