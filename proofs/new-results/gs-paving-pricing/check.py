"""Small independent check of the first prefix step for three rank-two buyers."""
from itertools import combinations_with_replacement, product


def partitions(n):
    if not n:
        yield ()
        return
    bit = 1 << (n - 1)
    for p in partitions(n - 1):
        yield p + (bit,)
        for i, block in enumerate(p):
            yield p[:i] + (block | bit,) + p[i + 1:]


def check(triple):
    # For rank two, parallel classes are exactly the hyperplanes.
    # Initial Hall is sufficient here by the same rank deficit test as in the note.
    forbidden = 0
    for a, b, c in product(*triple):
        for u, k in ((a, 1), (b, 1), (c, 1), (a | b, 2), (a | c, 2),
                     (b | c, 2), (a | b | c, 3)):
            if u.bit_count() < k:
                return False
            if u.bit_count() == k:
                forbidden |= u if k < 3 else u & ~(a & b & c)
    assert forbidden != 63, triple
    return True


if __name__ == '__main__':
    # Relabel items to put buyer one's partition in canonical block sizes.
    reps = {}
    all_choices = []
    for blocks in partitions(6):
        if len(blocks) < 2:
            continue
        choices = tuple(63 ^ b for b in blocks if b.bit_count() >= 3)
        # Larger complements never enter a tight or deficient union.
        # A placeholder retains the checks on other buyers.
        choices = choices or (63,)
        reps[tuple(sorted(b.bit_count() for b in blocks))] = choices
        all_choices.append(choices)
    total = valid = 0
    for first in reps.values():
        for second, third in combinations_with_replacement(all_choices, 2):
            total += 1
            valid += check((first, second, third))
    print(total, valid)
