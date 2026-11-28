"""Exclude fixed-boundary spherical relations by cutting one arc at a time."""

from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement
import sys

from check_c0_ambient_bands import AFFINE, syllables
from export_c0_derived_pair import kernel_word, shortened_endpoints
from export_c0_nonzero_systems import inverse
from export_shared_c0_triples import export


# Codes 1..4 denote t^a, and codes 5..10 denote x^(a-4).
ROTATE = tuple(bytes((4 + (a - 4) * scale % 7 if 5 <= a <= 10 else a)
                     for a in range(256)) for scale in (1, 4, 2))
INVERT = bytes((5 - a if 1 <= a <= 4 else 15 - a if 5 <= a <= 10 else a)
               for a in range(256))
LETTER = tuple(bytes((i,)) for i in range(11))
IDENTITY = (b"", 0)


def same_factor(a, b):
    return (a < 5) == (b < 5)


def combine(a, b):
    assert same_factor(a, b)
    if a < 5:
        return (a + b) % 5
    value = (a + b - 8) % 7
    return value + 4 if value else 0


def cyclic_reduce(letters, phase):
    while len(letters) > 1 and same_factor(letters[0], letters[-1]):
        # Move the first letter to the end, across the terminal z-power.
        last = combine(letters[-1], ROTATE[phase][letters[0]])
        letters = letters[1:-1] + (LETTER[last] if last else b"")
    if len(letters) == 1 and letters[0] >= 5:
        if phase:
            return b"", phase
        return min(letters.translate(rotation) for rotation in ROTATE), phase
    return letters, phase


def concatenate(left, right):
    """Multiply two reduced alternating spellings, before cyclic reduction."""
    i, j = len(left), 0
    while i and j < len(right) and same_factor(left[i - 1], right[j]):
        middle = combine(left[i - 1], right[j])
        i, j = i - 1, j + 1
        if middle:
            return left[:i] + LETTER[middle] + right[j:]
    return left[:i] + right[j:]


@lru_cache(maxsize=60_000)
def canonical(word):
    letters, phase = word
    if len(letters) <= 1:
        return word
    initial = min(a for a in letters if a < 5)
    best = min(
        (letters[i:] + letters[:i].translate(ROTATE[phase])).translate(rotation)
        for i, a in enumerate(letters) if a == initial
        for rotation in ROTATE
    )
    return best, phase


def inverse_class(word):
    letters, phase = word
    phase = -phase % 3
    return canonical(cyclic_reduce(letters[::-1].translate(INVERT).translate(ROTATE[phase]), phase))


def input_class(element):
    result = b""
    phase = 0
    for kind, residue, height in syllables(element):
        a = residue + 4 if kind == AFFINE else residue % 5
        result = concatenate(result, LETTER[ROTATE[phase][a]])
        phase = (phase + height) % 3
    return canonical(cyclic_reduce(result, phase))


def state(words):
    return tuple(sorted((word for word in words if word != IDENTITY),
                        key=lambda word: (len(word[0]), word)))


@lru_cache(maxsize=60_000)
def cyclic_charge(letters):
    return sum(i * letters.count(LETTER[i]) for i in range(1, 5)) % 5


def match_two(left, right):
    if len(left[0]) <= 1 and len(right[0]) <= 1:
        return True  # Keep the all-elliptic case as a necessary relaxation.
    return len(left[0]) == len(right[0]) and left == inverse_class(right)


class Search:
    def __init__(self):
        self.visits = Counter()
        self.visit = lru_cache(maxsize=140_000)(self.visit)

    def visit(self, words):
        count = len(words)
        self.visits[count] += 1
        if sum(cyclic_charge(letters) for letters, _ in words) % 5 or sum(s for _, s in words) % 3:
            return False
        if count < 2:
            return count == 0
        if count == 2:
            return match_two(*words)
        if len(words[-1][0]) <= 1:
            return True

        # A selected cut on the shortest hyperbolic boundary suffices.
        i = next(i for i, (letters, _) in enumerate(words) if len(letters) > 1)
        letters, phase = words[i]
        rest = words[:i] + words[i + 1:]
        return self.join(letters, phase, rest) or self.split(letters, phase, rest)

    def join(self, letters, phase, rest):
        seen = set()
        for i, (other, height) in enumerate(rest):
            if len(other) <= 1 or (i and rest[i] == rest[i - 1]):
                continue
            keep = rest[:i] + rest[i + 1:]
            for j in range(len(other)):
                if same_factor(letters[0], other[j]):
                    continue
                rotated = other[j:] + other[:j].translate(ROTATE[height])
                for shift in ROTATE:
                    joined = cyclic_reduce(concatenate(letters, rotated.translate(shift)),
                                           (phase + height) % 3)
                    if len(keep) == 1 and joined != IDENTITY and max(len(keep[0][0]), len(joined[0])) > 1:
                        if len(keep[0][0]) != len(joined[0]):
                            continue
                    key = state((*keep, canonical(joined)))
                    if key not in seen:
                        seen.add(key)
                        if self.visit(key):
                            return True
        return False

    def split(self, letters, phase, rest):
        charges = [cyclic_charge(word) for word, _ in rest]
        all_indices = range(len(rest))
        partitions = []
        for mask in range(1, (1 << len(rest)) - 1):
            selected = [i for i in all_indices if mask >> i & 1]
            left = tuple(rest[i] for i in selected)
            right = tuple(rest[i] for i in all_indices if not mask >> i & 1)
            partitions.append((left, right, -sum(charges[i] for i in selected) % 5,
                               -sum(rest[i][1] for i in selected) % 3))
        for j in range(1, len(letters), 2):
            left, right = letters[:j], letters[j:]
            for first, second, charge, shift in partitions:
                if cyclic_charge(left) != charge:
                    continue
                left_state = state((*first, canonical(cyclic_reduce(left, shift))))
                right_state = state((*second, canonical(cyclic_reduce(right, (phase - shift) % 3))))
                small, large = sorted((left_state, right_state), key=lambda s: (len(s), sum(len(w) for w, _ in s)))
                if self.visit(small) and self.visit(large):
                    return True
        return False


def cases(face_count):
    data = export()
    f, a = shortened_endpoints(data)
    b = kernel_word(data["kernel_relators"][0])
    f, a, b, fi, ai, bi = map(input_class, (f, a, b, inverse(f), inverse(a), inverse(b)))
    for name, marked in (("forward", (f, f, fi, ai)), ("reverse", (a, a, ai, fi))):
        for signs in combinations_with_replacement("+-", face_count):
            label = f"{name}/{''.join(signs) or 'zero'}"
            yield label, state((*marked, *(b if sign == "+" else bi for sign in signs)))


def main():
    counts = [int(arg) for arg in sys.argv[1:]] or [0, 1]
    for count in counts:
        for label, words in cases(count):
            search = Search()
            possible = search.visit(words)
            print(f"{label}: {'not excluded' if possible else 'excluded'}; "
                  f"states by boundary count {dict(sorted(search.visits.items()))}.", flush=True)
            search.visit.cache_clear()
            canonical.cache_clear()
            cyclic_charge.cache_clear()


if __name__ == "__main__":
    main()
