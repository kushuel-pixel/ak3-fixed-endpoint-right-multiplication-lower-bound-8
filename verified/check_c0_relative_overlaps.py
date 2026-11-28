"""Check literal overlaps among the affine lifts of b in the stronger quotient."""

from fractions import Fraction
import re

from check_short_boundary_bands import HERE, cyclic
from check_long_cycle_inputs import inverse, rotations


def base_lift():
    word_file = HERE.parent / "endpoint-source" / "proof" / "AK3SSevenWords.lean"
    literal = re.search(r'^def bWord : Word := literal "([xXyY]+)"$', word_file.read_text(), re.MULTILINE)
    assert literal is not None
    shift = slope = 0
    tape = []
    # Normal form has a kernel prefix followed by x^shift z^slope,
    # where z = y^5, t = y^6, y = t z^2 and z x z^-1 = x^4.
    for letter in literal[1]:
        if letter in "xX":
            shift = (shift + (1 if letter == "x" else -1) * pow(4, slope, 7)) % 7
        else:
            tape.append((shift, 1 if letter == "y" else 4))
            slope = (slope + (2 if letter == "y" else -2)) % 3
    assert (shift, slope) == (0, 0)
    return cyclic(tape)


def common_prefix(left, right):
    for index, (a, b) in enumerate(zip(left, right)):
        if a != b:
            return index
    return min(len(left), len(right))


def main():
    base = base_lift()
    classes, oriented = set(), set()
    for shift in range(7):
        for slope in range(3):
            row = [((shift + pow(4, slope, 7) * site) % 7, exp) for site, exp in base]
            arrangements = set(map(tuple, rotations(row) + rotations(inverse(row))))
            classes.add(min(arrangements))
            oriented.update(arrangements)
    ordered = sorted(oriented)
    # Any shared prefix is an interval in lexicographic order, so a
    # maximum occurs between adjacent words.
    longest = max(common_prefix(left, right) for left, right in zip(ordered, ordered[1:]))
    assert (len(base), len(classes), len(oriented), longest) == (71, 21, 2982, 23)
    print(f"{len(classes)} lift classes, length {len(base)}, {len(oriented)} signed rotations.")
    print(f"Longest literal piece: {longest} syllables, ratio {Fraction(longest, len(base))}.")


if __name__ == "__main__":
    main()
