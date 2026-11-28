"""Write the two necessary nonzero-translation tests over the kernel of C0."""

from itertools import product
import json
import re

from check_short_boundary_bands import HERE, cyclic
from check_c0_relative_overlaps import base_lift


# An element is a kernel word followed by x^shift z^slope.
IDENTITY = ([], 0, 0)


def act(word, shift, slope):
    return [(name, (shift + pow(4, slope, 7) * a) % 7, (slope + b) % 3 if name != "t" else 0, exp)
            for name, a, b, exp in word]


def reduce_word(word):
    reduced = []
    for name, a, b, exp in word:
        if reduced and reduced[-1][:3] == (name, a, b):
            exp += reduced.pop()[3]
        if name == "t":
            exp %= 5
        if exp:
            reduced.append((name, a, b, exp))
    return reduced


def multiply(*args):
    word, shift, slope = IDENTITY
    for tail, a, b in args:
        word = reduce_word(word + act(tail, shift, slope))
        shift, slope = (shift + pow(4, slope, 7) * a) % 7, (slope + b) % 3
    return word, shift, slope


def inverse(element):
    word, a, b = element
    slope = -b % 3
    shift = -pow(4, slope, 7) * a % 7
    return act([(name, i, j, -exp) for name, i, j, exp in reversed(word)], shift, slope), shift, slope


def conjugate(c, w):
    return multiply(c, w, inverse(c))


def commutator(a, b):
    return multiply(a, b, inverse(a), inverse(b))


def literal_word(letters):
    letters_to_elements = {"x": ([], 1, 0), "y": ([("t", 0, 0, 1)], 0, 2)}
    return multiply(*(letters_to_elements[c] if c in letters_to_elements
                      else inverse(letters_to_elements[c.lower()]) for c in letters))


def variable(name, shift=0):
    return ([(name, 0, 0, 1)], shift, 0)


def export():
    data = (HERE.parent / "endpoint-source" / "proof" / "AK3SSevenWords.lean").read_text()
    raw = dict(re.findall(r'^def ([frab])Word : Word := literal "([xXyY]+)"$', data, re.MULTILINE))
    f, a = literal_word(raw["f"]), literal_word("X" + raw["a"] + "x")
    assert f[1:] == a[1:] == (0, 1)
    assert literal_word(raw["r"]) == literal_word("x" * 7) == literal_word("y" * 15) == IDENTITY
    lifted = literal_word(raw["b"])
    assert lifted[1:] == (0, 0)
    relator = cyclic([(i, e) for name, i, b, e in lifted[0]])
    assert relator == base_lift()
    relators = [[((a + pow(4, b, 7) * i) % 7, e) for i, e in relator]
                for a, b in product(range(7), range(3))]

    systems = []
    for translation in (1, 3):
        d = variable("d", translation)
        h, k = (variable(name, 5 * translation % 7) for name in ("h", "k"))
        c, e = (variable(name) for name in ("c", "e"))
        q = multiply(inverse(f), conjugate(d, a))
        assert q[1:] == (translation, 0)
        equations = [multiply(conjugate(outer, q), inverse(commutator(endpoint, inner)))
                     for outer, endpoint, inner in ((c, f, h), (e, a, k))]
        assert all(eq[1:] == (0, 0) for eq in equations)
        systems.append({"translation": translation, "equations": [eq[0] for eq in equations]})
    return {
        "group": "Kernel of the affine projection of C0",
        "generator_order": 5,
        "kernel_relators": relators,
        "variables": ["d", "h", "k", "c", "e"],
        "equation_rhs": 1,
        "letter_format": ["symbol", "shift", "slope", "exponent"],
        "letter_semantics": {
            "t": "t_shift ^ exponent",
            "variable": "alpha(shift,slope)(variable) ^ exponent",
            "alpha_on_t_i": "t_((shift + 4^slope * i) mod 7)",
        },
        "systems": systems,
    }


if __name__ == "__main__":
    print(json.dumps(export(), separators=(",", ":")))
