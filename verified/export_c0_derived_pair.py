"""Write the two normalized C0 tests as equations in its derived affine kernel."""

from itertools import product
import json
import re
import sys

from export_c0_nonzero_systems import HERE, conjugate, inverse, literal_word, multiply
from export_shared_c0_triples import export


def kernel_word(tape):
    return ([("t", i, 0, exponent) for i, exponent in tape], 0, 0)


def schreier_generator(i, sheet):
    return 1 + 4 * (i - 1) + sheet


def rewrite_in_derived_free_group(element, start=0):
    word, shift, slope = element
    assert (shift, slope) == (0, 0)
    rewritten = []
    sheet = start
    for name, i, _, exponent in word:
        assert name == "t"
        for _ in range(exponent):
            if i and sheet != 4:
                rewritten.append(schreier_generator(i, sheet))
            elif i:
                rewritten.extend(-schreier_generator(i, r) for r in reversed(range(4)))
            sheet = (sheet + 1) % 5
    assert sheet == start
    return free_reduce(rewritten)


def free_reduce(word):
    reduced = []
    for letter in word:
        if reduced and reduced[-1] == -letter:
            reduced.pop()
        else:
            reduced.append(letter)
    return reduced


def reconstruct(word, generators):
    return multiply(*(generators[letter - 1] if letter > 0 else inverse(generators[-letter - 1])
                      for letter in word))


def exponent_vector(word):
    return [word.count(i) - word.count(-i) for i in range(1, 25)]


def shortened_endpoints(data):
    source_file = HERE.parent / "endpoint-source" / "proof" / "AK3SSevenWords.lean"
    literal = re.search(r'^def fWord : Word := literal "([xXyY]+)"$', source_file.read_text(), re.MULTILINE)
    assert literal is not None
    source = literal_word(literal[1])
    short_index = data["shared_obstruction"]["shortening_relator_index"]
    shortening_relator = data["kernel_relators"][short_index]
    assert len(shortening_relator) == 71
    target = multiply(inverse(kernel_word(shortening_relator[50:])), ([], 0, 1))
    return source, target


def describe_equations():
    data = export()
    relators = data["kernel_relators"]
    source, target = shortened_endpoints(data)
    x = ([], 1, 0)
    generators = [
        kernel_word([(0, r), (i, 1), (0, (-r - 1) % 5)])
        for i, r in product(range(1, 7), range(4))
    ]
    generators = [multiply(generator) for generator in generators]
    assert all(rewrite_in_derived_free_group(generator) == [i]
               for i, generator in enumerate(generators, 1))

    def checked(element, phase=0):
        reduced = rewrite_in_derived_free_group(element, phase)
        assert reconstruct(reduced, generators) == conjugate(kernel_word([(0, phase)]), element)
        return reduced

    systems = []
    for name, basis, goal in (("forward", source, target), ("reverse", target, source)):
        shifted = conjugate(x, basis)
        shift_after_basis = conjugate(basis, shifted)
        systems.append({
            "direction": name,
            "constant": checked(multiply(goal, inverse(basis))),
            "alpha": [checked(conjugate(basis, generator)) for generator in generators],
            "gamma": [checked(conjugate(shift_after_basis, generator)) for generator in generators],
        })
    return {
        "rewritten_relators": [checked(kernel_word(word), phase)
                              for word, phase in product(relators, range(5))],
        "systems": systems,
    }


def audit(data):
    from sympy import Matrix, eye
    from sympy.matrices.normalforms import hermite_normal_form

    relator_lengths = list(map(len, data["rewritten_relators"]))
    print(f"{len(relator_lengths)} relators on 24 generators; lengths {min(relator_lengths)}–{max(relator_lengths)}.")
    for system in data["systems"]:
        alpha = Matrix([exponent_vector(word) for word in system["alpha"]]).T
        gamma = Matrix([exponent_vector(word) for word in system["gamma"]]).T
        # v cancels from the abelianization of c alpha(c)^-1 v gamma(w) w^-1 v^-1.
        linear = (eye(24) - alpha).row_join(gamma - eye(24))
        assert hermite_normal_form(linear) == eye(24)
        print(f"{system['direction']}: constant length {len(system['constant'])}; "
              "the abelianized variable map spans the full integer lattice.")


if __name__ == "__main__":
    equations = describe_equations()
    if "--audit" in sys.argv[1:]:
        audit(equations)
    else:
        print(json.dumps(equations, separators=(",", ":")))
