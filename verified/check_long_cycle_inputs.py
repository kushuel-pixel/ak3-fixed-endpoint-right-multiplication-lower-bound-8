"""Compare the pinned seven-relator and annular presentations by their tapes."""

from ast import literal_eval
from pathlib import Path
import re
import sys


def lean_list(source, definition):
    match = re.search(rf"^def {definition}\b[^\n]*?:=\s*#?(\[)", source, re.MULTILINE)
    if match is None:
        raise ValueError(f"Missing list for {definition}")
    start = match.start(1)
    depth = 0
    for offset, char in enumerate(source[start:], start):
        depth += (char == "[") - (char == "]")
        if depth == 0:
            value = source[start:offset + 1]
            return literal_eval(value.replace("#[", "[").replace("true", "True").replace("false", "False"))
    raise ValueError(f"Unterminated list for {definition}")


def inverse(tape):
    return [(factor, (-exponent) % 5) for factor, exponent in reversed(tape)]


def rotations(tape):
    return [tape[offset:] + tape[:offset] for offset in range(len(tape))]


def reduce_tape(tape):
    reduced = []
    for factor, exponent in tape:
        if reduced and reduced[-1][0] == factor:
            exponent += reduced.pop()[1]
        if exponent % 5:
            reduced.append((factor, exponent % 5))
    return reduced


def read_word(word, sheet):
    tape = []
    for letter in word:
        if letter in "xX":
            sheet = (sheet + (1 if letter == "x" else -1)) % 7
            continue
        if letter == "Y":
            sheet = 2 * sheet % 7
        weight = (0, 1) if sheet == 0 else (1, 2) if sheet in (1, 2, 4) else (0, 3)
        tape.extend([weight] if letter == "y" else inverse([weight]))
        if letter == "y":
            sheet = 4 * sheet % 7
    return sheet, tape


def read_cycle(words, definition, align=False):
    literal = re.search(rf'^def {definition} : Word := literal "([xXyY]+)"$', words, re.MULTILINE)
    if literal is None:
        raise ValueError(f"Missing pinned word {definition}")
    word = f"X{literal[1]}x" if align else literal[1]
    sheet = 3
    tape = []
    for next_sheet in (6, 5, 3):
        sheet, weight = read_word(word, sheet)
        if sheet != next_sheet:
            raise ValueError(f"{definition}: expected sheet {next_sheet}, got {sheet}")
        tape.extend(weight)
    return reduce_tape(tape)


def check(weighted_data, cycle_data, annular_data, annular_input, weighted_words):
    weighted_rows = lean_list(weighted_data, "relatorRows")
    digits = lean_list(annular_data, "digits")
    first = lean_list(annular_data, "firstU")
    if (len(weighted_rows), len(digits), len(first)) != (7, 17, 17):
        raise ValueError("Unexpected number of rows")
    rows = [[((int(start) + i) % 2, e) for i, e in enumerate(row)]
            for start, row in zip(first, digits, strict=True)]

    for index, weighted in enumerate(weighted_rows):
        positive, negative = rows[2 * index: 2 * index + 2]
        offset = rotations(weighted).index(positive)
        if negative != inverse(positive):
            raise ValueError(f"The annular pair for R{index} is not inverse")
        print(f"R{index}: {len(weighted)} syllables, positive rotation {offset}, inverse exact")

    if rows[14] != [(1, 2), (0, 3)] or rows[15] != inverse(rows[14]):
        raise ValueError("The annular P boundary differs from u^2 y^3")
    short1 = lean_list(cycle_data, "shortA3_1")
    short2 = lean_list(cycle_data, "shortA3_2")
    if short2 != lean_list(annular_input, "rawV"):
        raise ValueError("The annular V tape differs from shortA3_2")
    print("P: u^2 y^3; V: shortA3_2, exact tape equality")

    if read_cycle(weighted_words, "fWord") != rows[14]:
        raise ValueError("Original f does not read P on the long cycle")
    if read_cycle(weighted_words, "aWord", align=True) != reduce_tape(weighted_rows[2] + short1):
        raise ValueError("The R2 removal does not certify the first shortening of A^3")
    rotated = rotations(weighted_rows[4])[1]
    prefix, relator_piece, suffix = short1[:11], rotated[:21], rotated[21:]
    if short1 != prefix + relator_piece or short2 != reduce_tape(prefix + inverse(suffix)):
        raise ValueError("The R4 rotation does not certify the second shortening of A^3")
    print("Original f and aligned A: 3 -> 6 -> 5 -> 3; R2 and R4 certify the A tape")


if __name__ == "__main__":
    check(*(Path(path).read_text(encoding="utf-8-sig") for path in sys.argv[1:]))
