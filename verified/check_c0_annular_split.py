"""Exclude the annular branch of the forward (1,2), E=13 search."""

from collections import Counter, defaultdict
from functools import lru_cache
import json

from check_c0_extremal_bands import possible_triangle_ends
from check_c0_three_face_bands import HERE, replay_input


def read_bands(raw, edges):
    lines = raw.splitlines()
    holes, count, _, scale, slack = map(int, lines[0].split())
    cuts = [tuple(map(int, line.split())) for line in lines[1:1 + count]]
    faces = [[] for _ in range(holes)]
    for i, (*_, face) in enumerate(cuts):
        faces[face].append(i)
    labels = [row[:3] for row in cuts]
    options = defaultdict(list)
    for line in lines[1 + count:]:
        a, b, width, deficit, phases, *ends = map(int, line.split())
        if deficit > slack - scale * (3 * (holes - 2) - edges):
            continue
        face_mask = (1 << cuts[a][5]) | (1 << cuts[b][5])
        end_a, end_b = a, b
        for _ in range(width - 1):
            end_a, end_b = cuts[end_a][3], cuts[end_b][3]
        before_a, before_b = cuts[a][4], cuts[b][4]
        assert len(ends) == 2 * phases
        for s, t in zip(ends[::2], ends[1::2], strict=True):
            left = (before_a, end_b, (labels[before_a][2] + s) % 3)
            right = (before_b, end_a, (labels[before_b][2] + t) % 3)
            options[face_mask].append((left, right, a, b, width, deficit))
    return faces, labels, options, scale


def minimum_sides(row, widths):
    length = len(row)
    dp = [[0] * length]
    for size in range(1, length + 1):
        dp.append([
            min((1 + dp[size - w][(i + w) % length] for w in widths[cut] if w <= size),
                default=1 << 20)
            for i, cut in enumerate(row)
        ])
    return min(dp[length])


def check(raw, weights):
    faces, labels, options, scale = read_bands(raw, 13)
    assert len(faces) == 7 and len(weights) == len(labels)
    reasons = Counter()

    @lru_cache(maxsize=None)
    def component(mask):
        boundary = [row for i, row in enumerate(faces) if mask & (1 << i)]
        # One rim is a monogon, and every other rim is a triangular disk.
        edges = 3 * len(boundary) - 4
        budget = scale * edges - sum(weights[i] for row in boundary for i in row)
        if edges < 1 or budget < 0:
            reasons["edge or weight bound"] += 1
            return False
        bands = [band for pair, choices in options.items() if pair & mask == pair
                 for band in choices if band[-1] <= budget]
        while True:
            turns = {end for a, b, *_ in bands for end in (a, b)}
            triangular = possible_triangle_ends(labels, turns)
            monogons = {end for end in turns if end[0] == end[1]}
            if not monogons:
                reasons["no monogon"] += 1
                return False
            permitted = triangular | monogons
            live = [row for row in bands
                    if ((row[0] in triangular and row[1] in permitted)
                        or (row[1] in triangular and row[0] in monogons))]
            if len(live) == len(bands):
                break
            bands = live
        widths = [set() for _ in labels]
        for _, _, a, b, width, _ in bands:
            widths[a].add(width)
            widths[b].add(width)
        if sum(minimum_sides(row, widths) for row in boundary) > 2 * edges:
            reasons["interval side bound"] += 1
            return False
        return True

    full = (1 << len(faces)) - 1
    possible = [mask for mask in range(1, full, 2) if component(mask) and component(full ^ mask)]
    assert not possible, possible
    print(f"Annulus with two monogons: {full // 2} boundary partitions excluded.")
    print(f"Rejected component tests: {dict(sorted(reasons.items()))}.")


def main():
    _, raw = replay_input(1, 2)
    record = json.loads((HERE / "c0-three-face-band-weights.json").read_text())["1,2"]
    check(raw, record["weights"])


if __name__ == "__main__":
    main()
