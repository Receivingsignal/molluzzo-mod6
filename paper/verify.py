"""Check the finite certificate for balanced Steinhaus triangles modulo 6.

Run "python verify.py" independently, or add "--source main.tex" to
compare the computed data with the LaTeX tables as well. Python 3.8+.
"""

import argparse
from collections import Counter
from math import comb
from pathlib import Path
import re


# Prefix, repeating block, and the residue classes assigned to the word.
WORDS = {
    "A": ("2113", "355410", (0, 8)),
    "B": ("", "432402105402", (3,)),
    "C": ("0412", "155442152445", (11,)),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def counts(values):
    c = Counter(values)
    return tuple(c[r] for r in range(6))


def compute(name, prefix, period, classes):
    require(len(prefix) <= 4 and 12 % len(period) == 0, f"{name}: period")
    require(set(prefix + period) <= set("012345"), f"{name}: digits")
    x = list(map(int, (prefix + 32 * period)[:32]))
    # Direct binomial expansion on the entire triangle of size 32.
    # No wraparound, folding, or implicit assumption about vertical periods.
    rows = [
        [sum(comb(i, k) * x[j + k] for k in range(i + 1)) % 6
         for j in range(32 - i)]
        for i in range(32)
    ]
    require(rows[4][:16] == rows[16][:16], f"{name}: rows 4 and 16")
    for i in (4, 8, 12):
        block = counts(v for row in rows[i:i + 4] for v in row[4:16])
        require(block == (8,) * 6, f"{name}: square rows {i} to {i+3}")
    print(f"{name}: rows 4 and 16 agree, square counts = {(24,) * 6}")

    initial = []
    for r in classes:
        b = next(n for n in range(8, 20) if n % 12 == r)
        for n in [t for t in range(1, 8) if t % 12 == r] + [b, b + 12]:
            c = counts(v for i in range(n) for v in rows[i][:n - i])
            require(all(12 * y == n * (n + 1) for y in c), f"{name}: n={n}")
            print(f"  n={n:2d}  counts = {c}")
            if n == 8:
                head = counts(v for i in range(4) for v in rows[i][:8 - i])
                tail = counts(v for i in range(4, 8) for v in rows[i][:8 - i])
                require(head == (4, 4, 5, 4, 5, 4) and tail == (2, 2, 1, 2, 1, 2),
                        "size-eight example")
            if n == 3:
                require([rows[i][:3-i] for i in range(3)] ==
                        [[4, 3, 2], [1, 5], [0]], "small triangle")
        initial.append((name, r, b, b * (b + 1) // 12, (b + 12) * (b + 13) // 12))
    return rows, initial


def compare_source(path, arrays, initial):
    """Check the specific table syntax in the accompanying source."""
    src = path.read_text(encoding="utf-8")
    src = re.sub(r"(?m)%.*$", "", src)
    compact = re.sub(r"\s+", "", src)

    for name, (prefix, period, classes) in WORDS.items():
        word = (r"\rep{" + prefix + "}{" + period + "}" if prefix
                else r"(\word{" + period + r"})^\infty")
        header = r",\,".join(map(str, classes)) + "&" + name + "&" + word
        require(compact.count(header) == 1, f"source: word {name}")

    found = {}
    for line in src.splitlines():
        if r"\texttt{" not in line:
            continue
        cells = re.findall(r"\\texttt\{([0-5]{4}) ([0-5]{12})\}", line)
        index = int(line.split("&", 1)[0])
        require(index not in found, f"source: duplicate row {index}")
        found[index] = [list(map(int, a + b)) for a, b in cells]
    expected = {i: [arrays[key][i][:16] for key in "ABC"] for i in range(17)}
    require(found == expected, "source: array table")
    data = re.findall(r"\\\(([ABC])\\\)&(\d+)&(\d+)&(\d+)&(\d+)\\\\", compact)
    table = [(key, int(r), int(b), int(p), int(q)) for key, r, b, p, q in data]
    require(table == initial, "source: initial counts table")
    print("Source tables match the independently computed certificate.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="also compare the LaTeX tables")
    args = parser.parse_args()
    allowed = [r for r in range(12) if r * (r + 1) % 12 == 0]
    require(sorted(r for _, _, rs in WORDS.values() for r in rs) == allowed,
            "residue classes")
    arrays, initial = {}, []
    for name, params in WORDS.items():
        arrays[name], entries = compute(name, *params)
        initial.extend(entries)
    if args.source is not None:
        compare_source(args.source, arrays, initial)
    print("PASS: all finite certificate checks succeeded.")


if __name__ == "__main__":
    main()
