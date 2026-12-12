# Strongly balanced Steinhaus triangles modulo six

**v0.2.0 · Unsigned working draft for human review**

[Manuscript](paper/main.pdf) · [Lean proof](Molluzzo.lean) · [Offline comparison](index.html) · [Classification data](classification/rows.csv)

## What changes when the first row has to stay fixed?

Louis Darques [already gave a balanced triangle at every admissible length](https://github.com/DasBUCH-Catalia/the-book/releases/tag/v1.0-molluzzo-6). The present draft asks whether the **same** top row can be shortened by 12 digits repeatedly, keeping all six counts equal each time. This is strong balance in [Chappelon and Eliahou, Definition 3](https://arxiv.org/pdf/1102.2065#page=10). No priority claim is made.

For example, the published word for length 15 gives 20 occurrences of each digit. Trim 12 digits and the three rows become `504`, `54`, `3`. The counts differ. Our row B starts with `432`, which generates `15` and `0`, one occurrence of each digit. Both length-15 triangles are balanced. The published word for class 12 already works for every multiple of 12. The question concerns **all four** classes.

Open `index.html` locally. At size 15 choose **Trim 12**, compare the two constructions, then try **Reselect at −12**. The latter permits changing the word. Only trimming the original word tests the prefix condition.

## Kernel-checked theorem

If and only if 6 divides n(n+1)/2, there is a word of length n whose prefixes of lengths n−12t are all balanced for 0 ≤ 12t ≤ n. Each new digit is the sum of its two neighbors above modulo six. Positions in the top row count as well.

| n modulo 12 | Infinite row, repeat the parenthesized digits |
| --- | --- |
| 0 or 8 | `2113(355410)` |
| 3 | `(432402105402)` |
| 11 | `0412(155442152445)` |

With Lean 4.12.0 on the path, run from this directory. The file imports only Init.

```sh
lean -j1 Molluzzo.lean
```

The explicit witness in `Molluzzo.strong_main` precedes the universal quantifier for truncations. The equivalence `Molluzzo.molluzzo_mod_six` uses equality of counts in row order. Their printed dependencies are `propext` and `Quot.sound`. The proof and its replay do not depend on an external search program.

## Separate finite checks

With Python 3.10 or later, run the following from this directory.

```sh
python check_all.py
```

This checks the snapshot hashes, the short proof tables, a comparison with Darques's eight rows, the binary cutoff obstruction and the classification. No Python packages are needed. For the raw list of 52 rows use `python classification/enumerate_rows.py --csv`. Treat the first column as text to preserve initial zeros.

Sections 4–5 study a restricted class of arrays. Both axes must be eventually periodic with period 12, with each cutoff uniform in the other coordinate. If infinitely many prefixes are balanced, exactly one of the two least cutoffs equals four and the other is smaller. Section 4 proves this by parity. The binary enumeration is an independent consistency check. In this class a finite family covering every admissible length by strongly balanced prefixes needs at least three rows. The algebraic arguments and Python enumerations in these sections are **outside the Lean theorem**.

For the alternative count of 56 rows with infinitely many balanced prefixes, run `python classification/enumerate_rows.py --tail --csv`. The four extra rows work at lengths 15, 27, 39 and so on but fail at length 3. They cannot supply strong balance for that class.

## Sources and disclosure

The comparison uses the eight numerical words in Table 1 of [L. Darques, *A balanced Steinhaus triangle of every admissible size modulo 6*](https://github.com/DasBUCH-Catalia/the-book/blob/83a19b5ef11702d6cb7a3aeaf6daf9c7ec424236/pages/molluzzo-6/molluzzo-m6-paper.pdf), Das Buch · Catalia, August 2026. The comparison code is independent. The manuscript discusses the literature, including outstanding bibliographic uncertainties.

OpenAI Codex agents contributed the problem selection, constructions, mathematical arguments, formalization, code, searches and writing. The earlier draft overlooked Darques's work. This revision credits it explicitly and narrows the claim. The manuscript awaits human review. Machine checking of stated theorems does not establish publication priority.
