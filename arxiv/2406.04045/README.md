# On the Diameter of Undirected Cayley Graphs of Finite Abelian Groups

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Béla Bajnok and W. Kyle Beatty, *On the Diameter of Undirected Cayley
Graphs of Finite Abelian Groups* (`arXiv:2406.04045v1`).

## Formalization Notes

The notes below record minor boundary conditions identified during the Lean 4 formalization of
Béla Bajnok and W. Kyle Beatty, *On the Diameter of Undirected Cayley Graphs of Finite Abelian
Groups* (`arXiv:2406.04045v1`).

### 1. Noncyclic lower bound at $s = 1$ (Section 1, Theorem 1.7, `main.tex:167-170`)

- **Compiled source statement (`arXiv:2406.04045v1`, `main.tex:167-170`)**:
  > Let $s$ be a positive integer.
  > - The largest noncyclic group with an $s$-spanning set of size $2$ has order at least $2s^2$.

- **Note**: For $s = 1$, we have $2s^2 = 2$, but no noncyclic finite abelian group admits a
  $1$-spanning subset of size $2$. Indeed, any finite abelian group $G$ with a $1$-spanning
  $2$-subset satisfies $|G| \le a(2, 1) = 5$ by Proposition 1.1; the only noncyclic finite abelian
  group of order at most $5$ is $\mathbb{Z}_2 \times \mathbb{Z}_2$ (order $4$), in which every
  element has order at most $2$, so any $2$-subset $\{a_1, a_2\}$ has $1$-span
  $\{0, a_1, a_2\}$ of size at most $3 < 4$. In Proposition 2.3 (`main.tex:271-275`), the
  construction $\mathbb{Z}_s \times \mathbb{Z}_{2s}$ of order $2s^2$ is cyclic when $s = 1$
  ($\mathbb{Z}_1 \times \mathbb{Z}_2 \cong \mathbb{Z}_2$) and noncyclic for all $s \ge 2$.

- **Formalized counterexample and amended statement**:
  - `Papers.arxiv_2406_04045.not_exists_noncyclic_isSpanningSet_one`
    (`Papers/arxiv_2406_04045/Constructions.lean`) proves that for $s = 1$, no noncyclic finite
    abelian group `G` (`¬ IsAddCyclic G`) admits a `1`-spanning `2`-subset.
  - `Papers.arxiv_2406_04045.exists_noncyclic_isSpanningSet_two_mul_sq`
    (`Papers/arxiv_2406_04045/Constructions.lean`) proves the sharp statement for all $s \ge 2$ via
    `ZMod s × ZMod (2 * s)`.

### 2. Odd-$s$ maximum order for $\mathbb{Z}_2 \times \mathbb{Z}_{2k}$ at $s = 1$ (Section 1, Theorem 1.9, `main.tex:197-200`)

- **Compiled source statement (`arXiv:2406.04045v1`, `main.tex:197-200`)**:
  > Let $k$ and $s$ be positive integers. The largest possible order of a group of the form
  > $\mathbb{Z}_2 \times \mathbb{Z}_{2k}$ that has an $s$-spanning set of size $2$ is $2s^2$ when
  > $s$ is even and $2s^2 - 2$ when $s$ is odd.

- **Note**: At $s = 1$, the odd-$s$ formula gives $2s^2 - 2 = 0$, which is degenerate and cannot be
  the order of any group $\mathbb{Z}_2 \times \mathbb{Z}_{2k}$ ($k \ge 1$). In fact, no group
  $\mathbb{Z}_2 \times \mathbb{Z}_{2k}$ ($k \ge 1$) admits a $1$-spanning $2$-subset (by
  Theorem 4.2 or Theorem 4.3, as well as `not_exists_noncyclic_isSpanningSet_one`).

- **Formalized counterexample and amended statement**:
  - `Papers.arxiv_2406_04045.not_exists_isSpanningSet_zmod_two_one`
    (`Papers/arxiv_2406_04045/ZModTwo.lean`) proves that for every $k \ge 1$,
    `ZMod 2 × ZMod (2 * k)` has no `1`-spanning `2`-subset.
  - `Papers.arxiv_2406_04045.zmod_two_max_order_of_odd` (`Papers/arxiv_2406_04045/ZModTwo.lean`)
    restricts the odd-$s$ maximum-order statement to $s \ge 3$ (`hs : 3 ≤ s`), while
    `Papers.arxiv_2406_04045.exists_isSpanningSet_zmod_two_iff_of_odd` (Theorem 4.3) holds for all
    odd $s \ge 1$ (with both sides false at $s = 1$) and
    `Papers.arxiv_2406_04045.zmod_two_max_order_of_even` covers all even $s \ge 2$.

### 3. Boundary conditions in the floor–ceiling construction (Section 2, Theorem 2.4, `main.tex:294-298`)

- **Compiled source statement (`arXiv:2406.04045v1`, `main.tex:294-298`)**:
  > Let $c$ and $s$ be positive integers so that the remainder of $s$ mod $c$ is at least
  > $(c - 1)/2$. Let $u = \lfloor s/c \rfloor$, $v = \lceil s/c \rceil$, and $k = 2uv$. Then
  > $A = \{(1, u), (1, v)\}$ is an $s$-spanning set in $G = \mathbb{Z}_c \times \mathbb{Z}_{ck}$.

- **Note**: Two boundary cases are excluded by the proof's implicit assumptions $v = u + 1$ and
  $k \ge 1$:
  - When $c = 1$, the remainder $s \bmod 1 = 0 \ge (1 - 1)/2$ holds, but $v = \lceil s/1 \rceil = u \ne u + 1$.
    For example, $c = 1, s = 2$ gives $u = v = 2$ and $k = 8$, where $A = \{(0, 2)\}$ in
    $\mathbb{Z}_1 \times \mathbb{Z}_8$ only spans elements with even second coordinate.
  - When $s < c$, we get $u = \lfloor s/c \rfloor = 0$ and $k = 2uv = 0$, which degenerates to
    $\mathbb{Z}_c \times \mathbb{Z}_0$ rather than a finite abelian group of order $c^2 k$.

- **Formalized counterexamples and amended statement**:
  - `Papers.arxiv_2406_04045.not_isSpanningSet_floor_ceil_c_one`
    (`Papers/arxiv_2406_04045/Constructions.lean`) proves the $c = 1, s = 2$ counterexample.
  - `Papers.arxiv_2406_04045.not_isSpanningSet_floor_ceil_lt`
    (`Papers/arxiv_2406_04045/Constructions.lean`) proves that at $c = 3, s = 1$,
    `ZMod 3 × ZMod (3 * 0)` is infinite and `{(1, 0), (1, 1)}` is not `1`-spanning.
  - `Papers.arxiv_2406_04045.isSpanningSet_floor_ceil`
    (`Papers/arxiv_2406_04045/Constructions.lean`) adds the hypotheses `hc : 2 ≤ c` and
    `hcs : c ≤ s`, ensuring $v = u + 1$ and $k \ge 1$. All downstream applications in the paper
    (Corollary 2.5 and Theorem 4.3) satisfy $2 \le c \le s$.

## Source & Attribution

- **Title**: *On the Diameter of Undirected Cayley Graphs of Finite Abelian Groups*
- **Author(s)**: Béla Bajnok, W. Kyle Beatty
- **Copyright**: Copyright © 2024 Béla Bajnok, W. Kyle Beatty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.04045 (`arXiv:2406.04045v1`); DOI: https://doi.org/10.2140/cnt.2025.14.1; Comb. Number Th. 14 (2025) 1-12
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All proved theorems, propositions, lemmas, and corollaries in Sections 1–4 of `arXiv:2406.04045v1`
are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2406_04045` on canonical `Mathlib` (`SimpleGraph.addCayley`,
`SimpleGraph.ediam`, `SimpleGraph.diam`, `ZMod`, `IsAddCyclic`) and `PaperLib`
(`Nat.delannoyNumber`) carriers. The three open conjectures posed in the paper (Conjectures 1.6,
1.10, and 4.1) are stated as `Prop` definitions rather than axioms. See `## Formalization Notes`
for minor boundary conditions in Theorems 1.7, 1.9, and 2.4.

## Module Overview

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2406_04045/Defs.lean` | §1–§4 definitions & open conjectures | `signedSpan`, `pairSignedSpan`, `IsSpanningSet`, `isSpanningSet_iff_ediam_addCayley_le`, `SignedCoeff`, `evalSigned`, `IsPerfectSpanningSet`, `indexSet2`, `IsSRegular`, `NoncyclicMaxSpanningOrderConjecture`, `PerfectSpanningSetConjecture`, `ZModTwoSpanningConjecture` |
| `Papers/arxiv_2406_04045/DelannoyBound.lean` | §1 (Proposition 1.1, Delannoy recursion, perfect $s$-spanning sets) | `card_signedCoeff`, `card_le_delannoyNumber_of_isSpanningSet`, `card_le_delannoyNumber_of_ediam_le`, `card_le_delannoyNumber_of_diam_eq`, `delannoyNumber_recurrence`, `isPerfectSpanningSet_iff_isSpanningSet_and_card`, `isPerfectSpanningSet_singleton_zmod` |
| `Papers/arxiv_2406_04045/Constructions.lean` | §1–§2 (Lemma 2.1, Proposition 2.2, Theorem 1.5, Proposition 2.3, Theorem 2.4, Corollary 2.5, Theorem 1.7) | `card_indexSet2_filter_add_eq`, `card_indexSet2_filter_same_parity`, `card_indexSet2_filter_diff_parity`, `card_indexSet2`, `isSpanningSet_pair_succ_zmod`, `cyclic_card_le_of_ediam_addCayley_le`, `exists_cyclic_ediam_addCayley_le_max`, `isSpanningSet_zmod_prod_two_mul`, `isSpanningSet_floor_ceil`, `not_isSpanningSet_floor_ceil_c_one`, `not_isSpanningSet_floor_ceil_lt`, `exists_noncyclic_isSpanningSet_of_dvd_two_mul_add_one`, `exists_noncyclic_isSpanningSet_two_mul_sq`, `not_exists_noncyclic_isSpanningSet_one` |
| `Papers/arxiv_2406_04045/SRegularUpper.lean` | §1 & §3 (Theorem 3.1, Theorem 3.2, Theorem 1.8, Theorem 3.3) | `isSRegular_of_prime`, `card_le_filter_sum_eq_of_isSRegular`, `mul_card_le_filter_sum_eq_of_isSRegular`, `card_le_of_isSRegular_even`, `card_le_of_isSRegular_odd`, `isSRegular_order_cases`, `card_le_of_isSRegular_three_le`, `card_eq_max_of_isSRegular_iff`, `isSRegular_three_max_of_mod_three_eq_one` |
| `Papers/arxiv_2406_04045/ZModTwo.lean` | §1 & §4 (Theorem 4.2, Theorem 4.3, Theorem 4.4, Theorem 1.9) | `card_le_two_mul_sq_of_zmod_two`, `exists_isSpanningSet_zmod_two_iff_of_odd`, `exists_isSpanningSet_zmod_two_of_even`, `isSpanningSet_zmod_two_sq_of_even`, `zmod_two_max_order_of_even`, `zmod_two_max_order_of_odd`, `not_exists_isSpanningSet_zmod_two_one` |
