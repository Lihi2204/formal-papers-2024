# Problems on the Triangular Lattice

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Problems on the Triangular Lattice* by Gaston A. Brouwer, Jonathan Joe,
Abby A. Noble, and Matt Noble (`arXiv:2405.12321v1`).

## Formalization Notes

Source: Gaston A. Brouwer, Jonathan Joe, Abby A. Noble, and Matt Noble, *Problems on the Triangular
Lattice*, `arXiv:2405.12321v1` (`problems_on_triangular_lattice_paper.tex`).

### 1. Index Reuse Following Question 5 (Section 4, p. 11, line 433)

- **Source location**: `arXiv:2405.12321v1`, Section 4 (*Further Work*), p. 11,
  `problems_on_triangular_lattice_paper.tex`, line 433 (the prose paragraph immediately following
  Question 5).
- **Note**: In Section 1 (p. 2, line 92), the authors note that the $n$-row
  triangular lattice $T_n$ realizes a modified triple system on $k = \frac{n(n+1)}{2}$ vertices with
  parameter $r = a_0(n) = a_2(n)$. In Section 4, Question 5 (line 430) reuses the letter $n$ for the
  ground-set cardinality $|\mathcal{X}| = n$ ($\mathcal{X} = \{1, \dots, n\}$), and the following
  sentence (line 433) writes: *"If $n$ is a triangular number with $r = a_2(n)$ as defined in
  Section 3, our observations on equilateral triangles in $T_n$ guarantee that such a structure
  exists."* Evaluating $a_2$ at the vertex count $n = \frac{m(m+1)}{2}$ rather than at the row count
  $m$ yields $2 a_2(n) > \binom{n}{2}$ for every integer $n \ge 3$ (for example, at the triangular
  number $n = 6 = \frac{3 \cdot 4}{2}$, $\binom{6}{2} = 15$ while $a_2(6) = 48$), so no collection
  of $3$-element subsets of $\{1, \dots, n\}$ can have $r = a_2(n)$ zero-triple pairs and
  $r = a_2(n)$ two-triple pairs when $n \ge 3$.
- **Lean counterexample**: `Papers.arxiv_2405_12321.not_exists_isModifiedSteinerTriple_six_pairCountTwo_six`
  and `Papers.arxiv_2405_12321.not_exists_isModifiedSteinerTriple_iccOne_pairCountTwo_self` in
  `Papers/arxiv_2405_12321/ModifiedTripleSystem.lean`.
- **Formalized statement**: Matching Section 1 (line 92), for every row count $m \in \mathbb{N}$, the
  equilateral triangles of $T_m$ induce a modified triple system on
  $\mathcal{X} = \{1, \dots, \frac{m(m+1)}{2}\}$ with $r = a_2(m)$
  (`Papers.arxiv_2405_12321.instIsModifiedSteinerTripleTriangularLatticeBlocks`,
  `Papers.arxiv_2405_12321.exists_isModifiedSteinerTriple_iccOne_triangular`, and
  `Papers.arxiv_2405_12321.exists_isModifiedSteinerTriple_fin_triangular` in
  `Papers/arxiv_2405_12321/ModifiedTripleSystem.lean`).

## Source & Attribution

- **Title**: *Problems on the Triangular Lattice*
- **Authors**: Gaston A. Brouwer, Jonathan Joe, Abby A. Noble, Matt Noble (Department of
  Mathematics and Statistics, Middle Georgia State University)
- **Copyright**: Copyright © 2024 Gaston A. Brouwer, Jonathan Joe, Abby A. Noble, Matt Noble
  (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2405.12321v1 (`arXiv:2405.12321v1`, submitted May 20, 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The source preprint is provided without warranties of any kind, as
  set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of the CC BY 4.0
  legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2405.12321.lean` and
  `Papers/arxiv-2405.12321/*.lean`), together with this `README.md`, are an
  AI-generated formalization adapted from the source preprint, translating its mathematical
  definitions, lemmas, theorems, and proofs into Lean 4. No endorsement by, or affiliation with,
  the original authors or copyright holders is implied.

## Mathematical Scope & Foundations

Every definition, lemma, theorem, exact small-value determination, and upper-bound table entry in
Sections 1–4 of `arXiv:2405.12321v1` is formalized on Euclidean planar carriers
(`EuclideanSpace ℝ (Fin 2)` and `Affine.Triangle`) and proved unconditionally in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external or custom axioms:

1. **Planar triangular lattice and equilateral triangle enumeration (Section 1)**:
   - Embedding of $(i, j) \in \mathbb{Z} \times \mathbb{Z}$ as
     $(i + j/2,\, \frac{\sqrt{3}}{2} j) \in \mathbb{R}^2$, defining the finite $n$-row triangular
     lattice $T_n$ (`Papers.arxiv_2405_12321.triangularRowLattice`, $|T_n| = n(n + 1)/2$) and the
     infinite $n$-row stripe $S_n$ (`Papers.arxiv_2405_12321.triangularStripe`).
   - Euclidean equilateral $3$-element subsets (`Papers.arxiv_2405_12321.IsEquilateralTriple`), closed
     forms for the total equilateral triangle count $\alpha(n) = (n^4 + 2n^3 - n^2 - 2n)/24$
     (`Papers.arxiv_2405_12321.triangularEquilateralCount_eq`), the horizontal-bottom equilateral
     triangle count $\beta(n) = (n^3 - n)/6$
     (`Papers.arxiv_2405_12321.triangularHorizEquilateralCount_eq`), and the pair identity
     $\gamma(n) = \binom{|T_n|}{2} = 3\alpha(n)$
     (`Papers.arxiv_2405_12321.triangularPairCount_eq_three_mul_triangularEquilateralCount`).
   - Proper colorings forbidding monochromatic equilateral triangles and the chromatic numbers
     $f(n)$ of $T_n$ (`Papers.arxiv_2405_12321.triangularChromatic`, Question 1) and $g(n)$ of $S_n$
     (`Papers.arxiv_2405_12321.stripeChromatic`).

2. **Exact small values, computational upper bounds, and asymptotic bounds (Section 2)**:
   - Exact determinations $f(1) = 1$, $f(2) = 2$, $f(3) = 2$, $f(4) = 3$ (Theorem 2.1), and
     $f(5) = f(6) = f(7) = f(8) = 3$, along with verified proper colorings proving all twelve
     table upper bounds for $9 \le n \le 20$ ($f(9..11) \le 4$, $f(12..15) \le 5$,
     $f(16..17) \le 6$, $f(18..20) \le 7$).
   - Unboundedness $\lim_{n \to \infty} f(n) = \infty$ (Theorem 2.2,
     `Papers.arxiv_2405_12321.tendsto_triangularChromatic_atTop`) via van der Waerden's theorem
     (`Nat.isArithProgRamsey_vanDerWaerden`).
   - Middle-column coloring bound $f(n) \le \lfloor n/2 \rfloor + 1$, stripe decomposition bound
     $g(n) \le 2 f(n)$, a period-$4$ proper $4$-coloring of $S_6$ establishing $g(6) \le 4$,
     planar region separation for $m > \frac{4}{3} n$ (Lemma 2.3,
     `Papers.arxiv_2405_12321.not_equilateral_spanning_stripeRegions`), general $S_k$ stripe gluing
     $f(n) \le (8k + 1) + (\lfloor n/(2k) \rfloor + 1) g(k)$, existence of the limit
     $\lim_{n \to \infty} f(n)/n = \inf_{k \ge 1} f(k)/k \le g(k)/(2k)$, and the main asymptotic
     upper bound $\lim_{n \to \infty} f(n)/n \le 1/3$
     (`Papers.arxiv_2405_12321.asymptoticChromaticRatio_le_one_third`).

3. **Pair extension counts and $60^\circ$–$120^\circ$ rhombi (Section 3)**:
   - Partition of $\binom{|T_n|}{2}$ into $a_0(n), a_1(n), a_2(n)$ according to the number ($0, 1$,
     or $2$) of third vertices in $T_n$ completing a pair to an equilateral triangle, with $T_4$
     values $(9, 27, 9)$.
   - Bijection between pairs counted by $a_2(n)$ and Euclidean $60^\circ$–$120^\circ$ rhombi in
     $T_n$ (`Papers.arxiv_2405_12321.card_sixtyRhombiIn`), side-midpoint incidence for minimally
     contained rhombi in $T_k$ (Lemma 3.1,
     `Papers.arxiv_2405_12321.obtuse_mem_triangularSideMidpoints_of_minimal`), minimal-rhombus counts
     $m(k) = \frac{3}{2}(k - 1)$ for odd $k$ and $m(k) = 0$ for even $k$ (Lemma 3.2), closed-form
     polynomial formulas for $a_2(n)$ (Theorem 3.3) and $a_1(n)$ (Theorem 3.4), and equality
     $a_0(n) = a_2(n)$ for all $n$ (Theorem 3.5, `Papers.arxiv_2405_12321.pairCountZero_eq_pairCountTwo`).

4. **Modified Steiner triple systems (Section 4)**:
   - Definition of modified triple systems (`Papers.arxiv_2405_12321.IsModifiedSteinerTriple`) with $r$
     pairs in $0$ triples, $r$ pairs in $2$ triples, and all remaining pairs in $1$ triple;
     equivalence at $r = 0$ with Steiner triple systems (`IsSteinerTriple`); realization on
     $\{1, \dots, m(m + 1)/2\}$ with $r = a_2(m)$ from $T_m$; and existence at order $6$ with
     $r = 3$ contrasting with nonexistence of a Steiner triple system of order $6$ ($r = 0$).

Questions 2–5 in the paper (`f(9) = 4?`, whether $\exists k, f(k)/k < 1/3$ and the exact value of
$\lim_{n \to \infty} f(n)/n$, a bijective proof of $a_0(n) = a_2(n)$, and the general $(v, r)$
existence spectrum for modified triple systems) are open research questions posed by the authors and
are not assumed as hypotheses anywhere in the formalization.

## Module Overview

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2405.12321/Defs.lean` | Sections 1–3 | Planar embedding `triangularPoint`, $T_n$, $S_n$, Euclidean equilateral hyperedges, $\alpha(n), \beta(n), \gamma(n)$, proper colorings, $f(n)$ and $g(n)$ |
| `Papers/arxiv-2405.12321/SmallColorings.lean` | Section 2 | Exact values $f(1) = 1$, $f(2) = f(3) = 2$, $f(4..8) = 3$ (Theorem 2.1), and table upper bounds $f(9..20)$ |
| `Papers/arxiv-2405.12321/SeparationRegions.lean` | Section 2 | Planar $\pm 60^\circ$ rotations, equilateral third-vertex characterization, Lemma 2.3 stripe regions $R_1, R_2$ and threshold sharpness |
| `Papers/arxiv-2405.12321/Asymptotics.lean` | Section 2 | Theorem 2.2 ($\lim_{n \to \infty} f(n) = \infty$), $f(n) \le \lfloor n/2 \rfloor + 1$, $g(n) \le 2 f(n)$, $g(6) \le 4$, stripe gluing, and $\lim_{n \to \infty} f(n)/n \le 1/3$ |
| `Papers/arxiv-2405.12321/PairCounting.lean` | Section 3 | Pair counts $a_0(n), a_1(n), a_2(n)$, $60^\circ$–$120^\circ$ rhombi, Lemmas 3.1–3.2, and Theorems 3.3–3.5 ($a_0(n) = a_2(n)$) |
| `Papers/arxiv-2405.12321/ModifiedTripleSystem.lean` | Section 4 | Modified triple systems (`IsModifiedSteinerTriple`), equivalence with `IsSteinerTriple` at $r = 0$, $T_m$ realization, and Section 4 formalization note |
| `Papers/arxiv-2405.12321.lean` | All | Top-level umbrella re-exporting all modules |

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2405_12321'
```
