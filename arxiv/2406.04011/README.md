# `arxiv-2406.04011` — Formalization Overview

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Béla Bajnok, *"The spanning number and the independence number of a subset of an abelian group"* (`arXiv:2406.04011v1`).

## Source & Attribution

- **Title**: *The spanning number and the independence number of a subset of an abelian group*
- **Author(s)**: Bela Bajnok
- **Copyright**: Copyright © 2024 Bela Bajnok (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.04011 (`arXiv:2406.04011v1`, dated 2024-06-06); Number Theory, Chudnovsky, Chudnovsky, Nathanson (editors), Springer--Verlag (2004), pp. 1--16
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, propositions, theorems, corollaries, examples, non-monotonicity witnesses, and the closing $S^9$ spherical $3$-design classification from `main.tex` are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), stated directly on canonical shared carriers (`ZMod n`, finite `AddCommGroup`, `Quadrature.UnitSphere`, `Quadrature.IsSphericalDesign`, `MvPolynomial.harmonicSubmodule`, `Finset.IsKLFree`).

Two minor statement discrepancies in `arXiv:2406.04011v1` (Theorem 17 for $t \in \{2, 3\}$ without distinctness of residues modulo $n$, and Corollary 18(3)(b) with $a_i = 2i + 1$ instead of $a_i = 2i - 1$) are documented with compiling counterexamples and repaired statements in [Formalization Notes](#formalization-notes). Illustrative computer-generated small-$n$ value displays (Equations (3), (4), (9), (10), (11)) are accompanied by the paper's general cyclic regime theorems, all bold-faced extremal perfect/tight families, and explicit non-monotonicity witnesses (`not_monotone_maxIndependentSize_zmod_three`, `maxIndependentSize_zmod_19_five`).

## Module-to-Section Map

| Module | Paper Section(s) | Key Formalized Results |
| :--- | :--- | :--- |
| [`../arxiv-2406.04011.lean`](Papers/arxiv_2406_04011/) | Full paper | Top-level re-export umbrella for all eight modules |
| [`Spanning.lean`](Papers/arxiv_2406_04011/Spanning.lean) | Section 2 (Definition 1–Proposition 5) | `IsSpanning`, `spanningNumber`, `minSpanningSize`, `p(G, 1)`, Delannoy bound `delannoyBound` (Theorem 2), cyclic bounds (Proposition 3), `IsPerfectSpanning` (Definition 4, Proposition 5, `{1, 2s+1}`) |
| [`Independence.lean`](Papers/arxiv_2406_04011/Independence.lean) | Section 3 (Definition 6–Proposition 7) | `IsIndependent`, `independenceNumber`, `maxIndependentSize`, multiset-sum equivalence, `q(G, 0)`, `q(G, 1)`, `q(G, 2)`, elementary abelian $2$-group bounds |
| [`ThreeIndependent.lean`](Papers/arxiv_2406_04011/ThreeIndependent.lean) | Section 3 ($t = 3$: Theorem 8, Equation (8), Theorem 9) | Sum-free reduction, `fiveModSixSet`, exact formula `maxIndependentSize_zmod_three` for $q(\mathbb{Z}_n, 3)$, elementary abelian $p$-group equivalence, general bounds $n/9 \le q(G, 3) \le n/4$ |
| [`TightIndependence.lean`](Papers/arxiv_2406_04011/TightIndependence.lean) | Section 3 (Theorem 10–Theorem 14) & Section 1 (Examples 1 and 3) | `indepBound` (Theorem 10), cyclic regimes (Proposition 11), `IsTightIndependent` (Definition 12, Proposition 13), even-$t$ duality (Theorem 14, `spanning_independence_even_thm`), `q(ZMod 19, 5) = 1`, Section 1 Example 1 optimality/uniqueness, Section 1 Example 3 |
| [`SphericalDesignBounds.lean`](Papers/arxiv_2406_04011/SphericalDesignBounds.lean) | Section 4 (Definition 15–Proposition 16) & low-size obstructions | `IsSphericalDesignSet`, harmonic characterization, DGS bound `dgsBound` (Equation (13)), circle designs (Proposition 16), odd $3$-design obstructions on $S^9$ ($n = 21$) and $S^{10}, S^{11}$ ($n = 25$) |
| [`SphereNineObstruction.lean`](Papers/arxiv_2406_04011/SphereNineObstruction.lean) | Section 1 Example 2 / Section 4 ($S^9$, $n = 23$) | Nonexistence of a $23$-point spherical $3$-design on $S^9$ (`no_three_design_s9_twenty_three`, `no_three_designSet_s9_twenty_three`) |
| [`TorusDesigns.lean`](Papers/arxiv_2406_04011/TorusDesigns.lean) | Section 4 (Equation (15), Theorem 17, Corollary 18) | Torus designs `torusDesignSet`, repaired Theorem 17 and Corollary 18, and compiling counterexamples |
| [`SphericalDesigns.lean`](Papers/arxiv_2406_04011/SphericalDesigns.lean) | Section 1 Example 2 & Section 4 ($S^9$ classification) | $25$-point $3$-design `ex2Set`, optimality for $t > 3$ and $d > 9$, odd $n \ge 27$ constructions (`s9OddDesignSet`), complete classification `exists_three_design_s9_iff` and `ex2_min_odd_s9` |

## Formalization Notes

Formalization of Béla Bajnok, *"The spanning number and the independence number of a subset of an
abelian group"* (`arXiv:2406.04011v1`, dated 2024-06-06; published in *Number Theory*,
Chudnovsky–Chudnovsky–Nathanson eds., Springer–Verlag, 2004, pp. 1–16) surfaced two minor
statement discrepancies in the compiled source `main.tex`, proved
under standard Lean axioms. Both discrepancies are documented below with compiling Lean
counterexamples and repaired statements in
[`Papers/arxiv-2406.04011/TorusDesigns.lean`](Papers/arxiv_2406_04011/TorusDesigns.lean).

---

### 1. Theorem 17 (`main.tex:541–545`) Requires Pairwise Distinctness Modulo $n$ for $t \in \{2, 3\}$

* **Source location**: `main.tex:541–545` (Theorem 17), using the torus point configuration `X_n(A)` from Equation (15) (`main.tex:536–537`), within `arXiv:2406.04011v1`.
* **Discrepancy**: For odd $d$ and $m = (d + 1)/2$, `main.tex:536–543` fixes integers $a_1, \dots, a_m$ (not required to be distinct, as used explicitly in Corollary 18(1)(b) at `main.tex:560, 585` with $a_i = 1$ for $1 \le i \le m$), sets $A := \{a_1, \dots, a_m\}$, and forms the $m$-plane torus configuration $X_n(A) \subset S^d$. Theorem 17 states that if $t \le 3$ and $A$ is $t$-independent in $\mathbb{Z}_n$, then $X_n(A)$ is a spherical $t$-design on $S^d$. Without the additional condition that $a_1, \dots, a_m$ are pairwise distinct modulo $n$ (equivalently $|A| = m$ in $\mathbb{Z}_n$), repeated residues modulo $n$ create identical coordinate pairs across distinct planes, causing degree-$2$ cross-plane polynomials to fail when $t \in \{2, 3\}$. (For $t = 1$, no distinctness hypothesis is needed.)
* **Counterexamples** (`Papers.arxiv_2406_04011.erratum_connect_counterexample` and `Papers.arxiv_2406_04011.erratum_connect_injective_int_counterexample`): Take $d = 3$ ($m = 2$), $n = 5$, $t = 2$, and either $a = (1, 1)$ or the pairwise distinct integer tuple $a = (1, 6)$. In both cases the image modulo $5$ is $A = \{1\} \subseteq \mathbb{Z}_5$, which is $2$-independent in $\mathbb{Z}_5$ (satisfying all stated hypotheses of Theorem 17), yet $(X_0 - X_2)^2$ vanishes identically on $X_5(a)$ while having sphere integral $1/2$ on $S^3$. Thus neither the indexed family nor the point set $X_5(a)$ is a spherical $2$-design.
* **Repaired statements**:
  * [`Papers.arxiv_2406_04011.isSphericalDesign_torusDesignPoint_one`](Papers/arxiv_2406_04011/TorusDesigns.lean): at $t = 1$, `1`-independence of the image $\{a_1, \dots, a_m\} \subset \mathbb{Z}_n$ suffices without distinctness.
  * [`Papers.arxiv_2406_04011.isSphericalDesign_torusDesignPoint_of_le_three`](Papers/arxiv_2406_04011/TorusDesigns.lean) and [`Papers.arxiv_2406_04011.isSphericalDesignSet_torusDesignSet_of_le_three`](Papers/arxiv_2406_04011/TorusDesigns.lean): for $1 \le t \le 3$, adding `2 ≤ t → Function.Injective (fun i ↦ (a i : ZMod n))` restores the full theorem for both indexed families and finite subsets.

---

### 2. Corollary 18(3)(b) (`main.tex:578`) Index Shift `a_i = 2i + 1` vs `a_i = 2i - 1`

* **Source location**: `main.tex:578` (Corollary 18, item 3(b)), within `arXiv:2406.04011v1`.
* **Discrepancy**: For odd $d$ ($m = (d + 1)/2$) and either even $n \ge 2d + 2$ or odd $n \ge 3d + 3$, item 3(b) defines $a_i = 2i + 1$ for $1 \le i \le m$, whereas the intended odd sequence from $1$ is $a_i = 2i - 1$ for $1 \le i \le m$ (i.e. $\{1, 3, \dots, 2m - 1\}$). Because $a_m = 2m + 1 = d + 2$ exceeds $n/4$ at the sharp even threshold $n = 2d + 2$ (and exceeds $n/6$ at the sharp odd threshold $n = 3d + 3$), $a_i = 2i + 1$ fails to be $3$-independent and fails to yield a spherical $3$-design in both parity regimes. Note that in the proof (`main.tex:585`) and in Proposition 13 item 3 (`main.tex:430`), the paper writes $\{1, 3, \dots, 2m - 1\}$.
* **Counterexamples**:
  * **Even $n$** (`Papers.arxiv_2406_04011.erratum_cor18_even_counterexample`): Take $d = 3$ ($m = 2$) and $n = 8 = 2d + 2$. Under $a_i = 2i + 1$, $a = (3, 5)$ satisfies $3 + 5 \equiv 0 \pmod 8$, and the quadratic polynomial $(X_0 - X_2)^2$ vanishes at every point of $X_8(3, 5)$ while integrating to $1/2$ on $S^3$.
  * **Odd $n$** (`Papers.arxiv_2406_04011.erratum_cor18_odd_counterexample`): Take $d = 3$ ($m = 2$) and $n = 13 \ge 3d + 3 = 12$. Under $a_i = 2i + 1$, $a = (3, 5)$ satisfies $3 + 5 + 5 \equiv 0 \pmod{13}$, and the cubic polynomial $X_0(X_2^2 - X_3^2) - X_1(2 X_2 X_3)$ takes the constant positive value $2^{-3/2}$ on all $13$ points of $X_{13}(3, 5)$ while integrating to $0$ on $S^3$.
* **Repaired statements**:
  * [`Papers.arxiv_2406_04011.isSphericalDesign_torus_three_even`](Papers/arxiv_2406_04011/TorusDesigns.lean) and [`Papers.arxiv_2406_04011.isSphericalDesign_torus_three_odd`](Papers/arxiv_2406_04011/TorusDesigns.lean) use $a_i = 2i - 1$ for $1 \le i \le m$ (0-indexed `2 * i.1 + 1`), establishing the $3$-design property, injectivity, and cardinality $n$.
