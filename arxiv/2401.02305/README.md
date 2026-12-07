# Formalization of *Using Schur Rings to Produce GRRs for Dihedral Groups.* (`arXiv:2401.02305v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All citations refer to the compiled LaTeX source `Paper1.tex` (`arXiv:2401.02305v2`). Every item below records a discrepancy where the stated inequality, parameter range, or table entry admits an explicit counterexample on genuine `DihedralGroup` / integer carriers under the paper's standing assumptions, together with the compiling Lean 4 counterexample and adjusted formulation.

### 1. Section 2 — `n = 7` Exception in Theorem 2.1 and Corollary 2.1

* **Source location**: `Paper1.tex:321–323` (Theorem 2.1), `Paper1.tex:332–334` (Corollary 2.1), and proof line `Paper1.tex:460`.
* **Note**: Theorem 2.1 assumes only that $n > 5$ is odd (and Corollary 2.1 assumes that the smallest prime factor of odd $n$ exceeds $5$). In the proof's analysis of $B_6^2$ (`Paper1.tex:460`), excluding coincidences $x(r - s) \equiv y(r - s) \pmod n$ with $x \in \{\pm 1, \pm 2, \pm 3\}$ and $y \in \{\pm 4, \pm 5, \pm 6\}$ requires $n > 7$ rather than $n > 5$ because $y - x = 7$ occurs for $(x, y) \in \{(-1, 6), (-2, 5), (-3, 4)\}$. Indeed, at $n = 7$, taking $(r, s, t) = (2, 3, 0)$ (which appears in the Section 3.3 table at `Paper1.tex:616`) satisfies $0 \le r, s, t < 7$, pairwise coprime differences modulo $7$, and $3 \cdot 2 - 2 \cdot 3 = 0$, yet the nontrivial affine automorphism $r(i) \mapsto r(2i)$, $sr(i) \mapsto sr(2i + 3)$ of `DihedralGroup 7` stabilizes $\{ab^2, ab^3, a\}$ while fixing $1$, so $\mathrm{Cay}(D_7, \{ab^2, ab^3, a\})$ is not a GRR of $D_7$.
* **Counterexample**: `Papers.arxiv_2401_02305.not_isGRR_mulCayley_dihedralTripleSet_seven_two_three_zero` (`Papers/arxiv-2401-02305/DihedralGRR.lean`).
* **Formalization**: Strengthen `5 < n` to `7 < n` in Theorem 2.1 (`isGRR_mulCayley_dihedralTripleSet_of_three_mul_sub_two_mul`) and add `n ≠ 7` in Corollary 2.1 (`isGRR_mulCayley_dihedralTripleSet_of_minFac_three_mul_sub_two_mul`, which remains valid for composite multiples of $7$ such as $n = 49$, proved in `isGRR_mulCayley_dihedralTripleSet_fortyNine_three_four_one`). Moreover, explicit nonnegative residue bounds `0 ≤ r, s, t` are added in Corollary 2.1 to match Section 3.2's standing positive-integer ordering convention (`Paper1.tex:562`) so distinctness below `n.minFac` ensures pairwise coprimality modulo $n$.

### 2. Section 2 — `n = 7` and `n = 13` Exceptions in Theorem 2.2 and Corollary 2.2

* **Source location**: `Paper1.tex:503–505` (Theorem 2.2) and `Paper1.tex:514–516` (Corollary 2.2).
* **Note**: Theorem 2.2 and Corollary 2.2 state `n > 5` (respectively `5 < n.minFac`) for the congruence $3r + s \equiv 4t \pmod n$. However, the squared sum $B_6 = \sum_{j \in \{\pm 1, \pm 3, \pm 4\}} b^{ju}$ satisfies $B_6^2 = \dots + 3(b^{2u} + b^{-2u}) + 4(b^{4u} + b^{-4u}) + \dots$, which admits level-set collisions at $n = 7$ and $n = 13$. Explicit counterexamples satisfy all stated hypotheses:
  1. At $n = 7$, $(r, s, t) = (1, 4, 0)$ satisfies $3 \cdot 1 + 4 = 7 \equiv 4 \cdot 0 \pmod 7$ with pairwise coprime differences, yet the affine automorphism $r(i) \mapsto r(-i)$, $sr(i) \mapsto sr(-i + 1)$ stabilizes $\{ab, ab^4, a\}$ while fixing $1$.
  2. At $n = 13$, $(r, s, t) = (0, 4, 1)$ satisfies $3 \cdot 0 + 4 = 4 \equiv 4 \cdot 1 \pmod{13}$ with pairwise coprime differences, yet the affine automorphism $r(i) \mapsto r(3i)$, $sr(i) \mapsto sr(3i + 1)$ cyclically permutes $\{a, ab^4, ab\}$ while fixing $1$.
* **Counterexamples**: `Papers.arxiv_2401_02305.not_isGRR_mulCayley_dihedralTripleSet_seven_one_four_zero` and `Papers.arxiv_2401_02305.not_isGRR_mulCayley_dihedralTripleSet_thirteen_zero_four_one` (`Papers/arxiv-2401-02305/DihedralGRR.lean`).
* **Formalization**: Add `n ≠ 7` and `n ≠ 13` (plus `0 ≤ r, s, t` in Corollary 2.2) in `isGRR_mulCayley_dihedralTripleSet_of_three_mul_add_eq_four_mul` and `isGRR_mulCayley_dihedralTripleSet_of_minFac_three_mul_add_eq_four_mul` (which still apply to $n = 11$ and composite multiples such as $n = 49$).

### 3. Section 3.2 — Half-Open Interval Hypotheses in Theorem 2.1 (Section 3.2) and Corollary 3.1

* **Source location**: `Paper1.tex:565–580` (Section 3.2, Theorem 2.1) and `Paper1.tex:586–588` (Corollary 3.1).
* **Note**:
  1. Theorem 2.1 (Section 3.2) assumes $\alpha r - \beta s \equiv \gamma t \pmod{p_1}$ and $\alpha r - \beta s \in [0, p_1]$ with no interval bound on $\gamma t$, deducing $x = 0$ in $\alpha r - \beta s = \gamma t + x p_1$. Both the upper endpoint $\alpha r - \beta s = p_1$ and unbounded $\gamma t \ge p_1$ allow $x \neq 0$:
     * At $p_1 = 11 < 13 = p_2$, $(\alpha, \beta, \gamma) = (3, 2, 1)$, and $(r, s, t) = (5, 2, 0)$, $3 \cdot 5 - 2 \cdot 2 = 11 \in [0, 11]$ and $11 \equiv 0 \pmod{11}$, yet $11 \not\equiv 0 \pmod{13}$.
     * Even with positive parameters in $(0, p_1)$ and $\alpha r - \beta s \in (0, p_1)$, taking $p_1 = 11 < 13 = p_2$, $(\alpha, \beta, \gamma) = (3, 2, 3)$, and $(r, s, t) = (6, 7, 5)$ gives $3 \cdot 6 - 2 \cdot 7 = 4 \equiv 3 \cdot 5 \pmod{11}$ while $4 \not\equiv 15 \pmod{13}$ (and similarly $3 \cdot 2 + 3 = 9 \equiv 4 \cdot 5 \pmod{11}$ while $9 \not\equiv 20 \pmod{13}$).
  2. Corollary 3.1 omits the residue bounds $0 \le r, s, t < p_1$, pairwise distinctness, and the strict inequality $0 \le 3r - 2s < p_1$ (subsequently referenced at `Paper1.tex:603`). Allowing the endpoint $3r - 2s = p_1$ at $(p_1, p_2) = (11, 17)$, $(r, s, t) = (9, 8, 0)$ yields a non-GRR $\mathrm{Cay}(D_{17}, \{ab^9, ab^8, a\})$, and omitting $0 \le 3r - 2s$ at $(p_1, p_2) = (11, 13)$, $(r, s, t) = (3, 9, 2)$ yields a non-GRR $\mathrm{Cay}(D_{13}, \{ab^3, ab^9, ab^2\})$.
* **Counterexamples**: `not_modEq_upper_endpoint_counterexample`, `not_modEq_pos_rhs_overflow_counterexample`, `not_modEq_three_mul_add_counterexample`, `not_isGRR_mulCayley_seventeen_endpoint`, and `not_isGRR_mulCayley_thirteen_unbounded` in `Papers.arxiv_2401_02305` (`Papers/arxiv-2401-02305/ModularInherit.lean`).
* **Formalization**: Require the half-open residue bounds $\alpha r - \beta s \in [0, m_1)$ and $\gamma t \in [0, m_1)$ in `Int.eq_of_modEq_of_mem_Ico` / `Int.modEq_of_modEq_of_mem_Ico`, and require $r, s, t \in [0, p_1)$ pairwise distinct with $3r - 2s \in [0, p_1)$ and $7 < p_2$ in `isGRR_mulCayley_dihedralTripleSet_of_prime_inherit`.

### 4. Section 3.3 — Row $p = 7$ Exception and Row $p = 67$ Typo in the Prime Table

* **Source location**: `Paper1.tex:603, 616, 631`.
* **Note**:
  1. Line 603 states that every row $(p, r, s, t)$ of the prime table yields a GRR of $D_p$ for the row's prime $p$ and all larger primes. Row 1 (`Paper1.tex:616`) lists $p = 7$, $(r, s, t) = (2, 3, 0)$, $\{ab^2, ab^3, a\}$; as noted in Item 1 above, $\mathrm{Cay}(D_7, \{ab^2, ab^3, a\})$ is **not** a GRR of $D_7$, though it **is** a GRR of $D_{p_2}$ for every prime $p_2 > 7$.
  2. Row $p = 67$ (`Paper1.tex:631`) prints $(r, s, t) = (22, 33, 0)$ in columns 2–4 (satisfying $3 \cdot 22 - 2 \cdot 33 = 0$), whereas column 5 prints `{ab^{22}, ab^{38}, a}` with `38` instead of `33`. No permutation of `(22, 38, 0)` satisfies $3r - 2s \equiv t \pmod{67}$ or $3r + s \equiv 4t \pmod{67}$.
* **Counterexamples**: `not_isGRR_mulCayley_dihedralTripleSet_seven_two_three_zero` (`DihedralGRR.lean`), `sixty_seven_table_row_modEq_and_typo_not_modEq`, and `not_modEq_of_perm_sixty_seven_typo` (`ModularInherit.lean`).
* **Formalization**: `isGRR_mulCayley_of_mem_sectionThreePrimeTable` proves the GRR property for every row `(p, r, s, t) ∈ sectionThreePrimeTable` and every prime $p_2 \ge p$ with $7 < p_2$, while `tableRowParams 67 = (22, 33, 0)` and `sectionThreePrimeTable` record the corrected triple `(67, 22, 33, 0)`.

### 5. Section 4 — `p = 13` Exception in the Infinite Family `{a, ab^3, ab^4}`

* **Source location**: `Paper1.tex:652` (Conclusion).
* **Note**: The conclusion claims that both $\{a, ab^2, ab^3\}$ and $\{a, ab^3, ab^4\}$ are connecting sets for GRRs of all $D_n$ where $n > 11$ is prime, citing Corollaries 2.1, 2.2, and 3.1. While $\{a, ab^2, ab^3\}$ indeed yields a GRR of $D_p$ for every prime $p > 7$ (hence all primes $p > 11$), for the prime $n = 13 > 11$ the set $\{a, ab^3, ab^4\}$ corresponds to $(r, s, t) = (4, 0, 3)$ solving $3r + s \equiv 4t \pmod{13}$ (the $p = 13$ exception to Corollary 2.2). In `DihedralGroup 13`, the affine automorphism $r(i) \mapsto r(3i)$, $sr(i) \mapsto sr(3i + 4)$ cyclically permutes $\{a, ab^4, ab^3\}$ while fixing $1$, so $\mathrm{Cay}(D_{13}, \{a, ab^3, ab^4\})$ is not a GRR of $D_{13}$.
* **Counterexample**: `Papers.arxiv_2401_02305.not_isGRR_mulCayley_dihedralTripleSet_thirteen_four_zero_three` (`Papers/arxiv-2401-02305/ModularInherit.lean`).
* **Formalization**: Prove `isGRR_mulCayley_dihedralTripleSet_two_three_zero_of_prime` for all primes $p > 7$ (`{a, ab^2, ab^3}`), prove `isGRR_mulCayley_dihedralTripleSet_four_zero_three_of_prime` for the sharp prime range $p > 13$ (`{a, ab^3, ab^4}`), and also verify $p = 11$ separately (`isGRR_mulCayley_dihedralTripleSet_eleven_four_zero_three`).

## Source & Attribution

- **Title**: *Using Schur Rings to Produce GRRs for Dihedral Groups.*
- **Author(s)**: Jonathan Ebejer, Josef Lauri (University of Malta)
- **Copyright**: Copyright © 2024 Jonathan Ebejer, Josef Lauri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.02305 (`arXiv:2401.02305v2`); arXiv math.CO
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2401.02305v2`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, propositions, theorems, corollaries, concrete examples, and figure calculations in Sections 1–4 of `arXiv:2401.02305v2` (`Paper1.tex`, lines 1–838) are formalized **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with **zero** `sorry`, **zero** custom axioms, and **zero** external megatheorems.

Where the preprint's statements omit boundary hypotheses or contain small-$n$ exceptions (`n = 7` in Theorem 2.1, Corollary 2.1, and row 1 of the Section 3.3 table; `n = 7, 13` in Theorem 2.2, Corollary 2.2, and the Section 4 claim for `{a, ab^3, ab^4}`; half-open bounds in Theorem 2.1 of Section 3.2 and Corollary 3.1; and the `p = 67` column-5 typo in Section 3.3), the formalization proves the sharp amended theorem alongside explicit compiling counterexamples documented in `## Formalization Notes`.

All paper-specific declarations live strictly inside `namespace Papers.arxiv_2401_02305` and are built on shared canonical carriers and Schur-ring foundations in `Mathlib`, `TauCeti`, and `PaperLib/`.

## Module Map

| Module | Coverage in `arXiv:2401.02305v2` | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv-2401-02305.lean` | Root paper export | Imports `Foundations`, `DihedralGRR`, `ModularInherit` |
| `Papers/arxiv-2401-02305/Foundations.lean` | Section 1: GRRs, Cayley graphs, Schur rings, structure constants, $\mathbb{Z}_8$ colour graph (Figs. 1–2), automorphism correspondence (Thms. 1.5.1–1.5.2), Schur–Wielandt principle, $D_7$ GRR example, Observation 1 | `exists_iso_mulCayley_cubic_of_isGRR`, `basicElements_ofMulAutSubgroup`, `basicElements_conjClasses`, `exists_basicSets_partition_of_simpleQuantity_mem`, `cyclicEightSchurRing`, `structConst_cyclicEightB2_cyclicEightB3_cyclicEightB1`, `structConst_cyclicEightB2_cyclicEightB1_cyclicEightB4`, `existsUnique_nonid_basicCayley_adj_cyclicEight`, `dihedralSevenConnSet`, `isTrivial_ofSet_dihedralSevenConnSet`, `isGRR_mulCayley_dihedralSevenConnSet` |
| `Papers/arxiv-2401-02305/DihedralGRR.lean` | Section 2: Lemma 2.1, Lemma 2.2, Theorem 2.1, Corollary 2.1, Theorem 2.2, Corollary 2.2, sharp $n = 7, 13$ counterexamples, $D_{11}$ & $D_{49}$ witnesses | `pair_pow_mem_basicElements_of_coprime`, `dihedralTripleSet`, `isTrivial_ofSet_dihedralTripleSet_of_natAbs_coprime`, `isGRR_mulCayley_dihedralTripleSet_of_three_mul_sub_two_mul`, `isGRR_mulCayley_dihedralTripleSet_of_minFac_three_mul_sub_two_mul`, `isGRR_mulCayley_dihedralTripleSet_of_three_mul_add_eq_four_mul`, `isGRR_mulCayley_dihedralTripleSet_of_minFac_three_mul_add_eq_four_mul`, `not_isGRR_mulCayley_dihedralTripleSet_seven_two_three_zero`, `not_isGRR_mulCayley_dihedralTripleSet_seven_one_four_zero`, `not_isGRR_mulCayley_dihedralTripleSet_thirteen_zero_four_one` |
| `Papers/arxiv-2401-02305/ModularInherit.lean` | Sections 3–4: Theorem 2.1 (Section 3.2), Corollary 3.1, boundary counterexamples, Figs. 3–4 ($D_{11}$ & $D_{13}$), Section 3.3 prime table ($7 \le p < 100$) & $p = 67$ typo, Section 4 prime families $\{a, ab^2, ab^3\}$ & $\{a, ab^3, ab^4\}$ | `Int.eq_of_modEq_of_mem_Ico`, `Int.modEq_of_modEq_of_mem_Ico`, `isGRR_mulCayley_dihedralTripleSet_of_prime_inherit`, `isGRR_mulCayley_dihedralTripleSet_thirteen_three_four_one`, `tableRowParams`, `sectionThreePrimeTable`, `isGRR_mulCayley_of_mem_sectionThreePrimeTable`, `not_modEq_of_perm_sixty_seven_typo`, `isGRR_mulCayley_dihedralTripleSet_two_three_zero_of_prime`, `isGRR_mulCayley_dihedralTripleSet_four_zero_three_of_prime`, `not_isGRR_mulCayley_dihedralTripleSet_thirteen_four_zero_three` |

Supporting paper-independent mathematical foundations promoted to `PaperLib/`:

* `PaperLib/Combinatorics/SimpleGraph/GraphicalRegularRep.lean`: `SimpleGraph.IsGRR`, Sabidussi's characterization (`SimpleGraph.IsGRR.exists_iso_mulCayley`), abelian exponent-two obstruction, connectedness of GRRs, and cubic Cayley connecting-set dichotomy (`SimpleGraph.cubic_mulCayley_genSet_dichotomy`).
* `PaperLib/Algebra/SchurRing/Basic.lean`: `SchurRing`, `simpleQuantity`, `structConst`, `levelSet_mem` (Schur–Wielandt principle), complete lattice structure, `ofMulAutSubgroup`, and `conjClasses`.
* `PaperLib/Algebra/SchurRing/CayleyAut.lean`: `basicCayleyDigraph`, `cayleyDigraphAut`, `cayleySimpleGraphAut`, `autGroup`, `cayleySimpleGraphAut_eq_autGroup_ofSet`, and `isGRR_mulCayley_of_isTrivial_ofSet`.
