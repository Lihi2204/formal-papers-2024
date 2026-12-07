# A Closed Formula for Linear Recurrences with Constant Coefficients (`arXiv:2408.12660`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: `arXiv:2408.12660` (`2025-09-01` revision, `MAIN_recurrence_relations_SMALL_2024_04.tex`).

---

### 1. Nonzero Constant-Term Condition in Theorem 1.1 (`MAIN_recurrence_relations_SMALL_2024_04.tex`, lines 133–148)

- **Source statement (`arXiv:2408.12660`, `2025-09-01` revision)**: Theorem 1.1 defines $\{c_n\} \subseteq \mathbb{C}$ by $c_n = a_1 c_{n-1} + \dots + a_j c_{n-j}$ with $c_0, \dots, c_{j-1} \in \mathbb{C}$, defines $s_{r,k,h} = \sum_{\ell \ge j - k} \binom{k+\ell}{h} a_\ell r^{-k-\ell}$ and $N_r = (-1)^{m_r - 1} (\sum_{\ell \ge m_r} \binom{\ell}{m_r} a_\ell r^{-\ell})^{-1}$ for each root $r$ of $p(z) = z^j - a_1 z^{j-1} - \dots - a_j$, and asserts that for all $n \ge 0$,
  $$c_n = \sum_r \sum_{i=1}^{m_r} \kappa_{r,i} n^{m_r - i} r^n.$$
- **Note**: Standard treatments of the generalized Binet expansion for all $n \ge 0$ (including Flajolet and Sedgewick, *Analytic Combinatorics*, Theorem IV.9, cited on line 131) assume $a_j \ne 0$ (equivalently $p(0) = -a_j \ne 0$ for $j \ge 1$, i.e., `E.charPoly.coeff 0 ≠ 0`) so that $0$ is not a characteristic root:
  1. When $a_j = 0$ and $j \ge 1$, $r = 0$ is a root of $p(z)$, so $r^{-k-\ell}$ and $r^{-\ell}$ involve negative powers of $0$.
  2. More fundamentally, when $0$ has multiplicity $m_0 \ge 2$ as a root of $p(z)$, initial values $c_n$ for $1 \le n < m_0$ need not admit *any* exponential-polynomial representation $\sum_r P_r(n) r^n$ valid for all $n \ge 0$, because $0^n = 0$ for every $n \ge 1$.
- **Lean counterexample & adjusted formulation (`Papers/arxiv_2408_12660/MainTheorem.lean`)**:
  - `Papers.arxiv_2408_12660.errata_zero_coeff_counterexample` exhibits the order-$2$ recurrence $c_n = 0 \cdot c_{n-1} + 0 \cdot c_{n-2}$ ($p(z) = z^2$) with $c_0 = 0, c_1 = 1$ ($c_n = 0$ for $n \ge 2$), proving that `0 < E.order` and `E.IsSolution c` hold, yet no polynomials $P_r \in \mathbb{C}[X]$ satisfy $c_n = \sum_r P_r(n) r^n$ for all $n \ge 0$, and the closed sum evaluates to $0 \ne 1 = c_1$ at $n = 1$.
  - `Papers.arxiv_2408_12660.main_theorem` states Theorem 1.1 for all $n \in \mathbb{N}$ under `E.charPoly.coeff 0 ≠ 0` (and `main_theorem_of_paperCoeff_ne_zero` under `0 < E.order` and `paperCoeff E E.order ≠ 0`).
  - `Papers.arxiv_2408_12660.binet_closed_formula_ge_rootMultiplicity_zero` proves the sharp unconditional generalization without assuming $a_j \ne 0$: summing over the nonzero characteristic roots `E.charPoly.roots.toFinset.erase 0`, the exact formula holds for all $n \ge \mathrm{mult}_0(E.\mathrm{charPoly})$.

---

### 2. Minor Proof & Typographical Notes (Non-Statement)

The statements of Lemma 2.2 (up to dummy-variable naming), Lemma 2.3, Proposition 2.4, and Lemma 2.5 require no extra hypotheses beyond natural formal power series typing. The following minor typographical slips in the paper's displays and proofs are handled cleanly in the formalization:

1. **Generating-function exponent typo in Lemma 2.2 (`lines 203, 329`)**: Equation (203) (repeated at (329)) writes $\sum_{n \ge 0} F_n^{(a_1,\dots,a_j)} z^k$ on the left-hand side instead of $\sum_{n \ge 0} F_n^{(a_1,\dots,a_j)} z^n$ (as written with index $k$ in the proof on lines 210 and 217). Formalized as formal power series `PowerSeries.mk (nacciSeq E)` in `denomPoly_mul_mk_nacciSeq` and `mk_nacciSeq_eq_X_pow_mul_inv` (`GeneratingFunctions.lean`).
2. **Missing factor $a_\ell$ on `line 333`**: In the proof of Lemma 2.3, the final equality of display (333) writes $\sum_{\ell \ge b} F_{n+j-1+b-a-\ell}^{(a_1,\dots,a_j)}$, omitting $a_\ell$ (which is present in the matrix display on lines 310–316 and in (340)). Formalized with `paperCoeff E ℓ` intact in `companionQ_pow_apply_eq_sum_nacciSeq` (`GeneratingFunctions.lean`).
3. **Scaling and polynomial orientation in the proof of Lemma 2.5 (`lines 385–397`)**: Reindexing $k' = k - (j - \ell)$ in display (385) produces an extra factor $r_1^j$ (`r₁ ^ E.order`), and the recurrence relation $\sum_{\ell=1}^j a_\ell b_\ell = 0$ corresponds to the reciprocal annihilation of $b_\ell$ by $p(z) = z^j - a_1 z^{j-1} - \dots - a_j$ as a formal power series multiplier (`(E.charPoly : K⟦X⟧) * PowerSeries.mk b`) rather than $z^j p(1/z)$. Both are accounted for in `zeroing_lemma` (`ZeroingLemma.lean`).
4. **Characteristic vs. denominator polynomial symbol in the proof of Theorem 1.1 (`lines 414–424`)**: Lines 414–424 reuse $p(z)$ to denote the denominator polynomial $1 - a_1 z - \dots - a_j z^j = z^j p_{\mathrm{char}}(1/z)$ from Proposition 2.4 (whose root is $r^{-1}$ rather than $r$). `GeneratingFunctions.lean` and `KappaRecurrence.lean` distinguish `E.charPoly` and `E.denomPoly` explicitly.

## Source & Attribution

- **Title**: *A closed formula for linear recurrences with constant coefficients*
- **Author(s)**: Glenn Bruda, Bruce Fang, Pico Gilman, Raul Marquez, Steven J. Miller, Beni Prapashtica, Daeyoung Son, Saad Waheed, Janine Wang
- **Copyright**: Copyright © 2025 Glenn Bruda, Bruce Fang, Pico Gilman, Raul Marquez, Steven J. Miller, Beni Prapashtica, Daeyoung Son, Saad Waheed, Janine Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.12660v3 (`arXiv:2408.12660v3`, `2025-09-01` revision; arXiv math.CO, `MAIN_recurrence_relations_SMALL_2024_04.tex`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Status

All definitions, lemmas, propositions, theorems, and worked examples of `arXiv:2408.12660` (`2025-09-01` revision) are formalized inside `namespace Papers.arxiv_2408_12660` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom or external megatheorem axioms:

- **Main Closed-Form Binet Theorem (`MainTheorem.lean`)**:
  - `main_theorem` (Theorem 1.1): proves $c_n = \sum_r \sum_{i=1}^{m_r} \kappa_{r,i} n^{m_r - i} r^n$ for every solution $c : \mathbb{N} \to \mathbb{C}$ of a linear recurrence `E : LinearRecurrence ℂ` satisfying `E.charPoly.coeff 0 ≠ 0` (equivalently $a_j \ne 0$ when $j = \text{order}(E) \ge 1$, ensuring $0$ is not a characteristic root; see `## Formalization Notes` and `errata_zero_coeff_counterexample`).
  - `binetPoly`, `eq_sum_binetPoly_eval_mul_pow`, and `eq_binetPoly_of_sum_eval_mul_pow`: formalize the characteristic-root polynomial $p_r^{\mathbf{u}}(X)$ (Definition 2.6), its Binet expansion $c_n = \sum_r p_r^{\mathbf{u}}(n) r^n$, and its uniqueness.
  - `binet_closed_formula_ge_rootMultiplicity_zero` and `binet_closed_formula_of_splits`: generalize Theorem 1.1 to any characteristic-zero field $K$ over which `E.charPoly` splits, holding for all $n \ge \mathrm{mult}_0(E.\mathrm{charPoly})$ even when $a_j = 0$ (summing over nonzero characteristic roots).
- **Generating Functions & Companion Matrix (`GeneratingFunctions.lean`)**:
  - `denomPoly_mul_mk_nacciSeq` and `mk_nacciSeq_eq_X_pow_mul_inv` (Lemma 2.2): closed rational generating function of the $(a_1, \dots, a_j)$-nacci sequence `nacciSeq E` (Definition 2.1).
  - `companionQ_pow_generatingFunction` and `companionQ_pow_apply_eq_sum_nacciSeq`: Chen–Louck generating function for powers of `companionQ E` and expansion of $(Q(a_1,\dots,a_j)^n)_{a,b}$ in terms of `nacciSeq E`.
  - `sol_eq_sum_nacciSeq` (Lemma 2.3) and `denomPoly_mul_mk_eq_paperGFNum` / `mk_eq_paperGFNum_mul_inv` (Proposition 2.4).
- **Zeroing Lemma & Algebraic Pole Extraction (`ZeroingLemma.lean`, `KappaCombinatorics.lean`, `KappaRecurrence.lean`)**:
  - `zeroing_lemma` (Lemma 2.5): orthogonality identity $\sum_{k=0}^{j-1} k^{M_1} r_1^k s_{r_2, k, M_2} = 0$ for distinct nonzero characteristic roots $r_1 \ne r_2$.
  - `coeff_eval_mul_pow_recurrence` and `closedKappa_eq_closedKappaRec`: algebraic derivation of the $\kappa_{r,i}$ recurrence (Eq. (39)) via Hasse derivatives (`Polynomial.hasseDeriv`) and equivalence with the subset-sum formula (Eq. (2)).
- **Worked Applications (`Applications.lean`)**:
  - `main_theorem_simple_roots` and `closedKappa_one`: simplification for simple roots and leading coefficients $i = 1$.
  - `jNacci_closed_formula`: separability of $X^j - X^{j-1} - \dots - 1$ for $j \ge 2$ and closed formula $F(n, j) = \sum_r \frac{r^{n+1}(1 - r^{-j})}{r^{j+1} - j}$.
  - `ahlgrenSeq_closed_formula` and `ahlgrenSeq_trig_formula`: closed and trigonometric formulas for the Ramanujan/Ahlgren $F_6(q^2)$ congruence-mod-12 sequence ($c_n = 3n + 1 + \sin(\pi n / 2) - \cos(\pi n / 2)$).
  - `pentagonalSeq_closed_formula`, `genPentagonalOrder_bijective`, `pentagonalSeq_eq_pentagonal`, `range_pentagonal_genPentagonalOrder`, and `pentagonal_genPentagonalOrder_strictMono`: closed formula and strictly increasing bijective enumeration of Mathlib's generalized pentagonal numbers `pentagonal` (note: the motivational classical Euler pentagonal number $q$-series identity mentioned in prose on line 176 is background context and not re-proved here).

## Section-to-Module Map

| Source section | Lean module | Key declarations |
|:--- |:--- |:--- |
| §1 Definitions & §2 Definition 2.1, `p_r^u`, Eq. (39) | `Papers/arxiv_2408_12660/Defs.lean` | `paperCoeff`, `nacciSeq`, `companionQ`, `rootCoeffS`, `normFactorN`, `kappaSubsets`, `closedKappa`, `binetPoly`, `closedKappaRec` |
| §2 Lemma 2.2, Lemma 2.3, Proposition 2.4 | `Papers/arxiv_2408_12660/GeneratingFunctions.lean` | `denomPoly_mul_mk_nacciSeq`, `mk_nacciSeq_eq_X_pow_mul_inv`, `companionQ_pow_generatingFunction`, `companionQ_pow_apply_eq_sum_nacciSeq`, `sol_eq_sum_nacciSeq`, `paperGFNum`, `denomPoly_mul_mk_eq_paperGFNum`, `mk_eq_paperGFNum_mul_inv` |
| §2 Lemma 2.5 | `Papers/arxiv_2408_12660/ZeroingLemma.lean` | `one_sub_X_pow_mul_mk_pow_is_poly`, `one_sub_X_pow_mul_mk_choose_is_poly`, `zeroingAuxSeq`, `zeroing_lemma` |
| §1 Eq. (3) & §2 Eq. (40) = Eq. (39) | `Papers/arxiv_2408_12660/KappaCombinatorics.lean` | `kappaSubsets_succ`, `closedKappa_one`, `closedKappa_succ`, `closedKappa_eq_closedKappaRec` |
| §2 Proof of Eq. (39) (lines 406–444) | `Papers/arxiv_2408_12660/KappaRecurrence.lean` | `denomPoly_eq_one_sub_C_mul_X_pow_mul`, `normFactorN_mul_denomPoly_factor_eval_inv`, `coeff_eval_mul_pow_recurrence` |
| §1 Theorem 1.1, `p_r^u` uniqueness & zero-root generalization | `Papers/arxiv_2408_12660/MainTheorem.lean` | `main_theorem`, `main_theorem_of_paperCoeff_ne_zero`, `eq_sum_binetPoly_eval_mul_pow`, `eq_binetPoly_of_sum_eval_mul_pow`, `binet_closed_formula_of_splits`, `binet_closed_formula_ge_rootMultiplicity_zero`, `errata_zero_coeff_counterexample` |
| §1 Applications (`j`-nacci, Ahlgren $F_6(q^2)$, pentagonal) | `Papers/arxiv_2408_12660/Applications.lean` | `main_theorem_simple_roots`, `jNacci_closed_formula`, `ahlgrenSeq_closed_formula`, `ahlgrenSeq_trig_formula`, `pentagonalSeq_closed_formula`, `genPentagonalOrder_bijective`, `pentagonalSeq_eq_pentagonal`, `range_pentagonal_genPentagonalOrder`, `pentagonal_genPentagonalOrder_strictMono` |
| Umbrella export | `Papers/arxiv-2408.12660.lean` | Re-exports all seven modules |
