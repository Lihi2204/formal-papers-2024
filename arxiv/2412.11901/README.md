# Formalization of `arxiv-2412.11901`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Title**: *The Frankl-Pach upper bound is not tight for any uniformity*  
**Authors**: Gennian Ge, Zixiang Xu, Chi Hoi Yip, Shengtong Zhang, and Xiaochen Zhao  
**Source**: `JCTA_RevisionV1.tex` (arXiv:2412.11901v2)  
**Umbrella module**: `Papers.arxiv_2412_11901` (`Papers/arxiv_2412_11901.lean`)

## Formalization Notes

These notes record two minor edge-case side conditions made explicit during formalization of
`JCTA_RevisionV1.tex` (*The Frankl-Pach upper bound is not tight for any uniformity*, Gennian Ge,
Zixiang Xu, Chi Hoi Yip, Shengtong Zhang, and Xiaochen Zhao), together with two representation
conventions. None of these adjustments affect Theorem 1.4 (`JCTA_RevisionV1.tex`, lines 157–159),
which holds without any additional hypothesis — and in fact extends from $d \ge 2$ to all $d \ge 1$.

---

### Note 1 — Boundary Guard on $\alpha \in \mathbb{R}^+$ in Theorem 3.2 (Lovász Kruskal–Katona)

1. **Source location**: `JCTA_RevisionV1.tex`, lines 266–269 (Theorem 3.2):
   > *"For any $\alpha \in \mathbb{R}^+$, if $\mathcal{G}$ is a $(d + 1)$-uniform set family with
   > $|\mathcal{G}| = \binom{\alpha}{d + 1}$, then
   > $|\partial_d \mathcal{G}| \ge \binom{\alpha}{d} = |\mathcal{G}| \cdot \frac{d + 1}{\alpha - d}$."*
2. **Edge case**: Quantifying over all $\alpha \in \mathbb{R}^+$ without requiring $\alpha > d$
   (or $\mathcal{G} \neq \emptyset$) allows taking the empty $(d + 1)$-uniform family
   $\mathcal{G} = \emptyset$ and any integer $\alpha \in \{1, \dots, d\} \subseteq \mathbb{R}^+$. In
   particular, at $d = 2$, $\alpha = 2 \in \mathbb{R}^+$, and $\mathcal{G} = \emptyset$ on $[3]$:
   - $\mathcal{G}$ is vacuously $3$-uniform and $|\mathcal{G}| = 0 = \binom{2}{3}$;
   - $|\partial_2 \mathcal{G}| = 0 < 1 = \binom{2}{2}$, falsifying $|\partial_d \mathcal{G}| \ge \binom{\alpha}{d}$;
   - $\alpha - d = 2 - 2 = 0$, making the fraction $\frac{d + 1}{\alpha - d}$ divide by zero.
3. **Lean witness**: `Papers.arxiv_2412_11901.exists_counterexample_lovasz_kk_pos_empty` in
   `Papers/arxiv_2412_11901/MainTheorem.lean` verifies on `Fin 3` at `d = 2`, `α = (2 : ℝ)`, and
   `𝒢 = ∅` that `0 < α`, `(𝒢 : Set _).Sized (2 + 1)`, and `(#𝒢 : ℝ) = Ring.choose α (2 + 1)`, yet
   `¬ (Ring.choose α 2 ≤ (#(∂ 𝒢) : ℝ))` and `α - (2 : ℝ) = 0`.
4. **Formalized statements**:
   - `Papers.arxiv_2412_11901.choose_le_card_shadow_and_eq_mul_div_of_lt` (`MainTheorem.lean`):
     requiring `(d : ℝ) < α` yields both `Ring.choose α d ≤ (#(∂ 𝒢) : ℝ)` and
     `Ring.choose α d = (#𝒢 : ℝ) * (((d + 1 : ℕ) : ℝ) / (α - d))` (since `α > d` forces
     `Ring.choose α (d + 1) > 0`, hence `#𝒢 ≥ 1` and `α ≥ d + 1`).
   - `Papers.arxiv_2412_11901.choose_le_card_shadow_and_eq_mul_div_of_pos_of_nonempty`
     (`MainTheorem.lean`): under the paper's `0 < α` together with `𝒢.Nonempty`,
     `Papers.arxiv_2412_11901.abs_choose_real_lt_one_of_pos_of_le`
     (`|Ring.choose α (d + 1)| < 1` for `0 < α ≤ d`) automatically forces `(d : ℝ) < α`, recovering
     both conclusions. At the paper's call site in the proof of Proposition 3.3
     (`JCTA_RevisionV1.tex`, lines 281–291), `𝒴` is nonempty since
     `n.choose d < n.choose (d + 1)` for `1 ≤ d` and `2 * d + 2 ≤ n`.

---

### Note 2 — Explicit $d \ge 1$ Guard in Proposition 3.3

1. **Source location**: `JCTA_RevisionV1.tex`, lines 273–278 and line 296 (Proposition 3.3):
   > *"Let $n \ge 2d + 2$. Then there is no $\mathcal{F} = \{F_1, \ldots, F_m\} \subseteq
   > \binom{[n]}{d + 1}$ together with $B_i \subseteq F_i$ and $|\mathcal{F}| = \binom{n}{d}$
   > satisfying: (1) For each $Y \in \binom{[n]}{d + 1} \setminus \mathcal{F}$ and each
   > $Z \subsetneq Y$, there exists exactly one $F_i \in \mathcal{F}$ with $F_i \cap Y = Z = B_i$;
   > (2) $F_i \cap F_j \neq B_i$ for any $1 \le i, j \le m$."*
2. **Edge case**: Unlike Theorem 1.3 ($d \ge 1$) and Theorem 1.4 ($d \ge 2$), the standalone
   statement of Proposition 3.3 omits the standing positive lower bound on $d$. When $d = 0$ and
   $n = 2 \ge 2 \cdot 0 + 2$, take $\mathcal{F} = \{\{0\}\} \subseteq \binom{\{0, 1\}}{1}$ ($m = 1$)
   with $B_1 = \emptyset \subseteq \{0\}$:
   - $|\mathcal{F}| = 1 = \binom{2}{0}$;
   - the sole element of $\binom{\{0, 1\}}{1} \setminus \mathcal{F}$ is $Y = \{1\}$, whose sole
     proper subset is $Z = \emptyset$, and $\{0\} \cap \{1\} = \emptyset = B_1$ uniquely;
   - $F_1 \cap F_1 = \{0\} \neq \emptyset = B_1$.
   At line 296 of the proof, $\binom{n - 1}{d} - \binom{n}{d} < 0$ requires $d \ge 1$ (since at
   $d = 0$, $\binom{n - 1}{0} - \binom{n}{0} = 1 - 1 = 0$).
3. **Lean witness**: `Papers.arxiv_2412_11901.exists_counterexample_impossible_zero_fin_two` in
   `Papers/arxiv_2412_11901/MainTheorem.lean` verifies `2 * 0 + 2 ≤ Fintype.card (Fin 2)` and
   constructs `ℱ = {{0}}` and `B = fun _ ↦ ∅` on `Fin 2` satisfying all hypotheses of
   Proposition 3.3 at `d = 0`.
4. **Formalized statements**:
   - `Papers.arxiv_2412_11901.not_exists_indexed_powersetCard_card_eq_choose_exactOne_inter_ne` and
     `Papers.arxiv_2412_11901.not_exists_sized_card_eq_choose_exactOne_inter_ne`
     (`MainTheorem.lean`) prove Proposition 3.3 for all `1 ≤ d` and `2 * d + 2 ≤ n`.
   - Consequently, `Papers.arxiv_2412_11901.card_lt_choose_of_sized_vcDim_le` proves
     `#ℱ < (Fintype.card α).choose d` for all `1 ≤ d` and `2 * d + 2 ≤ Fintype.card α`, and
     `Papers.arxiv_2412_11901.card_lt_choose_of_subset_powersetCard_vcDim_le` specializes directly
     to the exact hypotheses `2 ≤ d` and `2 * d + 2 ≤ n` of Theorem 1.4.

---

### Note 3 — Representation of $V_{n, d}$ and Degree-Drop Polynomials $h_H$

- **Source convention**: In `JCTA_RevisionV1.tex` (lines 162, 181, and 206), $V_{n, d}$ is defined
  as the vector space spanned by squarefree monomials in $\mathbb{R}[\boldsymbol{x}]$ of degree at
  most $d$ (which has dimension $\sum_{i=0}^d \binom{n}{i}$), and the degree-drop polynomials are
  written directly in squarefree form as
  $h_H(\boldsymbol{x}) = \sum_{j \notin H} x_j \cdot \prod_{k \in H} x_k + (|H| - d - 1)\prod_{k \in H} x_k \in V_{n, d}$.
- **Formalization representation**: In `Papers/arxiv_2412_11901/Polynomials.lean`,
  `degDropMvPoly` uses the algebraically compact expression
  $(\sum_j x_j - d - 1)\prod_{j \in H} x_j$ (which has total degree at most $d$ for $|H| < d$) and
  maps formal polynomials to Boolean-cube functions via the linear evaluation homomorphism
  `evalCharVecLinearMap ℝ α : MvPolynomial α ℝ →ₗ[ℝ] (Finset α → ℝ)` into
  `Finset.multilinearSubmodule ℝ α d` (of exact dimension $\sum_{i=0}^d \binom{|\alpha|}{i}$).
  Because $x_j^2 = x_j$ on $\{0, 1\}^n$,
  `evalCharVecLinearMap_degDropMvPoly_eq_squarefree` verifies that `degDropMvPoly` and the
  squarefree expression from `JCTA_RevisionV1.tex` induce identical functions on the Boolean cube,
  and `LinearIndependent.of_comp` lifts linear independence back to `MvPolynomial α ℝ`
  (`linearIndependent_shadowClaimMvPoly`, `linearIndependent_exactOneClaimMvPoly`). For
  completeness, `finrank_restrictTotalDegree_fin_two_two`,
  `sum_choose_lt_finrank_restrictTotalDegree_fin_two`, and
  `degDropMvPoly_notMem_restrictDegree_one_fin_three` document why the non-squarefree
  `degDropMvPoly` is evaluated in `Finset.multilinearSubmodule` rather than formal
  `MvPolynomial.restrictTotalDegree` or `MvPolynomial.restrictDegree`.

---

### Note 4 — Totalization Guard for Empty Set Families in Definition 1.1

- **Source location**: `JCTA_RevisionV1.tex`, lines 134–136 (Definition 1.1):
  the VC-dimension of $\mathcal{F} \subseteq 2^V$ is defined as the largest size of a shattered
  subset $S \subseteq V$.
- **Boundary behavior**: When $\mathcal{F} = \emptyset$, the set of shattered subsets is empty (even
  $S = \emptyset$ requires an $F \in \mathcal{F}$ realizing $F \cap \emptyset = \emptyset$), whereas
  Mathlib's `Finset.vcDim` totalizes `(∅ : Finset (Finset α)).vcDim = 0` via `sup` on `ℕ`.
  `Papers.arxiv_2412_11901.isGreatest_card_shatters_vcDim` (`Polynomials.lean`) states the
  greatest-element characterization under the sharp guard `ℱ.Nonempty`, and
  `Papers.arxiv_2412_11901.not_isGreatest_card_shatters_vcDim_empty` proves that `IsGreatest` fails
  for `ℱ = ∅`. All upper-bound theorems (Lemma 1.2, Theorem 1.3, Theorem 2.2, and Theorem 1.4) hold
  unconditionally for `ℱ = ∅` as well.

## Source & Attribution

- **Title**: *The Frankl-Pach upper bound is not tight for any uniformity*
- **Author(s)**: Gennian Ge and Zixiang Xu and Chi Hoi Yip and Shengtong Zhang and Xiaochen Zhao
- **Source**: [https://arxiv.org/abs/2412.11901](https://arxiv.org/abs/2412.11901) (submitted December 2024; latest arXiv record: [`arXiv:2412.11901v2`](https://arxiv.org/abs/2412.11901v2), June 2025); DOI: [10.1016/j.jcta.2025.106078](https://doi.org/10.1016/j.jcta.2025.106078); Journal reference: J. Combin. Theory Ser. A 217 (2026), Paper No. 106078, 9pp
- **Copyright**: Copyright © 2024–2026 Gennian Ge and Zixiang Xu and Chi Hoi Yip and Shengtong Zhang and Xiaochen Zhao (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2412_11901.lean` and `Papers/arxiv_2412_11901/**/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (with formalization adjustments recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Overview

This directory contains a complete, `0`-`sorry`, standard Lean axioms (`[propext, Classical.choice, Quot.sound]`)
Lean 4 formalization of `arxiv-2412.11901`. Using a multilinear polynomial method combined with
Lovász's real-valued Kruskal–Katona shadow bound, the paper proves that for every $d \ge 2$ and
$n \ge 2d + 2$, any $(d + 1)$-uniform set family $\mathcal{F} \subseteq \binom{[n]}{d + 1}$ of
VC-dimension at most $d$ satisfies $|\mathcal{F}| < \binom{n}{d}$, showing that the 1984 Frankl–Pach
upper bound $\binom{n}{d}$ is never tight for $n \ge 2d + 2$ regardless of whether $d$ is a prime
power.

## Module Breakdown

| Module | File | Scope |
|:--- |:--- |:--- |
| `Papers.arxiv_2412_11901.Polynomials` | `Papers/arxiv_2412_11901/Polynomials.lean` | Definition 1.1, Lemma 1.2 + Hamming-ball sharpness, Lemma 2.1, `charVec`, `evalCharVecLinearMap`, `setMonomialMvPoly`, `forbiddenMvPoly`, `degDropMvPoly`, Boolean-cube equivalence with the squarefree `JCTA_RevisionV1.tex` expression, and formal polynomial dimension comparisons |
| `Papers.arxiv_2412_11901.ShadowBound` | `Papers/arxiv_2412_11901/ShadowBound.lean` | $\partial_d \mathcal{F}$ characterization, `shadowClaimMvPoly`, Claim 2.3, Theorem 2.2 (without `[Fintype α]` and on `[Fintype α]`), Katona shadow specialization, Theorem 1.3 via shadow bound, and optimality at $n = 2d + 1$ |
| `Papers.arxiv_2412_11901.MainTheorem` | `Papers/arxiv_2412_11901/MainTheorem.lean` | `exactOneClaimMvPoly`, Claim 3.1, Theorem 3.2 + Note 1 boundary witness, Proposition 3.3 + Note 2 boundary witness, Theorem 1.4 ($d \ge 1$ on `[Fintype α]` and $d \ge 2$ on `Fin n`), and `[Nontrivial]` witnesses |
| `Papers.arxiv_2412_11901` | `Papers/arxiv_2412_11901.lean` | Public umbrella re-exporting all modules |

## Source-to-Lean Correspondence

All paper declarations live in `namespace Papers.arxiv_2412_11901`.

| Source item (`JCTA_RevisionV1.tex`) | Lean declaration(s) | Notes |
|:--- |:--- |:--- |
| Definition 1.1 (lines 134–136) | `shatters_iff_forall_subset_exists_inter_eq`, `isGreatest_card_shatters_vcDim`, `not_isGreatest_card_shatters_vcDim_empty` | Bridges `Finset.Shatters` and `Finset.vcDim`; guards `ℱ = ∅` with `ℱ.Nonempty` |
| Lemma 1.2 (lines 139–143) | `card_le_sum_choose_of_vcDim_le`, `vcDim_and_card_powersetCardLe_univ` | Sauer–Shelah bound and Hamming-ball sharpness over arbitrary `[Fintype α]` |
| Theorem 1.3 (lines 147–149, 174) | `Finset.card_le_choose_of_sized_vcDim_le` (`PaperLib`), `card_le_choose_of_card_le_card_shadow`, `card_le_choose_of_subset_powersetCard_vcDim_le` | Deduced directly from `#ℱ ≤ #(∂ ℱ) ≤ (Fintype.card α).choose d` |
| Theorem 1.4 (lines 157–159) | `card_lt_choose_of_sized_vcDim_le`, `card_lt_choose_of_subset_powersetCard_vcDim_le`, `exists_nontrivial_main_theorem_witness_fin_six` | Generalized to `1 ≤ d` on `[Fintype α]`, plus exact `2 ≤ d` specialization on `Fin n` |
| Optimality at $n = 2d + 1$ (line 160) | `vcDim_powersetCard_succ_le_of_card_le`, `sized_vcDim_le_and_card_powersetCard_succ_of_card_eq` | Full family `powersetCard (d + 1) univ` at `Fintype.card α = 2 * d + 1` has `vcDim ≤ d` and `#ℱ = #(∂ ℱ) = (2 * d + 1).choose d` |
| Notations (lines 162, 171, 180–183, 213–217) | `charVec`, `evalCharVecLinearMap`, `setMonomialMvPoly`, `forbiddenMvPoly`, `degDropMvPoly`, `evalCharVecLinearMap_degDropMvPoly_eq_squarefree`, `mem_shadow_iff_card_eq_and_exists_subset` | `forbiddenMvPoly` unifies both $f_{F_i}$ and $y_{Y, Z}$ |
| Lemma 2.1 (lines 167–169) | `linearIndependent_pi_of_eval_triangular`, `linearIndependent_mvPolynomial_of_eval_triangular`, `exists_linearIndependent_eval_triangular_fin_two` | Generalized to arbitrary `[CommRing R] [IsDomain R]` and `[LinearOrder ι]` without finiteness |
| Theorem 2.2 (lines 171–174) | `card_le_card_shadow_of_sized_hasForbiddenSubset`, `card_le_card_shadow_of_sized_vcDim_le`, `card_le_card_shadow_of_subset_powersetCard_vcDim_le`, `card_le_card_shadow_of_sized_intersecting` | Proved without `[Fintype α]` via ground-set restriction `ℱ.sup id`, plus Katona's intersecting shadow case |
| Claim 2.3 (lines 187–205) | `shadowClaimMvPoly`, `linearIndependent_evalCharVecLinearMap_shadowClaimMvPoly`, `linearIndependent_shadowClaimMvPoly` | Linear independence proved in both `Finset α → ℝ` and `MvPolynomial α ℝ` |
| Claim 3.1 (lines 219–260) | `exactOneClaimMvPoly`, `linearIndependent_evalCharVecLinearMap_exactOneClaimMvPoly`, `linearIndependent_exactOneClaimMvPoly`, `existsUnique_mem_inter_eq_and_eq_of_card_eq_choose`, `existsUnique_mem_inter_eq_and_eq_of_subset_powersetCard` | Schur-complement block elimination on the Boolean cube and unique realization when `#ℱ = (Fintype.card α).choose d` |
| Theorem 3.2 (lines 266–269) | `choose_le_card_shadow_and_eq_mul_div_of_lt`, `choose_le_card_shadow_and_eq_mul_div_of_pos_of_nonempty`, `exists_counterexample_lovasz_kk_pos_empty` | Built on `PaperLib.Combinatorics.SetFamily.LovaszShadow`; see Note 1 |
| Proposition 3.3 (lines 273–297) | `not_exists_indexed_powersetCard_card_eq_choose_exactOne_inter_ne`, `not_exists_sized_card_eq_choose_exactOne_inter_ne`, `exists_counterexample_impossible_zero_fin_two` | Proved for all `1 ≤ d` and `2 * d + 2 ≤ n` in both indexed `Fin m` and `Finset` forms; see Note 2 |

## Library Reuse

- **Mathlib**: `Finset.Shatters`, `Finset.vcDim`, `Finset.card_le_card_shatterer`, `Finset.shadow` (`∂ ℱ`), `Set.Sized`, `Set.Intersecting`, `Ring.choose`, `MvPolynomial`.
- **PaperLib**:
  - `PaperLib.Combinatorics.SetFamily.LinearAlgebra` (`Finset.multilinearSubmodule`, `Finset.finrank_multilinearSubmodule`)
  - `PaperLib.Combinatorics.SetFamily.Trace` (`Finset.vcDim_powersetCardLe_univ`)
  - `PaperLib.Combinatorics.SetFamily.FranklPach` (`Finset.HasForbiddenSubset`, `Finset.exists_hasForbiddenSubset_of_sized_vcDim_le`, `Finset.card_le_choose_of_sized_vcDim_le`)
  - `PaperLib.Combinatorics.SetFamily.LovaszShadow` (`Ring.choose` real binomial APIs, `Finset.choose_pred_le_card_shadow`)
