# Local Permutation Polynomials and Their Companions (`arXiv:2408.03382`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Local permutation polynomials and their companions*
- **Author(s)**: Sartaj Ul Hasan, Hridesh Kumar
- **Copyright**: Copyright © 2024 Sartaj Ul Hasan, Hridesh Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.03382 (`arXiv:2408.03382v1`); DOI: https://doi.org/10.1016/j.ffa.2025.102717; *Finite Fields and Their Applications*, Vol. 109, Article No. 102717, 2026
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of Sartaj Ul Hasan and Hridesh Kumar, *"Local permutation polynomials and their companions"* (`arXiv:2408.03382`, compiled source `main.tex`), built entirely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or megatheorems.

Every compiled definition, lemma, remark, and theorem in `main.tex` is formalized over canonical Mathlib and PaperLib carriers (`MvPolynomial (Fin 2) F`, `Polynomial F`, `Polynomial.IsPermutation`, `IsLatinSquare`, `LatinSquare`, `Equiv.Perm`, `Subgroup`, `List.formPerm`, and `orderOf`). One mathematical inaccuracy in the statement of Lemma 4.7 is documented in [Formalization Notes](#formalization-notes) together with a verified counterexample (`cycleSetB_counterexample_six`) and the sharp characterization (`card_cycleSetB_iff`); all downstream theorems (Theorems 4.8–4.10) hold without change because they invoke Lemma 4.7 exclusively for powers of two.

## Module Structure

- [`Papers/arxiv_2408_03382.lean`](Papers/arxiv_2408_03382/) — top-level module exporting all eight submodules.
- [`Defs.lean`](Papers/arxiv_2408_03382/Defs.lean) — bivariate local permutation polynomials (`IsLocalPermPoly`), Latin square correspondence (`lppLatinSquare`), permutation polynomial tuples (`IsPermPolyTuple`, `AssociatedTuple`), fixed-point-free subgroups (`HasNoNonIdFixedPoints`), permutation group polynomials (`IsPermGroupPolyFor`, `IsPermGroupPoly`), LPP equivalence (`LPPEquiv`), orthogonality (`AreOrthogonalLPPs`), companions (`IsCompanion`, `HasCompanion`), simple intersection (`IntersectsSimply`, `PolyIntersectsSimply`, `PolyIntersectsLPPSimply`), and pairwise swap permutations (`pairSwapPerm`).
- [`CycleLemma.lean`](Papers/arxiv_2408_03382/CycleLemma.lean) — Lemma 4.7 on cyclic exponent sets (`cycleSetA`, `cycleSetB`, `card_cycleSetA`, sharp repair `card_cycleSetB_iff`, power-of-two case `card_cycleSetB_two_pow`, and `t = 6` counterexample `cycleSetB_counterexample_six`), plus the two-cycle simple-intersection criterion (`twoCyclePerm`, `twoCycleSubgroup_spec`, `intersectsSimply_of_piecewise_twoCycle`) shared by Theorems 4.8–4.10.
- [`BivariateLPP.lean`](Papers/arxiv_2408_03382/BivariateLPP.lean) — bijection between reduced bivariate polynomials and functions `F × F → F` (`reducedBivariateEquivFun`), existence of representing univariate permutation polynomials (`exists_permPoly_of_perm`), Lemma 2.1 (`\label{tpl}`, `lppEquivPermPolyTuple`), existence of permutation group polynomials from regular subgroups (`exists_permGroupPolyFor`), conjugacy of associated subgroups under LPP equivalence (`exists_conj_eq_of_lppEquiv`), Lemma 4.3 (`\label{ortho_tpl}`, `areOrthogonalLPPs_iff_intersectsSimply`), and Lemma 4.4 (`\label{T43}`, `companion_of_intersectsLPPSimply`, `companion_of_perm_intersectsSimply`, `hasCompanion_of_perm_intersectsSimply`).
- [`Klenian.lean`](Papers/arxiv_2408_03382/Klenian.lean) — Lemma 2.2 (`\label{JJ_tpl}`, `klenianGroup`, `klenianGroup_spec`, explicit disjoint-cycle decompositions `klenianAlphaFin_eq_prod_cycles`, `klenianBetaFin_eq_prod_cycles`, and `exists_klenianPoly`), Theorem 4.5 (`\label{T44}`, `not_hasCompanion_zeroKlenian`), and Theorem 4.6 (`\label{T45}`, `hasCompanion_klenian`).
- [`Family1.lean`](Papers/arxiv_2408_03382/Family1.lean) — Theorem 3.1 (`\label{T31}`, `family1Group`, `family1Group_spec`, `family1Group_not_abelian`, `family1Group_card_orderTwo`, `exists_family1Poly`) and Theorem 4.8 (`\label{T46}`, `hasCompanion_family1`).
- [`Family2.lean`](Papers/arxiv_2408_03382/Family2.lean) — Theorem 3.2 (`\label{T32}`, `family2Group`, `family2Group_spec`, `family2Group_not_abelian`, `family2Group_card_orderTwo`, `exists_family2Poly`) and Theorem 4.9 (`\label{T47}`, `hasCompanion_family2`, `hasCompanion_family2_two_mul`).
- [`Family3.lean`](Papers/arxiv_2408_03382/Family3.lean) — Theorem 3.3 (`\label{T33}`, `family3Group`, `family3Group_spec`, `family3Group_not_abelian`, `family3Group_card_orderTwo`, `exists_family3Poly`) and Theorem 4.10 (`\label{T48}`, `hasCompanion_family3`).
- [`Inequivalence.lean`](Papers/arxiv_2408_03382/Inequivalence.lean) — conjugation invariants (`isAbelian_of_conj`, `card_orderTwo_eq_of_conj`), Remark 3.4 (`\label{Not_Abelian}`, `remark34_groups_not_abelian_vs_klenian`), Theorem 3.5 (`theorem35_inequivalence` and all six pairwise inequivalence theorems), and a joint instantiation on `GaloisField 2 4` (`nonvacuity_gf16`).

## Paper-to-Lean Map

| Paper item (`arXiv:2408.03382`) | Lean declaration (`namespace Papers.arxiv_2408_03382`) | Module |
| --- | --- | --- |
| Sec. 1 reduced bivariate bijection | `reducedBivariateEquivFun` | `BivariateLPP.lean` |
| Sec. 1 inline defs (LPP, Latin square) | `IsLocalPermPoly`, `lppLatinSquare` | `Defs.lean` |
| Sec. 2 inline def (permutation polynomial tuple) | `IsPermPolyTuple`, `AssociatedTuple` | `Defs.lean` |
| Lemma 2.1 | `lppEquivPermPolyTuple`, `lppEquivPermPolyTuple_associated` | `BivariateLPP.lean` |
| Sec. 2 inline def (permutation group polynomial) | `IsPermGroupPolyFor`, `IsPermGroupPoly` | `Defs.lean` |
| Lemma 2.2 | `klenianGroup_spec`, `exists_klenianPoly` | `Klenian.lean` |
| Sec. 2 inline def (LPP equivalence) | `LPPEquiv`, `exists_conj_eq_of_lppEquiv` | `Defs.lean`, `BivariateLPP.lean` |
| Sec. 2 inline defs (orthogonality, companion) | `AreOrthogonalLPPs`, `IsCompanion`, `HasCompanion` | `Defs.lean` |
| Theorem 3.1 | `family1Group_spec`, `exists_family1Poly` | `Family1.lean` |
| Theorem 3.2 | `family2Group_spec`, `exists_family2Poly` | `Family2.lean` |
| Theorem 3.3 | `family3Group_spec`, `exists_family3Poly` | `Family3.lean` |
| Remark 3.4 | `remark34_groups_not_abelian_vs_klenian` | `Inequivalence.lean` |
| Theorem 3.5 (Sec. 3 inequivalence) | `theorem35_inequivalence` | `Inequivalence.lean` |
| Def. 4.1–4.2 (`\label{D45}`, simple intersection) | `IntersectsSimply`, `PolyIntersectsSimply`, `PolyIntersectsLPPSimply` | `Defs.lean` |
| Lemma 4.3 | `areOrthogonalLPPs_iff_intersectsSimply` | `BivariateLPP.lean` |
| Lemma 4.4 | `companion_of_intersectsLPPSimply`, `companion_of_perm_intersectsSimply` | `BivariateLPP.lean` |
| Theorem 4.5 | `not_hasCompanion_zeroKlenian` | `Klenian.lean` |
| Theorem 4.6 | `hasCompanion_klenian` | `Klenian.lean` |
| Lemma 4.7 | `card_cycleSetA`, `card_cycleSetB_iff`, `card_cycleSetB_two_pow` | `CycleLemma.lean` |
| Theorem 4.8 | `hasCompanion_family1` | `Family1.lean` |
| Theorem 4.9 | `hasCompanion_family2`, `hasCompanion_family2_two_mul` | `Family2.lean` |
| Theorem 4.10 | `hasCompanion_family3` | `Family3.lean` |

## Formalization Notes

This file records mathematical inaccuracies identified in the compiled LaTeX source (`main.tex`, `arXiv:2408.03382`, Sartaj Ul Hasan and Hridesh Kumar, *"Local permutation polynomials and their companions"*).

### 1. Lemma 4.7 (`\label{L45}`, Section 4, `main.tex` lines 582–594)

**Claim in source.** For every even integer $2 \leq t \leq q$ and every $t$-cycle $C = (c_{i_0}, c_{i_1}, \ldots, c_{i_{t-1}})$, the paper defines
$$A = \{ C^{t - 2 - 2s}(c_{i_s}) : 0 \leq s < t/2 \} \cup \{ C^{t - 2 - 2(s - t/2)}(c_{i_s}) : t/2 \leq s < t \},$$
$$B = \{ C^{2s}(c_{i_s}) : 0 \leq s < t/2 \} \cup \{ C^{2(s - t/2)}(c_{i_s}) : t/2 \leq s < t \},$$
and states that $|A| = |B| = t$.

**Issue.** The first equality $|A| = t$ holds for all even $t \geq 2$ (formalized as `card_cycleSetA`), because the shifted index of $C^{t-2-2s}(c_{i_s})$ is $(t - 2 - s) \bmod t$ and the shifted index of $C^{t-2-2(s-t/2)}(c_{i_s})$ is $(2t - 2 - s) \bmod t = (t - 2 - s) \bmod t$, which is injective modulo $t$ on $\{0, \ldots, t-1\}$.

However, for $B$, the shifted index of $C^{2s}(c_{i_s})$ is $(3s) \bmod t$ for $0 \leq s < t/2$, and the shifted index of $C^{2(s-t/2)}(c_{i_s})$ is $(3s - t) \bmod t = (3s) \bmod t$ for $t/2 \leq s < t$. Multiplication by $3$ modulo $t$ is injective if and only if $\gcd(3, t) = 1$, i.e. $3 \nmid t$; whenever $3 \mid t$, each residue occurs $3$ times and $|B| = t / 3 < t$.

**Verified counterexample.** In `CycleLemma.lean`, `cycleSetB_counterexample_six` constructs the explicit $6$-cycle $C = (0, 1, 2, 3, 4, 5)$ on `ZMod 7` (a finite field of cardinality $q = 7$, with even $t = 6$ satisfying $2 \leq t \leq q$) and proves $|A| = 6$ while $|B| = 2 \neq 6$ (namely $B = \{0, 3\}$).

**Sharp repair and downstream impact.** `card_cycleSetB_iff` in `CycleLemma.lean` proves the sharp equivalence
$$|B| = t \iff \neg (3 \mid t)$$
for every even $t \geq 2$ and every $t$-cycle $C$. In particular, `card_cycleSetB_two_pow` proves $|B| = t$ whenever $t = 2^k$ ($k \geq 1$). Because Theorems 4.8, 4.9, and 4.10 apply Lemma 4.7 only to cycles whose length $t$ is a power of $2$, all three theorems and their proofs remain completely valid.
