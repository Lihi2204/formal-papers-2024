# Formalization of `arXiv:2402.06182`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the distances between Pisot numbers generating the same number field*
- **Author(s)**: Toufik Zaimi
- **Copyright**: Copyright © 2024 Toufik Zaimi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.06182 (`arXiv:2402.06182`, version `arXiv:2402.06182v1`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of every mathematical definition, lemma, proposition, theorem, corollary, and explicit example in `main.tex` (`arXiv:2402.06182v1`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). All declarations reside inside `namespace Papers.arxiv_2402_06182` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

Two source discrepancies are documented in [Formalization Notes](#formalization-notes), each accompanied by a verified counterexample theorem proved under standard Lean axioms: (1) the typographical index swap in the compiled definition of $D_K$ (`main.tex:119`), refuted by `erratum_main_tex_L119_counterexample` and repaired via `diffSet`; and (2) the cyclotomic non-embeddability sub-clause in the prime-degree Theorem 1.3(vi) criteria (`main.tex:254-255`), refuted in both branches by `erratum_main_tex_L254_cyclotomic_embedding` (`erratum_main_tex_L254_branch_large_discr`, `erratum_main_tex_L254_branch_not_totient`) while both prime-degree sufficient criteria themselves hold and are proved directly (`theorem_1_3_vi_of_prime_not_totient`, `theorem_1_3_vi_of_prime_large_discr`, `exists_discr_bound_theorem_1_3_vi_of_prime`). Minor proof-text typos in `main.tex` (e.g. `main.tex:806` writing `"does belong"` instead of `"does not belong"`, `main.tex:815` writing `2ω_j` for `ω_j`, `main.tex:828` writing `q` for `n`, `main.tex:900` citing `"Theorem 3.1(i)"` for Theorem 1.3(i), and `main.tex:934` writing `\sigma_j(\beta)` for `\sigma_j(d_*)`) do not affect any theorem statements and are corrected naturally in the Lean proofs.

## Module Structure

| Module | Source Coverage | Key Contents |
| :--- | :--- | :--- |
| [Papers/arxiv-2402.06182.lean](Papers/arxiv_2402_06182/) | Full paper | Public re-export of all 8 paper modules |
| [Defs.lean](Papers/arxiv_2402_06182/Defs.lean) | §1 (`main.tex:75-226`) | `pisotFieldSet`, `diffSet`, `smallConjSet`, `IsSalemTrace`, `salemTraceSet`, `IsRootOfUnityTrace` (with `natDegree_minpoly`, `rootSet_minpoly_eq`), `rootOfUnityTraceSet`, bounded-degree finiteness (`finite_isPisot_natDegree_eq_Iic`), equation (1), `ℚ` case |
| [PisotDensity.lean](Papers/arxiv_2402_06182/PisotDensity.lean) | §1 (`main.tex:91-167`), §4 (`700-711`) | Multiplicative closure, Fan--Schmeling relative density, non-uniform discreteness of fixed-degree Pisot numbers (`nonuniform_discreteness_poly_pisot`, `not_exists_uniformly_discrete_pisot_of_degree`), `pisotSeq`, `consecDiffSet`, sharp `ρ`-density formula, telescoping (2), `pisotFieldSet_rat_sub_self`, `L119` counterexample |
| [SalemLemmas.lean](Papers/arxiv_2402_06182/SalemLemmas.lean) | §3 Lemmas 3.0--3.3 (`420-629`) | Kronecker approximation (`lemma_3_0_kronecker`), Salem lift & maximal real subfield (`lemma_3_1_*`), Pisot--Boyd (`lemma_3_2_*`), power & conjugate density (`lemma_3_3_*`) |
| [Theorem1_1.lean](Papers/arxiv_2402_06182/Theorem1_1.lean) | §1 (`171-190`), §4 (`689-849`) | `Theorem 1.1(i)--(iii)` and `Corollary 1.2` |
| [TotallyRealLemmas.lean](Papers/arxiv_2402_06182/TotallyRealLemmas.lean) | §3 Lemma 3.4 (`637-685`) | `θ > 2^((d-1)/2)` norm bound, `(1+√5)/2` characterization (`lemma_3_4_i_*`), conjugate density in `[-1, 1]^(d-1)` (`lemma_3_4_ii_*`) |
| [Theorem1_3.lean](Papers/arxiv_2402_06182/Theorem1_3.lean) | §1 (`230-255`), §5 (`853-977`) | `Theorem 1.3(i)--(vi)`, `d₃ = u₃` remark, prime-degree criteria (`theorem_1_3_vi_of_prime_not_totient`, `theorem_1_3_vi_of_prime_large_discr`, `exists_discr_bound_theorem_1_3_vi_of_prime`), and `erratum_main_tex_L254_cyclotomic_embedding` |
| [Quadratic.lean](Papers/arxiv_2402_06182/Quadratic.lean) | §2 (`273-389`) | Explicit quadratic $\wp_K, \mathcal{F}_K, U_K$, Propositions 2.1 and 2.2, `min T_{ℚ(√5)}`, minimal quadratic/quartic Salem trace `(1 + √13) / 2` |
| [Cubic.lean](Papers/arxiv_2402_06182/Cubic.lean) | §2 Remark 2.3 (`392-417`) | Cubic `U_K` dichotomy, discriminants `49`, `81`, `229`, smallest degree-6 Salem and cubic Salem trace numbers |

## Source-to-Lean Correspondence

- **§1 Definitions, finiteness, non-uniform discreteness, (1), (2), and `K = ℚ`**: `pisotFieldSet`, `diffSet`, `smallConjSet`, `IsSalemTrace`, `salemTraceSet`, `IsRootOfUnityTrace`, `IsRootOfUnityTrace.natDegree_minpoly`, `IsRootOfUnityTrace.rootSet_minpoly_eq`, `rootOfUnityTraceSet`, `finite_monic_int_poly_root_norm_le`, `finite_isPisot_natDegree_le_Iic`, `finite_isPisot_natDegree_eq_Iic`, `diffSet_subset_smallConjSet`, `exists_rho_dense_pisotFieldSet`, `nonuniform_discreteness_poly_pisot`, `nonuniform_discreteness_Ioo_pisot`, `not_uniformly_discrete_pisot_of_degree`, `not_exists_uniformly_discrete_pisot_of_degree`, `pisotSeq`, `consecDiffSet`, `consecDiffSet_finite`, `pisotFieldSet_rhoDense_iff`, `sInf_consecDiffSet_le_diff`, `exists_nat_comb_of_mem_diffSet`, `pisotFieldSet_rat`, `pisotFieldSet_rat_sub_self`, `diffSet_rat`, `smallConjSet_rat`, `consecDiffSet_rat`, `erratum_main_tex_L119_counterexample`.
- **Theorem 1.1(i)--(iii) & Corollary 1.2**: `one_mem_diffSet`, `infinite_pairs_diff_eq_one`, `pisotFieldSet_subset_diffSet`, `pisotFieldSet_ssubset_diffSet`, `mem_diffSet_of_isSalem`, `diffSet_sdiff_pisotFieldSet_infinite`, `two_le_ncard_consecDiffSet`.
- **Theorem 1.3(i)--(vi) & Prime-Degree Criteria**: `diffSet_eq_smallConjSet_of_totallyReal`, `rootOfUnityTraceSet_eq_smallConjSet_inter_Ioo`, `rootOfUnityTraceSet_eq_diffSet_inter_Ioo`, `salemTraceSet_union_rootOfUnityTraceSet`, `disjoint_salemTraceSet_rootOfUnityTraceSet`, `natDegree_of_mem_salemTraceSet`, `two_pow_le_ncard_consecDiffSet`, `consecDiffSet_inter_Ioo_subset_rootOfUnityTraceSet`, `sInf_consecDiffSet_eq_sInf_rootOfUnityTraceSet`, `second_consecDiffSet_eq_second_rootOfUnityTraceSet`, `third_consecDiffSet_eq_third_rootOfUnityTraceSet`, `consecDiffSet_eq_one_and_second_eq_min_salemTraceSet`, `rootOfUnityTraceSet_eq_one_of_prime_not_totient`, `theorem_1_3_vi_of_prime_not_totient`, `rootOfUnityTraceSet_eq_one_of_prime_large_discr`, `theorem_1_3_vi_of_prime_large_discr`, `exists_discr_bound_theorem_1_3_vi_of_prime`, `erratum_main_tex_L254_branch_large_discr`, `erratum_main_tex_L254_branch_not_totient`, `erratum_main_tex_L254_cyclotomic_embedding`.
- **Propositions 2.1--2.2 & minimal quadratic Salem**: `prop_2_1_two`, `prop_2_1_three`, `prop_2_1_ge_six`, `prop_2_2_even`, `prop_2_2_five`, `min_salemTraceSet_sqrt_five`, `prop_2_2_odd`, `sInf_salemTraceSet_sqrt_thirteen`, `min_salemTraceSet_real_quadratic`, `smallest_quartic_salem_equation`.
- **Remark 2.3 (cubic case)**: `mem_rootOfUnityTraceSet_cubic_dichotomy`, `remark_2_3_discr_49`, `remark_2_3_discr_81`, `remark_2_3_discr_not_49_81`, `smallestCubicSalemTrace_le`, `smallestCubicSalem_le`, `remark_2_3_smallest_cubic_salem_field`, `remark_2_3_smallest_cubic_salem`.
- **Lemmas 3.0--3.4**: `lemma_3_0_kronecker`, `lemma_3_1_salem_of_trace`, `lemma_3_1_maximalRealSubfield`, `lemma_3_1_unique_totallyReal_subfield`, `lemma_3_2_pisot_boyd_salem`, `lemma_3_2_pisot_boyd_pisot`, `lemma_3_3_salem_pow_trace`, `lemma_3_3_salem_trace_dense`, `pisotFieldSet_sq_gt_two_pow_of_totallyReal`, `lemma_3_4_i_pisot_gt_two`, `lemma_3_4_ii_pisot_conjugates_dense`, `lemma_3_4_ii_pisotSeq_tendsto`.

## Verification

Verified on the frozen repository `HEAD` via scoped `lake build`, `lake exe runLinter --no-build`, `lake exe module-system 'Papers.arxiv_2402_06182'`, and `lake exe axioms --module 'Papers.arxiv_2402_06182'` (reporting solely standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Toufik Zaïmi, *On the distances between Pisot numbers generating the same number field* (`main.tex`, `arXiv:2402.06182v1`).

### Statement Discrepancies

### 1. Swapped index order in the definition of $D_K$ (`main.tex:119`, `arXiv:2402.06182v1`)

- **Compiled source statement (`main.tex:119`)**: With $\theta_1 < \theta_2 < \theta_3 < \cdots$ denoting the elements of $\wp_K$, line 119 writes
  $$D_K := \{\theta_m - \theta_n \mid (m, n) \in \mathbb{N}^2,\ n > m\},$$
  and equation (1) (`main.tex:128`) asserts $D_K \subset E_K \subset (0, \infty)$.
- **Discrepancy**: Because $\theta_m < \theta_n$ whenever $n > m$, the literal expression $\theta_m - \theta_n$ with $n > m$ yields strictly negative real numbers rather than elements of $E_K \subset (0, \infty)$. Throughout the remainder of the paper (`main.tex:126, 154-158, 724-726, 840-841, 881`), $D_K$ denotes the positive differences $\theta_n - \theta_m$ ($n > m$).
- **Counterexample in Lean**: [`Papers.arxiv_2402_06182.erratum_main_tex_L119_counterexample`](Papers/arxiv_2402_06182/PisotDensity.lean) proves under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) that `-1` belongs to `{x : ℝ | ∃ m n : ℕ, m < n ∧ x = pisotSeq ℚ m - pisotSeq ℚ n}` (`pisotSeq ℚ 0 - pisotSeq ℚ 1 = 2 - 3 = -1`) and does not belong to `smallConjSet ℚ` ($E_{\mathbb{Q}}$), refuting the inclusion $D_K \subset E_K$ under the literal index order.
- **Sharp repair**: [`Papers.arxiv_2402_06182.diffSet`](Papers/arxiv_2402_06182/Defs.lean) defines $D_K$ as the set of positive differences `θ₁ - θ₂` with `θ₁, θ₂ ∈ pisotFieldSet K` and `θ₂ < θ₁`. Under this intended definition, equation (1) (`diffSet_subset_smallConjSet`) and every downstream theorem in Sections 1, 2, 4, and 5 hold unconditionally.

### 2. Cyclotomic non-embeddability sub-clause in the prime-degree Theorem 1.3(vi) criteria (`main.tex:254-255`, `arXiv:2402.06182v1`)

- **Compiled source statement (`main.tex:252-255`)**: Immediately after Theorem 1.3(vi), lines 252--255 write:
  > Notice that Theorem 1.3(vi) holds, for example, when $d$ is prime and the discriminant of the field $K$ is sufficiently large or when $d$ is prime and $2d$ is not a totient number, so that the field $K$ cannot be embedded in a cyclotomic field.
- **Discrepancy**: Both sufficient conditions for Theorem 1.3(vi) (`U_K = {1}`) are true under the paper's standing hypotheses and are proved directly in [`Papers.arxiv_2402_06182.theorem_1_3_vi_of_prime_not_totient`](Papers/arxiv_2402_06182/Theorem1_3.lean), [`Papers.arxiv_2402_06182.theorem_1_3_vi_of_prime_large_discr`](Papers/arxiv_2402_06182/Theorem1_3.lean), and [`Papers.arxiv_2402_06182.exists_discr_bound_theorem_1_3_vi_of_prime`](Papers/arxiv_2402_06182/Theorem1_3.lean). However, the concluding sub-clause *"so that the field $K$ cannot be embedded in a cyclotomic field"* is false in both branches:
  1. *Large-discriminant branch*: For the prime degree $d = 2$ and any prime $p \equiv 1 \pmod 4$, the field $K = \mathbb{Q}(\sqrt{p})$ is totally real of degree $2$ with discriminant $\operatorname{discr}(K) = p$ (which exceeds any prescribed bound $B$ by Dirichlet's theorem on primes in arithmetic progressions), yet $K$ embeds into the cyclotomic field $\mathbb{Q}(\zeta_p)$ via the quadratic Gauss sum.
  2. *Non-totient branch*: For the prime degree $d = 7$, $2d = 14$ is not in the image of Euler's totient function $\varphi$. Yet in $\mathbb{Q}(\zeta_{29})$ (of degree $\varphi(29) = 28$), the cyclic subgroup generated by $12 \bmod 29$ has order $4$ and contains $-1 \equiv 12^2 \pmod{29}$, so its fixed field $K \subset \mathbb{Q}(\zeta_{29})$ is totally real of prime degree $7$ and embeds into $\mathbb{Q}(\zeta_{29})$.
- **Counterexample in Lean**: [`Papers.arxiv_2402_06182.erratum_main_tex_L254_cyclotomic_embedding`](Papers/arxiv_2402_06182/Theorem1_3.lean) (combining `erratum_main_tex_L254_branch_large_discr` and `erratum_main_tex_L254_branch_not_totient`) establishes both cyclotomic-embedding counterexamples under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Resolution**: Both prime-degree Theorem 1.3(vi) criteria are formalized directly without the cyclotomic non-embeddability claim.
