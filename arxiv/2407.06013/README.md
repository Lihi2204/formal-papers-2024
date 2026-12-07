# Formalization of `arXiv:2407.06013v6`: Revisit the Arimoto–Blahut Algorithm

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Revisit the Arimoto-Blahut algorithm: New Analysis with Approximation*
- **Author(s)**: Michail Fasoulakis, Konstantinos Varsos, Apostolos Traganitis
- **Copyright**: Copyright © 2025 Michail Fasoulakis, Konstantinos Varsos, Apostolos Traganitis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.06013 (`arXiv:2407.06013v6`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers **100%** of the compiled mathematical definitions, lemmas, propositions,
theorems, corollaries, and facts in `main.tex` (`arXiv:2407.06013v6`),
with all paper-specific declarations placed inside `namespace Papers.arxiv_2407_06013`.
Three compiled-source mathematical discrepancies were identified and resolved with explicit
counterexample theorems and sharp repaired statements in
[`Papers/arxiv_2407_06013/Errata.lean`](Papers/arxiv_2407_06013/Errata.lean) and
[`Papers/arxiv_2407_06013/ExactConvergence.lean`](Papers/arxiv_2407_06013/ExactConvergence.lean), documented below under
`## Formalization Notes`. The two schematic illustrations in Figure 1
(`fig:thm4`, `e-optimal.png`; `fig:thm5`, `interior.png`) illustrate Theorems 5 and 6 without
introducing additional formal claims, and Section 5 (`Discussion`) and `Acknowledgments` contain
prose remarks only.

## Module Map

### Paper Modules (`namespace Papers.arxiv_2407_06013`)

- [`Papers/arxiv_2407_06013.lean`](Papers/arxiv_2407_06013/): Root module re-exporting all eight
  paper submodules.
- [`Papers/arxiv_2407_06013/Defs.lean`](Papers/arxiv_2407_06013/Defs.lean): Natural-base mutual information and capacity
  (`channelMutualInfoNat`, `infoCapacityNat`), alternating-iteration capacity and error function
  (`arimotoBlahutIterCap`, `abError`), simplex $\ell_1$-balls and relative interior (`simplexBall`,
  `interiorSimplex`), finite `r`-norms (`vecRNorm`, `pmfRNormDist`) and equivalence with
  `pmfL1Dist`, discrete Pinsker inequality, KL convexity (`discreteKLDiv_convex_right`),
  uniform-reference KL bounds, and Definitions 1–3 (`IsApproxOptimal`, `HasInverseLinearRate`,
  `HasInverseExponentialRate`).
- [`Papers/arxiv_2407_06013/ApproxAnalysis.lean`](Papers/arxiv_2407_06013/ApproxAnalysis.lean): Continuity of `abError` at
  optimal inputs (`abError_le_of_pmfL1Dist_le`), Lemma 1 (`lemma1_approx_interior_ball`), Lemma 2
  (`lemma2_kl_diff_general`, `lemma2_kl_diff_uniform`), Theorem 4 (`thm4_strict_kl_drop`,
  `thm4_strict_kl_drop_uniform`, `thm4_prefix_iteration_bound`), and Theorem 5
  (`thm5_subsingleton_zero`, `thm5_approx_inverse_exponential_rate`).
- [`Papers/arxiv_2407_06013/Errata.lean`](Papers/arxiv_2407_06013/Errata.lean): Counterexamples refuting the three
  compiled-source discrepancies (`erratum1_interior_intersection_without_ball`,
  `erratum2_xi_always_zero`, `erratum2_corollary1_zero_kl_not_optimal`,
  `erratum2_full_support_zero_kl_not_optimal`, `erratum3_cor3_cor4_fail_without_uniqueness`).
- [`Papers/arxiv_2407_06013/JacobianExtension.lean`](Papers/arxiv_2407_06013/JacobianExtension.lean): Type-I support
  cardinality lower bound (`card_channelTypeISet_ge_two_of_nontrivial`), local KL and `abError`
  $\ell_1$-dominance, smooth coordinate extension `TExt`, and explicit Fréchet derivative
  `jacobianLM` (`hasFDerivAt_TExt`, `fderiv_TExt_eq`).
- [`Papers/arxiv_2407_06013/FisherContraction.lean`](Papers/arxiv_2407_06013/FisherContraction.lean): Fisher inner product
  (`fisherInner`, `fisherNorm`), Type-I tangent operator `kOp`, and strict Fisher-norm spectral
  contraction of `jacobianLM W p_star` on the active tangent space when
  `channelTypeIISet W p_star = ∅` (`fisherNorm_jacobian_le_of_mem_TI`).
- [`Papers/arxiv_2407_06013/JacobianContraction.lean`](Papers/arxiv_2407_06013/JacobianContraction.lean): Weighted active-plus-inactive
  norm (`weightedNorm`), full-tangent-space Jacobian contraction (`weightedNorm_jacobian_le`), and
  Mean Value Theorem local exponential $\ell_1$ and `abError` contraction
  (`local_l1_contraction_of_typeII_empty`).
- [`Papers/arxiv_2407_06013/LiteratureRates.lean`](Papers/arxiv_2407_06013/LiteratureRates.lean): Corollary 1
  (`cor1_arimoto_blahut_uniform_rate`, `cor1_arimoto_blahut_general_rate`), Theorem 2
  (`thm2_nakagawa_local_exponential`, `thm2_nakagawa_local_kl_exponential`), Theorem 1
  (`thm1_arimoto_unique_interior`), and Theorem 3 (`thm3_nakagawa_typeII_nonempty`, with joint
  non-vacuity witness `thm3_nakagawa_typeII_nonempty_witness`).
- [`Papers/arxiv_2407_06013/ExactConvergence.lean`](Papers/arxiv_2407_06013/ExactConvergence.lean): Fact 1
  (`fact1_kl_convex_in_output`, `fact1_kl_convex_in_input`), Lemma 3 (`lemma3_max_kl_on_ball`),
  Corollary 2 (`cor2_kl_lt_xi_optimal`, `cor2_kl_lt_xi_optimal_of_interior`), Theorem 6
  (`simplexBall_subset_optimalInputSet_const_channel`, `thm6_exact_convergence_positive_ball`, with
  non-vacuity witness `thm6_positive_ball_witness`), repaired Corollaries 3–4
  (`cor3_approx_kl_hitting`, `cor4_approx_norm_hitting`), Theorem 7
  (`thm7_unique_interior_global_exponential`), and Theorem 8
  (`thm8_unique_typeII_empty_global_exponential`).

### Shared Domain Modules (`namespace InformationTheory`)

- `PaperLib.InformationTheory.ChannelCapacity.ArimotoBlahut.Basic`: Channel output-law uniqueness on
  `optimalInputSet W`, KKT optimality conditions, Type I/II/III partition (`channelTypeISet`,
  `channelTypeIISet`, `channelTypeIIISet`), Arimoto–Blahut operator (`arimotoBlahutStep`),
  sequence (`arimotoBlahutSeq`), auxiliary capacity (`arimotoBlahutAuxCap`), and monotone gap
  descent (`arimotoBlahutGap`).
- `PaperLib.InformationTheory.ChannelCapacity.ArimotoBlahut.Convergence`: Exact KL telescoping identity,
  Arimoto's $O(\log |X| / t)$ sublinear rate, channel-independent geometric pre-approximation
  bound, and global asymptotic convergence from full-support initial distributions.

## Source-to-Lean Correspondence

| Compiled Source Item (`main.tex`) | Lean Declaration(s) | Notes |
| :--- | :--- | :--- |
| Preliminaries: $I(p,W)$, $C^*$, KKT partition (`main.tex:91-115`) | `channelMutualInfoNat`, `infoCapacityNat`, `channelTypeISet`, `channelTypeIISet`, `channelTypeIIISet`, `simplexBall`, `interiorSimplex`, `pmfRNormDist` | Built on canonical `DiscreteChannel`, `infoCapacity`, `discreteKLDiv`; natural-base scaling `Real.log 2 * ·`. |
| Arimoto–Blahut recurrence & $C(t+1, t)$ (`main.tex:120-132`) | `arimotoBlahutIterCap`, `arimotoBlahutStep`, `arimotoBlahutSeq` | Matches full-support invariance and `arimotoBlahutAuxCap` (`eq: capacity at t and t - 1`). |
| Error $f(p)$ & Definition 1 (`main.tex:136-143`) | `abError`, `IsApproxOptimal` | Includes `abError_mem_Icc`, `abError_antitone`, and `exists_abError_eq_zero_not_mem_optimalInputSet`. |
| Definition 2: Inverse linear rate (`main.tex:147-153`) | `HasInverseLinearRate` | `u t → ε` from above with `u t - ε = O(1 / t)` (`atTop`). |
| Definition 3: Inverse exponential rate (`main.tex:155-161`) | `HasInverseExponentialRate` | `u t → ε` from above with `∃ c > 1, u t - ε = O(1 / c^t)` (`atTop`). |
| Corollary 1 (`\label{cor:Arimoto-Blahut rate of convergence}`, `main.tex:165-168`) | `cor1_arimoto_blahut_uniform_rate`, `cor1_arimoto_blahut_general_rate` | Covers `O(log |X| / t)` decay and `⌊log |X| / ε⌋ + 1` hitting time. |
| Theorem 1 (`\label{thm:Unique solution in interior}`, `main.tex:170-171`) | `thm1_arimoto_unique_interior` | Proved via Fisher-metric Jacobian contraction + MVT + global convergence. |
| Theorem 2 (`\label{thm:Nakagawa2020 m_II empty}`, `main.tex:175-181`) | `thm2_nakagawa_local_exponential`, `thm2_nakagawa_local_kl_exponential` | Proved for all `1 ≤ r` (`pmfRNormDist`), `pmfL1Dist`, `abError`, and `discreteKLDiv`. |
| Theorem 3 (`\label{thm:Nakagawa2020}`, `main.tex:184-185`) | `thm3_nakagawa_typeII_nonempty`, `thm3_nakagawa_typeII_nonempty_witness` | Formalizes `HasInverseLinearRate · 0` (Definition 2) and convergence from full-support `p₀`, with `3 × 4` witness. |
| Lemma 1 (`main.tex:191-197`) | `abError_le_of_pmfL1Dist_le`, `lemma1_approx_interior_ball` | Continuity of `abError` at `p*` yields nonempty interior `ε`-optimal subsets in `simplexBall p* δ`. |
| Lemma 2 (`\label{lemma:Difference of KL- f}`, `main.tex:214-274`) | `discreteKLDiv_seq_sub_eq_sum_log_ratio`, `lemma2_kl_diff_general`, `lemma2_kl_diff_uniform` | Exact telescoping identity `D_KL(p* ‖ p^{t+1}) - D_KL(p* ‖ p^t) = -abError W (p^t) - D_KL(p* W ‖ p^t W)`. |
| Theorem 4 (`\label{Difference of KL}`, `main.tex:276-308`) | `thm4_strict_kl_drop`, `thm4_strict_kl_drop_uniform`, `thm4_prefix_iteration_bound` | Strict KL descent by `ε` and `t < D_KL(p* ‖ uniform) / ε < log |X| / ε` bound. |
| Theorem 5 (`\label{thm:rate of convergence}`, `main.tex:311-349`) | `thm5_subsingleton_zero`, `thm5_approx_inverse_exponential_rate` | Channel-independent geometric pre-approximation rate `c = log |X| / (log |X| - ε) > 1` and `O(log_c(log |X| / ε))` bound. |
| Section 4 interior-ball claim (`main.tex:360`) | `erratum1_interior_intersection_without_ball` | Counterexample (`BSC(1/4)`); see `## Formalization Notes` §1. |
| Fact 1 (`main.tex:365-367`) | `fact1_kl_convex_in_output`, `fact1_kl_convex_in_input`, `fact1_kl_convex_in_input_of_interior` | Convexity of `q ↦ D_KL(q* ‖ q)` and `p ↦ D_KL(p* W ‖ p W)` under output-support dominance. |
| Lemma 3 (`\label{lemma:boundary}`, `main.tex:369-379`) | `lemma3_max_kl_on_ball`, `erratum2_xi_always_zero` | `ξ = 0` on optimal balls, attained at a boundary point; see `## Formalization Notes` §2. |
| Corollary 2 (`\label{corollary 1}`, `main.tex:383-386`) | `cor2_kl_lt_xi_optimal`, `cor2_kl_lt_xi_optimal_of_interior`, `erratum2_corollary1_zero_kl_not_optimal`, `erratum2_full_support_zero_kl_not_optimal` | Strict `< ξ` holds vacuously as `ξ = 0`; `= 0` counterexamples on `Option Bool → Bool`. |
| Theorem 6 (`\label{thm: converge to exact solution in the interior}`, `main.tex:388-441`) | `simplexBall_subset_optimalInputSet_const_channel`, `thm6_exact_convergence_positive_ball`, `thm6_positive_ball_witness` | Proved unconditionally via positive-ball collapse to a zero-capacity constant channel (`PMF X` convergence expressed via `arimotoBlahutSeq = p₀` and `pmfL1Dist → 0`). |
| Corollaries 3 & 4 (`\label{Corollary:3}`, `main.tex:449-458`) | `cor3_approx_kl_hitting`, `cor4_approx_norm_hitting`, `erratum3_cor3_cor4_fail_without_uniqueness` | Repaired with `optimalInputSet W = {p_star}`; counterexample without uniqueness in `## Formalization Notes` §3. |
| Theorem 7 (`\label{thm:new Nakagawa}`, `main.tex:462-469`) | `thm7_unique_interior_global_exponential` | Global inverse-exponential convergence under `optimalInputSet W = {p_star}` and `p_star ∈ interiorSimplex X`. |
| Theorem 8 (`\label{thm:new AB}`, `main.tex:472-478`) | `thm8_unique_typeII_empty_global_exponential` | Global inverse-exponential convergence under `optimalInputSet W = {p_star}` and `channelTypeIISet W p_star = ∅`. |

## Formalization Notes

Three mathematical discrepancies in `main.tex` (`arXiv:2407.06013v6`)
are resolved via concrete counterexamples under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2407_06013/Errata.lean)
and sharp repaired theorems in [`ExactConvergence.lean`](Papers/arxiv_2407_06013/ExactConvergence.lean):

1. **Interior intersection of the optimal set need not contain a positive-radius ball (`main.tex:360`, `arXiv:2407.06013v6`)**:
   Section 4 asserts that any convex subset $S \subseteq \Delta^{m-1}$ (in particular, the set of
   capacity-achieving input distributions) intersecting $\operatorname{int} \Delta^{m-1}$ has
   nonempty interior in $\mathbb{R}^m$ and contains a positive-radius ball $B(x_0, \rho) \subseteq S$
   ($\rho > 0$). Even in the relative simplex topology (`simplexBall x₀ ρ`), a convex subset of
   $\Delta^{m-1}$ meeting `interiorSimplex` can be a singleton: on `binarySymmetricChannel (1 / 4)`
   over `Bool`, `optimalInputSet W` is convex and meets `interiorSimplex Bool` at
   `PMF.uniformFintype Bool`, yet equals `{PMF.uniformFintype Bool}` and contains no positive-radius
   ball (`Papers.arxiv_2407_06013.erratum1_interior_intersection_without_ball`). Accordingly,
   `lemma3_max_kl_on_ball`, `cor2_kl_lt_xi_optimal`, `cor2_kl_lt_xi_optimal_of_interior`, and
   `thm6_exact_convergence_positive_ball` take `simplexBall p_star ρ ⊆ optimalInputSet W` directly
   as an explicit hypothesis.
2. **Output uniqueness forces $\xi = 0$ on optimal balls, and $D_{\mathrm{KL}}(q^* \Vert q) = 0$ does not characterize optimal inputs (Lemma 3 `\label{lemma:boundary}`, `main.tex:369-379`; Corollary 2 `\label{corollary 1}`, `main.tex:383-386`; proof of Theorem 6 `\label{thm: converge to exact solution in the interior}`, `main.tex:388-441`, `arXiv:2407.06013v6`)**:
   All capacity-achieving inputs of a discrete memoryless channel $W$ induce the exact same output
   distribution (`InformationTheory.channelOutputPMF_eq_of_mem_optimalInputSet`), so whenever
   `simplexBall p_star ρ ⊆ optimalInputSet W` (`0 ≤ ρ`), the maximum output KL divergence $\xi$ on
   the ball is identically `0` (`Papers.arxiv_2407_06013.erratum2_xi_always_zero`), contradicting
   $\xi > 0$ at `main.tex:396` and making `< ξ` impossible under output-support dominance. Weakening
   `< ξ` to `≤ ξ` ($D_{\mathrm{KL}}(q^* \Vert q) = 0$) fails on the `Option Bool → PMF Bool` channel
   sending `none ↦ PMF.uniformFintype Bool` and `some b ↦ PMF.pure b`, where both `PMF.pure none` and
   a full-support mixture satisfy $D_{\mathrm{KL}}(q^* \Vert p W) = 0$ yet have strictly positive
   `abError` (`Papers.arxiv_2407_06013.erratum2_corollary1_zero_kl_not_optimal`,
   `Papers.arxiv_2407_06013.erratum2_full_support_zero_kl_not_optimal`). Theorem 6 itself remains
   true as stated and is proved unconditionally without $\xi > 0$ via
   `simplexBall_subset_optimalInputSet_const_channel` (any positive-radius optimal ball forces $W$ to
   have identical rows and zero capacity, so uniform initialization is optimal at `t = 0`), with
   non-vacuity witness `thm6_positive_ball_witness`.
3. **Corollaries 3 and 4 require uniqueness of the optimal input distribution (`\label{Corollary:3}`, `main.tex:449-458`, `arXiv:2407.06013v6`)**:
   When `optimalInputSet W` has multiple elements, uniform initialization can remain at an optimal
   distribution distinct from $p^*$: on the constant channel `fun _ : Bool ↦ PMF.pure false` with
   `p_star = PMF.pure false` and `p₀ = PMF.uniformFintype Bool`, `arimotoBlahutSeq W p₀ t = p₀` for
   all `t`, keeping `D_KL(p* ‖ p^t) = log 2 > 1 / 2` and `pmfL1Dist (p^t) p* = 1 > 1 / 2`
   (`Papers.arxiv_2407_06013.erratum3_cor3_cor4_fail_without_uniqueness`). Repaired statements
   `cor3_approx_kl_hitting` and `cor4_approx_norm_hitting` include `optimalInputSet W = {p_star}`,
   matching Theorems 7 and 8 where they are applied.

## Build and Verification

```bash
lake build PaperLib.InformationTheory.ChannelCapacity.ArimotoBlahut.Basic PaperLib.InformationTheory.ChannelCapacity.ArimotoBlahut.Convergence
lake exe runLinter --no-build PaperLib.InformationTheory.ChannelCapacity.ArimotoBlahut.Basic PaperLib.InformationTheory.ChannelCapacity.ArimotoBlahut.Convergence
lake env .lake/build/bin/module-system 'Papers.arxiv_2407_06013' PaperLib.InformationTheory.ChannelCapacity.ArimotoBlahut.Basic PaperLib.InformationTheory.ChannelCapacity.ArimotoBlahut.Convergence
```
