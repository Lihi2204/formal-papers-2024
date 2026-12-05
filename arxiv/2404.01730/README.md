# Asymptotics of Language Model Alignment (`arXiv:2404.01730v1`)

Lean 4 formalization of Joy Qiping Yang, Salman Salamatian, Ziteng Sun, Ananda Theertha Suresh, and Ahmad Beirami, *Asymptotics of Language Model Alignment* (`arXiv:2404.01730v1`, `main.tex`). All formalized theorems, lemmas, corollaries, examples, and counterexamples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Asymptotics of Language Model Alignment*
- **Author(s)**: Joy Qiping Yang, Salman Salamatian, Ziteng Sun, Ananda Theertha Suresh, Ahmad Beirami
- **Copyright**: Copyright © 2024 Joy Qiping Yang, Salman Salamatian, Ziteng Sun, Ananda Theertha Suresh, Ahmad Beirami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.01730 (`arXiv:2404.01730v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2404_01730.BestOfNLDPConjecture` (explicit `Prop` definition formalizing the open best-of-$N$ Large Deviation Principle conjecture at `main.tex:1039`; never assumed as an axiom).

## Mathematical Scope

This formalization covers all compiled definitions, assumptions, lemmas, propositions, theorems, corollaries, and worked examples in `main.tex` (`arXiv:2404.01730v1`), verified under standard Lean axioms:

- **KL-Constrained RL & Mismatched Tilting (`KLAlignment.lean`)**: Alignment distribution $q_{y \mid x}(y \mid x) = \exp(r(x, y)) / R_x$ (Definition 1, `alignmentDistribution`), discrete cross-entropy $H(p \Vert q)$ and Kullback–Leibler divergence $D_{\mathrm{KL}}(p \Vert q)$ bridged to `InformationTheory.pmfCrossEntropy` and `InformationTheory.klDiv` (`realCrossEntropy_eq_toReal_pmfCrossEntropy`, `realKL_eq_toReal_klDiv`), KL-constrained RL optimization (Definition 2, `IsOptimalKLAligned`), unique optimality of the mismatched tilted distribution $T(q, p, \alpha(\Delta))$ (Lemma 1 `mismatchedTilt_isOptimalKLAligned` and Appendix A), aligned family $\mathcal{T}(p, q)$ (Definition 4, `alignedFamily`, `alignedFamily_eq_optimalKLAligned_Ico`), relative-entropy closeness under near-optimal reward (Lemma 2, `klDiv_le_of_crossEntropy_le`), Rényi cross-entropy $H_t(p \Vert q)$ (Definition 5, `renyiCrossEntropy`, `tendsto_renyiCrossEntropy_one`), reward cumulant generating function identity $E_{\Delta, \rho}(p, q) = -H_{1+\rho}(\phi_\Delta \Vert q)$ (Lemma 3, `rewardCumulant_eq_neg_renyiCrossEntropy`), and the tilt semigroup law $T(q, T(q, p, \alpha), \beta) = T(q, p, \alpha + \beta)$ (Lemma 10, `mismatchedTilt_add`).
- **Memoryless Sources, Types & Tilted Typical Sets (`Defs.lean`, `MemorylessTypes.lean`)**: Simplex interior $\mathcal{S}^K_\zeta$ (Assumptions 1–2, `InSimplexInterior`), product distributions $p^{\otimes m}$ (`pmfPi`), product scaling of cross-entropy, KL divergence, and mismatched tilts, optimal memoryless aligned model $\phi_\delta^{\otimes m}$ (Lemma 4, `solution_to_KL_RL_iid`), empirical sequence types $t(y^m)$ (Definition 6, `seqType`), $m$-grained distributions and polynomial type counting (Definition 8, `IsMGrained`, `exists_finset_isMGrained_card_le`), the ternary memoryless source $p = (1/5, 3/10, 1/2)$, $q = (2/3, 1/9, 2/9)$ (Example 1 / Figure 1, `ternaryRefPMF`, `ternaryAlignPMF`), and the tilted typical sets $\mathcal{D}, \mathcal{E}, \mathcal{B}$ with inclusion relations (Lemma 9, `tiltedTypical_inclusions`).
- **Large Deviation Principles & Varadhan's Lemma (`MismatchedInfoLDP.lean`, `RewardLDP.lean`)**: Sequential real-valued Large Deviation Principle (Definition 7, `SatisfiesSeqRealLDP`), monotonicity and endpoint asymptotics of tilted cross-entropy (`crossEntropyTiltParam`), LDP for mismatched information $-\frac{1}{m} \log q^{\otimes m}(Y^m)$ under $p^{\otimes m}$ via Sanov's theorem and the contraction principle (Theorem 3, `mismatched_information_ldp`), LDP for aligned reward under $\phi_\delta^{\otimes m}$ (Theorem 1, `aligned_reward_ldp`), and scaled reward cumulants via Varadhan's integral lemma (Corollary 1, `aligned_reward_cumulant_varadhan`).
- **Best-of-$N$ Alignment (`BestOfN.lean`, `BestOfNTypeConvergence.lean`, `BestOfNEquivalence.lean`)**: Best-of-$N$ distribution $\pi_N$ with uniform tie-breaking and closed-form CDF representation (Definition 3, `bestOfNPMF`, `bestOfNPMF_apply_eq_cumul`), the 9-entry ternary non-product counterexample $\pi_2^2(0, 0) = 49/625 \ne (209/625)^2$ (Example 2 / Table 1, `example2BestOf2_table`, `example2BestOf2_not_product`), exchangeability under coordinate permutations (Lemma 5, `bestOfNPMF_comp_perm`, `bestOfNPMF_swap`), the KL upper bound $D_{\mathrm{KL}}(\pi_N \Vert p) \le \log N$ (Lemma 6, `realKL_bestOfNPMF_le_log`), exponential concentration of empirical types $t(Y^m)$ around $\phi_\delta$ for $N(m) = \max(1, \lfloor e^{m\delta} \rfloor)$ (Lemma 7 and Appendix C, `tendsto_bestOfNPMF_type_deviation`), asymptotic cross-entropy/reward equivalence (Lemma 8, `tendsto_bestOfNPMF_crossEntropy`), asymptotic KL equivalence $\lim_{m \to \infty} \frac{1}{m} D_{\mathrm{KL}}(\pi_{N(m)}^m \Vert \phi_\delta^{\otimes m}) = 0$ (Theorem 2, `tendsto_bestOfNPMF_klDiv`), and the open best-of-$N$ LDP conjecture (`BestOfNLDPConjecture`).
- **Concluding Remarks**: Section 5 (`main.tex:1103`) records empirical observations without formal mathematical theorems.

## Module Map

- `Papers/arxiv_2404_01730.lean`: Root module re-exporting all nine submodules.
- `Papers/arxiv_2404_01730/KLAlignment.lean`: Alignment distribution, discrete KL/cross-entropy, KL-constrained RL optimality, near-optimality closeness, Rényi cross-entropy, reward cumulants, and tilt semigroup law.
- `Papers/arxiv_2404_01730/Defs.lean`: Shared domain carrier `InSimplexInterior` ($\mathcal{S}^K_\zeta$).
- `Papers/arxiv_2404_01730/MemorylessTypes.lean`: Memoryless product tilting, optimal memoryless aligned model, empirical types, $m$-grained distributions, Example 1 ternary source, and tilted typical sets.
- `Papers/arxiv_2404_01730/MismatchedInfoLDP.lean`: Sequential LDP, tilted cross-entropy calculus, and mismatched information LDP (Theorem 3).
- `Papers/arxiv_2404_01730/RewardLDP.lean`: Aligned reward LDP (Theorem 1) and scaled cumulants via Varadhan's lemma (Corollary 1).
- `Papers/arxiv_2404_01730/BestOfN.lean`: Best-of-$N$ PMF and CDF formula, Example 2 non-product counterexample (Table 1), exchangeability (Lemma 5), and $\log N$ KL bound (Lemma 6).
- `Papers/arxiv_2404_01730/BestOfNTypeConvergence.lean`: Asymptotic concentration of empirical types under best-of-$N(m)$ (Lemma 7 and Appendix C).
- `Papers/arxiv_2404_01730/BestOfNEquivalence.lean`: Asymptotic reward equivalence (Lemma 8), asymptotic KL equivalence (Theorem 2), and `BestOfNLDPConjecture`.
- `Papers/arxiv_2404_01730/FormalizationNotes.lean`: Formal counterexamples on Example 1, standing-hypothesis non-vacuity witness, and sharp regime repairs.

## Formalization Notes

Two minor statement-level nuances in `main.tex` (`arXiv:2404.01730v1`) are formalized with machine-checked counterexamples, a standing-hypothesis non-vacuity witness (`Papers.arxiv_2404_01730.standingHypotheses_nonvacuous`), and sharp regime repairs in `Papers/arxiv_2404_01730/FormalizationNotes.lean`:

1. **Upper KL-budget range for the tilt parameter $\alpha(\delta)$ (Lemma 1, Lemma 4, Lemma 7, Lemma 8, and Theorem 2)**:
   Lemma 1 (`main.tex:373`), Lemma 4 (`main.tex:546`), Lemma 7 (`main.tex:988`), Lemma 8 (`main.tex:998`), and Theorem 2 (`main.tex:1024`) write $\delta \in [0, \log(1/\zeta)]$ (or $\Delta \ge 0$ in Lemma 1) and define $\alpha(\delta) \ge 0$ via $D_{\mathrm{KL}}(T(q, p, \alpha) \Vert p) = \delta$. Under Assumptions 1–2 ($p, q \in \mathcal{S}^K_\zeta$, $K \ge 2$), as $\alpha \to \infty$, $T(q, p, \alpha)$ converges to $\delta_{k_{\max}}$, so
   $$\sup_{\alpha \ge 0} D_{\mathrm{KL}}(T(q, p, \alpha) \Vert p) = -\log p(k_{\max}) < \log(1/\zeta).$$
   Using the ternary memoryless source from Example 1 ($p = (1/5, 3/10, 1/2)$, $q = (2/3, 1/9, 2/9)$, $\zeta = 1/10$) as a concrete counterexample witness, `Papers.arxiv_2404_01730.counterexample_klBudget_upperBound` shows that $\delta = 2 \in [0, \log(1/\zeta)]$ admits no $\alpha \ge 0$ with $D_{\mathrm{KL}}(T(q, p, \alpha) \Vert p) = 2$. The sharp repairs `Papers.arxiv_2404_01730.sharpRepair_klBudget_regime_general` and `Papers.arxiv_2404_01730.sharpRepair_klBudget_regime` establish unique existence of $\alpha(\delta) \ge 0$ on $[0, -\log p(k_{\max}))$ and saturation at the Dirac product $\delta_{k_{\max}}^{\otimes m}$ for $\delta \ge -\log p(k_{\max})$.

2. **Coordinate collision of $\phi_\delta = T(q, p, \alpha(\delta))$ in $\mathcal{S}^K_\zeta$ (Lemma 4)**:
   Lemma 4 (`main.tex:531`) states that $\phi_\delta^{\otimes m}$ satisfies Assumption 1 (`InSimplexInterior ζ`), which requires pairwise distinct symbol probabilities ($\phi_\delta(k) \ne \phi_\delta(k')$ for $k \ne k'$) alongside $\phi_\delta(k) > \zeta$. Using the ternary memoryless source from Example 1 at $\alpha^* = \log(3/2) / \log 6 > 0$ as a concrete counterexample witness for Lemma 4, `Papers.arxiv_2404_01730.counterexample_tilted_simplexInterior` verifies $0 < \delta^* = D_{\mathrm{KL}}(T(q, p, \alpha^*) \Vert p) < \log 5 < \log 10$ with $\phi_{\delta^*}(0) = \phi_{\delta^*}(1)$, so $\phi_{\delta^*} \notin \mathcal{S}^3_{1/10}$. The sharp repair `Papers.arxiv_2404_01730.sharpRepair_tilted_openSimplex` establishes strict positivity $\phi_\delta(k) > 0$ on the open simplex, which suffices for all downstream Large Deviation Principle and best-of-$N$ results.
