# Formalization of `arXiv:2408.05168`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Laura Eslava, Sergio I. López, and Marco L. Ortiz, *A degree-biased cutting process for random recursive trees*, `arXiv:2408.05168v2` (`Arxive2.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A degree-biased cutting process for random recursive trees*
- **Author(s)**: Laura Eslava, Sergio I. López, Marco L. Ortiz
- **Copyright**: Copyright © 2025 Laura Eslava, Sergio I. López, Marco L. Ortiz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.05168 (`arXiv:2408.05168`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All definitions, intermediate constructions, and theorems in `Papers.arxiv_2408_05168` and its supporting `PaperLib` library modules (`PaperLib.Combinatorics.LabeledTree.{IncreasingTree,ChildDegree}` and `PaperLib.Probability.RandomWalk.BarrierWalk.{Basic,Renewal,SlowlyVaryingMean,CauchyTailKernel,CauchyCLT,CauchyExceedance,CauchyLimit}`) are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero conjecture assumptions.

Every numbered definition, lemma, proposition, theorem, corollary, and equation in the compiled source `Arxive2.tex` (`arXiv:2408.05168v2`) is formalized inside `namespace Papers.arxiv_2408_05168`. Two published/preprint statements in the paper—Proposition 2.2 and Theorem 1.6(3)—are mathematically false as literally printed due to omitted second-order centering hypotheses/terms; for both, the Lean formalization provides compiling counterexamples/disproofs of the literal claims together with proofs of the sharp repaired statements (see [Formalization Notes](#formalization-notes)).

## Module Map

| Module | Source Coverage | Key Lean Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2408_05168/Defs.lean) | Defs 1.1, 1.4, Eqs. (2), (17), (18) | `RecursiveTree`, `rrtMeasure`, `OneCutSpace`, `oneCutMeasure`, `cuttingTreeSeq`, `deletionCuts`, `harmonicJumpPMF`, `harmonicWalkMeasure`, `harmonicBarrierJumps` |
| [`SplittingAndSize.lean`](Papers/arxiv_2408_05168/SplittingAndSize.lean) | Lemma 3.1, Eq. (10), Props 1.2 & 1.3 (Eq. (1)) | `pointedIncreasingTreeEquiv`, `oneCutMeasure_relabeled_cut_and_root`, `oneCutMeasure_relabeled_cut_full`, `expected_root_childDeg_eq_harmonic`, `map_cond_oneCutMeasure_root_eq_rrtMeasure`, `oneCutMeasure_cutSubtreeSize_eq` |
| [`RecursiveDistribution.lean`](Papers/arxiv_2408_05168/RecursiveDistribution.lean) | Prop 3.2 (Eqs. (11), (12)), Eqs. (13), (14), (15), Rmk 3.3 | `measureReal_deletionCuts_eq_one`, `measureReal_deletionCuts_eq_of_two_le`, `cutSizeWeight`, `no_pmf_cond_eq_cutSize`, `no_measure_div_Iic_eq_cutSize`, `isEquivalent_oneCutMeasure_cutSubtreeSize_self` |
| [`Domination.lean`](Papers/arxiv_2408_05168/Domination.lean) | Eqs. (16), (19), (20), (21), Thm 1.5 | `measureReal_harmonicBarrierJumps_eq_of_two_le`, `cond_harmonicJump_ge_cutSize`, `measureReal_le_deletionCuts_le_harmonicBarrierJumps`, `isStochasticallyDominated_deletionCuts_harmonicBarrierJumps`, `exists_isMonotoneCoupling_deletionCuts_harmonicBarrierJumps`, `strict_domination_witness_four` |
| [`UniformCutsAndBarrierWalk.lean`](Papers/arxiv_2408_05168/UniformCutsAndBarrierWalk.lean) | Prop 2.1, repaired Prop 2.2 + counterexample, Eqs. (3), (4), $X_n$ | `prop_esp_Mn`, `prop_conv_Mn_repaired`, `prop_conv_Mn_charFun_repaired`, `prop_conv_Mn_literal_counterexample`, `oneCutMeasure_uniformSize_eq`, `map_cond_oneCutMeasure_uniformRoot_eq_rrtMeasure`, `cauchyTailPMF_cond_Iio_eq_uniformSize`, `uniformDeletionCuts` |
| [`UniformCutAsymptotics.lean`](Papers/arxiv_2408_05168/UniformCutAsymptotics.lean) | Sec 2.1 ($X_n \stackrel{d}{=} M_n$), Eqs. (5), (6) | `measureReal_uniformDeletionCuts_eq_rec`, `map_uniformDeletionCuts_eq_map_cauchyTailIID`, `eq_esp_Mn_expectation`, `eq_esp_Mn_wlln`, `eq_esp_Xn_expectation`, `eq_esp_Xn_wlln`, `eq_conv_Xn`, `eq_conv_Xn_charFun` |
| [`HarmonicJumpAsymptotics.lean`](Papers/arxiv_2408_05168/HarmonicJumpAsymptotics.lean) | Eq. (22), Thm 1.6(1)–(2), repaired Thm 1.6(3) + literal disproof | `harmonicWalkMeasure_real_tail_ge`, `harmonicWalkMeasure_real_tail_equiv`, `sum_Icc_harmonicWalkMeasure_tail_eq`, `abs_integral_harmonicWalk_tailLt_sub`, `thm_J_mean_equiv`, `thm_J_wlln`, `thm_J_limit_repaired`, `thm_J_charFun_repaired`, `thm_J_literal_disproof`, `prop_conv_Mn_literal_counterexample_harmonic` |
| [`Coalescent.lean`](Papers/arxiv_2408_05168/Coalescent.lean) | Sec 4, Eq. (24), Prop 4.1 (Eqs. (25), (26)), non-consistency | `singleMergePartition`, `CoalescentSpace`, `coalescentMeasure`, `firstStepCoalescentAt`, `degreeBiasedCoalescentRate_eq_of_lt`, `degreeBiasedCoalescentRate_self`, `isLambdaConsistent_bolthausenSznitmanRate`, `degreeBiasedCoalescentRate_consistency_defect`, `not_isLambdaConsistent_degreeBiasedCoalescentRate` |

## Formalization Notes

This note documents two mathematical discrepancies found during the formalization of Laura Eslava, Sergio I. López, and Marco L. Ortiz, *A degree-biased cutting process for random recursive trees*, `arXiv:2408.05168v2` (`Arxive2.tex`), together with the corresponding compiling counterexamples and repaired statements in Lean 4 under standard Lean axioms.

### 1. Proposition 2.2 (`Arxive2.tex:316-324`)

### Discrepancy

Proposition 2.2 paraphrases Iksanov and Möhle (2008, Theorem 1.4) by assuming $\mathbf{P}(\xi \ge n) \sim \ell(n)/n$ with $\ell$ slowly varying, $\mathbf{E}[\xi] = \infty$, and positive functions $a, b, c$ satisfying:

- (i) $\lim_{x\to\infty} x\,\mathbf{P}(\xi \ge c(x)) = 1$,
- (ii) $b(\varphi(x)) \sim \varphi(b(x)) \sim x$, where $\varphi(x) := x \int_0^{c(x)} \mathbf{P}(\xi > y)\,dy$, and
- (iii) $a(x) \sim x^{-1} b(x) c(b(x))$,

concluding that $(M_n - b(n)) / a(n)$ converges in distribution to the spectrally negative $1$-stable variable $X$ with characteristic function $\exp(it\ln|t| - \frac{\pi}{2}|t|)$.

As stated, conditions (i)–(iii) are insufficient for distributional convergence: since $a(x) = o(b(x))$, replacing $b(x)$ by $b(x) + \psi(x)$ with $a(x) \ll \psi(x) = o(b(x))$ preserves all asymptotic equivalences in (i)–(iii) while shifting $(M_n - b(n)) / a(n)$ to $+\infty$ or $-\infty$. The missing hypothesis from Iksanov and Möhle (2008, Theorem 1.4, Eq. (1.8)) is the second-order centering condition
$$
\lim_{n \to \infty} \frac{n - \varphi(b(n)) + \gamma\, c(b(n))}{c(b(n))} = 0,
$$
where $\gamma$ is the Euler–Mascheroni constant. Conversely, once $\varphi(b(x)) \sim x$ and the centering condition above hold alongside (i) and (iii), both $\mathbf{E}[\xi] = \infty$ and $b(\varphi(x)) \sim x$ are automatically implied / not needed for the convergence proof.

### Compiling Counterexamples and Repaired Theorems

- **Everywhere-positive counterexample for $\mathbf{P}(\xi \ge n) = 1/n$** (`UniformCutsAndBarrierWalk.lean`, `Papers.arxiv_2408_05168.prop_conv_Mn_literal_counterexample`): on `(ℕ → ℕ, cauchyTailIIDMeasure)` with $c_{\mathrm{bad}}(x) = \max(x, 1)$, $b_{\mathrm{bad}}(x) = \max(x / \ln\max(x, e^2), 1)$, and $a_{\mathrm{bad}}(x) = \max(x / (\ln\max(x, e^2))^2, 1)$, all functions are strictly positive everywhere on $\mathbb{R}$, $\mathbf{E}[\xi_0] = \infty$, $\mathbf{P}(\xi_0 \ge n) = 1/n$, and conditions (i)–(iii) all hold, yet for every $K \in \mathbb{R}$, $\mathbf{P}((M_n - b_{\mathrm{bad}}(n))/a_{\mathrm{bad}}(n) \le K) \to 0$ and the normalized sequence fails to converge in distribution to any real probability law.
- **Everywhere-positive counterexample for $\zeta$** (`HarmonicJumpAsymptotics.lean`, `Papers.arxiv_2408_05168.prop_conv_Mn_literal_counterexample_harmonic`): on `(HarmonicWalkSpace, harmonicWalkMeasure)` with $c_J(x) = x\ln x$, $b_{J,\mathrm{bad}}(x) = 2x(\ln x)^{-2}$, and $a_J(x) = 4x(\ln x)^{-3}$ (clamped at $x = e^4$), all literal hypotheses of Proposition 2.2 hold simultaneously, yet $(M_n - b_{J,\mathrm{bad}}(n))/a_J(n)$ diverges to $+\infty$ in probability and fails to converge in distribution.
- **Repaired theorems** (`UniformCutsAndBarrierWalk.lean`, `Papers.arxiv_2408_05168.prop_conv_Mn_repaired` and `prop_conv_Mn_charFun_repaired`): restore the centering condition $\frac{n - \varphi(b(n)) + \gamma c(b(n))}{c(b(n))} \to 0$ and prove both distributional convergence to `spectrallyNegOneStableMeasure` and pointwise characteristic-function convergence.

### 2. Theorem 1.6(3) (`Arxive2.tex:272-276, 512-538`)

### Discrepancy

Theorem 1.6(3) states that for the harmonic jump distribution $\mathbf{P}(\zeta = k) = H_{k-1}/(k(k+1))$,
$$
\frac{J_n}{n}(\ln n)^3 - 2\ln n \stackrel{d}{\longrightarrow} 4X.
$$
In `Arxive2.tex:512-538`, the proof evaluates Proposition 2.2 with $a_J(x) = 4x(\ln x)^{-3}$, $b_{J,\mathrm{bad}}(x) = 2x(\ln x)^{-2}$, and $c_J(x) = x\ln x$. However, the truncated mean of $\zeta$ satisfies
$$
m^*(u) := \int_0^u \mathbf{P}(\zeta > y)\,dy = \frac{1}{2}(\ln u)^2 + (\gamma + 1)\ln u + O(1) \qquad (u \ge 2)
$$
(`HarmonicJumpAsymptotics.lean`, `Papers.arxiv_2408_05168.abs_integral_harmonicWalk_tailLt_sub`), and since $\ln(b_{J,\mathrm{bad}}(x)) = \ln x - 2\ln\ln x + \ln 2 + O(\frac{\ln\ln x}{\ln x})$, expanding $\varphi(b_{J,\mathrm{bad}}(x))$ gives
$$
\frac{x - \varphi(b_{J,\mathrm{bad}}(x)) + \gamma c_J(b_{J,\mathrm{bad}}(x))}{c_J(b_{J,\mathrm{bad}}(x))}
= \ln\ln x - (1 + \ln 2) + o(1) \longrightarrow +\infty.
$$
Consequently, the centering sequence omits a diverging second-order term, shifting $\frac{J_n}{n}(\ln n)^3 - 2\ln n$ upward by $4\ln\ln n - 4(1 + \ln 2)$. Note also minor slips in `Arxive2.tex:510` ($\ell(x) = (\ln n)^2/2$), `Arxive2.tex:528`–`530` (missing factors of $2$ and $4$ in the asymptotic display), and `Arxive2.tex:532` (citing Proposition 2.1 instead of Proposition 2.2).

### Compiling Disproof and Repaired Limit Theorems

- **Disproof of the literal claim** (`HarmonicJumpAsymptotics.lean`, `Papers.arxiv_2408_05168.thm_J_literal_disproof`): proves that for every $K \in \mathbb{R}$,
  $$
  \mathbf{P}\!\left(\frac{J_n}{n}(\ln n)^3 - 2\ln n \le K\right) \longrightarrow 0 \qquad (n \to \infty),
  $$
  and that $\frac{J_n}{n}(\ln n)^3 - 2\ln n$ fails to converge in distribution to any real probability measure.
- **Repaired Theorem 1.6(3)** (`HarmonicJumpAsymptotics.lean`, `Papers.arxiv_2408_05168.thm_J_norm_limit_repaired`, `thm_J_limit_repaired`, `thm_J_law_tendsto_repaired`, `thm_J_charFun_repaired`): using the sharp second-order centering
  $$
  b_{J,\mathrm{good}}(x) = \frac{2x}{(\ln x)^2} + \frac{4x\ln\ln x - 4(1 + \ln 2)x}{(\ln x)^3} \qquad (x \ge e^4),
  $$
  proves $(J_n - b_{J,\mathrm{good}}(n))/a_J(n) \stackrel{d}{\longrightarrow} X$ and the rearranged weak and characteristic-function limits
  $$
  \frac{J_n}{n}(\ln n)^3 - 2\ln n - 4\ln\ln n + 4(1 + \ln 2) \stackrel{d}{\longrightarrow} 4X.
  $$
