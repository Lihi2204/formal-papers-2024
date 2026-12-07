# On Constrained Matchings, Stable Under Random Preferences (`arXiv:2406.10319v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of Boris Pittel, *On Constrained Matchings, Stable Under Random Preferences* (`arXiv:2406.10319v1`, 2024; DOI: `10.1002/rsa.70036`, *Random Structures & Algorithms*, 2025), formalized from `main.tex` (compiled lines 1–992; note that Theorem 1.7 part (ii) at `main.tex:903` is `%`-commented out in the compiled source and therefore excluded).

Two minor, repairable discrepancies in the source paper—the lower range of the exponent $\delta$ in Lemma 1.2 (`main.tex:339–342`) and the threshold exponent in Theorem 1.4 (`main.tex:608`, `650–652`)—are formally disproved via explicit counterexamples and proved in sharp repaired form (`-1/3 ≤ δ < 1/3` and `c > (1 + 1/(2Δ))^2`), with all downstream theorems proved unconditionally; see [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *On Constrained Matchings, Stable Under Random Preferences*
- **Author(s)**: Boris Pittel
- **Copyright**: Copyright © 2024–2025 Boris Pittel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.10319 (`arXiv:2406.10319v1`, 2024); DOI: https://doi.org/10.1002/rsa.70036 (*Random Structures & Algorithms*, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Architecture

- **Reusable `PaperLib` theory**:
  - `PaperLib/Combinatorics/Optimization/StableMatching.lean` (paired with `PaperLib/Combinatorics/Optimization/StableMatching`): Finite two-sided one-to-one stable matchings with arbitrary admissibility relations, score-based stability equivalence, sequential Gale–Shapley deferred acceptance (`≤ |U| · |V|` termination, stability, left-optimality, right-pessimality), the Gusfield–Irving Rural Hospitals theorem (`matchedLeft`, `matchedRight`, and cardinality invariance), total-rank invariance, and concrete finite witnesses.
- **Paper formalization (`Papers/arxiv-2406.10319/`, namespace `Papers.arxiv_2406_10319`)**:
  - `AsymptoticHelpers.lean`: Elementary exponential/logarithmic bounds, `kernelF z = (1 - exp(-z))/z` log-derivative Lipschitz bounds, Feller-type integral bounds, and Laplace concave-integral upper bounds.
  - `UniformSpacings.lean`: Uniform spacing law via Dirichlet(1) / normalized i.i.d. exponentials, cube-sum disintegration identities (`(A)`–`(C)`), and Lemma 1.2 maximum-spacing tails and convergence in probability.
  - `SpacingSecondMoment.lean`: Second moment `U_ℓ = ∑ L_j^2` large-deviation bounds (repaired `-1/3 ≤ δ < 1/3`), `ℓ U_ℓ →_p 2`, `P(U_ℓ ≤ 3/ℓ) → 1`, and the Lemma 1.2 counterexample at `δ = -1/2`.
  - `Model.lean`: Canonical product probability space `(ModelSpace n, constrainedModelLaw n p)`, abstract predicate `HasConstrainedModelLaw` with `3n^2`-entry `iIndepFun` equivalence and non-vacuity witness `canonicalModel_hasConstrainedModelLaw`, a.e. tie-freeness, observables (`completeStableCount`, `partialStableSize`, `minTotalRankLeft/Right`, `maxTotalRankLeft/Right`), Gale–Shapley rank extremality, transpose/permutation symmetries, and distribution transfer lemmas.
  - `RankGenerating.lean` & `EdgeSplit.lean`: Rank-generating polynomial `rankGenPoly`, Chernoff coefficient tail bounds, diagonal/off-diagonal coordinate decomposition, and off-diagonal conditional fiber measures.
  - `IntegralFormulas.lean` & `MatchingBounds.lean`: Exact integral formulas `(3)`, `(4)`, `(6)`, `(6.5)`, `(7)`, and `(6.6)`, monotonicity of stability probability in `p`, and rank-tail union bounds.
  - `ExpectedCountBounds.lean` & `SupercriticalBounds.lean`: Upper and lower bounds on `E[S_n]` across subcritical and supercritical regimes.
  - `CriticalThreshold.lean`: Theorem 1.1 (`E[S_n] → 0` for `p ≤ (log^2 n / n)(1 - α log log n / log n)`, `α > 2`; `E[S_n] → ∞` for `p ≥ log^2 n / n`).
  - `PartialMatchingBounds.lean`: Theorem 1.3 (lower tail of `L_n` for `p ≫ 1/n`, `γ > 2`).
  - `PartialMatchingThreshold.lean`: Theorem 1.4 (repaired threshold `c > (1 + 1/(2Δ))^2`, completeness for `c > 9/4`, tightness of `n - L_n` for `c > 1`, and Theorem 1.4 divergence witnesses at `Δ = 1, c = 2`).
  - `SubcriticalMatchingSize.lean`: Theorem 1.5 (super-polynomial upper tail of `L_n` for `p ≤ c log^2 n / n`, `c < 1`).
  - `RankTailBounds.lean`, `SubcriticalRanksLower.lean`, & `SubcriticalRanks.lean`: Theorem 1.6 (concentration of `Q_n^{(-)}, Q_n^{(+)}, R_n^{(-)}, R_n^{(+)}` around `(p n^3)^{1/2}` for `p = c log^2 n / n`, `c < 1`).
  - `SupercriticalRanks.lean`: Theorem 1.7 (i) (lower bound `(1 - ε) n log n` on `Q_n^{(-)}, R_n^{(-)}` for `p ≥ c log^2 n / n`, `c > 9/4`).
  - `Papers/arxiv-2406.10319.lean`: Top-level public re-export umbrella.

## Source Correspondence

| Source Item (`main.tex`) | Lean 4 Declaration(s) |
| --- | --- |
| Standing model `(X, Y, A)` & non-vacuity (`L110–145`, `L137`) | `Papers.arxiv_2406_10319.ModelSpace`, `constrainedModelLaw`, `HasConstrainedModelLaw`, `hasConstrainedModelLaw_iff_iIndepFun`, `canonicalModel_hasConstrainedModelLaw` |
| Eq. `(3)` & monotonicity in `p` (`L151–154`) | `expectedCompleteStableCount_eq`, `prob_diagCompleteStable_eq`, `diagStabilityProb_mono`, `expectedCompleteStableCount_mono` |
| Eq. `(4)` (`L192–195`) | `prob_diagCompleteStable_and_totalRankLeft_eq` |
| Sec. 1.2 Proposal algorithm & Rural Hospitals (`L204–220`) | `StableMatching.isStable_galeShapley`, `StableMatching.not_canPropose_iterate_card_mul`, `StableMatching.matchedLeft_eq_of_isStable`, `StableMatching.matchedRight_eq_of_isStable`, `StableMatching.card_eq_of_isStable` |
| Eqs. `(6)`, `(6.5)`, `(7)`, `(6.6)` (`L246–290`) | `prob_galeShapley_eq_diagPartialMatching_le`, `prob_partialStableSize_eq_le`, `prob_partialStableSize_eq_le_expectedComplete`, `prob_diagPartialStable_and_totalRankLeft_eq` |
| Theorem 1.1 (i)–(ii) (`L293–296`) | `expectedCompleteStableCount_tendsto_zero`, `expectedCompleteStableCount_tendsto_atTop` (+ `HasConstrainedModelLaw.*`) |
| Eqs. `(A)`, `(B)`, `(C)` (`L303–315`) | `integral_cube_comp_sum_normalize_eq`, `integral_cube_comp_sum_eq`, `integral_cube_comp_sum_le` |
| Lemma 1.2 (`L330–343`, repaired) | `tendstoInProb_maxSpacing_div`, `tendstoInProb_mul_sumSqSpacing`, `maxSpacing_lowerTail_isBigO`, `maxSpacing_upperTail_tendsto_one`, `sumSqSpacing_largeDeviation`, `sumSqSpacing_largeDeviation_false_neg_half` |
| Theorem 1.3 (`L565–572`) | `partialStableSize_lowerTail_asymptotic`, `partialStableSize_lowerTail_superPoly`, `partialStableSize_lowerTail_tendsto_one`, `partialStableSize_unmatched_littleO` (+ `HasConstrainedModelLaw.*`) |
| Theorem 1.4 (`L608–610`, repaired) | `partialStableSize_threshold_le_sub`, `partialStableSize_threshold_le_sub_real`, `partialStableSize_eq_n_tendsto_one`, `partialStableSize_unmatched_tight`, `theorem3_threshold_discrepancy`, `theorem3_line650_bound_tendsto_atTop`, `theorem3_firstMoment_ell_pred_tendsto_atTop` (+ `HasConstrainedModelLaw.*`) |
| Theorem 1.5 (`L655–657`) | `partialStableSize_upperTail_exp`, `partialStableSize_upperTail_superPoly`, `partialStableSize_upperTail_tendsto_zero` (+ `HasConstrainedModelLaw.*`) |
| Theorem 1.6 (`L704–706`) | `totalRankLeft_subcritical_concentration`, `totalRankRight_subcritical_concentration` (+ `_of_lt_one` & `HasConstrainedModelLaw.*`) |
| Theorem 1.7 (i) (`L902–904`) | `minTotalRankLeft_supercritical_lowerTail`, `minTotalRankLeft_supercritical_lowerBound`, `minTotalRankRight_supercritical_lowerBound` (+ `HasConstrainedModelLaw.*`) |

## Formalization Notes

This document records genuine mathematical discrepancies identified in Boris Pittel, *On Constrained Matchings, Stable Under Random Preferences* (`arXiv:2406.10319v1`, `main.tex`), together with formal Lean 4 counterexamples, sharp repaired theorems, and verification that all downstream results in the paper remain unaffected.

---

### 1. Lemma 1.2 (`main.tex:339–342`): Lower Range of $\delta$ in the Large-Deviation Bound for $\ell U_\ell$

### Source Claim
In Lemma 1.2 (`main.tex:339–342`), it is stated that for every $\delta < \tfrac{1}{3}$,
$$\mathbb{P}\!\left(\left|\frac{\ell U_\ell}{2} - 1\right| \ge \ell^{-\delta}\right) = O\!\left(e^{-\Theta(\ell^{1/3 - \delta})}\right),$$
where $U_\ell = \sum_{j=1}^{\ell} L_j^2$ is the sum of squares of uniform spacings on $[0, 1]$.

### Discrepancy and Counterexample
The stated bound fails when $\delta < -\tfrac{1}{3}$. In particular, at $\delta = -\tfrac{1}{2}$ (so $\ell^{-\delta} = \ell^{1/2}$ and $\ell^{1/3 - \delta} = \ell^{5/6}$), forcing a single uniform spacing $L_1$ to satisfy $L_1 \ge \sqrt{2(1 + \ell^{1/2})/\ell} = \Theta(\ell^{-1/4})$ already ensures $\ell U_\ell / 2 - 1 \ge \ell^{1/2}$, and occurs with probability
$$\mathbb{P}\!\left(L_1 \ge \sqrt{\frac{2(1 + \ell^{1/2})}{\ell}}\right) = \left(1 - \sqrt{\frac{2(1 + \ell^{1/2})}{\ell}}\right)^{\ell - 1} \ge \exp\!\left(-4\ell^{3/4}\right)$$
for all sufficiently large $\ell$, which decays strictly slower than $C \exp(-c \ell^{5/6})$ for every $c, C > 0$. (Moreover, for $\delta < -1$, since $U_\ell \le 1$, we have $|\ell U_\ell / 2 - 1| \le \max(1, \ell/2 - 1) < \ell^{-\delta}$ for large $\ell$, so the event is empty for $\delta < -1$ while failing the stated exponential rate on $[-1, -1/3)$.)

### Formal Counterexample and Sharp Repair
- **Counterexample theorem (`δ = -1/2`)**: `Papers.arxiv_2406_10319.sumSqSpacing_largeDeviation_false_neg_half` (`Papers/arxiv-2406.10319/SpacingSecondMoment.lean:1190`) proves under standard Lean axioms that for all $c > 0$ and $C > 0$, the bound fails infinitely often at $\delta = -1/2$.
- **Sharp repaired theorem (`-1/3 ≤ δ < 1/3`)**: `Papers.arxiv_2406_10319.sumSqSpacing_largeDeviation` (`Papers/arxiv-2406.10319/SpacingSecondMoment.lean:1103`) proves the exponential large-deviation estimate for all $\delta \in [-1/3, 1/3)$.
- **Downstream impact**: All subsequent arguments in the paper apply Lemma 1.2 only for $\delta \in (0, 1/3)$ (specifically $\delta = 1/6$ in `tendstoInProb_mul_sumSqSpacing` and `prob_sumSqSpacing_le_three_div_tendsto_one`), so every downstream theorem holds without modification.

---

### 2. Theorem 1.4 (`main.tex:608–610` and `650–652`): Threshold Exponent for Fixed Matching Deficit $\Delta$

### Source Claim
In Theorem 1.4 (`main.tex:608–610`), it is stated:
> If $p \ge c\tfrac{\log^2 n}{n}$, $c > 1 + \tfrac{1}{2\Delta}$, then $\mathbb{P}(\mathcal{L}_n \le n - \Delta) \to 0$. In words, if $p > c\tfrac{\log^2 n}{n}$, $c > 1$, then the number of unmatched men and women is bounded in probability. In particular, for $c > \tfrac{9}{4}$, then whp $\mathcal{L}_n = n$.

In the proof (`main.tex:650–652`), the sum over $\ell \le n - \Delta$ is bounded by
$$n \cdot \exp\!\left[2\Delta\left(\log n - (1+o(1))c^{1/2}\log n\right)\right] = O\!\left(\exp\!\left[(2\Delta + 1 - (1+o(1)))2\Delta c^{1/2}\log n\right]\right) \to 0,$$
followed by the condition "if $c > \bigl(1 + \tfrac{1}{2\Delta}\bigr)^{1/2}$".

### Discrepancy and Counterexample
In `main.tex:650`, combining the leading factor $n = \exp(\log n)$ with $\exp[2\Delta(\log n - (1+o(1))c^{1/2}\log n)]$ gives
$$\exp\!\left[\left(2\Delta + 1 - 2\Delta c^{1/2}(1 + o(1))\right)\log n\right],$$
where the parenthesization in `main.tex:650` was mis-factored. Vanishing of the exponent $2\Delta + 1 - 2\Delta c^{1/2} < 0$ is equivalent to $c^{1/2} > 1 + \tfrac{1}{2\Delta}$, i.e.,
$$c > \left(1 + \frac{1}{2\Delta}\right)^2,$$
rather than $c > 1 + \tfrac{1}{2\Delta}$ (`main.tex:608`) or $c > \bigl(1 + \tfrac{1}{2\Delta}\bigr)^{1/2}$ (`main.tex:652`). At $\Delta = 1$, the sharp condition $\bigl(1 + \tfrac{1}{2\Delta}\bigr)^2 = \tfrac{9}{4}$ matches the paper's own specialization $c > \tfrac{9}{4}$ (`main.tex:609`). By contrast, at $\Delta = 1$ and $c = 2$ (which satisfies both $2 > 1 + \tfrac{1}{2}$ and $2 > \sqrt{1 + \tfrac{1}{2}}$), not only does the line-650 heuristic bound diverge to $+\infty$, but the exact `(6.5)`/`(15.01)` first-moment union-bound summand at $\ell = n - 1$ itself diverges to $+\infty$ at rate $\Omega(n^{3 - 2\sqrt{2}} / \log n)$ (with $3 - 2\sqrt{2} > 0$).

### Formal Counterexample Witnesses and Sharp Repair
- **Numeric discrepancy witness (`Δ = 1, c = 2`)**: `Papers.arxiv_2406_10319.theorem3_threshold_discrepancy` (`Papers/arxiv-2406.10319/PartialMatchingThreshold.lean:651`) proves $1 + \tfrac{1}{2} < 2$ and $\sqrt{1 + \tfrac{1}{2}} < 2$, whereas $2 < \bigl(1 + \tfrac{1}{2}\bigr)^2$ and $3 - 2\sqrt{2} > 0$.
- **Line-650 bound divergence (`Δ = 1, c = 2`)**: `Papers.arxiv_2406_10319.theorem3_line650_bound_tendsto_atTop` (`Papers/arxiv-2406.10319/PartialMatchingThreshold.lean:660`) proves $n \exp(2(\log n - \sqrt{2}\log n)) \to +\infty$.
- **First-moment union-bound divergence (`ℓ = n - 1, c = 2`)**: `Papers.arxiv_2406_10319.theorem3_firstMoment_ell_pred_tendsto_atTop` (`Papers/arxiv-2406.10319/PartialMatchingThreshold.lean:840`) proves that for $p_2(n) = \min(1, 2\log^2 n / n)$, the $\ell = n - 1$ union-bound term $\binom{n}{n-1}^2 (n-1)! \, I_{n, n-1}(p_2(n))$ diverges to $+\infty$.
- **Sharp repaired theorems (`c > (1 + 1/(2Δ))^2`)**: `Papers.arxiv_2406_10319.partialStableSize_threshold_le_sub` (`Papers/arxiv-2406.10319/PartialMatchingThreshold.lean:327`) and `Papers.arxiv_2406_10319.partialStableSize_threshold_le_sub_real` (`Papers/arxiv-2406.10319/PartialMatchingThreshold.lean:520`), together with the $\Delta = 1$ complete-matching corollary `partialStableSize_eq_n_tendsto_one` (`c > 9/4`) and the boundedness-in-probability statement `partialStableSize_unmatched_tight` (`c > 1`).
- **Downstream impact**: All subsequent results (Theorems 1.5, 1.6, and 1.7 (i)) use only the $c > 9/4$ case (for $\mathcal{L}_n = n$ whp) and the $c < 1$ subcritical regime, so every downstream theorem holds intact.

---

### 3. Harmless Typographical Notes in `main.tex`

- **Eqs. `(4)` and `(6.6)` (`main.tex:194`, `287`)**: Inside the product under $[\xi^{k-n}]$ (resp. $[\xi^{k-\ell}]$), the dummy variable is printed as $z$ rather than $\xi$; formalized with $\xi$ via `rankGenPoly`.
- **Proof of Theorem 1.1 (ii) (`main.tex:497`, `508`)**: Line 497 prints $t_j = \sum_{i \neq j} x_j^2$ for $\sum_{i \neq j} x_i^2$, and line 508 prints $\tfrac{2\eta^2}{n}$ for $\tfrac{3\eta^2}{2n}$ under $t/s^2 \le 3/n$; `SupercriticalBounds.lean` formalizes the exact bound from $t/s^2 \le 3/n$.
- **Theorem 1.3 (`main.tex:571`) and Theorem 1.5 (`main.tex:665`, `670`)**: Line 571 prints $c$ for $\gamma$ in prose, and lines 665, 670 print exponent $n$ for $\ell$ in display formulas where the argument operates on the $\ell \times \ell$ submatrix (`SubcriticalMatchingSize.lean` proves the exact $\ell$-exponent bounds).
