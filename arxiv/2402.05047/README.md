# Formalization of `arXiv:2402.05047`

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source checked: Tianlong Yu, *On the log-hyperconvexity index of pseudoconvex Hölder domains in $\mathbb{C}^n$*, `arXiv:2402.05047` (originally submitted February 2024; staged source `log-hyper.tex`, dated `2025-04-14`).

### 1. Global domain of validity for the double-logarithmic estimate (Theorem 1, Eq. (2) / Section 2, Eq. (2.41))

- **Source location**: `log-hyper.tex`, Theorem 1 (Eq. (2), lines 66–72) and Section 2 (Eq. (2.41), lines 254–257).
- **Description**: Theorem 1 displays the two-sided double-logarithmic estimate Eq. (2), and Section 2 (Eq. (2.41), lines 254–257) concludes that there exist constants $M_1, M_2 > 0$, $\tau > 0$, and a continuous negative plurisubharmonic exhaustion function $w$ on $\Omega$ such that
  $$-\frac{M_1}{(-\log d(z))^{\tau}\log(-\log d(z))} \le w(z) \le -\frac{M_2}{(-\log d(z))^{\tau}\log(-\log d(z))}$$
  holds `"for all z ∈ Ω"`. Because the global patching construction restricts active annuli $E'_n$ to boundary distances near $0$ and uses a constant truncation inside the interior, the double-logarithmic estimate holds near $\partial \Omega$ (specifically on a boundary collar $\{z \in \Omega \mid d(z) < \delta\}$ with $\delta < e^{-2}$, where $0 < -\log d(z)$ and $\log(-\log d(z)) > \log 2 > 0$). Globally, if $\sup_{z \in \Omega} d(z) \ge e^{-1}$, interior points can have $d(z) = e^{-1}$ (where $\log(-\log d(z)) = 0$), $e^{-1} < d(z) < 1$ (where $\log(-\log d(z)) < 0$, making both bounding fractions strictly positive rather than negative), or $d(z) \ge 1$ (where $-\log d(z) \le 0$).
- **Counterexamples**: On `Ω = Metric.ball (0 : EuclideanSpace ℂ (Fin n)) (1 / 2)` for every $n \ge 1$ (which satisfies `Ω.Nonempty`, `Bornology.IsBounded Ω`, `IsPseudoconvex Ω`, and `HasHolderBoundary Ω`):
  - `Papers.arxiv_2402_05047.counterexample_global_doubleLog_estimate_negative_ball_half` (`Papers/arxiv_2402_05047/LogHyperconvexityIndex.lean`) proves that at $z = 0 \in \Omega$ (where $d_\Omega(0) = 1 / 2 \in (e^{-1}, 1)$), any function with $w(0) \le 0$ strictly violates the lower bound of Eq. (2) / Eq. (2.41) for every $\tau \in \mathbb{R}$ and $M_1 > 0$.
  - `Papers.arxiv_2402_05047.counterexample_global_doubleLog_estimate_ball_half` (`Papers/arxiv_2402_05047/LogHyperconvexityIndex.lean`) proves further (without any sign assumption on $w$) that for every continuous function $w : \Omega \to \mathbb{R}$ and every $\tau, M_1 > 0$, there exists $z \in \Omega$ with $e^{-1} < d_\Omega(z) < 1 / 2$ (strictly negative nonzero denominator) where $w(z) < -M_1 / ((-\log d_\Omega(z))^\tau \log(-\log d_\Omega(z)))$.
- **Formalized Theorem Statements**:
  - `Papers.arxiv_2402_05047.exists_collar_doubleLog_exhaustion_and_pos_logHyperconvexityIndex`: establishes the complete conclusion of Theorem 1 (continuous strictly negative plurisubharmonic exhaustion $w$ on $\Omega$ with compact sublevel sets, `IsLogHyperconvexExponent Ω τ`, `0 < logHyperconvexityIndex Ω`, and `IsHyperconvex Ω`) with the two-sided estimate of Eq. (2) / Eq. (2.41) stated on an open boundary collar $\{z \in \Omega \mid d_\Omega(z) < \delta\}$ ($\delta \in (0, e^{-2})$).
  - `Papers.arxiv_2402_05047.exists_global_doubleLog_exhaustion_of_infDist_le`: establishes Eq. (2) / Eq. (2.41) globally for all $z \in \Omega$ under the sharp additional hypothesis $\exists \delta_{\max} < e^{-1},\ \forall z \in \Omega,\ d_\Omega(z) \le \delta_{\max}$ (which is always achievable up to a complex linear dilation).

## Source & Attribution

- **Title**: *On the log-hyperconvexity index of pseudoconvex Hölder domains in $\mathbb{C}^n$*
- **Author(s)**: Tianlong Yu
- **Copyright**: Copyright © 2025 Tianlong Yu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.05047 (`arXiv:2402.05047v6`, v2); arXiv math.CV (originally submitted February 2024; staged revision dated `2025-04-14`, `log-hyper.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, constructions, and theorems of Tianlong Yu's paper (`log-hyper.tex`, `arXiv:2402.05047`), formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms:

1. **Hyperconvexity and the Chen–Zheng log-hyperconvexity index** (`PaperLib.Analysis.SeveralComplexVariables.Hyperconvexity.Defs`, Definition 1, Eq. (1), lines 56–62):
   `Complex.IsHyperconvex`, `Complex.IsLogHyperconvexExponent`, and `Complex.logHyperconvexityIndex` ($\alpha_l(\Omega) \in [0, \infty]$) on complex normed spaces, together with complex-affine similarity invariance, benchmark evaluations on balls ($\alpha_l = \infty$) and punctured balls ($\alpha_l = 0$), and the implication `0 < logHyperconvexityIndex Ω → IsHyperconvex Ω`.
2. **Boundary-collar double-logarithmic exhaustion and positivity of $\alpha_l(\Omega)$** (`Papers.arxiv_2402_05047.exists_collar_doubleLog_exhaustion_and_pos_logHyperconvexityIndex`, `Papers.arxiv_2402_05047.logHyperconvexityIndex_pos_of_hasHolderBoundary`, `Papers.arxiv_2402_05047.isHyperconvex_of_hasHolderBoundary`, Theorem 1 (Eq. (2)) & Section 2 (Eq. (2.41)), lines 66–259):
   Every nonempty bounded pseudoconvex open set $\Omega \subseteq \mathbb{C}^n$ ($1 \le n$) with Hölder boundary (`HasHolderBoundary Ω`) admits $\tau > 0$, $\delta \in (0, e^{-2})$, $M_1, M_2 > 0$, and a continuous strictly negative plurisubharmonic exhaustion function $w : \mathbb{C}^n \to \mathbb{R}$ on $\Omega$ (with compact sublevel sets $\{z \in \Omega \mid w(z) \le c\}$ for every $c < 0$) satisfying the two-sided double-logarithmic estimate of Eq. (2) / Eq. (2.41) on the boundary collar $\{z \in \Omega \mid d_\Omega(z) < \delta\}$, yielding `Complex.IsLogHyperconvexExponent Ω τ`, `0 < Complex.logHyperconvexityIndex Ω`, and `Complex.IsHyperconvex Ω`.
3. **Global small-inradius estimate and boundary-collar scope note** (`Papers.arxiv_2402_05047.exists_global_doubleLog_exhaustion_of_infDist_le`):
   When additionally $\sup_{z \in \Omega} d_\Omega(z) \le \delta_{\max} < e^{-1}$ (which can always be achieved by an ambient complex dilation), Eq. (2) / Eq. (2.41) extends globally to all $z \in \Omega$. As documented in `## Formalization Notes`, Eq. (2) / Eq. (2.41) cannot hold globally on all $z \in \Omega$ when $\sup_{z \in \Omega} d_\Omega(z) \ge e^{-1}$ (for example on the Euclidean ball `Metric.ball 0 (1 / 2)`).

## Module Overview

### Shared Several-Complex-Variables Infrastructure (`PaperLib`)

* `PaperLib.Analysis.SeveralComplexVariables.Hyperconvexity.Defs`: `Complex.IsHyperconvex`, `Complex.IsLogHyperconvexExponent`, `Complex.logHyperconvexityIndex`, invariance properties, and ball / punctured-ball benchmarks.
* `PaperLib.Analysis.SeveralComplexVariables.Hyperconvexity.LocalGluing`: local characterization of continuous plurisubharmonic functions, convex-monotone post-composition, two-domain collar gluing (`Complex.pshGlue`), Richberg finite-cover max-patching (`Complex.richbergPatch`), and quadratic Levi compensation (`Complex.exists_add_norm_sq_isPlurisubharmonicOn`).
* `PaperLib.Analysis.SeveralComplexVariables.Hyperconvexity.OkaBoundaryDistance`: holomorphic pullback, biholomorphic invariance of `Complex.IsPseudoconvex`, frontier distance identity `infDist z (frontier Ω) = infDist z Ωᶜ > 0`, and Oka's boundary-distance plurisubharmonicity theorem.

### Paper Modules (`Papers.arxiv_2402_05047`)

* [`Papers/arxiv_2402_05047.lean`](Papers/arxiv_2402_05047/): Top-level re-export of all formalized paper modules.
* [`Papers/arxiv_2402_05047/GraphCoordinates.lean`](Papers/arxiv_2402_05047/GraphCoordinates.lean): Real-hyperplane decomposition (`imLast`, `imagNormal`, `realHyperplaneProj`), `holderBaseBall`, `holderGraphDomain` ($\Omega_t$), interior frontier characterization, pseudoconvexity of shifted local graph domains, and Oka boundary-distance plurisubharmonicity (Eq. (2.3), Eq. (2.4)).
* [`Papers/arxiv_2402_05047/ShiftDistanceBounds.lean`](Papers/arxiv_2402_05047/ShiftDistanceBounds.lean): Definition of `HasHolderBoundary` (Eq. (2.1)–(2.3)), ball and punctured-ball boundary benchmarks (`hasHolderBoundary_ball`, `not_hasHolderBoundary_punctured_ball`), shifted boundary-separation gaps `holderRelShiftGap` / `holderShiftGap` (Eq. (2.5)), and shifted boundary-distance inequalities (Eq. (2.9), Eq. (2.10), Eq. (2.25)).
* [`Papers/arxiv_2402_05047/HolderBoundaryCover.lean`](Papers/arxiv_2402_05047/HolderBoundaryCover.lean): Normalized finite Hölder boundary chart cover with smooth $C^2_c$ cutoffs and uniform iterated-logarithmic boundary-distance comparability (`exists_finite_holderBoundary_cover`, Eq. (2.26)).
* [`Papers/arxiv_2402_05047/AnnularPatching.lean`](Papers/arxiv_2402_05047/AnnularPatching.lean): Countable-annulus plurisubharmonic max-patching (`annularMaxPatch`, Eq. (2.7), Eq. (2.8), Eq. (2.30), Eq. (2.31)), interior constant truncation gluing (`collarConstantGlue`), and monotonicity of $\log(x + c) / \log x$.
* [`Papers/arxiv_2402_05047/LocalPatching.lean`](Papers/arxiv_2402_05047/LocalPatching.lean): Local patching sequences (`localPatchTerm`, `localPatchSeq`, Eq. (2.6), Eq. (2.11)–(2.17)), parameterized local family (`exists_localFamilyPatch`, Eq. (2.18)–(2.22)), exponent equalization and double-log profile bounds (`localLogLogProfile_bounds`, Eq. (2.23), Eq. (2.24)), and abstract distance comparability (`log_neg_log_comparable_of_shift_bounds`).
* [`Papers/arxiv_2402_05047/GlobalPatching.lean`](Papers/arxiv_2402_05047/GlobalPatching.lean): Global double-logarithmic patching sequences (`globalPatchTerm`, `globalBaseSeq`, `globalThresholdSeq`, Eq. (2.29)–(2.40)), collar exhaustion (`exists_globalLogLogPatch`), small-inradius global promotion (`exists_global_bounds_of_le_exp_neg_one`), and exponent admissibility (`isLogHyperconvexExponent_of_collar_logLog_bound`).
* [`Papers/arxiv_2402_05047/RichbergPatching.lean`](Papers/arxiv_2402_05047/RichbergPatching.lean): Richberg finite-cover collar family `w_fam t` (`exists_collar_richberg_family`, Eq. (2.27), Eq. (2.28)).
* [`Papers/arxiv_2402_05047/LogHyperconvexityIndex.lean`](Papers/arxiv_2402_05047/LogHyperconvexityIndex.lean): Main Theorem 1 (Eq. (2)) (`exists_collar_doubleLog_exhaustion_and_pos_logHyperconvexityIndex`, `exists_global_doubleLog_exhaustion_of_infDist_le`, `logHyperconvexityIndex_pos_of_hasHolderBoundary`, `isHyperconvex_of_hasHolderBoundary`), joint intended-domain witness (`exists_theorem_one_intended_domain_witness`), and global Eq. (2) / Eq. (2.41) counterexamples on `Metric.ball 0 (1 / 2)` (`counterexample_global_doubleLog_estimate_ball_half`, `counterexample_global_doubleLog_estimate_negative_ball_half`).

## Source-to-Lean Correspondence

| Compiled Source Item (`log-hyper.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Hyperconvexity (Section 1, line 52) | `Complex.IsHyperconvex` |
| Definition 1 (Eq. (1), lines 56–62) | `Complex.IsLogHyperconvexExponent`, `Complex.logHyperconvexityIndex` |
| Theorem 1 (Eq. (2), lines 66–72) | `exists_collar_doubleLog_exhaustion_and_pos_logHyperconvexityIndex`, `exists_global_doubleLog_exhaustion_of_infDist_le`, `logHyperconvexityIndex_pos_of_hasHolderBoundary`, `isHyperconvex_of_hasHolderBoundary` |
| Hölder boundary & local graphs (Section 2, Eq. (2.1)–(2.4), lines 77–91) | `HasHolderBoundary`, `holderBaseBall`, `holderGraphDomain`, `isPseudoconvex_holderGraphDomain` |
| Shift gap (Section 2, Eq. (2.5), lines 93–97) | `holderRelShiftGap`, `holderShiftGap`, `holderRelShiftGap_bounds`, `holderShiftGap_bounds` |
| Local shift inequalities (Section 2, Eq. (2.9)–(2.10), Eq. (2.25), lines 112–120) | `infDist_holderGraphDomain_add_relShiftGap_le`, `infDist_holderGraphDomain_add_shiftGap_le`, `infDist_holderGraphDomain_le_add_shift`, `infDist_holderGraphDomain_rpow_bounds` |
| Monotonicity of $\frac{\log(x+c)}{\log x}$ (Section 2, lines 129–130) | `log_add_div_log_le_of_le` |
| First (local) patching (Section 2, Eq. (2.6)–(2.22), lines 98–173) | `localPatchTerm`, `localPatchSeq`, `exists_localFamilyPatch`, `exists_local_chart_patch_family` |
| Equalization & comparability (Section 2, Eq. (2.23)–(2.26), lines 175–196) | `localLogLogProfile_bounds`, `log_neg_log_comparable_of_shift_bounds`, `log_neg_log_holderGraphDomain_sub_bounds`, `exists_finite_holderBoundary_cover` |
| Richberg cover patching (Section 2, Eq. (2.27)–(2.28), lines 197–206) | `exists_collar_richberg_family` |
| Second (global) patching (Section 2, Eq. (2.29)–(2.41), lines 208–259) | `globalPatchTerm`, `globalBaseSeq`, `globalThresholdSeq`, `exists_globalLogLogPatch`, `exists_global_bounds_of_le_exp_neg_one`, `isLogHyperconvexExponent_of_collar_logLog_bound` |
