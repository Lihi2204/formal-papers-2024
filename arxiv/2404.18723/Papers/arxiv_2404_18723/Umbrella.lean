/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. Akansha, "Exploring Chebyshev Polynomial Approximations: Error Estimates for Functions of
Bounded Variation", arXiv:2404.18723 (v1), https://arxiv.org/abs/2404.18723. Original paper
copyright (c) 2024 S. Akansha, licensed under Creative Commons Attribution 4.0 International
(CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2404_18723.Preliminaries
public import Papers.arxiv_2404_18723.ChebyshevTVar
public import Papers.arxiv_2404_18723.DecayBounds
public import Papers.arxiv_2404_18723.ErrorEstimates
public import Papers.arxiv_2404_18723.NumericalComparison

/-!
# Exploring Chebyshev Polynomial Approximations: Error Estimates for Functions of Bounded Variation

Root export module for S. Akansha,
*"Exploring Chebyshev Polynomial Approximations: Error Estimates for Functions of Bounded
Variation"* (`arXiv:2404.18723v1`, CC BY 4.0).

## Module Inventory

* `Papers.«arxiv-2404.18723».Preliminaries` — Section 2: Chebyshev polynomials of the first kind on
  $[-1, 1]$ and $[a, b]$, Gauss–Chebyshev quadrature nodes, exact and approximate Chebyshev
  coefficients, the aliasing identity (`ident_chebyshevApproxAccur`), and the $L^1([a, b])$ tail
  bounds for general Chebyshev approximations (`eLpNorm_chebyshevPartialSum_sub_approx_le_interval`,
  `integral_chebyshevPartialSum_sub_approx_le_interval`), together with bounded-variation and $L^1$
  counterexamples to the unguarded infinite-sum statements in Lemma 2.1 and Lemma 2.2.
* `Papers.«arxiv-2404.18723».ChebyshevTVar` — Section 3 (Eq. 3.2 & Remark 3.1): classical and
  distributional Chebyshev $T$-variation $\mathcal{V}_T(a, b; g)$ on $[a, b]$, exact evaluation
  formulas for absolutely continuous and piecewise-FTC functions with jump discontinuities, and
  separation from ordinary Jordan total variation.
* `Papers.«arxiv-2404.18723».DecayBounds` — Section 3 (Theorem 3.1, Lemma 3.1, Theorem 3.2):
  Majidian's $O(j^{-(k+1)})$ Chebyshev coefficient decay bound on $[a, b]$ (`thm_coeffbound`), the
  exact $p$-fold integration-by-parts recurrence for $c_j(a, b; f)$ including the desingularized
  boundary case $j = p$ (`thm_c_jformula`), and Xiang's sharper bounded-variation decay bound
  (`thm_decayc_jinV_k`).
* `Papers.«arxiv-2404.18723».ErrorEstimates` — Section 4 (Theorem 4.1, Remark 4.1, Theorem 4.2):
  Majidian's $L^1([a, b])$ error bound $\mathbb{T}_{d, n}^{\mathrm{Maj}}$ (`thm_errestimate`),
  its symmetry and monotonicity behavior in $d$ (`remark_ub_behavior_symmetry`,
  `remark_ub_behavior_anti_lt`, `remark_ub_behavior_mono_ge`), and Xiang's sharper $L^1([a, b])$
  error bound $\mathbb{T}_{d, n}^{\mathrm{Xiang}}$ (`thm_errestxiang18`).
* `Papers.«arxiv-2404.18723».NumericalComparison` — Section 5 (Example 5.1 & Figure 1): exact
  analysis of $g(t) = |t| / (t + 2)$ on $[-1, 1]$ ($k = 1$), evaluating
  $V_1^{\mathrm{Maj}} = 1 + 2\pi / \sqrt{3}$ and $V_1^{\mathrm{Xiang}} = 25 / 9$ and proving
  strict sharpness of Xiang's bounds.
-/

@[expose] public section

namespace Papers.arxiv_2404_18723

end Papers.arxiv_2404_18723

end
