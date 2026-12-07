# Learning Models on Rooted Regular Trees with Majority Update Policy (`arXiv:2405.12418v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of all
compiled definitions, lemmas, remarks, theorems, and explicit small-degree threshold calculations
in Moumanti Podder and Anish Sarkar, *"Learning models on rooted regular trees with majority update
policy: convergence and phase transition"* (`arXiv:2405.12418v1`).

## Formalization Notes

The notes below record minor statement discrepancies identified while formalizing the compiled
source `Fourth_draft.tex` (`arXiv:2405.12418v1`, lines 1–814) of
Moumanti Podder and Anish Sarkar, *"Learning models on rooted regular trees with majority update
policy: convergence and phase transition"*. Each item is paired with a compiling counterexample on
the paper's canonical carriers and the corresponding repaired Lean theorem(s) in
`namespace Papers.arxiv_2405_12418`, proved under standard Lean axioms.

---

### 1. Boundary Fixed Points on the Binary Tree (`\label{thm:main_m=2}`, `Fourth_draft.tex` lines 158–160)

- **Source statement (`arXiv:2405.12418v1`, Theorem 1.3, lines 158–160)**: States that for every
  $(p_B, p_R) \in [0, 1]^2$ with $(p_B, p_R) \neq (1, 1)$, the quadratic update polynomial $g_2$
  has a unique fixed point in the open interval $(0, 1)$.
- **Note**: As the authors themselves note in the proof (`\label{sec:analysis_m=2}`,
  `Fourth_draft.tex` line 319), when $p_B = 1$ and $p_R \in [0, 1)$ the unique fixed point of $g_2$
  in $[0, 1]$ is the boundary point $x = 1 \notin (0, 1)$ (since
  $g_2(x) - x = \frac{1}{2}(1 - p_R)(1 - x)(1 - p_R + (1 + p_R)x) > 0$ on $[0, 1)$), and
  symmetrically when $p_R = 1$ and $p_B \in [0, 1)$ the unique fixed point in $[0, 1]$ is
  $x = 0 \notin (0, 1)$.
- **Formalized counterexamples (`Papers/arxiv_2405_12418/BinaryTree.lean`)**:
  - `not_exists_fixedPt_Ioo_majorityPoly_two_of_pB_eq_one` (and concrete specialization
    `not_exists_fixedPt_Ioo_majorityPoly_two_one_zero` at $(p_B, p_R) = (1, 0)$)
  - `not_exists_fixedPt_Ioo_majorityPoly_two_of_pR_eq_one`
- **Amended theorems (`Papers/arxiv_2405_12418/BinaryTree.lean` & `ProcessConvergence.lean`)**:
  - `existsUnique_fixedPt_Icc_majorityPoly_two`: $g_2$ has a unique fixed point in the closed
    interval $[0, 1]$ whenever $(p_B, p_R) \neq (1, 1)$.
  - `existsUnique_fixedPt_Ioo_majorityPoly_two`: $g_2$ has a unique fixed point in $(0, 1)$ under
    the sharp condition $p_B < 1$ and $p_R < 1$.
  - `IsAbsMajorityProcess.existsUnique_fixedPt_tendsto_two`: global distributional convergence on
    $\mathbb{T}_2$ to that unique fixed point in $[0, 1]$ for all $(p_B, p_R) \neq (1, 1)$.

---

### 2. Central Binomial Constant Factor in $g'_m(1/2)$ and the $m = 2$ Case of Theorems 1.4 and 4.1 (`Fourth_draft.tex` lines 165, 329, 366–368, 536, 664, 674)

- **Source statements (`arXiv:2405.12418v1`)**:
  1. Display `\eqref{g'_{m}(1/2)}` (line 536) writes
     $$g'_m(1/2)\big|_p = \frac{m}{2^{m-2}}\left[\sum_{\ell=0}^{\lfloor (m-1)/2 \rfloor}
       \frac{(m-1)!(2\ell - m)f_m^\ell(p)}{\ell!(m-\ell)!}
       + \binom{m-1}{\lfloor (m-1)/2 \rfloor}\right],$$
     and lines 664 and 674 evaluate $g'_m(1/2)\big|_{p=1} = \frac{m}{2^{m-2}}\binom{m-1}{\lfloor (m-1)/2 \rfloor}$,
     giving $g'_2(1/2)\big|_{p=1} = 2$ and $g'_3(1/2)\big|_{p=1} = 3$.
  2. Theorem 4.1 (`\label{thm:convex_concave}`, lines 329, 366–368) and Theorem 1.4
     (`\label{thm:main_equal}`, lines 164–176) include $m = 2$ in the scope $m \ge 2$ (whereas the
     Abstract on line 67 states the phase transition for $m \ge 3$).
  3. Display `\eqref{convex_concave_objective}` (line 392) writes strict positivity
     $f_m(\ell + 2) - 2 f_m(\ell + 1) + f_m(\ell) > 0$ for all $\ell \le \lceil m/2 \rceil - 2$ and
     $p \in (0, 1]$, whereas at $p = 1$ the proof itself (line 505) computes that this second
     difference vanishes for $\ell < \lceil m/2 \rceil - 2$ and is strictly positive at the top
     index $\ell = \lceil m/2 \rceil - 2$ (similarly, the second binomial difference
     `\eqref{intermediate_5}` on line 493 vanishes when $\ell \le 1$, such as $(m, \ell) = (3, 0)$,
     while the first difference `\eqref{intermediate_4}` already supplies strict positivity for all
     $p \in (0, 1)$).
- **Note**: In summation by parts of $\frac{m}{2^{m-1}} \sum_{\ell=0}^{m-1} (f_m(\ell + 1) - f_m(\ell))\binom{m-1}{\ell}$,
  the folded sum over $\ell \le \lfloor (m - 1)/2 \rfloor$ carries a factor of $2$, whereas the
  boundary central binomial term $\binom{m-1}{\lfloor (m-1)/2 \rfloor}$ does not; placing that
  constant inside $\frac{m}{2^{m-2}}[\cdots]$ doubles it relative to its true value
  $\frac{m}{2^{m-1}}\binom{m-1}{\lfloor (m-1)/2 \rfloor}$. At $p = 1$, the true slopes for
  $m = 2, 3$ are $1, 3/2$ rather than $2, 3$. Because $g'_2(1/2)\big|_{p=1} = 1$ (and by Theorem
  1.3, $g_2(x) = \frac{1}{2}(1 - p)^2 + (2p - p^2)x$ is affine), at $m = 2$ the curve $g_2$ is
  neither strictly convex on $[0, 1/2]$ nor strictly concave on $[1/2, 1]$, has unique fixed point
  $1/2$ for all $p \in [0, 1)$, and has fixed-point set $[0, 1]$ at $p = 1$, so no threshold
  $p(2) \in (0, 1)$ satisfying Theorem 1.4 exists. For every $m \ge 3$, the odd/even slope ratios
  $\frac{2n+3}{2n+2} > 1$ and $\frac{2n+1}{2n} > 1$ are unaffected by the constant factor $1/2$,
  $g'_m(1/2)\big|_{p=1} \ge 3/2 > 1$, and both Theorem 4.1 and Theorem 1.4 hold in full (matching
  the $m \ge 3$ statement in the Abstract). Meanwhile, Lemma 4.3
  and Theorem 4.4 (`\label{thm:g'_{m}(1/2)_increasing}`) hold for all $m \ge 2$.
- **Formalized counterexamples**:
  - `deriv_majorityPoly_equal_half_ne_unhalved`, `deriv_majorityPoly_equal_half_two_one`,
    `deriv_majorityPoly_equal_half_three_one` (`Papers/arxiv_2405_12418/EqualSlope.lean`)
  - `not_strictConvexOn_majorityPoly_two_equal`, `not_strictConcaveOn_majorityPoly_two_equal`
    (`Papers/arxiv_2405_12418/EqualConvexity.lean`)
  - `not_exists_equalThreshold_two` (`Papers/arxiv_2405_12418/PhaseTransition.lean`)
- **Amended theorems**:
  - `deriv_majorityPoly_equal_half_eq`, `deriv_majorityPoly_equal_half_one`,
    `one_lt_deriv_majorityPoly_equal_half_one`, `existsUnique_equalThreshold`
    (`Papers/arxiv_2405_12418/EqualSlope.lean`)
  - `majorityKernel_secondDiff_nonneg`, `majorityKernel_secondDiff_pos`,
    `majorityKernel_secondDiff_one_one_top`, `strictConvexOn_majorityPoly_equal`,
    `strictConcaveOn_majorityPoly_equal` (`Papers/arxiv_2405_12418/EqualConvexity.lean`)
  - `IsAbsMajorityProcess.main_equal` (`Papers/arxiv_2405_12418/PhaseTransition.lean`)

---

### 3. Transversality / Sign Condition in Lemma 4.5 (`\label{lem:increasing_function_limits}`, `Fourth_draft.tex` lines 677–692)

- **Source statement (`arXiv:2405.12418v1`, Lemma 4.5, lines 677–684)**: Assumes that $h$ is
  continuous and strictly increasing on $[0, 1]$ with $h(0) \ge 0$, $h(1) \le 1$, and three
  distinct fixed points $0 \le \alpha_1 < \alpha_2 < \alpha_3 \le 1$ (meaning the fixed-point set
  of $h$ in $[0, 1]$ is $\{\alpha_1, \alpha_2, \alpha_3\}$), and concludes that iterates
  $\gamma_{n+1} = h(\gamma_n)$ converge to $\alpha_1$ for all $\gamma_0 \in [0, \alpha_2)$, to
  $\alpha_3$ for all $\gamma_0 \in (\alpha_2, 1]$, and to $\alpha_2$ for $\gamma_0 = \alpha_2$.
- **Note**: In lines 689–690 of the proof, it is asserted without an additional hypothesis
  that $y = h(x)$ lies beneath $y = x$ on $(\alpha_1, \alpha_2)$ and above $y = x$ on
  $(\alpha_2, \alpha_3)$. For a general strictly increasing continuous map $h$ with fixed-point set
  $\{\alpha_1, \alpha_2, \alpha_3\}$, $\alpha_1$ and $\alpha_2$ can be tangent fixed points with
  $h(x) > x$ on $(\alpha_1, \alpha_2)$ (for instance,
  $h(x) = x + \frac{1}{20}(x - \frac{1}{4})^2(x - \frac{1}{2})^2(\frac{3}{4} - x)$), in which case
  orbits starting in $(\alpha_1, \alpha_2) \subseteq [0, \alpha_2)$ increase to $\alpha_2$ rather
  than converging to $\alpha_1$. Both applications of Lemma 4.5 in the paper ($g_m$ for
  $p > p(m)$ in Section 4, where $g'_m(1/2) > 1$, and $g_3$ for $p_B = 1, p_R > \sqrt{3} - 1$ in
  Section 5, where $g_3(x) - x = (1 - x)r(x)$ changes sign across $\alpha_1 < \alpha_2$) satisfy
  $h(x) < x$ on $(\alpha_1, \alpha_2)$ and $x < h(x)$ on $(\alpha_2, \alpha_3)$ unconditionally.
- **Formalized counterexample (`Papers/arxiv_2405_12418/MajorityPoly.lean`)**:
  - `exists_strictMonoOn_three_fixedPts_not_tendsto_left`
- **Amended theorems (`Papers/arxiv_2405_12418/MajorityPoly.lean`)**:
  - `tendsto_orbit_of_strictMonoOn_three_fixedPts` (under the sign hypotheses $h(x) < x$ on
    $(\alpha_1, \alpha_2)$ and $x < h(x)$ on $(\alpha_2, \alpha_3)$)
  - `tendsto_orbit_of_strictMonoOn_three_fixedPts_of_one_lt_deriv` (under differentiability at
    $\alpha_2$ with $h'(\alpha_2) > 1$)

---

### 4. Limit at the Unstable Interior Fixed Point $\alpha_2(p_R)$ in Theorem 1.6 (`\label{thm:unequal}`, `Fourth_draft.tex` line 191)

- **Source statement (`arXiv:2405.12418v1`, Theorem 1.6, line 191)**: In the supercritical regime
  $m = 3$, $p_B = 1$, $p_R \in (\sqrt{3} - 1, 1)$ with interior fixed points
  $0 < \alpha_1(p_R) < \alpha_2(p_R) < 1$ of $g_3$, the final clause states *"whereas $\pi = 1$
  when $\pi_0 = \alpha_2$"*.
- **Note**: Because $\alpha_2(p_R)$ is itself a fixed point of $g_3$ (and Lemma 4.5 line
  682 gives $\gamma = \alpha_2$ when $\gamma_0 = \alpha_2$), the deterministic recurrence
  $\pi_{t+1} = g_3(\pi_t)$ starting at $\pi_0 = \alpha_2(p_R)$ satisfies
  $\pi_t = \alpha_2(p_R)$ for every $t \in \mathbb{N}$, so $\lim_{t \to \infty} \pi_t = \alpha_2(p_R) < 1$
  rather than $1$. (Also, at the boundary value $p_R = 1$, where $p_B = p_R = 1$, as noted in
  Section 5 line 806, $g_3$ has the three fixed points $\{0, 1/2, 1\}$ with $\alpha_1(1) = 0 \in [0, 1/2)$
  and $\alpha_2(1) = 1/2$, covered by both Theorem 1.4 at $m = 3, p = 1$ and the supercritical
  theorem with $\alpha_1(1) = 0$.)
- **Formalized counterexamples**:
  - `exists_supercritical_orbit_at_alpha2_not_tendsto_one`
    (`Papers/arxiv_2405_12418/AsymmetricCubic.lean`)
  - `exists_process_three_one_at_alpha2_not_tendsto_one`
    (`Papers/arxiv_2405_12418/PhaseTransition.lean`)
- **Amended theorems**:
  - `tendsto_orbit_majorityPoly_three_one_of_gt` (`Papers/arxiv_2405_12418/AsymmetricCubic.lean`)
  - `IsAbsMajorityProcess.tendsto_three_one_of_gt` and `IsAbsMajorityProcess.main_unequal`
    (`Papers/arxiv_2405_12418/PhaseTransition.lean`)

## Source & Attribution

- **Title**: *Learning models on rooted regular trees with majority update policy: convergence and phase transition*
- **Author(s)**: Moumanti Podder, Anish Sarkar
- **Copyright**: Copyright © 2024 Moumanti Podder, Anish Sarkar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.12418 (`arXiv:2405.12418v1`); arXiv math.PR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint `arXiv:2405.12418v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2405.12418v1` (`Fourth_draft.tex`,
  lines 1–814).
- **Namespace**: Every declaration resides in `namespace Papers.arxiv_2405_12418`, exported via
  `Papers/arxiv_2405_12418.lean`.
- **Canonical carriers**: Built directly on Mathlib's `SimpleGraph` / `SimpleGraph.IsTree`,
  `MeasureTheory.ProbabilityMeasure`, `MeasureTheory.Measure.infinitePi`,
  `ProbabilityTheory.bernoulliMeasure`, `ProbabilityTheory.binomial`, `unitInterval`,
  `StrictConvexOn` / `StrictConcaveOn`, `HasDerivAt` / `deriv`, and `Filter.Tendsto`.
- **Statement discrepancies**: Four minor statement discrepancies in `arXiv:2405.12418v1` (boundary
  fixed points on $\mathbb{T}_2$ in Theorem 1.3, a doubled central binomial constant in
  `\eqref{g'_{m}(1/2)}` excluding $m = 2$ from Theorems 1.4 and 4.1 in agreement with the Abstract,
  an implicit sign/transversality condition in Lemma 4.5, and the stationary limit at the unstable
  fixed point $\pi_0 = \alpha_2(p_R)$ in Theorem 1.6) are documented with compiling counterexamples
  and amended theorems in `## Formalization Notes`.

## Module Map & Theorem Correspondence

| Module | Mathematical content (`arXiv:2405.12418v1`) | Key declarations |
|:--- |:--- |:--- |
| `MajorityPoly.lean` | Binomial majority kernel $f_m(k)$, Bernstein update polynomial $g_m(x)$, first/second Bernstein derivatives, reflection symmetry, Remark 1.2, Remark 4.2, and Lemma 4.5 | `majorityTieWeight`, `majorityKernel`, `majorityPoly`, `deriv_majorityPoly`, `deriv_deriv_majorityPoly`, `majorityPoly_one_sub`, `tendsto_orbit_majorityPoly_of_unique_fixedPt`, `tendsto_orbit_of_strictMonoOn_three_fixedPts`, `tendsto_orbit_of_strictMonoOn_three_fixedPts_of_one_lt_deriv` |
| `TreeProcess.lean` | Infinite rooted $m$-regular tree $\mathbb{T}_m$, states $\{B, R\}$, Tychonoff product laws `iidTreeLaw`, Stone-Weierstrass weak-convergence characterization, and `IsAbsMajorityProcess` + existence | `rootedRegularTree`, `isTree_rootedRegularTree`, `TechState`, `iidTreeMeasure`, `iidTreeLaw`, `tendsto_iidTreeLaw_iff`, `absMajorityStep`, `IsAbsMajorityProcess`, `exists_isAbsMajorityProcess` |
| `ProcessConvergence.lean` | Section 2 & Theorem 1.1 (`thm:main_general`), unconditional epoch independence of $(X_t, Y_t)$, Remark 1.2 (`rem:unique_fixed_point_attractive`), and $m = 2$ process convergence | `IsAbsMajorityProcess.iIndepFun_state`, `IsAbsMajorityProcess.iIndepFun_X_Y`, `IsAbsMajorityProcess.processProbB_succ`, `IsAbsMajorityProcess.tendsto_processJointLaw_iff`, `IsAbsMajorityProcess.main_general`, `IsAbsMajorityProcess.tendsto_of_unique_fixedPt`, `IsAbsMajorityProcess.existsUnique_fixedPt_tendsto_two` |
| `BinaryTree.lean` | Section 3 & Theorem 1.3 (`thm:main_m=2`): $g_2(x)$ convexity/concavity/affinity trichotomy, fixed-point classification on $[0, 1]$ and $(0, 1)$, and orbit convergence | `majorityPoly_two_eq`, `strictConvexOn_majorityPoly_two`, `strictConcaveOn_majorityPoly_two`, `affine_majorityPoly_two`, `existsUnique_fixedPt_Icc_majorityPoly_two`, `existsUnique_fixedPt_Ioo_majorityPoly_two` |
| `EqualConvexity.lean` | Section 4 (lines 328–508) & Theorem 4.1 (`thm:convex_concave`): folded $g''_m(x)$, 7-scenario hypercube coupling, binomial tail differences, strict convexity/concavity for $m \ge 3$ | `deriv_deriv_majorityPoly_equal_eq_sum`, `majorityKernel_secondDiff_eq`, `majorityKernel_secondDiff_pos`, `majorityKernel_secondDiff_one_one_top`, `strictConvexOn_majorityPoly_equal`, `strictConcaveOn_majorityPoly_equal` |
| `EqualFixedPoints.lean` | Section 4 (lines 510–526, 710–718) & Lemma 4.3 (`lem:fixed_point_count_g'(1/2)`): boundary derivatives, strict monotonicity on $[0, 1]$, fixed-point dichotomy, and midpoint-slope criterion | `deriv_majorityPoly_equal_one`, `strictMonoOn_majorityPoly_equal`, `fixedPts_majorityPoly_equal_one`, `fixedPts_majorityPoly_equal_dichotomy`, `unique_fixedPt_majorityPoly_equal_iff_deriv_half_le_one`, `one_lt_deriv_half_iff_three_fixedPts_majorityPoly_equal` |
| `RussoKernel.lean` | Section 4 (lines 538–660): heterogeneous majority kernel $f_m^\ell(\overline{p})$, coordinate perturbations, and Russo diagonal derivative `\eqref{objective_derivative}` | `heterogeneousMajorityKernel`, `heterogeneousMajorityKernel_update_sub_of_lt`, `heterogeneousMajorityKernel_update_sub_of_le`, `hasDerivAt_heterogeneousMajorityKernel_diag`, `hasDerivAt_majorityKernelEqualPoly` |
| `EqualSlope.lean` | Section 4 (lines 527–538, 662–675) & Theorem 4.4 (`thm:g'_{m}(1/2)_increasing`): repaired midpoint slope $g'_m(1/2)$, strict monotonicity in $p$, odd/even $p = 1$ slope ratios, and threshold $p(m) \in (0, 1)$ | `deriv_majorityPoly_equal_half_eq`, `strictMono_deriv_majorityPoly_equal_half`, `deriv_majorityPoly_equal_half_one_odd_ratio`, `deriv_majorityPoly_equal_half_one_even_ratio`, `one_lt_deriv_majorityPoly_equal_half_one`, `existsUnique_equalThreshold`, `equalThreshold` |
| `SmallBranching.lean` | Section 4.1 (`subsec:small_m`, lines 719–770): analytical thresholds $p(3) = \frac{1}{3}(2 + 2^{1/3} - 2^{2/3}) \approx 0.557507$ and $p(4) \approx 0.42842$ | `majorityPoly_three_equal_eq`, `deriv_majorityPoly_three_equal_half`, `equalThresholdThreeVal`, `three_equal_cubic_eq_zero_iff`, `equalThresholdThreeVal_mem_Ioo`, `majorityPoly_four_equal_eq`, `fourEqualQuartic_roots` |
| `AsymmetricCubic.lean` | Section 5 (`sec:p_{B}=1`, lines 771–809) & Theorem 1.6 (`thm:unequal`, polynomial/orbit level): $m = 3, p_B = 1$ factorization $g_3(x) - x = (1 - x)r(x)$, threshold $p_R = \sqrt{3} - 1$, and orbit limits | `majorityPoly_three_one_sub_id`, `asymmetricCubicResidual`, `asymmetricCubicRoot₁`, `asymmetricCubicRoot₂`, `fixedPts_majorityPoly_three_one_of_lt`, `fixedPts_majorityPoly_three_one_of_eq`, `fixedPts_majorityPoly_three_one_of_gt`, `tendsto_orbit_majorityPoly_three_one_of_gt` |
| `PhaseTransition.lean` | Theorems 1.4 (`thm:main_equal`) & 1.6 (`thm:unequal`) at polynomial and full `IsAbsMajorityProcess` levels, Remark 1.5, $m = 3, 4$ threshold specializations, and concrete supercritical realizations | `equalLowerFixedPt`, `IsAbsMajorityProcess.main_equal`, `IsAbsMajorityProcess.tendsto_equal_of_le_threshold`, `IsAbsMajorityProcess.tendsto_equal_of_gt_threshold`, `equalThreshold_three_coe`, `equalThreshold_four_mem_Ioo`, `IsAbsMajorityProcess.main_unequal`, `exists_supercritical_equal_process_phase_transition`, `exists_supercritical_asymmetric_process_phase_transition` |
