# Higher Degree Inexact Model for Optimization Problems (`arXiv:2405.16140v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Higher Degree Inexact Model for Optimization Problems* (`arXiv:2405.16140v3`)
in `namespace Papers.arxiv_2405_16140`, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero additional axioms or external megatheorems.

## Formalization Notes

The notes below record minor statement discrepancies, omitted hypotheses, and typographical details
observed while formalizing `arXiv:2405.16140v3` (*Higher Degree Inexact Model for Optimization
Problems*, `main_arxiv.tex`) in Lean 4 under standard Lean axioms.
Each item below is paired with a compiling counterexample on canonical Euclidean carriers satisfying
the standing assumptions of the source text, together with the amended theorem proved in
`namespace Papers.arxiv_2405_16140`.

---

### 1. Factor of $2$ in the Hölder-Smoothness Parameter $L(\delta)$ (Section 3, Example 3.9 & Subsection 5.3)

- **Source location (`arXiv:2405.16140v3`)**: Section 3, Example 3.9 (Eqs. (3.10)–(3.11)) and
  Subsection 5.3.
- **Observation**: Combining Eq. (3.10) with Eq. (3.11) states the upper bound
  $f(x) \le f(y) + \langle \nabla f(y), x - y \rangle + \frac{L(\delta)}{2}\|x - y\|^2 + \delta\|x - y\|^q$
  with
  $$L_{\mathrm{paper}}(\delta) = \frac{1 + \nu - q}{2 - q}\left(\frac{L_\nu}{1 + \nu}\right)^{\frac{2 - q}{1 + \nu - q}} \left(\frac{1 - \nu}{\delta(2 - q)}\right)^{\frac{1 - \nu}{1 + \nu - q}}.$$
  Applying weighted Young's inequality to $\frac{L_\nu}{1 + \nu}\|x - y\|^{1 + \nu}$ produces the
  quadratic coefficient $L_{\mathrm{paper}}(\delta)\|x - y\|^2 = \frac{2 L_{\mathrm{paper}}(\delta)}{2}\|x - y\|^2$
  (matching Nesterov, *Mathematical Programming* 152 (2015), Lemma 2, at $q = 0$, where an extra
  factor of $\frac{1}{2}^{\frac{1 + \nu}{1 - \nu}}$ enters through $\frac{\delta}{2}$). Consequently,
  when written in the $\frac{L(\delta)}{2}\|x - y\|^2$ normalization of Definition 3.2, a factor of
  $2$ is omitted from $L(\delta)$, i.e., $L_{\mathrm{rep}}(\delta) = 2 L_{\mathrm{paper}}(\delta)$.
- **Lean counterexample**: `Papers.arxiv_2405_16140.counterexample_example_3_9_paperHolderLip`
  (`Papers/arxiv_2405_16140/Examples.lean`) exhibits $Q = [0, 2] \subset \mathbb{R}^1$,
  $f(x) = \max(0, x_0)^{3/2}$ ($\nu = 1/2$, $L_\nu = 3/2$), $q = 1/2$, $\delta = 1/3$, $y = 0$,
  and $x = 1$, for which $L_{\mathrm{paper}}(\delta) = 2/3$ gives
  $\frac{L_{\mathrm{paper}}(\delta)}{2}\|x - y\|^2 + \delta\|x - y\|^q = \frac{2}{3} < 1 = f(x) - f(y)$.
- **Amended Lean statements**: `Papers.arxiv_2405_16140.repairedHolderLip`,
  `Papers.arxiv_2405_16140.repairedHolderLip_zero_eq`,
  `Papers.arxiv_2405_16140.isInexactModelOn_of_hasHolderGradOn`, and
  `Papers.arxiv_2405_16140.isConvexInexactModelOn_of_hasHolderSubgradOn`
  (`Papers/arxiv_2405_16140/Examples.lean`), covering all $\nu \in [0, 1]$ including non-smooth
  subdifferentiable convex functions at $\nu = 0$.

---

### 2. Initial Step-Size Bound and Higher-Degree Line-Search Tolerance in Adaptive Methods (Sections 4, 5.1, 7 & 8)

- **Source location (`arXiv:2405.16140v3`)**:
  - Section 4, Algorithm 1 (Eqs. (4.1)–(4.2)) and Theorem 4.1 (Eq. (4.3));
  - Subsection 5.1, Algorithm 2 (Eqs. (5.1)–(5.4), where the cumulative weight update
    $A_{k+1} = A_k + \alpha_{k+1}$ is also left implicit) and Theorem 5.1 (Eq. (5.5));
  - Section 7, Definition 7.1 (Eqs. (7.4)–(7.5)), Algorithm 4 (Eqs. (7.6)–(7.9)), and
    Theorem 7.3 (Eq. (7.10));
  - Section 8, Definition 8.1 (Eq. (8.4)) and Theorem 8.2 (ergodic iterate Eq. (8.5) and
    primal-dual gap bound Eq. (8.6)).
- **Observation**:
  1. Following Gasnikov and Tyurin (*Comput. Math. Math. Phys.* 59 (2019)) and Stonyakin et al.
     (*Optim. Methods Softw.* 36 (2021)), the $k = 0$ halving step $L_1 \ge L_0 / 2$ requires an
     upper bound on the initial smoothness guess ($L_0 \le 2L$ or $L_0 \le 2\widehat{L}$); otherwise
     $1 / L_1 = 2 / L_0$ can be arbitrarily small at $N = 1$ even when $\delta = 0$.
  2. In proofs that reduce a $(\delta, L, q)$-model to a zero-degree $(\widehat{\delta}, \widehat{L})$-model
     via Young's inequality in Remark 3.4, Eqs. (3.3) and (3.5) ($\widehat{L} = L + q\rho$,
     $\widehat{\delta} = \frac{2 - q}{2}\delta^{\frac{2}{2 - q}}\rho^{-\frac{q}{2 - q}}$) and then
     minimize over $\rho > 0$ after running the algorithm, testing the unreduced exit slack
     $\delta\|x_{k+1} - x_k\|^q$ with unshifted $L_{k+1}$-proximal steps allows $L_{k+1}$ to halve
     to $2^{-(k+1)}L_0$ when $\delta$ is moderate, leaving $(q\rho - L_{k+1})/2 \cdot \|x_{k+1} - x_k\|^2$
     uncompensated. Similarly, in Theorem 5.1 (Eq. (5.5)) where $R$ bounds only $\|x_0 - x_*\|$
     rather than the diameter of $Q$, a single unreduced step can jump across a wider domain $Q$;
     and in Sections 7–8, convexity of $\psi(\cdot, u)$ (and convex-concavity of $f$) is needed for
     Jensen's step on the ergodic average $\widehat{y}_N$ in Eq. (8.5), while positive $q$-degree
     slack in Definition 7.1(i),(iv) or Definition 8.1, Eq. (8.4) without reduction allows
     stationary trajectories with $O(1)$ residual on monotone linear problems. Accordingly, the
     repaired VI and saddle-point theorems require those global slack inequalities to hold with the
     $N$-dependent reduced tolerance $\widehat{\delta}(\rho^*) = O(\delta / N^{q/2})$ (for example,
     zero slack in Definition 7.1(i),(iv) and Eq. (8.4)).
- **Lean counterexamples**:
  - `Papers.arxiv_2405_16140.counterexample_adapGM_large_L0` and
    `Papers.arxiv_2405_16140.counterexample_adapGM_literal_lineSearch`
    (`Papers/arxiv_2405_16140/AdaptiveGM.lean`);
  - `Papers.arxiv_2405_16140.counterexample_theo_Adaptive_FGM_literal`
    (`Papers/arxiv_2405_16140/AdaptiveFGM.lean`);
  - `Papers.arxiv_2405_16140.counterexample_thmm1inexact_literal`
    (`Papers/arxiv_2405_16140/MirrorProxVI.lean`);
  - `Papers.arxiv_2405_16140.counterexample_saddle_theorem_literal`
    (`Papers/arxiv_2405_16140/SaddlePoint.lean`).
- **Amended Lean statements**:
  - Section 4: `Papers.arxiv_2405_16140.theo_Adaptive_GM_reduced` (reduced $(\widehat{\delta}(\rho^*), 0)$
    exit tolerance under $L_0 \le 2\widehat{L}(\rho^*)$) and
    `Papers.arxiv_2405_16140.theo_Adaptive_GM_regularized` ($(L_{k+1} + q\rho^*)$-regularized
    proximal steps under the original $(\delta, q)$ exit condition and $L_0 \le 2L$);
  - Subsection 5.1: `Papers.arxiv_2405_16140.theo_Adaptive_FGM_reduced`;
  - Section 7: `Papers.arxiv_2405_16140.thmm1inexact_pointwise` and
    `Papers.arxiv_2405_16140.thmm1inexact_sSup`;
  - Section 8: `Papers.arxiv_2405_16140.saddle_mirrorProx_gap_le` and
    `Papers.arxiv_2405_16140.saddle_mirrorProx_sSup_sub_sInf_le`.

---

### 3. Ceiling Placement and Ball Invariance in Strongly Convex FGM Restarts (Subsection 5.2)

- **Source location (`arXiv:2405.16140v3`)**: Subsection 5.2, Eqs. (5.7)–(5.10), and Remark 5.3,
  Eq. (5.11).
- **Observation**: Setting the integer inner iteration count per restart epoch to
  $N = \lceil 4\sqrt{L/\mu} \rceil$ ensures $\frac{8L}{\mu N^2} \le \frac{1}{2}$ in Eq. (5.7),
  while the inexact error term scales with $N^{1 - 3q/2} = \lceil 4\sqrt{L/\mu} \rceil^{1 - 3q/2}$
  (and its reciprocal in Eq. (5.10) scales with $N^{3q/2 - 1}$). In Eqs. (5.8)–(5.11), the ceiling
  delimiters are placed around the entire fractional power
  $\lceil (4\sqrt{L/\mu})^{1 - 3q/2} \rceil$ and $\lceil (4\sqrt{L/\mu})^{3q/2 - 1} \rceil$, which
  need not equal $N^{1 - 3q/2}$ or be mutually reciprocal. In addition, maintaining the ball bound
  $\|x^{(m)} - x_*\| \le r$ across epochs holds when the target accuracy satisfies
  $\varepsilon \le 2r^2$ (and in Remark 5.3, Eq. (5.11), $\varepsilon(q) < \varepsilon(0)$ holds
  for $q \in (2/3, 2)$ whenever $2r < N^{3/2}$, e.g. whenever $r \le 1$ and $\mu \le L$).
- **Lean counterexample**: `Papers.arxiv_2405_16140.counterexample_subsect_5_2_ceiling`
  (`Papers/arxiv_2405_16140/AdaptiveFGM.lean`).
- **Amended Lean statements**: `Papers.arxiv_2405_16140.adapFGM_restart_one_epoch`,
  `Papers.arxiv_2405_16140.adapFGM_restarts_bound`,
  `Papers.arxiv_2405_16140.adapFGM_restarts_eps`,
  `Papers.arxiv_2405_16140.repairedAccuracyEps_lt_at_zero`, and
  `Papers.arxiv_2405_16140.repairedAccuracyEps_lt_at_zero_of_le_one`
  (`Papers/arxiv_2405_16140/AdaptiveFGM.lean`).

---

### 4. Degree-$q$ Dependence of Cumulative Weights $A_N$ in the Universal Fast Gradient Method (Subsection 5.3)

- **Source location (`arXiv:2405.16140v3`)**: Subsection 5.3, Eqs. (5.14)–(5.15), the unnumbered
  lower bound on $A_N$ following Eq. (5.15), and Eq. (5.16).
- **Observation**: The potential bound Eq. (5.14) and the accuracy split Eq. (5.15) hold for every
  $q \in [0, 2)$ under the schedule
  $\delta_k = \frac{\alpha_{k+1}\varepsilon}{4(\sqrt{2}R)^q A_{k+1}}$. Following Eq. (5.15), the
  text cites Nesterov (*Math. Program.* 152 (2015), Theorem 3) for the $q$- and $R$-independent
  lower bound
  $A_N \ge \frac{N^{\frac{1 + 3\nu}{1 + \nu}}\varepsilon^{\frac{1 - \nu}{1 + \nu}}}{2^{\frac{2 + 4\nu}{1 + \nu}} L_\nu^{\frac{2}{1 + \nu}}}$.
  Nesterov's bound corresponds to the zero-degree universal schedule $q = 0$ (with bounded initial
  parameter $L_0$); when $q > 0$, $\delta_k$ decreases as $R^{-q}$, so $L(\delta_k)$ grows with $R$
  and $A_N$ cannot be bounded below independently of $R$.
- **Lean counterexample**: `Papers.arxiv_2405_16140.counterexample_ufgm_A_N_pos_q`
  (`Papers/arxiv_2405_16140/UniversalFGM.lean`).
- **Amended Lean statements**: `Papers.arxiv_2405_16140.adapFGM_universal_bound` and
  `Papers.arxiv_2405_16140.ufgm_accuracy_split` (valid for all $q \in [0, 2)$), together with
  `Papers.arxiv_2405_16140.ufgm_A_N_lower_bound`,
  `Papers.arxiv_2405_16140.ufgm_iteration_bound`, and
  `Papers.arxiv_2405_16140.ufgm_suboptimality_le_eps` (`q = 0`,
  `Papers/arxiv_2405_16140/UniversalFGM.lean`).

---

### 5. Best-Iterate Index Range and $\mu \le L$ Condition in Strongly Convex Inexact GM (Section 6, Theorem 6.4)

- **Source location (`arXiv:2405.16140v3`)**: Section 6, Theorem 6.4 (displayed convergence bound
  Eq. (6.4) and proof inequality Eq. (6.5)).
- **Observation**:
  1. In the proof of Theorem 6.4, the telescopes run over steps $i = 0, \ldots, k - 1$, producing
     bounds on $f(x_{i+1}) - f(x^*)$ for $i \in \{0, \ldots, k - 1\}$, i.e.,
     $\min_{1 \le j \le k} (f(x_j) - f(x^*))$ (and hence $\min_{0 \le j \le k} (f(x_j) - f(x^*))$).
     Writing $\min_{0 \le i \le k - 1} (f(x_i) - f(x^*))$ in Theorem 6.4 (Eq. (6.4)) omits $x_k$:
     at $k = 1$ with $\delta = 0$, the left-hand side reduces to $f(x_0) - f(x^*)$ while the
     right-hand side is $\frac{\mu}{2}\|x_0 - x^*\|^2$, which fails for $L$-smooth $\mu$-strongly
     convex functions whenever $\mu < L$.
  2. When $\delta = 0$, the $(\delta, L, \mu, q)$-oracle inequalities force $\mu \le L$ on any set
     with at least two distinct points (`mu_le_L_of_exact`), whereas for $\delta > 0$ a quadratic can
     satisfy the oracle inequalities with $\mu > L$ by absorbing curvature into $\delta\|x - y\|^q$;
     in that regime $1 - \mu/L < 0$, so $(1 - \mu/L)^k$ can be negative at odd $k$. Adding the standard
     hypothesis $\mu \le L$ ensures $1 - \mu/L \in [0, 1)$.
- **Lean counterexamples**:
  `Papers.arxiv_2405_16140.counterexample_rate_strongly_lin_index_typo` and
  `Papers.arxiv_2405_16140.counterexample_rate_strongly_lin_mu_gt_L`
  (`Papers/arxiv_2405_16140/StronglyConvexOracle.lean`).
- **Amended Lean statements**: `Papers.arxiv_2405_16140.rate_strongly_lin_sharp` (Eq. (6.5) on
  $\min_{1 \le i \le k}$), `Papers.arxiv_2405_16140.rate_strongly_lin` (Theorem 6.4, Eq. (6.4) on
  $\min_{1 \le i \le k}$), and `Papers.arxiv_2405_16140.rate_strongly_lin_of_bestIterate_Icc_zero`
  (on $\min_{0 \le i \le k}$, `Papers/arxiv_2405_16140/StronglyConvexOracle.lean`).

## Source & Attribution

- **Title**: *Higher Degree Inexact Model for Optimization problems* (*Higher Degree Inexact Model for Optimization Problems*)
- **Author(s)**: Mohammad Alkousa, Fedor Stonyakin, Alexander Gasnikov, Asmaa Abdo, Mohammad Alcheikh
- **Copyright**: Copyright © 2024 Mohammad Alkousa, Fedor Stonyakin, Alexander Gasnikov, Asmaa Abdo, Mohammad Alcheikh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.16140 (`arXiv:2405.16140v3`, `arXiv:2405.16140`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification Summary

- **Formalized version**: `arXiv:2405.16140v3` (`main_arxiv.tex`, submitted 2024-05-25).
- **Axiom footprint**: Proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). No custom axioms, open-conjecture hypotheses, or external megatheorems are used.
- **Coverage**: All compiled mathematical definitions, remarks, examples, algorithms, convergence theorems, complexity bounds, and non-smooth distance-minimization objectives from Sections 2–9 of `arXiv:2405.16140v3` are formalized on general real Hilbert/inner-product spaces (`[NormedAddCommGroup E] [InnerProductSpace ℝ E]`) and canonical finite-dimensional Euclidean spaces (`EuclideanSpace ℝ (Fin n)`, `WithLp 2 (E₁ × E₂)`). Empirical benchmark plots in Section 9 (whose `.pdf` figure files are absent from the arXiv TeX bundle) are numerical experiments rather than theorem statements; the underlying non-smooth best-approximation and Fermat–Torricelli–Steiner optimization problems in Subsections 9.1–9.2 are formalized analytically and instantiated as end-to-end Universal Fast Gradient Method witnesses.
- **Formalization notes**: Five statement discrepancies in `arXiv:2405.16140v3` (factor of $2$ in the Hölder-smoothness parameter $L(\delta)$, initial smoothness guess $L_0 \le 2L$ and reduced line-search/slack tolerances in adaptive schemes, integer inner-step ceiling placement in strongly convex restarts, zero-degree $q = 0$ scope of Nesterov's $R$-independent $A_N$ growth bound in Subsection 5.3, and best-iterate indexing $1 \le i \le k$ / $0 \le i \le k$ with $\mu \le L$ in Theorem 6.4) are documented in `## Formalization Notes`, each backed by a compiling Lean counterexample and an amended theorem.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2405_16140` and are re-exported by `Papers/arxiv_2405_16140.lean`:

| Module | Sections of `arXiv:2405.16140v3` | Key Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2405_16140/Defs.lean` | Sections 2 & 3 (Definitions 3.1–3.2, Remarks 3.3–3.4) | `IsSmoothOn`, `HasLipschitzGradOn`, `IsInexactModelAt`, `IsConvexInexactModelOn`, `IsConvexInexactOracleOn`, Young's inequality reduction (`reducedLip`, `reducedDelta`, `young_rpow_le`, `IsConvexInexactModelOn.to_zero_deg`), and proximal three-point optimality (`proxModel_three_point_le`, `existsUnique_proxModel_min`) |
| `Papers/arxiv_2405_16140/Examples.lean` | Section 3 (Examples 3.5, 3.6, 3.8, 3.9) & Subsections 9.1–9.2 | Relative gradient error (`isInexactModelAt_of_relativeGradError`), finite-sum mini-batch and absolute gradient error (`isSmoothOn_sum`, `isInexactModelAt_of_absoluteGradError`), shifted-point evaluation (`isInexactModelAt_of_shiftedPoint`), $\nu$-Hölder smooth and subgradient models (`HasHolderSubgradOn`, `repairedHolderLip`, `isConvexInexactModelOn_of_hasHolderSubgradOn`, `counterexample_example_3_9_paperHolderLip`), and distance objectives (`bestApproxObj`, `fermatTorricelliObj`, `hasHolderSubgradOn_bestApproxObj`) |
| `Papers/arxiv_2405_16140/AdaptiveGM.lean` | Section 4 (Algorithm 1, Theorem 4.1) | Adaptive backtracking trajectories (`AdapGMExitCond`, `IsAdapGMTraj`, `IsRegAdapGMTraj`, `exists_isAdapGMTraj`), zero-degree Gasnikov–Tyurin bound (`adapGM_rate_zero_deg`), optimal $\rho^*$ trade-off (`inf_rho_adapGM_bound`), Theorem 4.1 rates (`theo_Adaptive_GM_reduced`, `theo_Adaptive_GM_regularized`), and counterexamples (`counterexample_adapGM_large_L0`, `counterexample_adapGM_literal_lineSearch`) |
| `Papers/arxiv_2405_16140/AdaptiveFGM.lean` | Subsections 5.1 & 5.2 (Algorithm 2, Theorem 5.1, Strongly Convex Restarts) | FGM recurrence and trajectories (`fgmAlpha`, `IsAdapFGMTraj`, `exists_adapFGMTraj`), time-varying potential step and telescoped bounds (`adapFGM_potential_step`, `adapFGM_universal_bound`), Theorem 5.1 rate (`fgm_A_ge_sq_div_eight`, `theo_Adaptive_FGM_reduced`), strongly convex multi-epoch restarts (`fgmRestartInnerSteps`, `adapFGM_restart_one_epoch`, `adapFGM_restarts_bound`, `adapFGM_restarts_eps`, `repairedAccuracyEps_lt_at_zero`), and counterexamples (`counterexample_theo_Adaptive_FGM_literal`, `counterexample_subsect_5_2_ceiling`) |
| `Papers/arxiv_2405_16140/UniversalFGM.lean` | Subsection 5.3 & Subsection 9.1 | Universal tolerance schedule (`ufgmDelta`, `ufgm_accuracy_split`), Nesterov's universal cumulative-weight lower bound (`ufgm_A_N_lower_bound`), universal iteration complexity (`ufgmComplexity`, `ufgm_iteration_bound`, `ufgm_suboptimality_le_eps`), $q > 0$ counterexample (`counterexample_ufgm_A_N_pos_q`), and concrete non-smooth best-approximation instantiation |
| `Papers/arxiv_2405_16140/StronglyConvexOracle.lean` | Section 6 (Definitions 6.1–6.2, Remark 6.3, Algorithm 3, Theorem 6.4) | $(\delta, L, \mu, q)$-models and oracles (`IsStronglyConvexInexactModelOn`, `IsStronglyConvexInexactOracleOn`, `IsStronglyConvexInexactOracleOn.to_zero_deg`), fixed-step inexact GM (`IsStronglyConvexGMTraj`, `existsUnique_isStronglyConvexGMTraj`), linear convergence rates (`rate_strongly_lin_sharp`, `rate_strongly_lin`, `rate_strongly_lin_of_bestIterate_Icc_zero`), and counterexamples (`counterexample_rate_strongly_lin_index_typo`, `counterexample_rate_strongly_lin_mu_gt_L`) |
| `Papers/arxiv_2405_16140/MirrorProxVI.lean` | Section 7 (Definition 7.1, Remark 7.2, Algorithm 4, Theorem 7.3) | Abstract VIs and Hilbert operator bridges (`IsAbstractVISol`, `isAbstractVISol_inner_iff`, `isAbstractMonotoneOn_inner_iff`), VI $(\delta, L, q)$-models (`IsVIInexactModelOn`), generalized Mirror Prox (`IsMirrorProxTraj`, `exists_isMirrorProxTraj`, `mirrorProxAvg`), Theorem 7.3 convergence bounds (`thmm1inexact_pointwise`, `thmm1inexact_sSup`), counterexample (`counterexample_thmm1inexact_literal`), and 2D skew-symmetric witness (`exists_mirrorProx_planarSkew_witness`) |
| `Papers/arxiv_2405_16140/SaddlePoint.lean` | Section 8 (Definition 8.1, Theorem 8.2) | Mathlib `IsSaddlePointOn` bridge (`isSaddlePointOn_iff_forall_le`), Euclidean product geometry on `WithLp 2 (E₁ × E₂)`, smooth monotone saddle operator (`saddleOperator`, `saddleOperator_first_order_le`), saddle-point $(\delta, L, q)$-models (`IsSaddleInexactModelOn`, `IsSaddleInexactModelOn.to_viModel`), Theorem 8.2 primal-dual gap bounds (`saddle_mirrorProx_gap_le`, `saddle_mirrorProx_sSup_sub_sInf_le`), counterexample (`counterexample_saddle_theorem_literal`), and bilinear witness (`exists_saddle_mirrorProx_bilinear_witness`) |

## Shared Mathematical Carriers Reused

- **Mathlib**: real inner-product spaces (`[NormedAddCommGroup E] [InnerProductSpace ℝ E]`), finite-dimensional Euclidean spaces (`EuclideanSpace ℝ (Fin n)`), $\ell_2$ product spaces (`WithLp 2 (E₁ × E₂)`), convex and strongly convex/concave functions (`Convex`, `ConvexOn`, `ConcaveOn`, `StrongConvexOn`, `StrongConcaveOn`), and saddle points (`IsSaddlePointOn`).
- **TauCeti & PaperLib**: `TauCeti.HasLipschitzGrad`, convex subdifferentials (`Optimization.subdiffOn`, `Optimization.hilbertSubdiff`), $\nu$-Hölder gradient smoothness (`Optimization.HasHolderGradOn`, `Optimization.holderQuadraticScale`), and monotone variational-inequality operators (`GameTheory.IsVariationalInequalitySol`, `GameTheory.IsMonotoneOperatorOn`, `GameTheory.planarSkew`).
