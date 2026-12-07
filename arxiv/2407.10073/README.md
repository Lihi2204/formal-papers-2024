# Universal Subgradient and Proximal Bundle Methods for Hybrid Composite Optimization (`arXiv:2407.10073v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the hybrid composite optimization (`HCO`) theory, complexity framework, and
universal parameter-free algorithms of `arXiv:2407.10073v4` inside
`namespace Papers.arxiv_2407_10073`.

## Formalization Notes

Below we record one statement discrepancy in Appendix A.1 (Lemma A.3(a)) and one
intermediate algebraic step in Subsection 4.2 (Case b of the proof of Lemma 4.4)
encountered while formalizing `version4-JOTA_revision.tex`
(`arXiv:2407.10073v4`), together with their compiling witnesses and how each result is formalized in
Lean. All complexity theorems and propositions in Sections 2–4 hold with their exact stated
constants.

### 1. Lower Bound in Lemma A.3(a)

- **Source location**: `version4-JOTA_revision.tex`
  (`arXiv:2407.10073v4`), Appendix A.1, Lemma A.3(a)
  and its proof, lines 2753–2774 (also referenced in the remark in Section 3,
  lines 1699–1700).
- **Observation**: For $\chi \in [0, 1)$, $\lambda > 0$, $\mu > 0$, and $\nu \in [0, \mu]$, with
  $$\sigma = \frac{\lambda[\nu(1 + \mu\lambda) + \chi(\mu - \nu)]}{1 + \mu\lambda + \chi\lambda(\nu - \mu)},$$
  Lemma A.3(a) states $\lambda[\chi\mu + (1 - \chi)\nu] \le \sigma \le \lambda\mu$
  (and hence $\sigma \ge \lambda\nu$). In lines 2769–2772, the proof writes
  $$\sigma - \lambda\mu
    = \frac{\lambda(\mu - \nu)(1 + \lambda\mu)(\chi - 1)}{1 + \mu\lambda + \chi\lambda(\nu - \mu)}
    \ge \frac{\lambda(\mu - \nu)(1 + \lambda\mu)(\chi - 1)}{1 + \mu\lambda}
    = \lambda(\mu - \nu)(\chi - 1).$$
  Because $\chi - 1 < 0$ whereas $0 < 1 + \mu\lambda + \chi\lambda(\nu - \mu) \le 1 + \mu\lambda$,
  replacing the positive denominator by the larger quantity $1 + \mu\lambda$ reverses the
  inequality: in fact,
  $$\sigma - \lambda[\chi\mu + (1 - \chi)\nu]
    = -\frac{\chi(1 - \chi)\lambda^2(\mu - \nu)^2}{1 + \mu\lambda + \chi\lambda(\nu - \mu)} \le 0,$$
  which is strictly negative whenever $0 < \chi < 1$, $\lambda > 0$, and $0 \le \nu < \mu$ (so
  $\sigma \le \lambda[\chi\mu + (1 - \chi)\nu]$ rather than $\ge$).
- **Compiling witness**: `Papers.arxiv_2407_10073.not_mul_convexComb_le_fscoSigma_counterexample`
  (and the general strict inequality `Papers.arxiv_2407_10073.fscoSigma_lt_mul_convexComb`) in
  `Papers/arxiv_2407_10073/TechnicalLemmas.lean` evaluates $(\chi, \lambda, \mu, \nu) =
  (1/2, 1, 2, 0)$, satisfying $\chi \in [0, 1)$, $\lambda > 0$, $\mu > 0$, and $\nu \in [0, \mu]$,
  for which $\sigma = 1/2 < 1 = \lambda[\chi\mu + (1 - \chi)\nu]$.
- **Adjusted formulation and downstream impact**: Bounding the positive denominator of $\sigma$ above by
  $1 + \mu\lambda$ directly in the definition of $\sigma$ yields the sharp lower bound
  $$\frac{\lambda[\chi\mu + (1 - \chi)\nu]}{1 + \mu\lambda} \le \sigma$$
  (`Papers.arxiv_2407_10073.le_fscoSigma`, with equality at $\chi = 0$ or $\nu = \mu$). Moreover,
  $\sigma \le \lambda\mu$ (`fscoSigma_le_mul`), $\lambda\nu \le \sigma$ (`mul_le_fscoSigma`), and
  Lemma A.3(b)–(c) (`fscoSigma_mono_lam`, `one_add_div_fscoSigma_le_min`) all hold
  as stated. Because Theorem 3.2 relies only on Lemma A.3(b)–(c), all
  iteration-complexity bounds in Sections 2–4 are unaffected.

### 2. Intermediate Inequality in Case b of Lemma 4.4

- **Source location**: `version4-JOTA_revision.tex`
  (`arXiv:2407.10073v4`), Subsection 4.2, proof of Lemma 4.4,
  Case b ($8\overline{N} > B$), lines 2433–2443.
- **Observation**: With $\varepsilon = (1 - \chi)\bar{\varepsilon}/2$ and
  $B = 8 + 12 \log\bigl(1 + \frac{L_f^2 D^2 \overline{N}}{16 M_f^2}\bigr)$ (Theorem 2.4), the
  final inequality in the Case b display writes
  $$\frac{(M_f^2 + L_f^2 D^2 / 16)\,\overline{N}}{M_f^2 + \varepsilon L_f}
    \le 1 + \frac{L_f^2 D^2 \overline{N}}{16 M_f^2}.$$
  Expanding the numerator gives
  $\frac{M_f^2 \overline{N}}{M_f^2 + \varepsilon L_f} +
   \frac{L_f^2 D^2 \overline{N}}{16(M_f^2 + \varepsilon L_f)}$; bounding the first term by $1$
  requires $\overline{N} \le 1 + \varepsilon L_f / M_f^2$, which need not hold under $8\overline{N} > B$.
  In particular, when $L_f = 0$ (a nonsmooth $M_f$-Lipschitz objective $f$) and $\overline{N} \ge 9$,
  one has $B = 8 < 8\overline{N}$, whereas the left-hand side equals $\overline{N} \ge 9$ and the
  right-hand side equals $1$.
- **Compiling witness**: `Papers.arxiv_2407_10073.exists_hco_case_b_condtilupp_counterexample`
  in `Papers/arxiv_2407_10073/BundleCycle.lean` constructs a 1-dimensional hybrid composite
  instance ($f(x) = x_0$, $f'(x) \equiv 1$, $h = \delta_{\overline{B}(0, 1/2)}$, $M_f = 1$,
  $L_f = 0$, $D = 1$, $\overline{N} = 9$, $\chi = 0$, $\bar{\varepsilon} = 1$, $\lambda = 9/16$)
  satisfying all standing assumptions (`IsSubgradOracleOn`, `IsHybridOracleOn`, nonempty
  `optSolutionSet`, `HasDomDiameter`, $M_f > 0$, $D > 0$) together with $B < 8\overline{N}$ and the
  stepsize condition of Lemma 4.4, on which the Case b inequality
  evaluates to $9 \le 1$.
- **Proof of Lemma 4.4**: Lemma 4.4 itself
  (`Papers.arxiv_2407_10073.not_forall_lt_tGap_of_isUPBCycle_of_lam_le` and
  `Papers.arxiv_2407_10073.exists_tGap_le_of_isUPBCycle_of_lam_le` in
  `Papers/arxiv_2407_10073/BundleCycle.lean`) holds with the exact constant $B$ of Theorem 2.4
  for all $M_f > 0$, $L_f \ge 0$, $D \ge 0$, $\chi \in [0, 1)$, $\bar{\varepsilon} > 0$, and
  $\overline{N} \ge 1$. When $8\overline{N} > B$ and $L_f D > \frac{7}{5} M_f$, retaining the
  unrelaxed bound $1 + u_\lambda \le 1 + 4\overline{N}/B$ together with
  $\frac{2 t_i}{\varepsilon} \le \frac{8\overline{N}}{B}\bigl(1 + \frac{L_f^2 D^2}{16 M_f^2}\bigr)$
  establishes $(1 + u_\lambda)\log(2 t_i / \varepsilon) \le \overline{N} - 1$ directly; when
  $8\overline{N} > B$ and $L_f D \le \frac{7}{5} M_f$, combining the compact-model quadratic growth
  recurrence (Lemma A.4), subgradient boundedness
  $\|f'(x) - f'(x^c)\| \le M_f + \frac{1}{2} L_f D$ on $\mathrm{dom}\,h$, and Jung's circumradius
  bound on $\{x^c, x_0, \dots, x_{\overline{N}-1}\} \subseteq \mathrm{dom}\,h$ yields a direct
  weighted telescoping bound $t_{i + \overline{N} - 1} \le \varepsilon$.

## Source & Attribution

- **Title**: *Universal subgradient and proximal bundle methods for convex and strongly convex hybrid composite optimization*
- **Author(s)**: Vincent Guigues, Jiaming Liang, Renato D. C. Monteiro
- **Copyright**: Copyright © 2024–2025 Vincent Guigues, Jiaming Liang, Renato D. C. Monteiro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.10073 (`arXiv:2407.10073v4`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint (`arXiv:2407.10073v4`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every compiled definition, lemma, proposition, and theorem in
`version4-JOTA_revision.tex` (`arXiv:2407.10073v4`) is formalized on
`EuclideanSpace ℝ (Fin n)` with extended-real potentials `EuclideanSpace ℝ (Fin n) → EReal`
**under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external
literature axioms or unproven conjecture hypotheses. Explicit positivity guards are included where
compiled formulas divide by problem parameters — notably `0 < Mf` on `U-PB` statements
parameterized by $B = 8 + 12 \log\bigl(1 + \frac{L_f^2 D^2 \overline{N}}{16 M_f^2}\bigr)$
(Theorem 2.4) to guard the denominator $16 M_f^2$ (while Proposition 4.6,
`IsUPBExecution.isFSCOExecution`, holds for all $M_f \ge 0$), and `0 < Mf ∨ 0 < Lf` on the
fraction form of eq. (6) (Lemma 2.1) alongside a cleared-denominator form valid for all
$M_f, L_f \ge 0$. In Appendix A.1, the lower bound in Lemma A.3(a) is formalized in
its sharp amended form $\frac{\lambda[\chi\mu + (1-\chi)\nu]}{1 + \mu\lambda} \le \sigma$
(`le_fscoSigma`; see `## Formalization Notes`).

The paper studies the hybrid composite optimization problem
$$\phi_* := \min_{x \in \mathbb{R}^n} \bigl\{ \phi(x) := f(x) + h(x) \bigr\}$$
where $f, h \in \overline{\mathrm{Conv}}(\mathbb{R}^n)$ satisfy $\mathrm{dom}\,h \subseteq \mathrm{dom}\,f$
and a subgradient oracle $f' : \mathrm{dom}\,h \to \mathbb{R}^n$ ($f'(x) \in \partial f(x)$) obeys
the $(M_f, L_f)$-hybrid bound $\|f'(x) - f'(y)\| \le 2 M_f + L_f \|x - y\|$ on $\mathrm{dom}\,h$.
Without requiring problem parameters $(M_f, L_f)$ or the intrinsic strong-convexity moduli
$\mu_\phi = \mu(f + h)$ and $\mu_h = \mu(h)$ as algorithm inputs, both the Universal Composite
Subgradient (`U-CS`) method and the Universal Proximal Bundle (`U-PB`) method adaptively achieve
both convex ($\mathcal{O}(1/\bar{\varepsilon}^2)$ nonsmooth / $\mathcal{O}(1/\bar{\varepsilon})$
smooth) and strongly convex ($\mathcal{O}(\log(1/\bar{\varepsilon})/\bar{\varepsilon})$ nonsmooth /
$\mathcal{O}(\log(1/\bar{\varepsilon}))$ smooth) iteration-complexity bounds simultaneously.

## Module Structure

- **`Papers/arxiv_2407_10073/Defs.lean`** — Problem formulation and structural foundations:
  `IsClosedProperConvex`, `IsClosedProperStronglyConvex`, intrinsic convexity supremum
  `intrinsicConvexity` ($\mu_\Phi$) with attainment and sum monotonicity, `IsSubgradOracleOn`,
  `IsHybridOracleOn` with the line-integral upper-curvature inequality
  `toReal_sub_linearization_le_of_isHybridOracleOn`, `optValue`, `optSolutionSet`, `initOptDist`,
  `HasDomDiameter`, the $\alpha$-Hölder-to-hybrid reduction `exists_isHybridOracleOn_of_holder`, and
  the exponential strong-convexity separation `intrinsicConvexity_exp_add_exp_neg`
  ($\mu_f = \mu_h = 0$ while $\mu_{f + h} = 2\alpha$ for $\alpha e^x + \alpha e^{-x}$).
- **`Papers/arxiv_2407_10073/TechnicalLemmas.lean`** — Appendix A.1 technical lemmas: weighted-norm
  $\varepsilon$-subdifferential lower bound
  `toReal_ge_add_inner_sub_add_weightedNorm_sq_of_mem_approxSubdifferential`, scalar contraction
  recurrence complexity bound `recurComplexityBound` and
  `inf_Icc_le_two_mul_of_ge_recurComplexityBound`, and the `FSCO` contraction factor `fscoSigma`
  (including the repaired lower bound `le_fscoSigma` and witness
  `not_mul_convexComb_le_fscoSigma_counterexample`; see `## Formalization Notes`) and complexity
  bound `fscoComplexityBound` across all parameter regimes.
- **`Papers/arxiv_2407_10073/FSCO.lean`** — Section 3 `FSCO` framework: inexact proximal blackbox
  `IsBlackBoxOutput`, approximate-subdifferential membership of `bbSlope`, residual bound
  `IsBlackBoxOutput.two_mul_lam_mul_bbResidual_le`, lower bound
  `IsBlackBoxOutput.toReal_ge_zeta_lower_bound`, fundamental contraction inequality
  `IsBlackBoxOutput.two_mul_lam_mul_sub_le`, `IsFSCOExecution`, and Theorem
  `exists_fsco_eps_solution_of_ge_fscoComplexityBound` (plus exact proximal-point specialization).
- **`Papers/arxiv_2407_10073/CompositeSubgradient.lean`** — Sections 2.1 and 4.1 `U-CS` method:
  `ucsLinearModel`, `ucsTrialPoint`, `ucsStepAccepted`, executable state recurrence `ucsIterState`,
  sufficient step-size acceptance `ucsStepAccepted_of_lam_le`, step-size lower bound
  `ucsLamLowerBound`, `IsUCSExecution`, `FSCO` reduction `IsUCSExecution.isFSCOExecution`, and
  universal complexity bounds `IsUCSExecution.nonterminating_steps_le` and
  `exists_ucsIterState_eps_solution`.
- **`Papers/arxiv_2407_10073/BundleUpdate.lean`** — Section 2.2 and Appendix A.2 bundle updates and
  inner-cycle recurrences: `IsBundleUpdate`, two-cuts aggregation `exists_twoCut_bundleUpdate`
  (`(E1)`), multiple-cuts model `multiCutModel` and `isBundleUpdate_multiCutModel` (`(E2)`), inner
  cycle quantities (`upbUlam`, `upbTau`, `upbB`, `phiBar`, `yIter`, `mVal`, `tGap`, `IsUPBCycle`),
  compact-model aggregation `exists_compactModel_of_isUPBCycle`, model contraction
  `mVal_succ_sub_upbTau_mul_ge`, and geometric gap decay `tGap_shift_sub_le_upbTau_pow_mul`.
- **`Papers/arxiv_2407_10073/BundleCycle.lean`** — Section 4.2 inner-cycle complexity and serious
  step threshold: logarithmic null-step bound `cast_lt_one_add_upbUlam_mul_log_of_lt_tGap`, initial
  gap bounds `tGap_zero_le_of_two_mul_lam_mul_le` and `tGap_zero_le_of_hasDomDiameter`,
  serious-cycle guarantee `exists_tGap_le_of_isUPBCycle_of_lam_le` for all $M_f > 0$, and
  formalization note witness `exists_hco_case_b_condtilupp_counterexample` (see
  `## Formalization Notes`).
- **`Papers/arxiv_2407_10073/BundleOuter.lean`** — Sections 2.2 and 4.2 outer `U-PB` complexity:
  proximal subproblem gap certificate `IsUPBCycle.prox_gap_yIter`, serious-step `FSCO` bridge
  `IsUPBCycle.isFSCOStep_of_tGap_le`, single-cut `NBar = 1` equivalence with `U-CS`
  (`tGap_zero_le_iff_ucsStepAccepted`, `IsUCSExecution.isUPBExecution`), `upbU`,
  `upbLamLowerBound`, `upbComplexityBound`, `IsUPBExecution`, constant-stepsize guarantee
  `IsUPBExecution.no_reset_and_const_lam_of_lam₀_le`, reset-cycle bound
  `IsUPBExecution.reset_cycles_le_ceil_log`, `IsUPBExecution.isFSCOExecution` (valid for all
  $M_f \ge 0$), and Theorem `IsUPBExecution.nonterminating_inner_steps_le`.
- **`Papers/arxiv_2407_10073/ProximalBundle.lean`** — Executable parameter-free multiple-cuts
  `U-PB` trajectory (`upbMultiCutBundle`, `upbMultiCutModel`, `upbMultiCutIter`,
  `upbMultiCutGlobalIter`), `exists_isUPBExecution_upbMultiCut`, universal termination theorem
  `exists_upbMultiCut_eps_solution`, and two-dimensional non-degenerate hybrid strongly-convex
  benchmark `exists_nontrivial_hybrid_composite_benchmark`.
