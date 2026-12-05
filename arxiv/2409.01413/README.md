# Formalization of `arXiv:2409.01413`: Probabilistic Iterative Hard Thresholding for Sparse Learning

## Formalization Notes

Compiled source: `main_rev_coap.tex` (`arXiv:2409.01413v2`,
Matteo Bergamaschi, Andrea Cristofari, Vyacheslav Kungurtsev, and Francesco Rinaldi,
*Probabilistic Iterative Hard Thresholding for Sparse Learning*).

All counterexamples and formal refutations below are proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) on `EuclideanSpace ℝ (Fin n)` with globally smooth,
Lipschitz-gradient objectives satisfying the paper's standing assumptions. Compiled
**Lemma 3** (`main_rev_coap.tex:704–729`, `arXiv:2409.01413`) is
formally refuted across all $x \in C_K$ (`Lemma3Disproof.lean`) because condition Eq. (18)
is unsatisfiable for every $x \in C_K$; all sound definitions, upstream lemmas, repaired forms of
discrepancies 1–9 and 11–15, **Theorem 3**, and **Theorem 4**
are formalized and proved directly without Eq. (18) across
`Papers/arxiv_2409_01413/`.

---

### 1. Unsigned entries in the hard-thresholding projection formula

- **Location:** Section 2, `main_rev_coap.tex:198`.
- **Compiled statement:** Defines
  $P_{C_K}(x) = \{z \in C_K : [z]_{\sigma^O(i)} = M_i(x),\; i \le K,\; [z]_{\sigma^O(i)} = 0,\; i > K\}$,
  where $M_i(x) = |[x]_{\sigma^O(i)}| \ge 0$ is the $i$-th largest absolute value.
- **Discrepancy:** Assigning the nonnegative magnitude $M_i(x)$ discards the sign of negative
  entries of $x$, producing a point outside $\arg\min_{z \in C_K} \|z - x\|^2$.
- **Formal counterexample:** `Papers.arxiv_2409_01413.errata_sparseProj_signed_entry`
  (`ErrataBasic.lean`): for $n = 2$, $K = 1$, $x = (-3, 0)^T \in C_1$, we have $P_{C_1}(x) = \{x\}$,
  whereas $z_{\mathrm{unsigned}} = (3, 0)^T \notin P_{C_1}(x)$ has $\|z_{\mathrm{unsigned}} - x\| = 6$.
- **Repair:** Retain the signed coordinate $[z]_{\sigma(i)} = [x]_{\sigma(i)}$ for $i \le K$,
  formalized in `Papers.arxiv_2409_01413.mem_sparseProj_iff_exists_sortingPerm`
  (`Background.lean`).

### 2. Signed sorting vs. magnitude sorting in PHT and Theorem 4

- **Location:** Section 3, Eq. (5) (`main_rev_coap.tex:394`), and Section 4,
  proof of Theorem 4 (`main_rev_coap.tex:1093–1097`).
- **Compiled statement:** Selects $\sigma_k \in \tilde{\Sigma}(x_k - \alpha \min\{1, \frac{\delta_k}{\alpha\|g_k\|}\} g_k)$
  by sorting the signed entries rather than componentwise absolute values, and concludes in the
  limit that $\sigma^* \in \tilde{\Sigma}(x^*)$ implies $I_{\mathcal{I}}(x^*) \subseteq I^*$.
- **Discrepancy:** Negative entries of $x^*$ sort below zero entries under $\tilde{\Sigma}(x^*)$,
  so $I_{\mathcal{I}}(x^*)$ can be completely excluded from $I^* = \{\sigma^*(1), \dots, \sigma^*(K)\}$.
- **Formal counterexample:** `Papers.arxiv_2409_01413.errata_signed_sorting_support_exclusion`
  (`ErrataBasic.lean`): for $n = 2$, $K = 1$, $x^* = (-2, 0)^T$, $f(x) = \frac{1}{2} x_0^2$,
  $\sigma = (0\;1) \in \tilde{\Sigma}(x^*)$ yields $I^* = \{1\}$ disjoint from
  $I_{\mathcal{I}}(x^*) = \{0\}$, with $[\nabla f(x^*)]_{I^*} = 0$ even though $x^*$ is not Basic
  Feasible.
- **Repair:** Sort componentwise absolute values `absVec` ($\sigma_k \in \tilde{\Sigma}(|x_k - \dots|)$),
  formalized in `Papers.arxiv_2409_01413.inactiveSet_subset_topKIndices_of_mem_sortingPerms_absVec`
  (`Background.lean`) and `Papers.arxiv_2409_01413.pht_support_recovery_of_subseq`
  (`Stationarity.lean`).

### 3. Linear-model descent constant $1/\alpha$ under support swapping

- **Location:** Section 3, `main_rev_coap.tex:437–440` and Eq. (11)
  (`main_rev_coap.tex:451`).
- **Compiled statement:** Applies the convex projection inequality
  $(x_k - v - P_{I_k}(x_k - v))^T (x_k - P_{I_k}(x_k - v)) \le 0$ to conclude
  $g_k^T(\hat{x}_k - x_k) \le -\frac{1}{\alpha}\max\{1, \frac{\alpha\|g_k\|}{\delta_k}\}\|\hat{x}_k - x_k\|^2 \le -\frac{1}{\alpha}\|\hat{x}_k - x_k\|^2$.
- **Discrepancy:** Because $x_k$ need not lie in the subspace $\{w : w_{[1:n]\setminus I_k} = 0\}$
  when $I_{\mathcal{I}}(x_k) \not\subseteq I_k$, the convex projection inequality fails on
  support-swapping steps.
- **Formal counterexample:** `Papers.arxiv_2409_01413.errata_support_swap_descent_constant`
  (`ErrataBasic.lean`): for $n = 2$, $K = 1$, $\alpha = 1$, $\delta = 2$, $x = (1, 0)^T$,
  $f(u) = -\frac{3}{2} u_1$, $g = (0, -\frac{3}{2})^T$, we get $I = \{1\}$,
  $\hat{x} = (0, \frac{3}{2})^T$, and $g^T(\hat{x} - x) = -\frac{9}{4} > -\frac{13}{4} = -\frac{1}{\alpha}\|\hat{x} - x\|^2$.
- **Repair:** On general sparse-projection steps ($I = \mathrm{topKIndices}\;K\;\sigma$), the sharp
  factor is $\frac{1}{2\alpha}$ (`Papers.arxiv_2409_01413.inner_pihtTrialPoint_sub_le_max`,
  `AlgorithmOps.lean`); when $I_{\mathcal{I}}(x) \subseteq I$, the full factor $\frac{1}{\alpha}$ holds
  (`Papers.arxiv_2409_01413.inner_pihtTrialPoint_sub_le_of_subset_max`).

### 4. Lemma 2 constant $1/(2\alpha)$ under support swapping

- **Location:** Section 4, Lemma 2 (`main_rev_coap.tex:576–586`).
- **Compiled statement:** Under Definition 4 model accuracy and
  $\delta_k \le \frac{1}{2\alpha\kappa_f\delta_{\max}}\|x_k - \hat{x}_k\|$, claims
  $f(x_k) - f(\hat{x}_k) \ge \frac{1}{2\alpha}\|\hat{x}_k - x_k\|^2$.
- **Discrepancy:** Inherits the constant $1/\alpha$ from Eq. (11) (Note 3), which
  fails when $I_{\mathcal{I}}(x_k) \not\subseteq I_k$.
- **Formal counterexample:** `Papers.arxiv_2409_01413.errata_lemma2_constant_half_alpha`
  (`ErrataBasic.lean`): for $n = 2$, $K = 1$, $\alpha = 1$, $\delta = \delta_{\max} = 1$,
  $\kappa_f = \frac{1}{5}$, $\kappa_g = \frac{2}{5}$, $x = (\frac{9}{10}, 0)^T$,
  $f(u) = -u_1 + \frac{1}{5} u_1^2$, every literal hypothesis of Lemma 2 holds, yet
  $f(x) - f(\hat{x}) = \frac{4}{5} < \frac{181}{200} = \frac{1}{2\alpha}\|\hat{x} - x\|^2$.
- **Repair:** Proved with the sharp constant $\frac{1}{4\alpha}$ under general sparse projection
  (`Papers.arxiv_2409_01413.objective_decrease_of_step_norm`, `Algorithm.lean`) and with the
  original constant $\frac{1}{2\alpha}$ when $I_{\mathcal{I}}(x_k) \subseteq I_k$
  (`Papers.arxiv_2409_01413.objective_decrease_of_step_norm_subset`).

### 5. Proposition 2 second inequality without off-support agreement

- **Location:** Section 3, Proposition 2 (`main_rev_coap.tex:487–515`).
- **Compiled statement:** Claims that Eq. (13) implies
  $|f(y) - f(x_k) - [g_k]_{I_k}^T [y - x_k]_{I_k}| \le \kappa_f \|[y - x_k]_{I_k}\| \delta_k^2$
  for every $y$ with $[y]_{I_k} \in B([x_k]_{I_k}, \delta_k)$.
- **Discrepancy:** In the proof (`main_rev_coap.tex:501–513`), the glued vector $\tilde{y}$ agrees
  with $y$ on $I_k$ and with $x_k$ off $I_k$, but line 511 writes $f(y)$ instead of $f(\tilde{y})$.
  When $y_i \ne (x_k)_i$ for $i \notin I_k$, the bound fails even when $[y]_{I_k} = [x_k]_{I_k}$.
- **Formal counterexample:** `Papers.arxiv_2409_01413.errata_prop2_unglued`
  (`ErrataAlgorithm.lean`):
  for $n = 2$, $I = \{1\}$, $x = 0$, $g = (1, 0)^T$, $\delta = 1$, $\kappa_f = \kappa_g = 2$,
  $f(u) = \sin(u_0)$ ($1$-smooth and bounded), `IsModelAccurate` holds globally, yet at
  $y = (\frac{\pi}{2}, 0)^T$ we have $\|[y - x]_I\| = 0$ and
  $|f(y) - f(x) - [g]_I^T [y - x]_I| = 1 > 0$.
- **Repair:** Formalized both for vectors agreeing with $x_k$ outside $I_k$
  (`Papers.arxiv_2409_01413.abs_sub_subspaceProj_inner_le_of_isModelAccurate`,
  `AlgorithmAccuracy.lean`) and for the glued point $\tilde{y}$
  (`Papers.arxiv_2409_01413.abs_sub_subspaceProj_inner_glued_le_of_isModelAccurate`).

### 6. Cubic residual in Definition 4 is unsatisfiable on smooth quadratics for small $\delta_k$

- **Location:** Section 3, Definition 4 (Eq. (13),
  `main_rev_coap.tex:479–485`).
- **Compiled statement:** Requires
  $|f(y) - f(x_k) - g_k^T(y - x_k)| \le \kappa_f \|y - x_k\| \delta_k^2$ on the ball of radius
  $\delta_k$ (order $\delta_k^3$ at distance $\delta_k$, rather than the quadratic order $\kappa_f \delta_k^2$
  of first-order Taylor accuracy).
- **Discrepancy:** Any function with nonzero second derivative has Taylor remainder
  $\Theta(\|y - x_k\|^2) = \Theta(\delta_k^2)$ at $\|y - x_k\| = \delta_k$, which exceeds
  $\kappa_f \delta_k^3$ for all sufficiently small $\delta_k > 0$.
- **Formal counterexample:** `Papers.arxiv_2409_01413.errata_modelAccurate_quadratic_small_delta`
  (`ErrataAlgorithm.lean`): for $f(u) = \frac{1}{2}\|u\|^2$ (globally $1$-smooth), any
  $\kappa_f > 0$, any $0 < \delta < \frac{1}{2\kappa_f}$, any nonempty $I$, any $x$, and every
  $g \in \mathbb{R}^n$, `IsModelAccurate κf κg δ I f x g` is false.
- **Repair:** We formalize Definition 4 (`IsModelAccurate` in `AlgorithmAccuracy.lean`, witnessed
  on linear/affine models by `piht_fin_two_model_accurate_benchmark` in `Algorithm.lean`) together
  with the smooth-compatible quadratic-remainder first-order accuracy (`IsFirstOrderAccurate` in
  `AlgorithmAccuracy.lean`, `IsSubspaceFirstOrderAccurate` in `LyapunovDrift.lean`), proving
  `isFirstOrderAccurate_of_lipschitz_gradient` (`AlgorithmAccuracy.lean`) and establishing
  Theorems 3 and 4 under the smooth-compatible probabilistic accuracy hypotheses
  `HasProbabilisticFirstOrderAccuracy` and `HasProbabilisticSubspaceAccuracy` (`LyapunovDrift.lean`,
  applied across `DriftTheorem.lean`, `ConvergenceStep1.lean`, `Convergence.lean`, `Stationarity.lean`,
  and jointly witnessed in `StochasticInstantiation.lean`).

### 7. Sign inversion of $\gamma \in (0, 1)$ in Algorithm 1

- **Location:** Section 3, Algorithm 1 (`main_rev_coap.tex:546, 554, 556`).
- **Compiled statement:** Initializes $\gamma \in (0, 1)$, then updates
  $\delta_{k+1} = \min\{\gamma \delta_k, \delta_{\max}\}$ on accepted steps and
  $\delta_{k+1} = \gamma^{-1} \delta_k$ on rejected steps.
- **Discrepancy:** With $\gamma \in (0, 1)$, accepted steps shrink $\delta_k$ while rejected steps
  expand $\delta_k$ (even past $\delta_{\max}$), contradicting both the prose
  (`main_rev_coap.tex:536–538`), the numerical setup ($\gamma = 2$, `main_rev_coap.tex:1248`), and
  the Lyapunov drift inequalities (`main_rev_coap.tex:906–910, 1027–1031`), which use $\gamma > 1$.
- **Formal counterexample:** `Papers.arxiv_2409_01413.errata_gamma_lt_one_inverts_radius`
  (`ErrataAlgorithm.lean`).
- **Repair:** Require $\gamma > 1$ throughout `IsAdaptedSubspacePIHT`, `DriftTheorem.lean`,
  `Convergence.lean`, and `Stationarity.lean`.

### 8. Lemma 4 fails under full-norm clipping with the literal acceptance ratio

- **Location:** Section 4, Lemma 4 (`main_rev_coap.tex:796–824`; note that `main_rev_coap.tex`
  duplicates the LaTeX label `lem:stepaccept` on both Lemma 4 and Lemma 5, so compiled
  cross-references to `lem:stepaccept` resolve to Lemma 5),
  paired with Eq. (9) (`main_rev_coap.tex:430–434`) and Algorithm 1 line 8
  (`main_rev_coap.tex:553`).
- **Compiled statement:** Uses full-norm clipping $\alpha \min\{1, \frac{\delta_k}{\alpha\|g_k\|}\}$
  to form $\hat{x}_k$, yet divides the acceptance ratio by $\|[g_k]_{I_k}\| \delta_k$ and claims
  acceptance whenever
  $\delta_k \le \min\{\frac{1}{\eta_2}, \frac{1-\eta_1}{2\varepsilon_f + \kappa_f\delta_{\max}}\}\|[g_k]_{I_k}\|$.
- **Discrepancy:** When $\|[g_k]_{I_k}\| \ll \|g_k\|$, the projected step length is
  $\frac{\|[g_k]_{I_k}\|}{\|g_k\|}\delta_k \ll \delta_k$, making the ratio
  $\rho_k = \frac{f_k^0 - f_k^s}{\|[g_k]_{I_k}\|\delta_k}$ arbitrarily small despite exact models.
  (Line 818 also upper-bounds $|[g_k]_{I_k}^T [\hat{x}_k - x_k]_{I_k}|$ instead of lower-bounding
  $-[g_k]_{I_k}^T[\hat{x}_k - x_k]_{I_k}$, and omits the lower bound on $\alpha$ needed in the
  unclipped regime.)
- **Formal counterexample:** `Papers.arxiv_2409_01413.errata_lemma4_full_clipping_rejected`
  (`ErrataAlgorithm.lean`), plus the resulting trajectory stall counterexample
  `Papers.arxiv_2409_01413.errata_thm3_full_clipping_stall` (`Errata.lean`).
- **Repair:** Either clip by the subspace gradient norm `subspaceClippedTrialPoint` with
  $(1 - \eta_1)/(2\varepsilon_f + \kappa_f \delta_{\max}) \le \alpha$
  (`Papers.arxiv_2409_01413.isAcceptedLiteral_of_subspaceClipped`, `Algorithm.lean`) or use
  model-based acceptance `IsAcceptedModel` (`Papers.arxiv_2409_01413.isAcceptedModel_of_predictedDecrease`).

### 9. Missing factor $1/2$ in Eq. (27) of Theorem 3

- **Location:** Section 4, Theorem 3, Eq. (27) (`main_rev_coap.tex:876–879`),
  compared with Lemma 5 (`main_rev_coap.tex:826–833`).
- **Compiled statement:** Theorem 3 assumes $\varepsilon_f \le \min\{\kappa_f, \eta_1\eta_2\}$,
  then invokes Lemma 5 (which requires $\varepsilon_f < \frac{\eta_1\eta_2}{2}$) in Case 1(c)
  (`main_rev_coap.tex:976–979`).
- **Discrepancy:** For $\varepsilon_f \in [\frac{\eta_1\eta_2}{2}, \eta_1\eta_2]$, the two-sided
  evaluation errors $2\varepsilon_f \delta_k^2$ can outweigh the accepted decrease
  $\eta_1\eta_2\delta_k^2$, allowing $f(\hat{x}_k) > f(x_k)$ on an accepted step with
  $\varepsilon_f$-accurate estimates.
- **Formal counterexample:** `Papers.arxiv_2409_01413.errata_lemma5_eps_f_factor_half`
  (`Errata.lean`).
- **Repair:** Enforce the sharp condition $\varepsilon_f < \frac{\eta_1\eta_2}{2}$ in Lemma 5
  (`objective_decrease_of_isAcceptedLiteral`, `Algorithm.lean`) and throughout Theorems 3 and 4.

### 10. Universal impossibility of Eq. (18) in Lemma 3 and Theorem 3 Case 1(a)

- **Location:** Section 4, Lemma 3 (Eq. (18),
  `main_rev_coap.tex:704–729`) and Theorem 3 Case 1(a) (`main_rev_coap.tex:946–956`).
- **Compiled statement:** Lemma 3 assumes Eq. (18),
  $\delta_k \le a \|x_k - P_{I_k}(x_k - \alpha\min\{1, \frac{\delta_k}{\alpha\|\nabla f(x_k)\|}\}\nabla f(x_k))\|$
  with $a = \frac{1}{2\alpha\kappa_f\delta_{\max} + 2\sqrt{K}}$ and
  $\alpha > \frac{\sqrt{K}}{\kappa_f\delta_{\max}}$, and Theorem 3 Case 1(a) deduces
  Eq. (18) from $\|[\nabla f(x_k)]_{I_k}\| \ge \zeta \delta_k$.
- **Discrepancy:** Because $K \ge 1$ and $\alpha, \kappa_f, \delta_{\max} > 0$, we have
  $a < \frac{1}{2\sqrt{K}} \le \frac{1}{2}$. For EVERY $x_k \in C_K$, EVERY sorting permutation
  $\sigma_k \in \tilde{\Sigma}(|x_k - \tau_k g_k|)$ ($I_k = \mathrm{topKIndices}\,K\,\sigma_k$),
  and every gradient $\nabla f(x_k)$, injecting $I_{\mathcal{I}}(x_k) \setminus I_k$ into
  $I_k \setminus I_{\mathcal{I}}(x_k)$ proves
  $\|x_k - P_{I_k}(x_k - \tau(\nabla f(x_k)) \nabla f(x_k))\| \le \sqrt{3}\,\delta_k$
  (`Papers.arxiv_2409_01413.norm_sub_pihtTrialPoint_le_sqrt_three`, `Algorithm.lean`), whereas
  $a \sqrt{3} < \frac{\sqrt{3}}{2} < 1$. Hence Eq. (18) is impossible at
  every $x_k \in C_K$ (not merely at $x_k = 0$), rendering the literal hypotheses of Lemma 3
  universally unsatisfiable (`Hypotheses -> False`) for all objectives $f$.
- **Formal refutations and witness:**
  `Papers.arxiv_2409_01413.errata_lemma3_cond_delta_b_impossible`,
  `Papers.arxiv_2409_01413.errata_lemma3_cond_delta_b_firstOrder_impossible`,
  `Papers.arxiv_2409_01413.errata_lemma3_hypotheses_unsatisfiable`,
  `Papers.arxiv_2409_01413.errata_lemma3_firstOrder_hypotheses_unsatisfiable`, and standing-hypothesis
  non-vacuity witness `Papers.arxiv_2409_01413.errata_lemma3_standing_hypotheses_nonvacuous`
  (`Lemma3Disproof.lean`), together with `Papers.arxiv_2409_01413.errata_thm2_cond_delta_b_impossible_at_zero`
  (`ErrataAlgorithm.lean`).
- **Treatment:** Because the hypothesis bundle is universally unsatisfiable, the vacuous literal Lemma 3 implication is
  omitted (zero `(hFalse : ...) → ...` wrappers); the triangle step-comparison bound
  `norm_sub_pihtTrialPoint_true_le` and universal $\sqrt{3}\,\delta$ bound
  `norm_sub_pihtTrialPoint_le_sqrt_three` are proved in `Algorithm.lean`, and **Theorem 3**
  (`DriftTheorem.lean`) bypasses Eq. (18) completely, proving Case 1(a) acceptance
  and decrease directly via `subspaceClippedTrialPoint_accepted_of_large_grad`.

### 11. Insufficiency of $\eta_2 \ge 3\kappa_f\alpha$ in Theorem 3 Case 2(b)

- **Location:** Section 4, Theorem 3, Eq. (26) (`main_rev_coap.tex:873–875`) and
  Case 2(b) (`main_rev_coap.tex:1015–1019`).
- **Compiled statement:** Assumes $\eta_2 \ge 3\kappa_f\alpha$ and claims on $A_k \cap B_k^c$ that
  an accepted step satisfies $f(x_k) - f(x_{k+1}) \ge (\eta_2/\alpha - 2\kappa_f)\delta_k^2 \ge \kappa_f\delta_k^2$.
- **Discrepancy:** Under the literal acceptance test `IsAcceptedLiteral` and subspace clipping,
  when $\alpha$ is small relative to $\delta_{\max}$, $\eta_2 \ge 3\kappa_f\alpha$ does not prevent
  the model error $\kappa_f\delta_{\max}\delta_k^2$ from dominating the predicted decrease, so
  $f(\hat{x}_k) > f(x_k)$ is possible on $A_k \cap B_k^c$.
- **Formal counterexample:** `Papers.arxiv_2409_01413.errata_thm2_eta2_bound_subspace`
  (`Errata.lean`).
- **Repair:** Require $2\kappa_f' \le \eta_2$ (i.e., $2\kappa_f\delta_{\max} \le \eta_2$ when reducing
  literal model accuracy with $\kappa_f' = \kappa_f \delta_{\max}$, or $2\kappa_f \le \eta_2$ for
  first-order accuracy) together with $1 - \eta_1 \le (2\varepsilon_f + \kappa_f')\alpha$ in
  `DriftTheorem.lean`.

### 12. Positive expected Lyapunov drift under noisy support-dropping steps

- **Location:** Section 4, Theorem 3 (`main_rev_coap.tex:869–887`,
  Case 1(d)/2(d) at `main_rev_coap.tex:982–985, 1023`).
- **Compiled statement:** Bounds the worst-case increase on $A_k^c \cap B_k^c$ by
  $\nu C_L \|[\nabla f(x_k)]_{I_k}\| \delta_k + (1 - \nu)(\gamma^2 - 1)\delta_k^2$ even when $I_k$
  is allowed to drop coordinates of $I_{\mathcal{I}}(x_k)$.
- **Discrepancy:** On $A_k^c \cap B_k^c$, a noisy gradient estimate $g_k$ can select a swapped
  support $I_k \not\supseteq I_{\mathcal{I}}(x_k)$, creating a step of order $\delta_k$ into an
  off-support direction where $f$ increases by $\Theta(\delta_k)$ while the good-event support has
  $[\nabla f(x_k)]_{I_{k,\mathrm{good}}} = 0$ and the good-event decrease is only $O(\delta_k^2)$.
  For small $\delta_k$, the expected Lyapunov drift is strictly positive for any fixed
  $\theta, \beta \in (0, 1)$, $\gamma > 1$, $\nu \in (0, 1)$.
- **Formal counterexample:** `Papers.arxiv_2409_01413.errata_thm2_support_drop_positive_drift`
  (`ErrataAlgorithm.lean`).
- **Repair:** Restrict trial steps to support-preserving subspace steps
  ($I_{\mathcal{I}}(x_k) \subseteq I_k$, `IsAdaptedSubspacePIHT`), under which the Lipschitz
  worst-case bound holds and Theorem 3 is proved in full (`ae_summable_sq_radius_of_subspaceAccuracy`
  and `ae_summable_sq_radius_of_firstOrderAccuracy` in `DriftTheorem.lean`).

### 13. Full-clipping trajectory stall in Theorem 4

- **Location:** Section 4, Theorem 4 (`main_rev_coap.tex:1049–1056`),
  combined with Algorithm 1 line 5 and line 8 (`main_rev_coap.tex:551–553`).
- **Compiled statement:** Asserts $\lim_{k \to \infty} \|[\nabla f(x_k)]_{I_k}\| = 0$ and
  $\bar{L}$-stationarity of limit points for Algorithm 1.
- **Discrepancy:** As a consequence of Note 8, under full-norm clipping and the literal
  acceptance ratio, an exact-gradient, exact-function trajectory with $\sum \delta_k^2 < \infty$
  can reject every step and remain permanently stuck at a non-stationary point with
  $\|[\nabla f(x_k)]_{I_k}\| = 100$.
- **Formal counterexample:** `Papers.arxiv_2409_01413.errata_thm3_full_clipping_stall`
  (`Errata.lean`).
- **Repair:** Subspace-clipped PIHT (`IsAdaptedSubspacePIHT`) resolves the acceptance mismatch
  (`Convergence.lean`, `Stationarity.lean`).

### 14. Theorem 4 Part 1 requires support stabilization (stochastic counterexample)

- **Location:** Section 4, Theorem 4 Part 1 (`main_rev_coap.tex:1049–1067`,
  Step 3 at `main_rev_coap.tex:1066`).
- **Compiled statement:** Claims that all assumptions of Theorem 3 with $\theta, \beta$
  sufficiently large imply $\lim_{k \to \infty} \|[\nabla f(x_k)]_{I_k}\| = 0$ almost surely.
- **Discrepancy:** Step 3 invokes the excursion argument of Chen–Menickelly–Scheinberg
  (Theorem 4.18), which requires Lipschitz continuity of $k \mapsto \|[\nabla f(x_k)]_{I_k}\|$
  along steps of size $O(\delta_k)$. When the support $I_k$ is allowed to switch back and forth
  without stabilizing, $\|[\nabla f(x_k)]_{I_k}\|$ can jump discontinuously from $0$ to $1$
  infinitely often even when $x_k$ barely moves and $\sum \delta_k^2 < \infty$.
- **Formal counterexample:** `Papers.arxiv_2409_01413.errata_thm3_no_support_stabilization_stochastic`
  (`StochasticCounterexample.lean`): constructs an explicit smooth bounded objective $f$ on
  $\mathbb{R}^2$ ($K = 1$) and an adapted two-stage process on the canonical Bernoulli product
  space `(ℕ → Bool, twoStageCoinMeasure p p, twoStageFiltration)` with
  $p \in [\mathrm{driftThreshold}, 1)$ satisfying `IsAdaptedSubspacePIHT`,
  `HasBoundedSmoothTrajectory`, `HasProbabilisticFirstOrderAccuracy`, and
  `HasProbabilisticSubspaceAccuracy`, for which
  $\|[\nabla f(X_k)]_{I_k}\| \not\to 0$ on a measurable event of probability at least $1/2$
  (hence almost-sure convergence fails).
- **Repair:** Step 1 (`ae_liminf_norm_subspaceProj_gradient_eq_zero`, `ConvergenceStep1.lean`) and
  Step 2 (`ae_summable_radius_on_large_grad`, `Convergence.lean`) are proved unconditionally without
  support stabilization; Step 3 (`ae_tendsto_norm_subspaceProj_gradient_zero_of_eventually_subset`,
  `_of_firstOrderAccuracy`, `_of_const_support`, `Convergence.lean`) is proved under almost-sure
  eventual support stabilization (`∃ K_I, ∀ k ≥ K_I, I (k + 1) ω ⊆ I k ω`).

### 15. Strictly sparse cluster points in Theorem 4 Part 2

- **Location:** Section 4, Theorem 4 Part 2 (`main_rev_coap.tex:1054–1056, 1100–1117`).
- **Compiled statement:** Deduces $[\nabla f(x^*)]_i = 0$ for all $i \in I_{\mathcal{I}}(x^*)$
  from $I_{\mathcal{I}}(x^*) \subseteq I^*$ and $[\nabla f(x^*)]_{I^*} = 0$, and immediately
  concludes at `main_rev_coap.tex:1107` that $x^*$ is Basic Feasible and $\bar{L}$-stationary
  with $\bar{L} = \max_{i \in I_{\mathcal{A}}(x^*)} |[\nabla f(x^*)]_i| / M_K(x^*)$.
- **Discrepancy:** When $\|x^*\|_0 < K < n$ (strictly sparse cluster point), Definition 1 requires
  the full gradient $\nabla f(x^*) = 0$ (not just on $I_{\mathcal{I}}(x^*)$), and $M_K(x^*) = 0$
  makes the ratio in line 1116 undefined. Convergence of $[\nabla f(x_k)]_{I_k} \to 0$ gives no
  control over coordinates outside $I^*$.
- **Formal counterexample:** `Papers.arxiv_2409_01413.errata_thm3_strict_sparse_cluster_not_bf`
  (`Errata.lean`): for $n = 2$, $K = 1$, $f(u) = u_1$, $x_k = (2^{-k}, 0)^T \to 0$,
  $\delta_k = 4^{-k}$, $I_k = \{0\}$, we have $[\nabla f(x_k)]_{I_k} = 0$ for all $k$, yet
  $x^* = 0$ ($\|x^*\|_0 = 0 < 1$) is neither Basic Feasible nor $\bar{L}$-stationary for any
  $\bar{L} > 0$.
- **Repair:** `Stationarity.lean` proves that every cluster point $x^*$ satisfies
  $x^* \in C_K$, $I_{\mathcal{I}}(x^*) \subseteq S$, and $[\nabla f(x^*)]_S = 0$, and implies
  Basic Feasibility and $\bar{L}$-stationarity whenever either $\|x^*\|_0 = K$ (full support) or
  $[\nabla f(x^*)]_i = 0$ for all $i \notin S$ (`ae_clusterPt_isBasicFeasible_and_isLStationary*`).

## Refuted Key Results

- **Lemma 3 (`main_rev_coap.tex:704–729`, `arXiv:2409.01413`)**:
  disproved in `Papers.arxiv_2409_01413.errata_lemma3_cond_delta_b_impossible`,
  `Papers.arxiv_2409_01413.errata_lemma3_cond_delta_b_firstOrder_impossible`,
  `Papers.arxiv_2409_01413.errata_lemma3_hypotheses_unsatisfiable`, and
  `Papers.arxiv_2409_01413.errata_lemma3_firstOrder_hypotheses_unsatisfiable`
  (`Lemma3Disproof.lean`; see also `Papers.arxiv_2409_01413.errata_thm2_cond_delta_b_impossible_at_zero`
  in `ErrataAlgorithm.lean` and `Papers.arxiv_2409_01413.norm_sub_pihtTrialPoint_le_sqrt_three` in
  `Algorithm.lean`), with standing-hypothesis non-vacuity witness
  `Papers.arxiv_2409_01413.errata_lemma3_standing_hypotheses_nonvacuous` (`Lemma3Disproof.lean`).
  Downstream results not formalized (depend on refuted Lemma 3): the
  vacuous literal Lemma 3 implication and its intermediate invocation of
  Eq. (18) inside Theorem 3 Case 1(a) (`main_rev_coap.tex:946–956`) are omitted;
  all compiled main theorems — including **Theorem 3** and
  **Theorem 4** — are proved directly without Eq. (18) via
  `Papers.arxiv_2409_01413.subspaceClippedTrialPoint_accepted_of_large_grad`
  (`DriftTheoremStep.lean`).

## Source & Attribution

- **Title**: *Probabilistic Iterative Hard Thresholding for Sparse Learning*
- **Author(s)**: Matteo Bergamaschi, Andrea Cristofari, Vyacheslav Kungurtsev, Francesco Rinaldi
- **Copyright**: Copyright © 2024 Matteo Bergamaschi, Andrea Cristofari, Vyacheslav Kungurtsev, Francesco Rinaldi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.01413 (`arXiv:2409.01413v2`, `main_rev_coap.tex`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical definitions, optimality hierarchy, algorithmic step
analysis, Lyapunov drift theory, and almost-sure convergence theory of *Probabilistic Iterative
Hard Thresholding for Sparse Learning* (`main_rev_coap.tex`,
`arXiv:2409.01413v2`) in Lean 4 inside `namespace Papers.arxiv_2409_01413`.

Every sound mathematical definition, proposition, remark, and theorem in Sections 1–4 is formalized
in its sharp form across `Papers/arxiv_2409_01413/`. During formalization, fifteen discrepancies in
the literal compiled formulas and hypotheses of `main_rev_coap.tex` were identified: fourteen
repairable formula and hypothesis discrepancies (Notes 1–9 and 11–15) are shown not to hold literally via concrete
counterexamples (`ErrataBasic.lean`, `ErrataAlgorithm.lean`, `Errata.lean`, and
`StochasticCounterexample.lean`) paired with their sharp
repaired theorems (Sections 2–4) and a joint non-degenerate stochastic instantiation
(`StochasticInstantiation.lean`), while compiled Lemma 3 (Note 10) is
formally refuted across all $x \in C_K$ (`Lemma3Disproof.lean`) and omitted as an
implication while Theorems 3 and 4 bypass Eq. (18) directly.

Section 5 (*Numerical Results*: universal adversarial attacks on MNIST and sparse Gaussian
graphical models on GDS2910) consists of empirical Python/TensorFlow/scikit-learn experiments and
plots (`accuracy_k.png`, `target_k.png`, `adv5.png`, `Mean_over_K.png`, `acceptance.png`,
`F_over_t.png`) with no mathematical theorem statements.

## Module Structure

- `Papers/arxiv_2409_01413.lean`: Root export module importing all twenty-two submodules.
- `Papers/arxiv_2409_01413/Background.lean`: Section 1 & Section 2 — sparse feasible set `sparseSet`
  (via `EuclideanSpace.l0Norm` from `PaperLib.Optimization.SparseSphere.Basic`), active/inactive
  sets, super-supports, sorting permutations, orthogonal sparse projection `sparseProj` (reusing
  `PaperLib.Analysis.Normed.BestApproximation.metricProjSet`), Basic Feasibility (Definition 1),
  `L`-stationarity (Definition 2), Lemma 1, Corollary 1, Theorem 1 (via `Optimization.HasHolderGradOn`
  from `PaperLib.Optimization.FirstOrder.HolderSmoothness`), worked examples (`(3,1,1)^T`
  projection and BF-vs-`L`-stationarity separation), and IHT fixed-point characterizations.
- `Papers/arxiv_2409_01413/AlgorithmOps.lean`: Section 3 operators — clipped step `clippedStepScale`,
  `pihtClippedPoint`, Pseudo Hard Thresholding `pseudoHardThreshold`, `pihtTrialPoint`,
  `linearModel`, `predictedDecrease`, and descent bounds (Eq. (11)).
- `Papers/arxiv_2409_01413/AlgorithmAccuracy.lean`: Section 3 accuracy and rules — function, model,
  and first-order accuracy (Definitions 3 & 4), Proposition 2, and Algorithm 1 acceptance and
  trust-region update rules (`IsAcceptedLiteral`, `IsAcceptedModel`, `nextRadius`, `nextIterate`).
- `Papers/arxiv_2409_01413/Algorithm.lean`: Deterministic lemmas of Section 4 — Lemmas 2, 4, and 5,
  step-comparison and universal $\sqrt{3}\,\delta$ bounds for formally refuted Lemma 3,
  `subspaceClippedTrialPoint`, and worked non-vacuity benchmarks
  (`piht_fin_two_quadratic_benchmark`, `piht_fin_two_model_accurate_benchmark`).
- `Papers/arxiv_2409_01413/LyapunovDrift.lean`: Two-stage filtration `TwoStageFiltration`,
  probabilistic accuracy predicates (Assumption 1), four-event conditional expectation drift
  inequalities, trajectory smoothness (Assumption 2), and Lyapunov potential `lyapunovPotential`.
- `Papers/arxiv_2409_01413/ErrataBasic.lean`: Shared `Fin 2` linear/sorting helpers and four
  concrete counterexamples on `EuclideanSpace ℝ (Fin 2)` documenting discrepancies 1–4 in
  `## Formalization Notes`.
- `Papers/arxiv_2409_01413/ErrataAlgorithm.lean`: Six concrete counterexamples on
  `EuclideanSpace ℝ (Fin n)` with globally smooth objectives documenting discrepancies 5–8, 10
  (at $x = 0$), and 12 in `## Formalization Notes`.
- `Papers/arxiv_2409_01413/Errata.lean`: Four concrete counterexamples on
  `EuclideanSpace ℝ (Fin 2)` documenting discrepancies 9, 11, 13, and 15 in `## Formalization Notes`.
- `Papers/arxiv_2409_01413/Lemma3Disproof.lean`: Universal refutations of Lemma 3
  (Eq. (18)) for all $x \in C_K$ and standing-hypothesis
  non-vacuity witness (`errata_lemma3_*`).
- `Papers/arxiv_2409_01413/DriftTheoremSetup.lean`: Adapted subspace-clipped PIHT process
  `IsAdaptedSubspacePIHT`, trajectory gradient bound, and drift constants / Remark 1
  (`driftZeta`, `driftNu`, `driftThreshold`, `exists_prob_thresholds`).
- `Papers/arxiv_2409_01413/DriftTheoremStep.lean`: Deterministic large-gradient decrease lemma
  (`subspaceClippedTrialPoint_accepted_of_large_grad`), bad-step Lyapunov bound, pointwise drift
  inequalities, and supermartingale summability helper.
- `Papers/arxiv_2409_01413/DriftTheorem.lean`: Conditional Lyapunov drift inequality and Theorem 3
  (`ae_summable_sq_radius_of_subspaceAccuracy`,
  `ae_summable_sq_radius_of_firstOrderAccuracy`).
- `Papers/arxiv_2409_01413/ConvergenceAzuma.lean`: Conditional-indicator Azuma–Hoeffding lower
  tail via `TauCeti.Probability.Moments.Azuma` and Borel–Cantelli
  (`ae_frequently_sum_ge_of_condExp_ge`).
- `Papers/arxiv_2409_01413/ConvergenceStep1.lean`: Theorem 4 Part 1 Step 1 — unconditional
  almost-sure `liminf = 0` (`ae_frequently_norm_subspaceProj_gradient_lt`,
  `ae_liminf_norm_subspaceProj_gradient_eq_zero`).
- `Papers/arxiv_2409_01413/Convergence.lean`: Theorem 4 Part 1 Steps 2–3 —
  radius summability on large-gradient steps (`ae_summable_radius_on_large_grad`) and almost-sure
  limit convergence under eventual support stabilization
  (`ae_tendsto_norm_subspaceProj_gradient_zero_of_*`).
- `Papers/arxiv_2409_01413/TwoStageBernoulliSpace.lean`: Canonical `Measure.infinitePi` Bernoulli
  two-stage filtered probability space on `ℕ → Bool` (`twoStageCoinMeasure`, `twoStageFiltration`).
- `Papers/arxiv_2409_01413/Stationarity.lean`: Theorem 4 Part 2 — PHT support recovery
  (`pht_support_recovery_of_subseq`), cluster-point Basic Feasibility, and `LBar`-stationarity
  (`ae_clusterPt_isBasicFeasible_and_isLStationary*`).
- `Papers/arxiv_2409_01413/StochasticCounterexampleSetup.lean`: Smooth 2D objective and scheduled
  adapted two-stage stochastic counterexample process (`ceObj`, `ceX`, `ceDelta`, `ceI`, `ceG`,
  `ceF0`, `ceFs`, `ceAcc`).
- `Papers/arxiv_2409_01413/StochasticCounterexampleSteps.lean`: Single-step and idle-run transition
  lemmas for the stochastic counterexample process (`ce_idle_run`, `ce_step_*`).
- `Papers/arxiv_2409_01413/StochasticCounterexampleDyn.lean`: Deterministic block-window excursion
  dynamics for the stochastic counterexample process (`windowHit`, `ce_window_absorbs`).
- `Papers/arxiv_2409_01413/StochasticCounterexample.lean`: Genuine `Measure.infinitePi` Bernoulli
  excursion counterexample (`errata_thm3_no_support_stabilization_stochastic`) proving that
  Theorem 4 Part 1's full limit conclusion fails without support stabilization (Note 14).
- `Papers/arxiv_2409_01413/StochasticInstantiation.lean`: Joint non-degenerate stochastic
  instantiation (`stochastic_piht_joint_instantiation`) on `EuclideanSpace ℝ (Fin 2)` ($K = 1$)
  simultaneously witnessing all hypotheses and conclusions of Theorems 3 and 4 with $p < 1$.

## Paper-to-Lean Mapping

| Paper item (`main_rev_coap.tex`) | Lean declaration (`Papers.arxiv_2409_01413.*`) | Module | Notes |
|---|---|---|---|
| Problem (1), $C_K$, $I_{\mathcal{A}}$, $I_{\mathcal{I}}$, super-support (L132–203) | `sparseSet`, `activeSet`, `inactiveSet`, `IsSuperSupport`, `sparseProj`, `mem_sparseProj_iff_exists_sortingPerm`, `sparseProj_three_one_one_example` | `Background.lean` | Signed entries repaired (Note 1) |
| Definition 1 (L219–225) | `IsBasicFeasible`, `isBasicFeasible_of_isMinOn` | `Background.lean` | Exact |
| Definition 2 (Eq. (2), L228–233) | `IsLStationary` | `Background.lean` | Exact |
| Lemma 1 (L236–242) | `isLStationary_iff` | `Background.lean` | Exact |
| Corollary 1 (L245–248) | `IsLStationary.isBasicFeasible`, `IsBasicFeasible.exists_isLStationary` | `Background.lean` | Exact + converse |
| Theorem 1 (L251–253) | `isLStationary_of_isMinOn` | `Background.lean` | Exact |
| BF vs. $L$-stationarity example (L323) & IHT Eq. (4) (L354–360) | `bf_not_isLStationary_example`, `IsIHTSequence`, `isLStationary_of_isIHTSequence_fixedPoint` | `Background.lean` | Exact ($\alpha > 0$ guarded) |
| PHT operator Eqs. (5)–(11) (L376–452) | `clippedStepScale`, `pihtClippedPoint`, `pseudoHardThreshold`, `pihtTrialPoint`, `linearModel`, `predictedDecrease`, `inner_pihtTrialPoint_sub_le_max`, `inner_pihtTrialPoint_sub_le_of_subset_max` | `AlgorithmOps.lean` | Magnitude sorting & descent constant repaired (Formalization notes 2–3) |
| Definition 3 (Eq. (12), L472–477) | `IsFuncEstimateAccurate` | `AlgorithmAccuracy.lean` | Exact |
| Definition 4 (Eq. (13), L479–485) | `IsModelAccurate`, `IsFirstOrderAccurate`, `isFirstOrderAccurate_of_lipschitz_gradient`, `piht_fin_two_model_accurate_benchmark` | `AlgorithmAccuracy.lean`, `Algorithm.lean` | Literal (witnessed on linear/affine models) + smooth-compatible quadratic form (Note 6) |
| Proposition 2 (Eq. (14), L487–515) | `norm_subspaceProj_gradient_sub_le_of_isModelAccurate`, `abs_sub_subspaceProj_inner_le_of_isModelAccurate`, `abs_sub_subspaceProj_inner_glued_le_of_isModelAccurate` | `AlgorithmAccuracy.lean` | Off-support agreement / glued point repaired (Note 5) |
| Algorithm 1 (L542–560) | `IsAcceptedLiteral`, `IsAcceptedModel`, `nextRadius`, `nextIterate`, `subspaceClippedTrialPoint`, `IsAdaptedSubspacePIHT` | `AlgorithmAccuracy.lean`, `Algorithm.lean`, `DriftTheoremSetup.lean` | $\gamma > 1$ & subspace clipping repaired (Formalization notes 7–8, 12) |
| Assumption 1 (L568–571) | `TwoStageFiltration`, `HasProbabilisticSubspaceAccuracy`, `HasProbabilisticFirstOrderAccuracy` | `LyapunovDrift.lean` | Smooth-compatible two-stage conditional probability (Note 6) |
| Lemma 2 (Eqs. (15)–(16), L576–614) | `objective_decrease_of_step_norm`, `objective_decrease_of_step_norm_firstOrder`, `objective_decrease_of_step_norm_subset` | `Algorithm.lean` | Sharp $\frac{1}{4\alpha}$ (swap) & $\frac{1}{2\alpha}$ (subset) (Note 4) |
| Lemma 3 (Eqs. (18)–(21), L704–791) | `norm_sub_pihtTrialPoint_true_le`, `norm_sub_pihtTrialPoint_le_sqrt_three`, `errata_lemma3_cond_delta_b_impossible`, `errata_lemma3_hypotheses_unsatisfiable`, `errata_lemma3_firstOrder_hypotheses_unsatisfiable`, `errata_lemma3_standing_hypotheses_nonvacuous` | `Algorithm.lean`, `Lemma3Disproof.lean` | Formally refuted: Eq. (18) universally false for all $x \in C_K$ (Note 10) |
| Lemma 4 (L796–824; duplicate LaTeX label `lem:stepaccept` in source resolves to Lemma 5) | `isAcceptedLiteral_of_subspaceClipped`, `isAcceptedModel_of_predictedDecrease` | `Algorithm.lean` | Subspace clipping / model acceptance repaired (Note 8) |
| Lemma 5 (L826–846; target of duplicate LaTeX label `lem:stepaccept`) | `objective_decrease_of_isAcceptedLiteral`, `objective_decrease_of_isAcceptedModel` | `Algorithm.lean` | Exact ($\varepsilon_f < \eta_1\eta_2/2$) |
| Lyapunov potential Eq. (25) & Assumption 2 (L848–867) | `lyapunovPotential`, `shiftedLyapunov`, `HasBoundedSmoothTrajectory` | `LyapunovDrift.lean`, `DriftTheoremSetup.lean` | Exact |
| Theorem 3 (Eqs. (26)–(28), L869–1039) | `ae_summable_sq_radius_of_subspaceAccuracy`, `ae_summable_sq_radius_of_firstOrderAccuracy` | `DriftTheoremStep.lean`, `DriftTheorem.lean` | Sharp parameter bounds & support preservation (Formalization notes 7–12) |
| Remark 1 (L1043–1045) | `exists_prob_thresholds`, `driftThreshold` | `DriftTheoremSetup.lean` | Explicit thresholds $\theta_0 \in (0, 1)$ |
| Theorem 4, Part 1 (L1049–1067) | `ae_liminf_norm_subspaceProj_gradient_eq_zero`, `ae_summable_radius_on_large_grad`, `ae_tendsto_norm_subspaceProj_gradient_zero_of_eventually_subset`, `_of_firstOrderAccuracy`, `_of_const_support` | `ConvergenceStep1.lean`, `Convergence.lean` | Unconditional `liminf = 0`; `Tendsto 0` under support stabilization (Formalization notes 13–14) |
| Theorem 4, Part 2 (L1054–1132) | `pht_support_recovery_of_subseq`, `ae_clusterPt_isBasicFeasible_and_isLStationary`, `_of_firstOrderAccuracy`, `_of_const_support` | `Stationarity.lean` | Full-support or off-support-zero guard for BF & $\bar{L}$-stationarity (Note 15) |
| Counterexamples & formal refutations (1–15) | `errata_*` (4 in `ErrataBasic.lean`, 6 in `ErrataAlgorithm.lean`, 4 in `Errata.lean`), `errata_lemma3_*` (5 in `Lemma3Disproof.lean`), `errata_thm3_no_support_stabilization_stochastic` | `ErrataBasic.lean`, `ErrataAlgorithm.lean`, `Errata.lean`, `Lemma3Disproof.lean`, `StochasticCounterexample*.lean` | See `## Formalization Notes` and `## Refuted Key Results` |
| Joint non-vacuity witnesses | `piht_fin_two_quadratic_benchmark`, `piht_fin_two_model_accurate_benchmark`, `stochastic_piht_joint_instantiation` | `Algorithm.lean`, `StochasticInstantiation.lean` | Non-degenerate 2D deterministic and stochastic PIHT runs |
