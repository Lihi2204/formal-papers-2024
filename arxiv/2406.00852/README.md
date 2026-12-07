# Formalization of arXiv:2406.00852

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Radu Ioan Boț and Dang-Khoa Nguyen, *"Tikhonov regularization of monotone operator flows not only ensures strong convergence of the trajectories but also speeds up the vanishing of the residuals"*, proving every compiled theorem, lemma, proposition, corollary, and remark construction in `main.tex` under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) on arbitrary real Hilbert spaces `{H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]`.

## Formalization Notes

These notes document eight groups of statements in `main.tex` (Radu Ioan Boț and Dang-Khoa Nguyen, *"Tikhonov regularization of monotone operator flows not only ensures strong convergence of the trajectories but also speeds up the vanishing of the residuals"*, `arXiv:2406.00852`, *Journal of Complexity*, DOI `10.1016/j.jco.2026.102029`) where the printed assumptions or bounds require adjustment to hold as general mathematical theorems. Each discrepancy is accompanied by a compiling Lean counterexample satisfying all stated assumptions and by the corresponding amended theorem proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Dissipative Differential Limsup Lemma (Lemma A.6, `main.tex:2052–2059`)

- **Printed statement**: Assuming $h : [t_0, +\infty) \to \mathbb{R}$ is locally absolutely continuous, $g : [t_0, +\infty) \to \mathbb{R}$ is bounded, $\varepsilon : [t_0, +\infty) \to \mathbb{R}_+$ is locally integrable, and $\dot{h}(t) + \varepsilon(t) h(t) \le \varepsilon(t) g(t)$ almost everywhere on $[t_0, +\infty)$, the lemma concludes that "$h$ is also bounded" and, when $\int_{t_0}^{+\infty} \varepsilon(t)\,dt = +\infty$, that $\limsup_{t \to +\infty} h(t) \le \limsup_{t \to +\infty} g(t)$.
- **Note**: The differential inequality implies upper boundedness of $h$, but not lower boundedness.
- **Lean counterexample**: `MonotoneEquation.dissipative_limsup_not_bddBelow_witness` (`PaperLib/Optimization/MonotoneEquation/HilbertACOpial.lean`), taking $h(t) = -e^t$, $\varepsilon(t) \equiv 1$, and $g(t) \equiv 0$ on $[0, +\infty)$, where $\dot{h}(t) + h(t) = 0$ everywhere yet $\neg\;\mathrm{BddBelow}(h([0, +\infty)))$.
- **Amended formalization**:
  - `MonotoneEquation.bddAbove_image_Ici_of_deriv_add_mul_le`: upper boundedness on $[t_0, +\infty)$.
  - `MonotoneEquation.limsup_ereal_le_of_deriv_add_mul_le`: unconditional `EReal` limsup inequality without lower boundedness.
  - `MonotoneEquation.limsup_le_of_deriv_add_mul_le` (requiring `BddBelow (h '' Set.Ici t₀)`, satisfied in all energy/distance applications where $h \ge 0$) and `MonotoneEquation.limsup_le_of_deriv_add_mul_le_of_isBounded`.

---

### 2. Integral Grönwall Inequality (Lemma A.7, `main.tex:2063–2077`)

- **Printed statement**: Assumes only that $h, g : [t_0, +\infty) \to \mathbb{R}$ are continuous with $h \ge 0$, that $k_-$ is locally integrable, and that $h(t) \le k(t) + \int_{t_0}^t g(u) h(u)\,du$, omitting $g \ge 0$ and (for the first conclusion's real-valued integral) local integrability of $k$ itself.
- **Note**: Without $g \ge 0$, the integral inequality does not preserve monotonicity of the Grönwall comparison operator, and both printed conclusions fail even for smooth/continuous $h \ge 0$, continuous $g$, and constant $k \equiv 1$. Additionally, a real-valued Lebesgue/Bochner integral $\int_{t_0}^t k(u) g(u) \exp(\int_u^t g(r)\,dr)\,du$ requires $k$ itself (not only $k_-$) to be locally integrable in the first conclusion.
- **Lean counterexample**: `gronwall_signed_weight_counterexample` (`Papers/arxiv-2406.00852/Appendix.lean`), taking $t_0 = 0$, $h(t) = \min(\max(t - 1, 0), 1) \ge 0$, $g(t) = -\max(1 - t, 0) \le 0$, and $k(t) \equiv 1$, where $g(u) h(u) = 0$ everywhere, so $h(t) \le 1 = k(t) + \int_0^t g(u) h(u)\,du$ for all $t \ge 0$, while at $t = 2$ both conclusions fail because $\int_0^2 g(u)\,du < 0$ gives $k(2) + \int_0^2 k(u)g(u)\exp(\int_u^2 g) = \exp(\int_0^2 g) < 1 = h(2)$.
- **Amended formalization**: `gronwall_integral_le_of_continuousOn` (adding `∀ t ≥ t₀, 0 ≤ g t` and local integrability of `k`) and `gronwall_le_mul_exp_of_monotoneOn` (adding `∀ t ≥ t₀, 0 ≤ g t` and deriving local integrability of `k` from `MonotoneOn k (Set.Ici t₀)`).

---

### 3. Time-Rescaled Tikhonov Velocity Rates (Theorem 2.15, `main.tex:1104–1158`)

- **Printed statement**: In Theorem 2.15 (`main.tex:1113–1116`), the velocity estimate for $\dot{z}(s) + \beta(s) M(z(s)) + \delta(s) z(s) = 0$ is printed as
  $$\|\dot{z}(s)\| = \mathcal{O}\!\left(\frac{1}{\gamma_\delta(t)}\right) \quad (1 < \delta_i \text{ or } \delta_i = \delta_s = 1), \qquad \|\dot{z}(s)\| = \mathcal{O}\!\left(\frac{\delta(s)}{\beta(s)}\right) \quad (-1 < \delta_i \le \delta_s < 1)$$
  (with a variable typo $t$ for $s$ in $\gamma_\delta(t)$).
- **Note**: In the proof itself (`main.tex:1156`), the chain rule yields $\|\dot{z}(s)\| = \beta(s)\|\dot{x}(\tau(s))\|$, so the printed velocity rates omit the factor $\beta(s)$. Both unmultiplied velocity estimates fail under all standing assumptions of Theorem 2.15.
- **Lean counterexamples** (`Papers/arxiv-2406.00852/TimeRescaling.lean`):
  - `rescaledTikhonov_supercritical_vel_counterexample`: on `EuclideanSpace ℝ (Fin 2)` with `planarRot`, $s_0 = 1$, $\beta(s) = s^2$, $\delta(s) = 2/s$, where $\delta_i = \delta_s = 3/2 > 1$, yet $\|\dot{z}(s)\| \ge 1$ for all $s \ge 1$ while $1/\gamma_\delta(s) = s^{-2} \to 0$.
  - `rescaledTikhonov_subcritical_vel_counterexample`: on `ℝ` with $M(x) = x - 1$, $s_0 = 1$, $\beta(s) = 2 s e^{s^2}$, $\delta(s) = 4 s$, where $\delta_i = \delta_s = 1/2 \in (-1, 1)$, yet $\|\dot{z}(s)\| \ge s \cdot (\delta(s)/\beta(s))$ for all $s \ge 2$.
- **Amended formalization**: `rescaledTikhonov_rates_and_tendsto_of_deltaIndex` (`TimeRescaling.lean`), proving $\|\dot{z}(s)\| = \mathcal{O}(\beta(s)/\gamma_\delta(s))$ when $1 < \delta_i$ or $\delta_i = \delta_s = 1$, and $\|\dot{z}(s)\| = \mathcal{O}(\delta(s))$ when $-1 < \delta_i \le \delta_s < 1$, matching the sharp proof identity.

---

### 4. Inverse-Linear Rescaled Corollary (Corollary 2.16, `main.tex:1175–1216`)

- **Printed statement**: For $\delta(s) = \alpha / s$ ($\alpha > 0$) and $\beta_i = \inf_{s \ge s_0} \frac{s\dot{\beta}(s)}{\beta(s)}$, $\beta_s = \sup_{s \ge s_0} \frac{s\dot{\beta}(s)}{\beta(s)}$, Corollary 2.16 splits cases at $\alpha - 2$, prints $\|\dot{z}(s)\| = \mathcal{O}(1/s^{\alpha - 1})$ and $\|M(z(s))\| = \mathcal{O}(1/s^{\alpha - 1})$ in the supercritical/critical regime and $\|\dot{z}(s)\| = \mathcal{O}(1/(s\beta(s)))$ in the subcritical regime, and concludes $\mathcal{O}(1 / s^{\min\{\alpha - 1, p + 1\}})$ for $\beta(s) = s^p$ ($p > -1$).
- **Note**: Three propagated consequences of the omitted $\beta(s)$ factor and threshold index translation occur:
  1. From the logarithmic-derivative identity $\frac{1}{\delta(s)}(\frac{\dot{\beta}(s)}{\beta(s)} - \frac{\dot{\delta}(s)}{\delta(s)}) = \frac{1}{\alpha}(\frac{s\dot{\beta}(s)}{\beta(s)} + 1)$, the critical threshold $\delta_i, \delta_s = 1$ corresponds to $\beta_i, \beta_s = \alpha - 1$, not $\alpha - 2$.
  2. Including the chain-rule factor $\beta(s)$ and exact $\gamma_\delta(s) = (s/s_0)^\alpha$, the supercritical/critical regime ($\alpha - 1 < \beta_i$ or $\beta_i = \beta_s = \alpha - 1$) yields $\|\dot{z}(s)\| = \mathcal{O}(\beta(s)/s^\alpha)$ and $\|M(z(s))\| = \mathcal{O}(1/s^\alpha)$, while the subcritical regime ($-1 - \alpha < \beta_i \le \beta_s < \alpha - 1$) yields $\|\dot{z}(s)\| = \mathcal{O}(1/s)$ and $\|M(z(s))\| = \mathcal{O}(1/(s\beta(s)))$.
  3. For $\beta(s) = s^p$ ($p > -1$), the sharp rates split into $\|\dot{z}(s)\| = \mathcal{O}(1/s^{\min\{\alpha - p, 1\}})$ and $\|M(z(s))\| = \mathcal{O}(1/s^{\min\{\alpha, p + 1\}})$.
- **Lean counterexamples** (`Papers/arxiv-2406.00852/AnchoredRescaling.lean`):
  - `rescaledTikhonov_alpha_div_s_supercritical_vel_counterexample` ($M = \mathrm{planarRot}$, $\alpha = 2$, $\beta(s) = s^2$, $\beta_i = \beta_s = 2 > 1 = \alpha - 1$: $\|\dot{z}(s)\| \ge 1 \notin \mathcal{O}(s^{-1})$).
  - `rescaledTikhonov_alpha_div_s_subcritical_vel_counterexample` ($M = \mathrm{planarRot}$, $\alpha = 6$, $\beta(s) = s^3$, $-7 < \beta_i = \beta_s = 3 < 4$: $\|\dot{z}(s)\| \ge s^{-3} \notin \mathcal{O}(s^{-4})$).
  - `rescaledTikhonov_alpha_div_s_threshold_vel_counterexample` ($M = \mathrm{planarRot}$, $\alpha = 4$, $\beta(s) = s^2$, $\beta_i = \beta_s = 2 = \alpha - 2 < 3 = \alpha - 1$: $\|\dot{z}(s)\| \ge s^{-2} \notin \mathcal{O}(s^{-3})$, directly refuting the printed $\alpha - 2$ threshold).
- **Amended formalization**: `one_lt_deltaInfIndex_alpha_div_s_iff`, `deltaIndex_alpha_div_s_eq_one_iff`, `deltaIndex_alpha_div_s_between_neg_one_and_one_iff`, `rescaledTikhonov_alpha_div_s_rates_and_tendsto`, and `rescaledTikhonov_rpow_beta_alpha_div_s_rates_and_tendsto` (`AnchoredRescaling.lean`).

---

### 5. Second-Order Damped Monotone Operator Flow (Theorem 3.2, `main.tex:1314–1345`)

- **Printed statement**: For $s_0 > 0$, $\alpha > 1$, $\beta \in C^1([s_0, +\infty); \mathbb{R}_{++})$, and a solution $z$ of the second-order damped system:
  - Part (i) states under $\alpha - 2 < \beta_i$ that $\|\dot{z}(s)\| = \mathcal{O}(\beta(s)/s^\alpha)$ and $\|M(z(s))\| = \mathcal{O}(1/s^\alpha)$;
  - Part (iii) states unconditionally (without extra divergence or regularity hypotheses on $\beta$) that $z(s)$ converges strongly to $\pi_{\mathrm{zer}\,M}(v)$ where $v = z_0 + \frac{s_0}{\alpha - 1}(\dot{z}_0 + \beta(s_0) M(z_0))$.
- **Note**:
  1. By Proposition 3.1, the equivalent first-order anchored flow has $\delta(s) = (\alpha - 1)/s$ (parameter $\alpha - 1$, not $\alpha$). Therefore the critical threshold is $(\alpha - 1) - 1 = \alpha - 2$, and the supercritical rates in Part (i) have denominator $s^{\alpha - 1}$ rather than $s^\alpha$: $\|\dot{z}(s)\| = \mathcal{O}(\beta(s)/s^{\alpha - 1})$ and $\|M(z(s))\| = \mathcal{O}(1/s^{\alpha - 1})$.
  2. Under only $s_0 > 0$, $\alpha > 1$, and $\beta \in C^1([s_0, +\infty); \mathbb{R}_{++})$, strong convergence in Part (iii) fails when $\int_{s_0}^{+\infty} \beta(s)\,ds < +\infty$ (or even when $\beta \to 0$ exponentially).
- **Lean counterexamples** (`Papers/arxiv-2406.00852/SecondOrderDamped.lean`):
  - `secondOrderDamped_supercritical_rate_counterexample`: on `EuclideanSpace ℝ (Fin 2)` with `planarRot`, $s_0 = 1$, $\alpha = 2$, $\beta(s) = s$ ($\beta_i = \beta_s = 1 > 0 = \alpha - 2$), the trajectory $z(s) = (s^{-1}\cos((s^2 - 1)/2), -s^{-1}\sin((s^2 - 1)/2))$ solves the second-order damped system yet satisfies $\|\dot{z}(s)\| \ge 1$ and $\|M(z(s))\| = 1/s$, giving a counterexample to both printed $s^2$ bounds.
  - `secondOrderDamped_unconditional_conv_counterexample`: on `ℝ` with $M = \mathrm{id}$, $s_0 = 2$, $\alpha = 2$, and positive $C^1$ weight $\beta(s) = \frac{(s - 1)e^{-s}}{s(1 + e^{-s})}$, the trajectory $z(s) = 1 + e^{-s}$ solves the second-order damped system with anchor $v = 1$, yet $z(s) \to 1 \ne 0 = \pi_{\mathrm{zer}\,M}(1)$.
- **Repaired formalization** (`SecondOrderDamped.lean`):
  - `secondOrderDamped_rates_and_tendsto_of_betaIndex`: proves Parts (i)–(iii) with repaired $s^{\alpha - 1}$ denominators under $\alpha - 2 < \beta_i$, and strong convergence under $-1 < \beta_i$ (the union of all rate regimes in Parts (i) and (ii)).
  - `secondOrderDamped_tendsto_zero_and_nearestPointProj`: proves Part (iii) in full generality under $\frac{1}{s\beta(s)} \to 0$, $\int_{s_0}^{+\infty} \beta = +\infty$, and either bounded variation of $\frac{1}{s\beta(s)}$ or logarithmic-derivative decay $\frac{1}{s\beta(s)}\lvert 1 + \frac{s\dot{\beta}(s)}{\beta(s)}\rvert \to 0$.

---

### 6. Halpern Infimized Anchor-Distance Constant (Proposition 4.2, `main.tex:1540–1559`, and Theorem 4.6, `main.tex:1750`)

- **Printed statement**: Defines $D_1(x_0, v; \mathrm{Fix}\,T) \coloneq \max\{\mathrm{dist}_{\mathrm{Fix}\,T}(x_0), \mathrm{dist}_{\mathrm{Fix}\,T}(v)\}$ (`maxInfDistBound`) and states it in the velocity recurrence, residual bound (Proposition 4.2(i)), and Lieder's $\alpha = 2$ estimate (Theorem 4.6) as the infimum over $\xi \in \mathrm{Fix}\,T$ of the pointwise estimates featuring $D_0(x_0, v, \xi) \coloneq \max\{\|x_0 - \xi\|, \|v - \xi\|\}$ (`initAnchorBound`).
- **Note**: Infimum and maximum do not commute when $v \ne x_0$: $\max\{\inf_\xi \|x_0 - \xi\|, \inf_\xi \|v - \xi\|\} \le \inf_\xi \max\{\|x_0 - \xi\|, \|v - \xi\|\}$ can be strict (and can equal $0$ even when $x_0 \ne v$ both lie in $\mathrm{Fix}\,T$). When $v = x_0$, both coincide with $\mathrm{dist}(x_0, \mathrm{Fix}\,T)$ (`infAnchorBound_self_eq_infDist`, `maxInfDistBound_self_eq_infDist`).
- **Lean counterexample**: `halpern_vel_maxInfDistBound_counterexample` (`Papers/arxiv-2406.00852/HalpernConvergence.lean`), on `ℝ` with $T(x) = \max(-1, \min(1, x))$ ($\mathrm{Fix}\,T = [-1, 1]$), $x_0 = 1$, and $v = -1$, where `maxInfDistBound (Function.fixedPoints T) x₀ v = 0`, yet both the velocity recurrence (Proposition 4.2(i)) and Lieder's $\alpha = 2$ non-asymptotic squared-velocity inequality (Theorem 4.6) fail at $k = 1$ for valid Halpern step sequences.
- **Amended formalization**: `infAnchorBound` ($D_{\inf}(x_0, v; S) = \inf_{\xi \in S} \max\{\|x_0 - \xi\|, \|v - \xi\|\}$) in `Defs.lean`, proved in `halpern_vel_le_infAnchorBound`, `halpern_residual_succ_le_infAnchorBound`, `halpern_lieder_vel_sq_le`, and all subsequent Halpern and relaxed-averaged rate theorems.

---

### 7. Boț–Csetnek–Meier Endpoint $\lambda = 1 / \theta$ Without Bounded Variation (Remark 4.9, `main.tex:1852`)

- **Printed statement**: States that for the Boț–Csetnek–Meier iteration with $0 < \lambda \le 1/\theta$, strong convergence follows from Theorem 4.8 even without assuming $\sum_{k \ge 1} |\beta_k - \beta_{k-1}| < +\infty$.
- **Note**: Theorem 4.8 (`main.tex:1784`) assumes the strict inequality $0 < \lambda < 1/\theta$. Without bounded variation (or vanishing relative step differences), strong convergence holds for $0 < \lambda < 1/\theta$, whereas at the endpoint $\lambda = 1/\theta$ the relaxed operator $(1 - \lambda)\mathrm{Id} + \lambda T$ need not be averaged and the iterates can oscillate.
- **Lean counterexample**: `bcmIter_endpoint_not_convergent_counterexample` (`Papers/arxiv-2406.00852/AveragedDiscretization.lean`), on `ℝ` with the $1$-averaged reflection $T(x) = 2 - x$ ($\theta = 1$, $\mathrm{Fix}\,T = \{1\}$), $\lambda = 1 = 1/\theta$, $z_0 = 4$, and alternating weights $\beta_{2n+1} = 1 - \frac{1}{n + 10}$, $\beta_{2n+2} = 1 - \frac{1}{(n + 10)^2}$ satisfying $\beta_k \in (0, 1)$, $\beta_k \to 1$, and $\sum_{k \ge 0} (1 - \beta_k) = +\infty$, for which `bcmIter T β 1 4` oscillates between $[3/2, 2]$ and $[0, 1/2]$ and fails to converge.
- **Amended formalization**: `bcmIter_tendsto_of_lt_inv_theta` (`AveragedDiscretization.lean`) under the strict condition $0 < \lambda < 1/\theta$ without bounded variation, and `bcmIter_tendsto_of_summable_diff` / `bcmIter_inv_linear_rates_and_tendsto` at $0 < \lambda \le 1/\theta$ under bounded variation or vanishing relative step differences.

---

### 8. Zero-Operator Initial-Data Equivalence (Remark 2.1(ii), `main.tex:343–352`)

- **Printed statement**: Remark 2.1(ii) (`main.tex:352`) states that for $M \equiv 0$, $x(t)$ converges to $0$ as $t \to +\infty$ if and only if $\int_{t_0}^{+\infty} \varepsilon(t)\,dt = +\infty$, adding *"This property holds irrespective of the initial data $x_0$..."*
- **Note**: The pointwise equivalence fails when $x_0 = 0$: if $x_0 = 0$, the unique trajectory $x(t) \equiv 0$ converges to $0$ even when $\int_{t_0}^{+\infty} \varepsilon(t)\,dt < +\infty$. Pointwise equivalence holds for any $x_0 \ne 0$, and the corresponding universal equivalence over all $x_0 \in \mathcal{H}$ holds whenever $\mathcal{H}$ is nontrivial.
- **Lean counterexample**: `tikhonovFlowSol_zero_init_zero_counterexample` (`Papers/arxiv-2406.00852/Defs.lean`), on $\mathbb{R}$ with $M \equiv 0$, $t_0 = 0$, $x_0 = 0$, and $\varepsilon(t) = e^{-t} > 0$, where $x(t) \equiv 0$ solves the flow and converges to $0$ even though $\varepsilon \in L^1([0, +\infty))$ and $\int_0^t \varepsilon(u)\,du \to 1 < +\infty$.
- **Repaired formalization** (`Defs.lean`):
  - `tendsto_zero_iff_tendsto_integral_of_isTikhonovFlowSol_zero` and `tendsto_zero_iff_not_integrableOn_of_isTikhonovFlowSol_zero` under $x_0 \ne 0$;
  - `forall_tendsto_zero_iff_tendsto_integral_of_isTikhonovFlowSol_zero` and `forall_tendsto_zero_iff_not_integrableOn_of_isTikhonovFlowSol_zero` universally quantified over all $x_0 \in \mathcal{H}$ on any nontrivial Hilbert space (`[Nontrivial H]`).

## Source & Attribution

- **Title**: *Tikhonov regularization of monotone operator flows not only ensures strong convergence of the trajectories but also speeds up the vanishing of the residuals*
- **Author(s)**: Radu Ioan Boț, Dang-Khoa Nguyen
- **Copyright**: Copyright © 2024 Radu Ioan Boț, Dang-Khoa Nguyen (arXiv preprint, 2024); © 2026 (*Journal of Complexity*) (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.00852 (`arXiv:2406.00852v4`); DOI: https://doi.org/10.1016/j.jco.2026.102029; *Journal of Complexity*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint and published article. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Generality**: Continuous-time and discrete-time Hilbert-space results are stated and proved over arbitrary real Hilbert spaces without `[FiniteDimensional]` or `[SeparableSpace]` restrictions.
- **Repaired source statements**: Eight groups of statements in `main.tex` require strengthened hypotheses, shifted thresholds, chain-rule factors, an infimized anchor-distance constant, or non-zero/quantified initial data as printed; each is formalized with its amended hypotheses/conclusions and paired with an explicit compiling counterexample to the printed claim in `## Formalization Notes`.
- **Non-vacuity witnesses**: Explicit infinite-dimensional witnesses on `lp (fun _ : ℕ ↦ ℝ) 2` verify joint satisfiability of standing and regime hypotheses in `cocoercive_lp_nat_two_witness`, `tikhonov_lp_nat_two_nonvacuity_witness`, `anchoredTikhonov_lp_nat_two_nonvacuity_witness`, `secondOrderDamped_lp_nat_two_nonvacuity_witness`, and `discrete_lp_nat_two_nonvacuity_witness`.

## Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2406_00852`, organized into ten modules imported by [`Papers/arxiv-2406.00852.lean`](Papers/arxiv_2406_00852/):

| Module | Sections / Source Labels | Summary |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2406_00852/Defs.lean) | Sec. 1–3 (`shiftedOp`, solution predicates, energy functionals, indices) | Shifted monotone operators, nearest-point projection & weak-strong demiclosedness API, global solution predicates (`IsMonotoneFlowSol`, `IsTikhonovFlowSol`, `IsRescaledTikhonovSol`, `IsAnchoredTikhonovSol`, `IsSecondOrderDampedSol`, `IsFastOGDASol`), Cauchy–Lipschitz global existence/uniqueness, `tikhonovGamma`/`Phi`/`Psi`, `initAnchorBound`/`maxInfDistBound`/`infAnchorBound`, and `EReal` indices |
| [`DiscreteDefs.lean`](Papers/arxiv_2406_00852/DiscreteDefs.lean) | Sec. 4 (`algo:Halpern`, `algo:Tikhonov`, `algo:BCM`, `algo:APPM`) | Halpern step sequences (`IsHalpernStepSeq`), inclusive $\theta$-averaged (`IsThetaAveraged`) and $\lambda$-relaxed (`relaxedOp`) operators, Boț–Csetnek–Meier iteration (`bcmIter`), and Kim's APPM (`kimAPPMY`, `kimAPPMX`) reduction to Halpern |
| [`Appendix.lean`](Papers/arxiv_2406_00852/Appendix.lean) | Appendix A (`thm:cocoercive`, `prop:weak`, `lem:lim-R`, `lem:gronwall`, `lem:Ou-Iang`, `lem:lims-0`) | $o(1/\sqrt{t})$ rates and weak convergence for cocoercive flows, weak convergence for integrable $\varepsilon$, locally AC monotone limits, repaired Grönwall inequalities (`gronwall_signed_weight_counterexample`), Ou-Iang–Brézis, and Xu's discrete lemmas |
| [`TikhonovFlow.lean`](Papers/arxiv_2406_00852/TikhonovFlow.lean) | Sec. 2.1 (`remark21`, `lem:bnd`, `prop:Tikh:converge`, `thm:Tikh:q=1:alpha=1`, `thm:Tikh:pre`, `thm:Tikh`, `rem:strongconvergence`) | Lyapunov differential inequalities, boundedness, strong convergence to $\pi_{\mathrm{zer}\,M}(0)$ under BV or $\dot{\varepsilon}/\varepsilon^2 \to 0$, constant-regularization exponential convergence (`tikhonov_const_reg_tendsto_unique_zero`), critical $\varepsilon(t) = 1/t$ rates, and Brézis–Grönwall pre-asymptotic bounds |
| [`TikhonovRates.lean`](Papers/arxiv_2406_00852/TikhonovRates.lean) | Sec. 2.1 (`thm:Tikh:eps`, `thm:Tikh:q=1`, `thm:Tikh:0<q<1`, `thm:Tikh:loglog`) | Extended-real index regimes ($1 < \varepsilon_i$, $\varepsilon_i = \varepsilon_s = 1$, $-1 < \varepsilon_i \le \varepsilon_s < 1$), power-law and $1/(t\log t)$ schedules, and `tikhonov_lp_nat_two_nonvacuity_witness` |
| [`TimeRescaling.lean`](Papers/arxiv_2406_00852/TimeRescaling.lean) | Sec. 2.2 (`prop:time-rescaling`, `thm:rescaling`, `thm:rescaling:rates`) | $C^1$ time-rescaling diffeomorphism $\tau$, integral substitution, trajectory & regularity equivalence, strong convergence, repaired velocity/operator rates (`rescaledTikhonov_rates_and_tendsto_of_deltaIndex`), and supercritical/subcritical counterexamples |
| [`AnchoredRescaling.lean`](Papers/arxiv_2406_00852/AnchoredRescaling.lean) | Sec. 2.2–2.3 (`thm:beta:alpha:small`, `sec:anchor`, `paper:ryu`) | Repaired inverse-linear $\delta(s) = \alpha/s$ and $\beta(s) = s^p$ ($p > -1$) rate regimes, three counterexamples (`_supercritical_vel_`, `_subcritical_vel_`, `_threshold_vel_`), anchored Tikhonov flow transfer, Suh–Park–Ryu specialization, and $\ell^2(\mathbb{N})$ witness |
| [`SecondOrderDamped.lean`](Papers/arxiv_2406_00852/SecondOrderDamped.lean) | Sec. 3 (`prop:connection`, `thm:second-order`, `rem33`) | Second-order damped to anchored first-order Tikhonov equivalence and existence/uniqueness, repaired Part (i)/(iii) rates and strong convergence, Fast OGDA borderline strong convergence, supercritical/unconditional counterexamples, and $\ell^2(\mathbb{N})$ witness |
| [`HalpernConvergence.lean`](Papers/arxiv_2406_00852/HalpernConvergence.lean) | Sec. 4.1–4.2 (`pre:coco`, `lem:numT`, `prop:numT`, `thm:Halpern-sc`, `thm:algo:0<q<1`, `thm:algo:q=1`, `rem47`) | Nonexpansive-operator $(1/2)$-cocoercivity reformulation, boundedness and energy descent, infimized anchor-distance bounds (`infAnchorBound` vs. `maxInfDistBound` counterexample), strong convergence, incomparability of BV and Xu conditions (`rem44`), and explicit $0 < q < 1$ and $q = 1$ (Lieder $\alpha = 2$) rates |
| [`AveragedDiscretization.lean`](Papers/arxiv_2406_00852/AveragedDiscretization.lean) | Sec. 4.3 (`algo:Tikhonov`, `strongconvergenceaveraged`, `rmk:bcm`, `rmk:Kim`) | Relaxed Halpern convergence & rates for $\theta$-averaged operators, strict relaxation convergence without BV (`0 < \lambda < 1/\theta`), BCM convergence/rates and $\lambda = 1/\theta$ oscillation counterexample, Kim's APPM infinite-dimensional $O(1/k)$ rates and strong convergence, and $\ell^2(\mathbb{N})$ witness |

Shared reusable infrastructure in `PaperLib.Optimization.MonotoneEquation.HilbertACOpial` (Hilbert-valued locally AC calculus, continuous Opial lemma, dissipative limsup bounds, Cesàro integral vanishing) and `PaperLib.Optimization.MonotoneEquation.SuzukiPolyak` (Suzuki's non-BV convergence lemma and Polyak power-law sequence rates) supports both continuous and discrete sections under standard Lean axioms.

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2406_00852'
lake exe module-system 'Papers.arxiv_2406_00852'
lake exe runLinter --no-build
```
