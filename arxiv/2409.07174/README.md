# Dynamical Analysis Of Fractional Order Generalized Logistic Map (`arXiv:2409.07174v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical theory, stability regions, delayed-feedback chaos control,
master–slave synchronization, multistability, concrete parameter examples, and boundary
counterexamples of S. Bhalekar, J. Chevala, and P. M. Gade, *Dynamical Analysis Of Fractional
Order Generalized Logistic Map* (`arXiv:2409.07174v1`).

## Formalization Notes

The notes below record four mathematical statement discrepancies identified while formalizing
Sachin Bhalekar, Janardhan Chevala, and Prashant M. Gade, *Dynamical Analysis Of Fractional Order
Generalized Logistic Map*, `arXiv:2409.07174v1` (`GLM-Arxiv.tex`).
Every counterexample below is proved in `Papers/arxiv_2409_07174/Counterexamples.lean` under
standard Lean axioms on genuine, everywhere pole-free fractional Caputo/Volterra trajectories
satisfying all standing assumptions of the paper, and each sharp amended theorem is proved in
`Papers/arxiv_2409_07174/MapAndEquilibria.lean`, `Papers/arxiv_2409_07174/Multistability.lean`, and
`Papers/arxiv_2409_07174/Synchronization.lean`.

---

### 1. Theorem 6.2 Gain Interval for Equations (7)–(8) (`GLM-Arxiv.tex:389–406`, `arXiv:2409.07174v1`)

- **Source location**: Section 6, Equations (7)–(8) (`GLM-Arxiv.tex:390–396`), Theorem 6.2
  (`GLM-Arxiv.tex:397–401`), and Note 1 (`GLM-Arxiv.tex:406–407`) in `arXiv:2409.07174v1`.
- **Note**: Equations (7) and (8) omit the linear terms $-x(j - 1)$ and
  $-y(j - 1)$ from the fractional Volterra summand:
  $$x(t) = x(0) + \frac{1}{\Gamma(\alpha)} \sum_{j=1}^t \frac{\Gamma(t - j + \alpha)}{\Gamma(t - j + 1)} \mu x(j - 1)(1 - x(j - 1)),$$
  $$y(t) = y(0) + \frac{1}{\Gamma(\alpha)} \sum_{j=1}^t \frac{\Gamma(t - j + \alpha)}{\Gamma(t - j + 1)} \bigl[\mu y(j - 1)(1 - y(j - 1)) + H(x(j - 1), y(j - 1))\bigr],$$
  which is the Wu–Baleanu fractional logistic system $\Delta^\alpha x(t) = g(x(t + \alpha - 1))$.
  Theorem 6.2 states that Equations (7) and (8) synchronize under $H_3(x, y) = k(x - y) - p(x^2 - y^2)$
  and $H_4(x, y) = k(x - y) + 2p(xy - x^2)$ when $p = \mu$ and $\mu - 1 < k < \mu - 1 + 2^\alpha$.
  Because $-x(j - 1)$ and $-y(j - 1)$ are absent from Equations (7)–(8), the linearized error
  multiplier is $1 + \mu - k$ rather than $\mu - k$, so stability ($1 - 2^\alpha < 1 + \mu - k < 1$)
  requires the shifted interval $\mu < k < \mu + 2^\alpha$ (as the authors themselves observe in
  Note 1 at `GLM-Arxiv.tex:406`), whereas on the nonempty subinterval $k \in (\mu - 1, \mu)$ the
  error grows monotonically away from zero.
- **Verified Lean counterexamples (`Papers/arxiv_2409_07174/Counterexamples.lean`)**:
  - `Papers.arxiv_2409_07174.wuBaleanu_H3_not_sync_on_unshifted_subinterval`: for every
    $0 < \alpha \le 1$, every $k \in (\mu - 1, \mu) \subset (\mu - 1, \mu - 1 + 2^\alpha)$, and
    any $x_0 \neq y_0$, the exact solutions of Equations (7)–(8) under $H_3$ satisfy
    $|x(t) - y(t)| \ge |x_0 - y_0| > 0$ for all $t \in \mathbb{N}$ and do not synchronize
    (instantiated at $\alpha \in \{1/2, 1\}, \mu = p = 2, k = 3/2, x_0 = 1/4, y_0 = 1/2$ in
    `Papers.arxiv_2409_07174.wuBaleanu_H3_counterexample`).
  - `Papers.arxiv_2409_07174.wuBaleanu_H4_not_sync_on_unshifted_subinterval`: for every
    $0 < \alpha \le 1$, $\mu > 0$, $k \in (\mu - 1, \mu)$, $x_0 = 0$, and arbitrarily small
    initial error $-y_0 > 0$ ($y_0 < 0$), the error under $H_4$ satisfies
    $x(t) - y(t) \ge -y_0 > 0$ for all $t \in \mathbb{N}$ and fails even locally to synchronize.
- **Amended Lean theorems (`Papers/arxiv_2409_07174/Synchronization.lean`)**:
  - `Papers.arxiv_2409_07174.wuBaleanu_sync_H3` and
    `Papers.arxiv_2409_07174.wuBaleanu_sync_H4_local` prove synchronization for Equations (7)–(8)
    on the shifted interval $\mu < k < \mu + 2^\alpha$.
  - `Papers.arxiv_2409_07174.glm_zero_right_sync_H3` and
    `Papers.arxiv_2409_07174.glm_zero_right_sync_H4_local` prove synchronization on the unshifted
    interval $\mu - 1 < k < \mu - 1 + 2^\alpha$ when Equations (1) and (4) are specialized to
    $r = 0$ (retaining $-x(j - 1)$ and $-y(j - 1)$).

---

### 2. Locality Requirement for Quadratic-Remainder Controllers $H_2$ and $H_4$ (`GLM-Arxiv.tex:353–358, 378–386, 397–401`, `arXiv:2409.07174v1`)

- **Source location**: Section 6, Theorem 6.1(b) (`GLM-Arxiv.tex:356–358`, proof via linearization
  at `GLM-Arxiv.tex:378–386`) and Theorem 6.2(b) (`GLM-Arxiv.tex:400–401`) in `arXiv:2409.07174v1`.
- **Note**: Unlike controllers $H_1$ and $H_3$ (whose nonlinear terms cancel
  $f(x) - f(y)$ identically away from poles, yielding an exact linear fractional error equation),
  controllers $H_2$ and $H_4$ leave a quadratic synchronization-error remainder (Equation (6),
  `GLM-Arxiv.tex:380–383`), and the proof invokes first-order linearization near $E = 0$. Stated
  without a local initial-perturbation bound $|x(0) - y(0)| < \delta$ (and bounded uniform pole
  separation of the master orbit when $r \neq 0$), synchronization does not hold globally across
  all pole-free initial states: nonzero fixed points of the slave error equation produce constant,
  everywhere pole-free trajectories with constant nonzero error.
- **Verified Lean counterexamples (`Papers/arxiv_2409_07174/Counterexamples.lean`)**:
  - `Papers.arxiv_2409_07174.glm_H2_not_global_sync_example_6_2_params`: at the exact nonzero-$r$
    parameter tuple of Example 6.2 ($\alpha = 1/5, \mu = p = -19/5, r = 7/2, k = -1/2 \in (-1, -1 + 2^{1/5})$),
    initializing at $x(0) = 0$ and $y(0) = (209 - \sqrt{38361}) / 266 \approx 0.04936$ produces
    constant, everywhere pole-free master and slave solutions $x(t) = 0$ and $y(t) = y(0)$ with
    constant nonzero error $E(t) = -y(0) \neq 0$.
  - `Papers.arxiv_2409_07174.glm_H2_not_global_sync_zero_right`: at $r = 0$, for every
    $0 < \alpha \le 1$, $\mu \neq 0$, and $k \in (-1, -1 + 2^\alpha)$, $x(0) = 0$ and
    $y(0) = -(k + 1)/\mu \neq 0$ yield constant pole-free trajectories with constant nonzero error
    $(k + 1)/\mu \neq 0$.
  - `Papers.arxiv_2409_07174.wuBaleanu_H4_not_global_sync` and
    `Papers.arxiv_2409_07174.glm_zero_right_H4_not_global_sync`: for every $0 < \alpha \le 1$ and
    $\mu \neq 0$, $H_4$ admits constant nonzero-error trajectories both on the shifted interval
    $k \in (\mu, \mu + 2^\alpha)$ for Equations (7)–(8) ($y(0) = -(k - \mu)/\mu$) and on the
    unshifted interval $k \in (\mu - 1, \mu - 1 + 2^\alpha)$ for Equations (1) and (4) at $r = 0$
    ($y(0) = -(k - \mu + 1)/\mu$).
- **Amended Lean theorems (`Papers/arxiv_2409_07174/Synchronization.lean`)**:
  - `Papers.arxiv_2409_07174.glm_sync_H2_local` proves local synchronization ($\exists \delta > 0$
    such that $|x(0) - y(0)| < \delta$ implies slave pole avoidance and $\lim_{t \to \infty} E(t) = 0$)
    around any bounded master orbit uniformly separated from the poles of $f_{\mu, r}$.
  - `Papers.arxiv_2409_07174.glm_sync_H2_of_poleFree`,
    `Papers.arxiv_2409_07174.wuBaleanu_sync_H4_local`, and
    `Papers.arxiv_2409_07174.glm_zero_right_sync_H4_local` prove trajectory-uniform local
    synchronization across all $x(0) \in \mathbb{R}$ in the pole-free regime $-4 < r \mu \le 0$
    (including $r = 0$).

---

### 3. Split Square-Root Factorization of Equilibria and Multipliers for $\mu < 0$ (`GLM-Arxiv.tex:133–135, 148–149, 172–173, 486–488`, `arXiv:2409.07174v1`)

- **Source location**: Section 3 (`GLM-Arxiv.tex:133–135, 148–149, 172–173`) and Section 8
  (`GLM-Arxiv.tex:486–488`) in `arXiv:2409.07174v1`.
- **Note**: In Section 3 (`GLM-Arxiv.tex:135`), the authors correctly note that
  the nonzero equilibria $x_2^*$ and $x_3^*$ are real whenever the quadratic discriminant
  $\Delta(\mu, r) = 4 r \mu + \mu^2 - 2 r \mu^2 + r^2 \mu^2 \ge 0$. However, in the displayed
  closed-form expressions for $x_2^*$, $x_3^*$, $f'(x_2^*)$, and $f'(x_3^*)$, $\sqrt{\Delta(\mu, r)}$
  is factored as $\sqrt{\mu}\sqrt{4 r + \mu - 2 r \mu + r^2 \mu}$. Whenever $\mu < 0$ and
  $\Delta(\mu, r) > 0$ (including the paper's negative-$\mu$ parameter regime $\mu = -3.8, r = 3.5$),
  both split radicands $\mu$ and $4 r + \mu - 2 r \mu + r^2 \mu = \Delta(\mu, r)/\mu$ are strictly
  negative: neither factor has a real square root, and in $\mathbb{C}$ the product of principal
  square roots equals $-\sqrt{\Delta(\mu, r)}$ rather than $+\sqrt{\Delta(\mu, r)}$.
- **Verified Lean counterexample (`Papers/arxiv_2409_07174/Counterexamples.lean`)**:
  - `Papers.arxiv_2409_07174.glm_split_radical_obstruction_of_neg` (general $\mu < 0, r \neq 0, \Delta > 0$)
    and `Papers.arxiv_2409_07174.glm_split_radical_neg_mu_obstruction` (instantiated at
    $(\mu, r) = (-19/5, 7/2)$ and $(\mu, r) = (-4, -1)$) prove that three distinct, pole-free real
    equilibria exist with real derivatives, while neither $\mu$ nor $4 r + \mu - 2 r \mu + r^2 \mu$
    admits a real square root and the product of their principal complex square roots is
    $-\sqrt{\Delta(\mu, r)} \neq \sqrt{\Delta(\mu, r)}$.
- **Amended Lean theorems (`Papers/arxiv_2409_07174/MapAndEquilibria.lean`)**:
  - `Papers.arxiv_2409_07174.glmEq2`, `Papers.arxiv_2409_07174.glmEq3`,
    `Papers.arxiv_2409_07174.glmDerivEq2`, and `Papers.arxiv_2409_07174.glmDerivEq3` are
    formulated using the unfactored discriminant $\sqrt{4 r \mu + \mu^2 - 2 r \mu^2 + r^2 \mu^2}$,
    giving `isEquilibrium_glmMap_iff`, `hasDerivAt_glmMap_glmEq2`, and `hasDerivAt_glmMap_glmEq3`
    across the entire real-existence domain ($\mu > 0$ and $\mu < 0$ alike), while
    `glmEq2_eq_split_sqrt_of_pos`, `glmEq3_eq_split_sqrt_of_pos`,
    `glmDerivEq2_eq_split_sqrt_of_pos`, and `glmDerivEq3_eq_split_sqrt_of_pos` establish exact
    agreement with the paper's split-radical expressions whenever $\mu > 0$.

---

### 4. Equilibrium Index Typo in Section 4 (`GLM-Arxiv.tex:252`, `arXiv:2409.07174v1`)

- **Source location**: Section 4 (`GLM-Arxiv.tex:252`) in `arXiv:2409.07174v1`.
- **Note**: At $\alpha = 0.8$, $r = 0.1$, and $\mu = 2$, the text states that the orbit converges
  to $x_1^*$. However, $f'(x_1^*) = \mu = 2 > 1$ lies outside the stability strip
  $(1 - 2^{0.8}, 1)$, whereas the positive equilibrium $x_2^*$ satisfies
  $1 - 2^{0.8} < f'(x_2^*) < 1$ and is asymptotically stable.
- **Amended Lean theorem (`Papers/arxiv_2409_07174/Multistability.lean`)**:
  - `Papers.arxiv_2409_07174.glm_sec4_convergent_eq2` proves local asymptotic stability of
    `glmEq2 2 (1 / 10)` at $\alpha = 4 / 5$, $\mu = 2$, $r = 1 / 10$.

## Source & Attribution

- **Title**: *Dynamical Analysis Of Fractional Order Generalized Logistic Map*
- **Author(s)**: Sachin Bhalekar, Janardhan Chevala, Prashant M. Gade
- **Copyright**: Copyright © 2024 Sachin Bhalekar, Janardhan Chevala, Prashant M. Gade (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.07174 (`arXiv:2409.07174v1`, submitted 2024-09-11); arXiv math.DS (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, theorem, analytical formula, and concrete parameter bound in Sections 1–8 of
`arXiv:2409.07174v1` (`GLM-Arxiv.tex`) is proved in Lean 4 inside
`namespace Papers.arxiv_2409_07174` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero external megatheorems and zero open-conjecture assumptions:

- **Discrete fractional calculus & linearized stability foundations**
  (`PaperLib/Analysis/DiscreteFractional/`): forward $h$-differences, fractional sums,
  Caputo-like differences, equivalence between Caputo fractional difference equations and discrete
  Volterra summation equations, causal $\ell^1(\mathbb{N})$ resolvents via Wiener's $1/f$ theorem
  on $\ell^1(\mathbb{Z})$, linearized asymptotic stability on $1 - 2^\alpha < f'(x_*) < 1$, and
  unit-delay feedback stability inside the parametric $(b, a)$-region via Hurwitz's theorem on the
  unit disk.
- **Generalized logistic map & equilibrium stability** (Sections 1–3): rational map
  $f_{\mu, r}(x) = \mu x(1 - x) / (1 + r \mu x(1 - x))$ built on `Dynamics.logisticMap`, classical
  reduction at $(\alpha, r) = (1, 0)$, zero and critical-point preservation away from poles,
  horizontal asymptotics $\lim_{x \to \pm\infty} f_{\mu, r}(x) = 1/r$, global pole-free
  characterization $-4 < r \mu \le 0$ and Volterra orbit boundedness, complete real equilibrium
  classification ($x_1^* = 0$, $x_2^*$, $x_3^*$), closed-form derivatives, and fractional-order
  local asymptotic stability criteria.
- **Periodic-orbit absence, stability monotonicity & multistability** (Sections 4 & 7): qualitative
  numerical bifurcation plots in Sections 4 and 7 are complemented by complete proofs of every
  analytical property discussed there — absence of non-constant exact periodic orbits for
  $0 < \alpha < 1$, strict expansion of the linear stability region with increasing $\alpha$,
  convergent period-1 parameter examples, integer-order reduction at $\alpha = 1$, coexisting
  asymptotically stable equilibria $x_2^* \neq x_3^*$ across all $0 < \alpha \le 1$ at
  $r = -0.97, \mu = 1.2$ (and at $\alpha = 1, r = -0.97, \mu = 1.5$), and exact basin separation
  at $r = -0.97$ for all $\mu \in (1, 2]$ between $x(0) = 0.9$ (trapped in $[0, 1]$) and
  $x(0) = 1.1$ (converging monotonically to $x_3^* < 0$).
- **Delayed-feedback chaos control** (Section 5): unit-delay ($\tau = 1$) controlled fractional
  Volterra dynamics, $r$-independent stabilization of $x_1^* = 0$ for all $(b, \mu)$ in the region
  bounded by $a = 1$, $a = 1 - 2^\alpha(1 + b)$, and the parametric boundary curve
  $(b(t), a(t))$, together with rigorous threshold enclosures and asymptotic stability proofs for
  both concrete chaos-control regimes ($\alpha = 0.2, \mu = -3.85, r = 3.5, b = 3.3 \in (3.22, 5.03)$
  and $\alpha = 0.8, \mu = -3, r = 2, b = 1.4 \in (1.29, 1.48)$).
- **Master–slave chaos synchronization & boundary counterexamples** (Section 6 & `## Formalization Notes`):
  global synchronization under $H_1$ (away from poles, and unconditionally when $-4 < r \mu \le 0$),
  local synchronization under $H_2$, shifted ($\mu < k < \mu + 2^\alpha$) and unshifted
  ($\mu - 1 < k < \mu - 1 + 2^\alpha$) synchronization theorems for $H_3$ and $H_4$, concrete
  verifications of Examples 6.1–6.2 and Notes 1–2 (noting the minor rounding print `4.2311` vs.
  $2.5 + 2^{0.8} \approx 4.2411$ in Note 1, which still contains $k = 4$), and pole-free
  counterexamples documenting the statement discrepancies in `## Formalization Notes`.

## Section-to-Module Mapping

| Source section (`GLM-Arxiv.tex`) | Lean module(s) | Key declarations |
|:--- |:--- |:--- |
| Section 1: Introduction (lines 53–61) | `Papers/arxiv_2409_07174/MapAndEquilibria.lean` | `glmDenom`, `glmMap`, `glmMap_eq_zero_iff`, `hasDerivAt_glmMap_quotient`, `deriv_glmMap_eq_zero_iff`, `tendsto_glmMap_atTop`, `forall_glmDenom_ne_zero_iff`, `glm_orbit_bounded_of_poleFree` |
| Section 2: Preliminaries & Theorem 2.1–2.2 (lines 65–125) | `PaperLib/Analysis/DiscreteFractional/{Defs,Equivalence,LinearStability}.lean`, `Papers/arxiv_2409_07174/MapAndEquilibria.lean` | `DiscreteFractional.forwardHDiff`, `DiscreteFractional.discreteFracSum`, `DiscreteFractional.caputoDiff`, `DiscreteFractional.caputoDiffOn_eq_iff_volterraMapSol`, `DiscreteFractional.IsEquilibrium`, `DiscreteFractional.IsStable`, `DiscreteFractional.IsAsymptoticallyStable`, `DiscreteFractional.isAsymptoticallyStable_of_deriv_mem_Ioo` |
| Section 3: A GLM and its stability (lines 126–185) | `Papers/arxiv_2409_07174/MapAndEquilibria.lean` | `glmDiscriminant`, `glmEq1`, `glmEq2`, `glmEq3`, `isEquilibrium_glmMap_iff`, `glmDerivEq2`, `glmDerivEq3`, `isAsymptoticallyStable_glmEq1`, `isAsymptoticallyStable_glmEq2`, `isAsymptoticallyStable_glmEq3` |
| Section 4: Global bifurcation and period-doubling (lines 187–305) | `Papers/arxiv_2409_07174/Multistability.lean` | `glm_periodic_orbit_eq_const`, `glm_no_nontrivial_periodic_orbit`, `glmLinearStableSet_mono`, `glmLinearStableSet_eq1_strictMono`, `glm_sec4_convergent_eq1`, `glm_sec4_convergent_eq2` |
| Section 5: Control of chaos using delayed feedback (lines 306–341) | `PaperLib/Analysis/DiscreteFractional/{DelayedBoundary,DelayedStability}.lean`, `Papers/arxiv_2409_07174/DelayedControl.lean` | `DiscreteFractional.delayedStabilityRegion`, `DiscreteFractional.isDelayedAsymptoticallyStable_zero_of_mem_delayedStabilityRegion`, `glmDelayedOrbit`, `glmDelayedSol`, `isDelayedAsymptoticallyStable_glmEq1`, `isDelayedAsymptoticallyStable_glmEq1_regime1`, `isDelayedAsymptoticallyStable_glmEq1_regime2` |
| Section 6: Synchronization of chaos (lines 342–436) | `Papers/arxiv_2409_07174/Synchronization.lean` | `glmSlaveOrbit`, `glmSlaveSol`, `IsSynchronized`, `glmControllerH1`, `glmControllerH2`, `glm_sync_H1`, `glm_sync_H2_local`, `wuBaleanu_sync_H3`, `wuBaleanu_sync_H4_local`, `glm_zero_right_sync_H3`, `glm_zero_right_sync_H4_local`, `wuBaleanu_note1_example`, `wuBaleanu_note2_example`, `wuBaleanu_sufficient_not_necessary`, `example_6_1_gain_bounds`, `example_6_2_gain_bounds_and_local_sync` |
| Section 7: Multistability (lines 438–475) | `Papers/arxiv_2409_07174/Multistability.lean` | `glm_sol_one_iff_eq9`, `glm_orbit_one_eq_iterate`, `isAsymptoticallyStable_one_glmEq1`, `hasCoexistingStableEquilibria_for_all_alpha`, `hasCoexistingStableEquilibria_one_three_halves`, `glm_multistability_basin_separation` |
| Statement discrepancies & sharpness counterexamples | `Papers/arxiv_2409_07174/Counterexamples.lean`, `## Formalization Notes` | `wuBaleanu_H3_not_sync_on_unshifted_subinterval`, `wuBaleanu_H4_not_sync_on_unshifted_subinterval`, `glm_H2_not_global_sync_example_6_2_params`, `glm_H2_not_global_sync_zero_right`, `wuBaleanu_H4_not_global_sync`, `glm_split_radical_neg_mu_obstruction` |
