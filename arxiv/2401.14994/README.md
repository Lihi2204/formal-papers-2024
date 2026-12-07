# Complete Solution of the Lady in the Lake Scenario (`arXiv:2401.14994`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the differential-game analysis in Alexander Von Moll and Meir Pachter, *Complete Solution of the Lady in the Lake Scenario* (`arXiv:2401.14994`, publication date 2024-01-26).

## Formalization Notes

All references cite the compiled LaTeX source `main.tex` (`arXiv:2401.14994`, publication date `2024-01-26`). Each item below is paired with a compiling Lean counterexample on the paper's actual relative polar carriers and a amended theorem.

---

### 1. Sign of the Maximizing Cosine on the Classical Barrier (`\label{eq:barrier_definition}`, lines 385–388)

- **Source statement**: Expanding the barrier condition
  $$\min_{\omega} \max_{\psi} \left( -\frac{\mathrm{d}\theta}{\mathrm{d}r}\mu \cos\psi + \frac{\mu}{r}\sin\psi - \omega \right) = 0$$
  yields the maximizing control written as
  $$\cos\psi = \frac{\mathrm{d}\theta/\mathrm{d}r}{\sqrt{(\mathrm{d}\theta/\mathrm{d}r)^2 + 1/r^2}}, \qquad \sin\psi = \frac{1}{r\sqrt{(\mathrm{d}\theta/\mathrm{d}r)^2 + 1/r^2}}.$$
- **Note**: Because the coefficient of $\mu \cos\psi$ is $-\mathrm{d}\theta/\mathrm{d}r$, the maximizing cosine requires $-\mathrm{d}\theta/\mathrm{d}r$ in the numerator rather than $+\mathrm{d}\theta/\mathrm{d}r$. Along the barrier $B(r)$ ($0 < \mu < r$), $\mathrm{d}\theta/\mathrm{d}r = -\frac{1}{\mu}\sqrt{1 - \mu^2 / r^2} < 0$, so substituting the printed formula gives inner product $2(\mu^2 / r^2 - 1) < 0$ rather than $0$.
- **Counterexample (`Classical.lean`)**: `Papers.arxiv_2401_14994.barrier_printed_cos_dot_eq` and `Papers.arxiv_2401_14994.barrier_printed_cos_counterexample` evaluate the printed expression at $\mu = 1/2$ ($\mu_{\mathrm{crit}} < 1/2 < 1$) and $r = 1$, giving normal inner product $-3/2 \ne 0$.
- **Amended formalization**: `Papers.arxiv_2401_14994.barrier_condition_saddle` establishes the saddle-point condition with $\cos\psi = (-\mathrm{d}\theta/\mathrm{d}r)/\sqrt{(\mathrm{d}\theta/\mathrm{d}r)^2 + 1/r^2}$.

---

### 2. Sign in the FL Tributary Radial Adjoint ODE (`\label{eq:λrdot_FL_generic}`, line 556)

- **Source statement**: For $\mathscr{H} = \lambda_r \mu \cos\psi + \lambda_\theta \left(\frac{\mu}{r}\sin\psi - \omega\right) + 1$, the radial adjoint equation is printed as
  $$\dot{\lambda}_r = -\frac{\partial\mathscr{H}}{\partial r} = -\lambda_\theta \frac{\mu}{r^2}\sin\psi^*.$$
- **Note**: Differentiating $\lambda_\theta(\mu / r)\sin\psi$ with respect to $r$ gives $\partial\mathscr{H}/\partial r = -\lambda_\theta (\mu / r^2)\sin\psi$, so $-\partial\mathscr{H}/\partial r = +\lambda_\theta (\mu / r^2)\sin\psi^*$. Note that the paper's subsequent sign conclusion on line 662 ($\mathrm{sign}(\dot{\lambda}_r) = -\mathrm{sign}(\sin\psi^*) = -1$ for $\lambda_\theta = \nu < 0$) uses the corrected positive-$\lambda_\theta$ sign.
- **Counterexample (`FocalLine.lean`)**: `Papers.arxiv_2401_14994.hasDerivAt_minTimeHamiltonian_r` proves $\partial\mathscr{H}/\partial r = -\lambda_\theta(\mu/r^2)\sin\psi$, and `Papers.arxiv_2401_14994.fl_adjoint_sign_counterexample` exhibits $(\mu, s, r) = (1/2, 1/4, 1/3)$ where $-\partial\mathscr{H}/\partial r = -9/16 \ne 9/16$.
- **Amended formalization**: `Papers.arxiv_2401_14994.hasDerivAt_flFlowLambdaR_forward` proves $\frac{\mathrm{d}}{\mathrm{d}t}\lambda_r(T - t; s) = +\nu(\mu / r(T - t)^2)\sin(\psi(T - t; s)) < 0$ along every FL tributary.

---

### 3. Case 2 Root Selection in `\label{eq:determine_rf}` (`\label{eq:t_L_case2}`–`\label{eq:t_M_case2}`, lines 812–826)

- **Source statement**: For both Case 1 and Case 2, the FL entry point is specified by
  $$s^* = \min s \quad \text{s.t.}\quad \delta(s) = 0,\quad s \in (0, \mu],$$
  falling back to Case 2 when Case 1 admits no root.
- **Note**: In Case 2 ($0 < r < \mu$ and $\theta_c(r) < \theta < \pi$), the Case 2 arrival-time formula satisfies $t_{L,2}(s) < 0$ for all $s \in (0, r)$ and $t_{L,2}(r) = 0$. Whenever $\pi - r/\mu < \theta < \pi$, $\delta_2(0) = \pi - r/\mu - \theta < 0$ while $\delta_2(r) = \pi - \theta > 0$, so by continuity $\delta_2$ admits a spurious root $s_{\mathrm{bad}} \in (0, r)$ with negative transit time strictly below the unique physical root $s^* \in (r, \sqrt{\mu r})$.
- **Counterexample (`EntryPoint.lean`)**: `Papers.arxiv_2401_14994.exists_case2_spurious_root_lt_r` and `Papers.arxiv_2401_14994.case2_spurious_root_lt_r_counterexample` exhibit $(\mu, r, \theta) = (1/2, 1/10, 3) \in \mathrm{flRegion}(1/2)$, where Case 1 has no root in $(0, \min(\mu, \sqrt{\mu r})]$ and $\delta_2$ has a spurious root $s_{\mathrm{bad}} \in (0, 1/10)$ with $s_{\mathrm{bad}} < s^*$ and $t_{L,2}(s_{\mathrm{bad}}) < 0$.
- **Amended formalization**: `Papers.arxiv_2401_14994.existsUnique_case2_root` restricts Case 2 to $s \in (r, \sqrt{\mu r})$ (equivalently $t_{L,2}(s) > 0$), where $\Theta_2$ is strictly decreasing (`Papers.arxiv_2401_14994.strictAntiOn_flAngleCase2`) and has a unique root $s^* = \mathrm{flEntryPoint}\,\mu\,r\,\theta$.

---

### 4. UL Terminal Adjoint Branch and Missing Initial Radius in `\label{eq:UL_flowfield}` (lines 895–934)

- **Source statement**:
  1. In `\label{eq:ν_UL}`, the paper states that solving $\sqrt{1/\mu^2 + \nu^2/r_f^2} = (1 - \nu)/\mu$ algebraically for $\nu$ yields $\nu = 2 r_f^2 / (r_f^2 - \mu^2)$ (alongside $\nu = 0$, which the authors then select).
  2. In Lemma `\label{lem:UL_flowfield}`, the UL tributary retrograde flowfield is written as $r(\tau) = \mu\tau$, $\theta(\tau) = \tau$ with $r(0) \in [0, 1)$ and $\theta(0) = 0$.
- **Note**:
  1. Squaring `\label{eq:ν_UL}` introduces $\nu = 2 r_f^2 / (r_f^2 - \mu^2)$, which satisfies $1 - \nu < 0$ whenever $r_f > \mu$ and therefore does not solve the unsquared equation. (When $r_f < \mu$, it induces $\dot{\theta}(t_f) > 0$, moving away from $\theta = 0$.)
  2. Evaluating $r(\tau) = \mu\tau$ at $\tau = 0$ gives $0$, contradicting $r(0) \in [0, 1)$ for $r(0) > 0$ and tracing only the boundary ray $\theta = r/\mu$ rather than the interior $\theta < r/\mu$.
- **Counterexamples (`UniversalLine.lean`)**: `Papers.arxiv_2401_14994.ul_nonzero_nu_extraneous_counterexample` checks $\mu = 1/2$, $r_f = 3/4$ where $\sqrt{1/\mu^2 + \nu^2/r_f^2} = 26/5 \ne -26/5 = (1 - \nu)/\mu$; `Papers.arxiv_2401_14994.ulFlow_printed_missing_r0_counterexample` verifies that $(\mu\tau, \tau)$ misses $(1/2, 1/2) \in \mathrm{ulRegion}(1/2)$.
- **Amended formalization**: `Papers.arxiv_2401_14994.ul_nu_solutions_iff` classifies the exact real roots of `\label{eq:ν_UL}`, `Papers.arxiv_2401_14994.ul_negative_nu_thetaDot_pos` treats the $r_f < \mu$ branch, and `Papers.arxiv_2401_14994.ulFlowR` defines the repaired flowfield $r(\tau) = r_0 + \mu\tau$ (`Papers.arxiv_2401_14994.existsUnique_ulFlow_of_mem_ulRegion`, `Papers.arxiv_2401_14994.ulRegion_eq_image_ulFlow`).

---

### 5. Partition Inequality Prose Typo in `\label{lem:FL_UL_boundary}` (line 960)

- **Source statement**: In the proof of Lemma `\label{lem:FL_UL_boundary}`, the region above the partition line $\mathcal{P} = \{(r, \theta) \mid 0 \le r \le 1,\, \theta = r/\mu\}$ is described in prose as $\theta > \mu / r$.
- **Note**: The reciprocal $\mu / r$ swaps numerator and denominator relative to $\mathcal{P}$ ($\theta = r/\mu$) and the UL inequality $\theta \le r/\mu$ on line 937.
- **Counterexample (`Synthesis.lean`)**: `Papers.arxiv_2401_14994.flRegion_not_gt_mu_div_r_counterexample` verifies at $\mu = 3/10$ that $(1/10, 2)$ lies strictly above $\mathcal{P}$ inside `flRegion (3/10)` ($1/3 < 2 \le \pi$) yet fails $2 > (3/10)/(1/10) = 3$.
- **Amended formalization**: `Papers.arxiv_2401_14994.flRegion` uses $r / \mu < \theta$ and `Papers.arxiv_2401_14994.fullSolution_region_partition` proves the exact mutually exclusive partition of $\{p \in \mathcal{R} \mid 0 < p.1\}$.

## Source & Attribution

- **Title**: Complete Solution of the Lady in the Lake Scenario
- **Authors**: Alexander Von Moll, Meir Pachter
- **Source**: [`arXiv:2401.14994v1`](https://arxiv.org/abs/2401.14994) (`math.OC`, publication date `2024-01-26`; no explicit `vN` suffix in staged source metadata)
- **Public Domain Dedication / Copyright Notice**: Dedicated to the public domain by the authors via Creative Commons Zero v1.0 Universal (CC0 1.0). The preprint title footnote records AFRL clearance (`AFRL-2024-0127`, cleared `2024-01-09`, Distribution Statement A, approved for public release, unlimited distribution).
- **Source Paper License**: [Creative Commons Zero v1.0 Universal (CC0 1.0)](https://creativecommons.org/publicdomain/zero/1.0/) ([legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 4(b) of [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/legalcode), the source work is provided "as-is" without warranties of any kind, express or implied.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2401_14994.lean`, `Papers/arxiv_2401_14994/**/*.lean`, and `README.md`) is an AI-generated mathematical translation and formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or the Air Force Research Laboratory is implied.

## Scope

Every formalizable mathematical definition, proposition, lemma, theorem, and Hamilton–Jacobi–Isaacs (HJI) verification claim in the compiled source manuscript (`main.tex`, Sections 1–4) is formalized and proved in **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no extra mathematical axioms.

Key formalization scope notes:
- **Analytic completion of graphical arguments**: In the proof of Lemma 8, the manuscript verifies graphically that Focal Line (FL) tributaries do not cross one another and cover the region above the partition line $\mathcal{P} = \{(r, \theta) \mid \theta = r / \mu\}$. Here both properties are proved analytically via strict monotonicity of the Case 1 / Case 2 angle maps (`Papers.arxiv_2401_14994.flFlow_above_partition`, `Papers.arxiv_2401_14994.flFlow_injective`, `Papers.arxiv_2401_14994.existsUnique_flFlow_of_above_partition`).
- **Constructive entry-point root resolution**: Rather than treating the implicit root equation $\delta(s) = 0$ numerically, `Papers.arxiv_2401_14994.flEntryPoint` and `Papers.arxiv_2401_14994.flTransitTime` are defined via unique existence in the physical root domain (Case 1 on $(0, \min(\mu, \sqrt{\mu r})]$ and Case 2 on $(r, \sqrt{\mu r})$) and proved smooth ($C^1$) off the Focal Line (`Papers.arxiv_2401_14994.hasFDerivAt_flTotalValue`).
- **Sub-barrier domain of Theorem 1**: On `subBarrierRegion μ`, the condition $\theta = \pi$ printed in the Focal Line branch of Theorem 1 agrees verbatim with $r \le \mu \land \theta = \pi$ (`Papers.arxiv_2401_14994.minTimeValue_eq_printed_on_subBarrierRegion`).
- **Non-degenerate intended-domain verification**: Joint satisfiability across the classical barrier, critical speed threshold $\mu_{\mathrm{crit}} \in (0.21, 0.22)$, Focal Line, Case 1/Case 2 regions, partition line, and Universal Line region is verified at $\mu = 3 / 10$ (`Papers.arxiv_2401_14994.complete_game_benchmark_three_tenths`).

## Module Structure

| Paper Section | Content | Lean Module |
|:--- |:--- |:--- |
| Sections 2–3 | State space $\mathcal{R}$, controls, singular surfaces, polar/retrograde ODEs, Cartesian kinematics, pointwise Hamiltonians | `Papers.arxiv_2401_14994.Defs` |
| Section 2 | Classical value function $V$, straight-line trajectories, $\theta_T(\mu)$, $\mu_{\mathrm{crit}}$, barrier $B(r)$, Isaacs normal condition, semi-permeability | `Papers.arxiv_2401_14994.Classical` |
| Section 3.1–3.1.2 | Focal Line $\mathcal{F}$, adaptive robustness, adjoints, tangential entry, retrograde flowfield, Cartesian straight lines | `Papers.arxiv_2401_14994.FocalLine` |
| Section 3.2 | Universal Line $\mathcal{U}$, tributary controls & adjoints, repaired flowfield $r(\tau) = r_0 + \mu \tau$, region coverage, UL HJI verification | `Papers.arxiv_2401_14994.UniversalLine` |
| Section 3.1.3 & Lemma `\label{lem:FL_UL_boundary}` | Case 1/Case 2 arrival-time discrepancy maps, threshold $\theta_c(r)$, non-crossing, global coverage, `flEntryPoint` & `flTransitTime` | `Papers.arxiv_2401_14994.EntryPoint` |
| Section 3.3 (Theorem 1 & Remark 2) | $s \to 0^+$ limit onto $\mathcal{P}$, global partition, $C^1$ inverse-function gradient, HJI PDE & optimality, complete $(\psi^*, \omega^*, t_f^*)$ | `Papers.arxiv_2401_14994.FullSolution` |
| Section 1, Section 3.3, Section 4 | Lake-center ascent, end-to-end FL and UL trajectories to $E$, barrier escape from $E$ to $(1, \theta_T)$, $\mu = 3 / 10$ benchmark | `Papers.arxiv_2401_14994.Synthesis` |
