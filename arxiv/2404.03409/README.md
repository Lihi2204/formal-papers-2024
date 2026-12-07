# Analytical Characterization of Epileptic Dynamics in a Bistable System (`arXiv:2404.03409v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, lemmas, theorems, and proofs from Yuzhen Qin,
Ahmed El-Gazzar, Danielle S. Bassett, Fabio Pasqualetti, and Marcel van Gerven, *"Analytical
Characterization of Epileptic Dynamics in a Bistable System"* (`arXiv:2404.03409v1`).

## Formalization Notes

This document records two statement discrepancies identified in Section IV (Theorem 3) of the compiled preprint `arXiv:2404.03409v1`
(`main.tex`), together with their compiling Lean 4 counterexamples
and amended theorem statements in `Papers/arxiv_2404_03409/NetworkOscillators.lean` and
`Papers/arxiv_2404_03409/NetworkInstability.lean`.

---

### 1. Theorem 3(i) (`\label{RA_network}`, `main.tex` lines 350–355 & 380–385) — Division of $|C|$ by $b$ and Uncoupled Boundary

### Compiled Source Statement (`arXiv:2404.03409v1`)

For the $n$-oscillator network system `\eqref{network}` (`main.tex` lines 332–340) with parameters
$\omega, a, b > 0$ in the bistable regime, Theorem 3(i) states that if $|C| < |\sigma|/b$, then the
set
$$
  \mathcal{Z} \coloneq \left\{ z \in \mathbb{R}^{2n} \colon \|z\|^2 \le a - \sqrt{a^2 + \sigma/b + |C|} \right\}
$$
belongs to the region of attraction of the equilibrium $z = 0$, so that every trajectory starting at
$z(0) \in \mathcal{Z}$ converges to $z = 0$ as $t \to \infty$.

### Mathematical Analysis

In the Lyapunov derivation of Theorem 3(i) (`main.tex` lines 377–385), the time derivative of
$V(z) = \frac{1}{2}\|z\|^2$ satisfies
$$
  \dot{V}(z) \le \sum_{k=1}^n \|z_k\|^2 \left(\sigma + 2ab\|z_k\|^2 - b\|z_k\|^4 + |C|\right).
$$
For $\|z\|^2 \le \nu \le a$, each term satisfies $\|z_k\|^2 \le \nu$, so monotonicity of
$\eta \mapsto \sigma + 2ab\eta - b\eta^2$ on $[0, a]$ gives
$\sigma + 2ab\|z_k\|^2 - b\|z_k\|^4 + |C| \le \sigma + 2ab\nu - b\nu^2 + |C|$ (written with squares
as $\sigma + 2ab\nu^2 - b\nu^4 + |C|$ in lines 382–383). Solving the quadratic equation
$\sigma + 2ab\nu - b\nu^2 + |C| = 0$ by dividing through by $b > 0$ yields
$$
  (\nu - a)^2 = a^2 + \frac{\sigma + |C|}{b}, \qquad \nu = a - \sqrt{a^2 + \frac{\sigma + |C|}{b}},
$$
which is positive when $|C| < |\sigma|$ and $-a^2 b < \sigma < 0$. (Note also that line 342 writes
$-a^2/b < \sigma < 0$ in prose, whereas the single-oscillator bistable regime from Lemma 1(iii) and
the term $\sigma/b$ inside the square root correspond to $-a^2 b < \sigma < 0$.)

In the stated formula for $\mathcal{Z}$, the term $|C|$ inside the radicand is not divided by $b$,
so at $\eta = \nu_{\mathrm{paper}} := a - \sqrt{a^2 + \sigma/b + |C|}$ one has
$$
  \sigma + 2ab\nu_{\mathrm{paper}} - b\nu_{\mathrm{paper}}^2 + |C| = (1 - b)|C|.
$$
- When $b = 1$ (as in the numerical plots in Fig. 1, line 108, and Fig. 3, line 290) or more
  generally $b \ge 1$ with $C \ne 0$, $(1 - b)|C| \le 0$ and $\mathcal{Z} \subseteq \mathcal{Z}_{\mathrm{rep}}$,
  so the stated region $\mathcal{Z}$ is indeed contained in the region of attraction of $z = 0$.
- When $0 < b < 1$, however, $(1 - b)|C| > 0$: for couplings satisfying
  $|\sigma| < \frac{n-1}{n}C < \frac{n-1}{n}\frac{|\sigma|}{b}$, the synchronous subspace has
  positive linear growth rate $\sigma + \frac{n-1}{n}C > 0$, so nonzero synchronous trajectories
  starting in $\mathcal{Z}$ grow away from the origin rather than converging to $0$.
- In addition, in the uncoupled case $C = 0$ (which satisfies $|C| = 0 < |\sigma|/b$), placing one
  oscillator on the unstable limit cycle $\mathcal{C}_2$ and the remaining oscillators at $0$ gives
  a point on the closed boundary $\|z\|^2 = a - \sqrt{a^2 + \sigma/b}$ of $\mathcal{Z}$ whose
  trajectory is periodic of constant positive radius and does not converge to $0$.

### Compiling Counterexamples and Amended Theorems

- **Counterexample for $0 < b < 1$**:
  `Papers.arxiv_2404_03409.exists_not_tendsto_zero_networkRegionPaper_of_b_lt_one` in
  `Papers/arxiv_2404_03409/NetworkOscillators.lean` constructs an explicit 4-node network trajectory
  with $\omega = 1, a = 2, b = 1/4, \sigma = -1/2, C = 1$ (satisfying $n \ge 2$, $\omega, a, b > 0$,
  $-a^2 b = -1 < \sigma < 0$, $-a^2/b = -16 < \sigma < 0$, and $|C| = 1 < |\sigma|/b = 2$) starting
  in `Papers.arxiv_2404_03409.networkRegionPaper 4 2 (1 / 4) (-1 / 2) 1` whose squared norm remains bounded below
  by $2 - \sqrt{3} > 0$ for all $t \ge 0$ and does not converge to $0$.
- **Boundary counterexample for $C = 0$**:
  `Papers.arxiv_2404_03409.exists_not_tendsto_zero_networkRegionPaper_of_C_eq_zero` constructs an explicit 2-node
  periodic trajectory at $n = 2, \omega = 1, a = 1, b = 1, \sigma = -1/2, C = 0$ (satisfying
  $n \ge 2$, $\omega, a, b > 0$, $-a^2 b = -1 < \sigma < 0$, $-a^2/b = -1 < \sigma < 0$, and
  $|C| = 0 < |\sigma|/b = 1/2$) on the boundary of
  `Papers.arxiv_2404_03409.networkRegionPaper 2 1 1 (-1 / 2) 0` (and
  `Papers.arxiv_2404_03409.networkRegionRepaired`) with node $0$ on $\mathcal{C}_2$ and node $1$
  at $0$, maintaining constant squared norm $1 - \sqrt{1/2} > 0$.
- **Amended theorems**:
  - `Papers.arxiv_2404_03409.tendsto_zero_of_mem_networkRegionOpen`: for $0 < b$, $-a^2 b < \sigma$,
    every trajectory starting in the open region
    $\mathcal{Z}_{\mathrm{open}} = \{z : \|z\|^2 < a - \sqrt{a^2 + (\sigma + |C|)/b}\}$
    (which forces $0 < a$, $\sigma < 0$, and $|C| < |\sigma|$, including $C = 0$; inhabited at $0$ by
    `Papers.arxiv_2404_03409.zero_mem_networkRegionOpen`) stays in $\mathcal{Z}_{\mathrm{open}}$
    and converges to $0$ as $t \to \infty$.
  - `Papers.arxiv_2404_03409.tendsto_zero_of_mem_networkRegionRepaired`: for $n \ge 1$, $-a^2 b < \sigma < 0$,
    $|C| < |\sigma|$, and $C \ne 0$, every trajectory starting in the closed region
    $\mathcal{Z}_{\mathrm{rep}} = \{z : \|z\|^2 \le a - \sqrt{a^2 + (\sigma + |C|)/b}\}$ stays in
    $\mathcal{Z}_{\mathrm{rep}}$ and converges exponentially to $0$ as $t \to \infty$.
  - `Papers.arxiv_2404_03409.tendsto_zero_of_mem_networkRegionPaper_of_one_le_b`: when $b \ge 1$, $n \ge 1$,
    $-a^2 b < \sigma < 0$, $|C| < |\sigma|/b$, and $C \ne 0$, every trajectory starting in the
    paper's stated region $\mathcal{Z}$ stays in $\mathcal{Z}$ and converges to $0$ as
    $t \to \infty$.

---

### 2. Theorem 3(ii) (`\label{RA_network}`, `main.tex` lines 356 & 389) — Eigenvalue Threshold for Instability of $z = 0$

### Compiled Source Statement (`arXiv:2404.03409v1`)

Theorem 3(ii) states that if $|C| > |\sigma|/b$, the equilibrium $z = 0$ of the network system
`\eqref{network}` becomes unstable, with proof: *"Linearization the system at $z = 0$ leads to a
Jacobian matrix, of which eigenvalues have positive real parts. Then, $z = 0$ becomes unstable."*

### Mathematical Analysis

Because the nonlinear terms $2ab(x_k^2 + y_k^2)z_k$ and $-b(x_k^2 + y_k^2)^2 z_k$ are cubic and
quintic in $z_k$, the Fréchet derivative (Jacobian) of `\eqref{network}` at $z = 0$ is independent
of $a$ and $b$:
$$
  (D F(0) z)_k = \begin{pmatrix} \sigma & -\omega \\ \omega & \sigma \end{pmatrix} z_k
    + \frac{C}{n} \sum_{\ell \ne k} z_\ell.
$$
The all-to-all off-diagonal coupling matrix $\frac{C}{n}(1_n 1_n^\top - I_n)$ has eigenvalue
$\frac{n-1}{n}C$ on the $2$-dimensional synchronous subspace $\{z : z_1 = \dots = z_n\}$ and
eigenvalue $-\frac{1}{n}C$ on the $2(n-1)$-dimensional zero-sum anti-synchronous subspace
$\{z : \sum_{k=1}^n z_k = 0\}$. Thus the eigenvalues of the Jacobian at $z = 0$ have real parts
$$
  \sigma + \frac{n - 1}{n} C \quad \text{and} \quad \sigma - \frac{1}{n} C.
$$
For $n \ge 2$ and $\sigma < 0$, both real parts are strictly negative whenever
$$
  -n|\sigma| < C < \frac{n}{n - 1}|\sigma|.
$$
In particular, for couplings $C$ with $|\sigma|/b < |C|$ lying inside $(-n|\sigma|, \frac{n}{n-1}|\sigma|)$
(for example $n = 2, a = 1, b = 1, \sigma = -1/2, C = \pm 3/4$), every eigenvalue of the Jacobian at
$z = 0$ has strictly negative real part and $z = 0$ is locally exponentially stable rather than
unstable.

### Compiling Counterexample and Amended Theorems

- **Counterexample in the subcritical coupling band**:
  `Papers.arxiv_2404_03409.tendsto_zero_of_subcritical_coupling_band`,
  `Papers.arxiv_2404_03409.isExpStableOn_of_subcritical_coupling_band`, and
  `Papers.arxiv_2404_03409.exists_locally_exponentially_stable_of_abs_C_gt_abs_sigma_div_b` in
  `Papers/arxiv_2404_03409/NetworkInstability.lean` prove that when $n = 2, \omega = 1, a = 1,
  b = 1, \sigma = -1/2, C = 3/4$ (where $n \ge 2$, $\omega, a, b > 0$, $-a^2 b = -1 < \sigma < 0$,
  $-a^2/b = -1 < \sigma < 0$, and $|C| = 3/4 > |\sigma|/b = 1/2$), the quadratic form
  $\langle z, D F(0) z \rangle$ is strictly negative for all $z \ne 0$ and the equilibrium $z = 0$
  is locally exponentially stable (`ODE.IsExpStableOn`) for the nonlinear network `\eqref{network}`.
- **Amended theorems**:
  - `Papers.arxiv_2404_03409.hasFDerivAt_networkVectorField_zero` and `Papers.arxiv_2404_03409.inner_self_networkJacobianAtZero`:
    establish the exact Fréchet derivative `Papers.arxiv_2404_03409.networkJacobianAtZero` at $z = 0$ and its modal
    quadratic-form identity.
  - `Papers.arxiv_2404_03409.exists_pos_inner_networkJacobianAtZero_iff`: for $n \ge 2$, the Jacobian at $z = 0$
    admits a direction with positive real growth rate $\langle z, D F(0) z \rangle > 0$ if and only
    if $\sigma + \frac{n-1}{n}C > 0$ or $\sigma - \frac{C}{n} > 0$ (equivalently
    $C > \frac{n}{n-1}|\sigma|$ or $C < -n|\sigma|$ when $\sigma < 0$).
  - `Papers.arxiv_2404_03409.exists_networkTrajectory_escape_of_pos_sync_gain` and
    `Papers.arxiv_2404_03409.exists_networkTrajectory_escape_of_pos_antiSync_gain`: when
    $\sigma + \frac{n-1}{n}C > 0$ ($n \ge 1$) or $\sigma - \frac{C}{n} > 0$ ($n \ge 2$), the
    equilibrium $z = 0$ of the nonlinear network `\eqref{network}` is Lyapunov unstable, with
    synchronous or anti-synchronous trajectories starting arbitrarily close to $0$ escaping to
    macroscopic squared norm ($\ge n a$ or $\ge 2 a$).

## Source & Attribution

- **Title**: Analytical Characterization of Epileptic Dynamics in a Bistable System
- **Authors**: Yuzhen Qin, Ahmed El-Gazzar, Danielle S. Bassett, Fabio Pasqualetti, and Marcel van Gerven
- **Copyright**: Copyright © 2024 Yuzhen Qin, Ahmed El-Gazzar, Danielle S. Bassett, Fabio Pasqualetti, and Marcel van Gerven (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2404.03409 (`arXiv:2404.03409v1`, submitted 2024-04-04)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL https://creativecommons.org/licenses/by/4.0/, full legal code https://creativecommons.org/licenses/by/4.0/legalcode
- **Disclaimer of Warranties**: The original paper is provided by its authors "as-is" and without warranties of any kind, as set forth in Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2404_03409.lean` and `Papers/arxiv_2404_03409/*.lean`) and companion documentation (`Papers/arxiv_2404_03409/README.md`) constitute an AI-generated formalization adapted from the source preprint `arXiv:2404.03409v1`, translating its mathematical definitions, statements, and proofs into machine-checked Lean 4 code. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Every mathematical definition, lemma, and theorem in Sections I–IV and the Appendix of
`arXiv:2404.03409v1` (`main.tex`) is formalized and proved in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no extra
axioms or conditional hypotheses:

- Planar oscillator states $\mathrm{col}(x, y) \in \mathbb{R}^2$ are modeled on the canonical
  Euclidean space `EuclideanSpace ℝ (Fin 2)` with the Euclidean 2-norm, inner product, and
  point-to-set infimum distance `Metric.infDist`.
- Coupled $n$-oscillator network states $z \in \mathbb{R}^{2n}$ are modeled on the Euclidean $L^2$
  product space `Papers.arxiv_2404_03409.NetworkState n := PiLp 2 (fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 2))`.
- Global forward existence and uniqueness on $[0, \infty)$ for the autonomous bistable oscillator
  are established via Lyapunov compact-trapping (`Papers.arxiv_2404_03409.bistableFlow`), and
  trajectory-level theorems are stated on canonical `ODE.IsGlobalForwardODESol`,
  `ODE.IsGlobalODESolutionIci`, `ODE.IsClassKL`, and `ODE.IsExpStableOn` carriers from
  `PaperLib.Analysis.ODE.{CompactExit,ControlBarrier}`.
- Section V is an empirical illustration training a 64-node network on EEG recordings, and
  Section VI gives prose concluding remarks; neither contains mathematical definitions, lemmas, or
  theorems.
- Two statement discrepancies in Theorem 3 (Section IV) regarding $1/b$ parameter scaling and the
  eigenvalues of the all-to-all coupling Jacobian at the origin are documented with compiling
  counterexamples and sharp amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2404.03409v1`) | Lean Module | Primary Declarations |
|:--- |:--- |:--- |
| Section I Notation (`main.tex:118`) and Section II model `\eqref{main}`, polar system `\eqref{dyna_r}` (`main.tex:124–141`) | `Papers/arxiv_2404_03409/Defs.lean` | `Papers.arxiv_2404_03409.planarCol`, `Papers.arxiv_2404_03409.planarRot90`, `Papers.arxiv_2404_03409.infDist_circle_eq_abs_norm_sub_sqrt`, `Papers.arxiv_2404_03409.radialGain`, `Papers.arxiv_2404_03409.bistableVectorField`, `Papers.arxiv_2404_03409.bistableVectorField_neg`, `Papers.arxiv_2404_03409.radialRHS`, `Papers.arxiv_2404_03409.polarToCartesian`, `Papers.arxiv_2404_03409.hasDerivAt_polarToCartesian_of_radial_ode`, `Papers.arxiv_2404_03409.hasDerivAt_norm_of_bistable_ode` |
| Section II $\gamma_\mu$, limit cycles $\mathcal{C}_1, \mathcal{C}_2$, radial equilibria, global flow $\phi(t, z)$ (`main.tex:142–151, 164, 177`) | `Papers/arxiv_2404_03409/LimitCycles.lean` | `Papers.arxiv_2404_03409.bistableGamma`, `Papers.arxiv_2404_03409.bistableGammaZero`, `Papers.arxiv_2404_03409.outerLimitCycle`, `Papers.arxiv_2404_03409.innerLimitCycle`, `Papers.arxiv_2404_03409.radialRHS_eq_zero_iff_of_bistable`, `Papers.arxiv_2404_03409.limitCycleOrbit`, `Papers.arxiv_2404_03409.periodic_limitCycleOrbit`, `Papers.arxiv_2404_03409.bistableFlow`, `Papers.arxiv_2404_03409.isGlobalForwardODESol_bistableFlow` |
| Section III-A Definition 1 (`main.tex:176–185`), candidate basins $\mathcal{A}_e, \mathcal{A}_\ell, \mathcal{A}_\ell', \mathcal{A}_\ell''$, Appendix Lyapunov functions (`main.tex:443–462`) | `Papers/arxiv_2404_03409/Basins.lean` | `Papers.arxiv_2404_03409.equilibriumBasin`, `Papers.arxiv_2404_03409.limitCycleBasin`, `Papers.arxiv_2404_03409.regionOfAttractionEq`, `Papers.arxiv_2404_03409.regionOfAttractionCycle`, `Papers.arxiv_2404_03409.regionOfAttractionCycleInner`, `Papers.arxiv_2404_03409.regionOfAttractionCycleOuter`, `Papers.arxiv_2404_03409.lyapunovEq`, `Papers.arxiv_2404_03409.lyapunovCycleInner`, `Papers.arxiv_2404_03409.lyapunovCycleOuter` |
| Section III-A Theorem 1 (`\label{stability}`, `main.tex:189–199`) and Appendix proof (`main.tex:440–463`): forward invariance and exact basins | `Papers/arxiv_2404_03409/IndividualOscillator.lean` | `Papers.arxiv_2404_03409.mem_regionOfAttractionEq_of_mem`, `Papers.arxiv_2404_03409.mem_regionOfAttractionCycle_of_mem`, `Papers.arxiv_2404_03409.norm_sq_le_mul_exp_of_mem_regionOfAttractionEq`, `Papers.arxiv_2404_03409.equilibriumBasin_bistableFlow`, `Papers.arxiv_2404_03409.lyapunovCycleInner_le_mul_exp_of_mem_regionOfAttractionCycleInner`, `Papers.arxiv_2404_03409.lyapunovCycleOuter_le_mul_exp_of_mem_regionOfAttractionCycleOuter`, `Papers.arxiv_2404_03409.limitCycleBasin_bistableFlow` |
| Section II Lemma 1 (`\label{local_stability}`, `main.tex:153–161`) and Section III-A separatrix partition (`main.tex:250–255`) | `Papers/arxiv_2404_03409/BifurcationRegimes.lean` | `Papers.arxiv_2404_03409.regionOfAttractionEq_union_innerLimitCycle_union_regionOfAttractionCycle`, `Papers.arxiv_2404_03409.strictAntiOn_sub_bistableGammaZero_Icc`, `Papers.arxiv_2404_03409.hasDerivAt_radialRHS_zero`, `Papers.arxiv_2404_03409.hasDerivAt_radialRHS_sqrt_add_bistableGammaZero`, `Papers.arxiv_2404_03409.hasDerivAt_radialRHS_sqrt_sub_bistableGammaZero`, `Papers.arxiv_2404_03409.equilibriumBasin_bistableFlow_of_lt_neg_sq`, `Papers.arxiv_2404_03409.equilibriumBasin_bistableFlow_neg_sq_mul`, `Papers.arxiv_2404_03409.limitCycleBasin_bistableFlow_neg_sq_mul`, `Papers.arxiv_2404_03409.limitCycleBasin_innerLimitCycle_bistableFlow`, `Papers.arxiv_2404_03409.equilibriumBasin_bistableFlow_of_nonneg`, `Papers.arxiv_2404_03409.limitCycleBasin_bistableFlow_of_nonneg`, `Papers.arxiv_2404_03409.exists_bistableFlow_escape_of_pos_sigma` |
| Section III-B Forced model `\eqref{forced}` (`main.tex:257–265`), $\mathcal{B}_\mu$, input norm, Lyapunov bounds (`main.tex:294–320`) | `Papers/arxiv_2404_03409/ForcedOscillator.lean` | `Papers.arxiv_2404_03409.forcedBistableVectorField`, `Papers.arxiv_2404_03409.isGlobalODESolutionIci_forcedBistable_bistableFlow`, `Papers.arxiv_2404_03409.issBall`, `Papers.arxiv_2404_03409.inputSupNorm`, `Papers.arxiv_2404_03409.hasDerivWithinAt_half_norm_sq_of_forced`, `Papers.arxiv_2404_03409.radialGain_lt_mul_of_mem_issBall`, `Papers.arxiv_2404_03409.lyapunovDeriv_le_neg_of_norm_ge` |
| Section III-B Theorem 2 (`\label{Theo_ISS}`, `main.tex:270–285`), $\sigma$-sensitivity (`main.tex:324`), nonzero-input witness | `Papers/arxiv_2404_03409/InputToStateStability.lean` | `Papers.arxiv_2404_03409.mem_issBall_of_forced_ode`, `Papers.arxiv_2404_03409.norm_le_exp_add_inputSupNorm`, `Papers.arxiv_2404_03409.theo_ISS_explicit`, `Papers.arxiv_2404_03409.theo_ISS`, `Papers.arxiv_2404_03409.issInputThreshold`, `Papers.arxiv_2404_03409.issBall_ssubset_of_sigma_lt`, `Papers.arxiv_2404_03409.issInputThreshold_strictAnti_sigma`, `Papers.arxiv_2404_03409.forced_bistable_nonzero_input_witness` |
| Section IV Coupled network `\eqref{network}` (`main.tex:332–345`), coupling bounds, sync & anti-sync reductions | `Papers/arxiv_2404_03409/NetworkCoupling.lean` | `Papers.arxiv_2404_03409.NetworkState`, `Papers.arxiv_2404_03409.networkVectorField`, `Papers.arxiv_2404_03409.networkLyapunov`, `Papers.arxiv_2404_03409.sum_erase_inner_eq`, `Papers.arxiv_2404_03409.inner_self_networkVectorField_le_sub_div`, `Papers.arxiv_2404_03409.syncState`, `Papers.arxiv_2404_03409.networkVectorField_syncState`, `Papers.arxiv_2404_03409.isGlobalForwardODESol_syncState_bistableFlow`, `Papers.arxiv_2404_03409.antiSyncState`, `Papers.arxiv_2404_03409.networkVectorField_antiSyncState`, `Papers.arxiv_2404_03409.isGlobalForwardODESol_antiSyncState_bistableFlow` |
| Section IV Theorem 3(i) (`\label{RA_network}`, `main.tex:348–387`), monotonicity (`main.tex:394`), counterexamples | `Papers/arxiv_2404_03409/NetworkOscillators.lean` | `Papers.arxiv_2404_03409.networkRegionPaper`, `Papers.arxiv_2404_03409.networkRegionRepaired`, `Papers.arxiv_2404_03409.networkRegionOpen`, `Papers.arxiv_2404_03409.zero_mem_networkRegionOpen`, `Papers.arxiv_2404_03409.tendsto_zero_of_mem_networkRegionOpen`, `Papers.arxiv_2404_03409.tendsto_zero_of_mem_networkRegionRepaired`, `Papers.arxiv_2404_03409.tendsto_zero_of_mem_networkRegionPaper_of_one_le_b`, `Papers.arxiv_2404_03409.exists_not_tendsto_zero_networkRegionPaper_of_b_lt_one`, `Papers.arxiv_2404_03409.exists_not_tendsto_zero_networkRegionPaper_of_C_eq_zero`, `Papers.arxiv_2404_03409.networkRegionRepaired_mono_abs_C`, `Papers.arxiv_2404_03409.network_region_benchmark_witness` |
| Section IV Theorem 3(ii) (`\label{RA_network}`, `main.tex:356, 389`): linearization, modal instability, subcritical stability, counterexample | `Papers/arxiv_2404_03409/NetworkInstability.lean` | `Papers.arxiv_2404_03409.networkJacobianAtZero`, `Papers.arxiv_2404_03409.hasFDerivAt_networkVectorField_zero`, `Papers.arxiv_2404_03409.inner_self_networkJacobianAtZero`, `Papers.arxiv_2404_03409.exists_pos_inner_networkJacobianAtZero_iff`, `Papers.arxiv_2404_03409.exists_networkTrajectory_escape_of_pos_sync_gain`, `Papers.arxiv_2404_03409.exists_networkTrajectory_escape_of_pos_antiSync_gain`, `Papers.arxiv_2404_03409.tendsto_zero_of_subcritical_coupling_band`, `Papers.arxiv_2404_03409.isExpStableOn_of_subcritical_coupling_band`, `Papers.arxiv_2404_03409.exists_locally_exponentially_stable_of_abs_C_gt_abs_sigma_div_b` |
