# Formalization of *Dissipative measure-valued solutions and weak-strong uniqueness for the Euler alignment system* (`arXiv:2412.09590`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of *Dissipative
measure-valued solutions and weak-strong uniqueness for the Euler alignment system* under standard
Lean axioms with zero megatheorem axioms.

## Formalization Notes

All main theorems of Abhishek Chaudhary, Ujjwal Koley, and Emil Wiedemann, *Dissipative
measure-valued solutions and weak-strong uniqueness for the Euler alignment system*
(`arXiv:2412.09590v1`, `v1`, DOI: `https://doi.org/10.1007/s00028-025-01150-1`) hold as intended.
Formalization under standard Lean axioms uncovered three local technical discrepancies (Case 1) in
intermediate or auxiliary formulas of the `v1` manuscript. Each is paired below with its compiling
Lean counterexample theorem refuting the literal printed statement, its sharp amended formulation,
and its premise-valid non-vacuity witness.

---

### Note 1: Inverted Upper Density Cutoff in Relative Pressure Coercivity (Eqs. (4.1) and (4.32))

1. **Source Location:**
   Section 4 (*Weak-Strong Uniqueness*), Eq. (4.1) (`main.tex`, lines 819–825) and Eq. (4.32)
   (`main.tex`, line 1068).
   For $0 < \delta < 1$ chosen so that $r(t, x) \in [\delta, \delta^{-1}]$, the manuscript writes the
   outer density cutoff region as $s \in [0, \delta/2] \cup [2\delta, \infty)$ instead of
   $s \in [0, \delta/2] \cup [2\delta^{-1}, \infty)$, claiming a strictly positive lower bound
   $P(s \mid r) \ge c(\delta)(1 + s^\gamma)$ throughout $[2\delta, \infty)$.

2. **Mathematical Counterexample:**
   Whenever $\delta < 1/2$, the equilibrium point $s = r = 1$ lies inside $[2\delta, \infty) \times
   [\delta, \delta^{-1}]$, yet the Bregman relative pressure potential vanishes identically on the
   diagonal ($P(1 \mid 1) = 0$), contradicting $0 \ge c \cdot (1 + 1^\gamma) = 2c > 0$.

3. **Lean Refutation, Repair & Witness (`Papers/arxiv_2412_09590/PressurePotential.lean`):**
   - **Counterexample theorem:**
     `Papers.arxiv_2412_09590.erratum_inverted_cutoff_coercivity_false`
   - **Adjusted formulation:**
     `Papers.arxiv_2412_09590.exists_relativePressurePotential_coercive` (replaces the upper
     threshold $2\delta$ by $2\delta^{-1}$, proving the three-regime global coercivity bound on
     $[0, \delta/2]$, $[\delta/2, 2\delta^{-1}]$, and $[2\delta^{-1}, \infty)$, which feeds
     **Theorem 2.2** in `WeakStrongUniqueness.lean`).

---

### Note 2: Unnormalized Torus Integral in Mean-Velocity Compatibility (Eqs. (2.11) and (3.24))

1. **Source Location:**
   Section 2 (`Definition 2.3`, Eq. (2.11), `main.tex`, line 472) and Section 3
   (Eq. (3.24), `main.tex`, lines 705 and 738).
   On $\mathbb{T}^d = ([-\pi, \pi]\text{ with periodic identification})^d$ of Lebesgue volume
   $|\mathbb{T}^d| = (2\pi)^d \ne 1$, the spatial averages are written without the volume factor
   $(2\pi)^{-d}$ as $\bar{\mathbf{v}}(t) = \int_{\mathbb{T}^d} \langle \nu_{t,x}; \mathbf{v}\rangle\,dx$
   and $\bar{\mathbf{U}}(t) = \int_{\mathbb{T}^d} \mathbf{U}(t,x)\,dx$.

2. **Mathematical Counterexample:**
   For the constant equilibrium solution $(\varrho, \mathbf{u}) \equiv (1, \mathbf{e}_0)$
   ($\nu_{t,x} = \delta_{(1, \mathbf{e}_0)}$, $\mathcal{D} \equiv 0$) tested against $\mathbf{U}
   \equiv \mathbf{e}_0$, the right-hand side of Eq. (2.11) vanishes identically because
   $\mathbf{v} - \mathbf{w} = 0$, $\mathbf{U}(t,x) - \mathbf{U}(t,y) = 0$, and $\mathcal{D}(\tau) =
   0$, whereas the unnormalized left-hand side equals
   $$\int_0^\tau \int_{\mathbb{T}^d} |((2\pi)^d - 1)\mathbf{e}_0 - ((2\pi)^d - 1)\mathbf{e}_0|^2\,dx\,dt$$
   only at matched velocities and equals $\tau (2\pi)^d ((2\pi)^d - 1)^2 > 0$ at $\mathbf{U} \equiv 0$
   while the nonlocal alignment kernel integrand and $\mathcal{D}(\tau)$ both remain $0$.

3. **Lean Refutation, Repair & Witnesses (`Defs.lean`, `WitnessesAndErrata.lean`, `VanishingViscosityLimit.lean`):**
   - **Counterexample theorem:**
     `Papers.arxiv_2412_09590.erratum_unnormalized_mean_compatibility_false`
   - **Adjusted formulation:**
     `Papers.arxiv_2412_09590.torusMean` ($\bar{f} = (2\pi)^{-d} \int_{\mathbb{T}^d} f(x)\,dx$)
     in `IsDissipativeMeasureValuedSol` (`Defs.lean`) and `compatibility_of_viscous_lower`
     (`VanishingViscosityLimit.lean`).
   - **Premise-valid witnesses:**
     `Papers.arxiv_2412_09590.constEq_isDissipativeMeasureValuedSol` and
     `Papers.arxiv_2412_09590.shear_isDissipativeMeasureValuedSol`.

---

### Note 3: Vacuum Velocity Escape in `Remark 3.1` Without State-Space Tightness

1. **Source Location:**
   Section 3 (*Proof of Theorem 2.1*), `Remark 3.1`, `main.tex`, lines 800–804:
   > *"It is clear from the proof of Theorem 2.1 that the energy estimate (3.1) alone is sufficient
   > to obtain a dissipative measure-valued solution in the sense of Definition 2.3, except the
   > compatibility condition (2.11) and the support of a binary tensor Young measure (2.12)–(2.13).
   > To prove these latter properties, we utilized the uniform lower bound on the densities
   > $\varrho_\varepsilon$."*

2. **Mathematical Counterexample:**
   Because the kinetic energy density $\frac{1}{2}\varrho_k |\mathbf{u}_k|^2$ is weighted by
   $\varrho_k$, Eq. (3.1) provides zero control over $\mathbf{u}_k$ on vacuum
   regions $\{\varrho_k = 0\}$. Setting $\varrho_k(t, x) \equiv 0$ and $\mathbf{u}_k(t, x) \equiv
   (k + 1)\mathbf{e}_0$ for $m \ge 1$ gives exact viscous dissipative weak solutions
   (`IsViscousDissipativeWeakSol`) with initial data $(0, 0)$ and total mechanical energy $E_0 = 0$
   for every $\varepsilon_k \ge 0$, yet $|(\varrho_k, \mathbf{u}_k)| = k + 1 \to \infty$ everywhere,
   so every $f \in C_0(U)$ converges to $0$ and **no** subsequence can generate **any** probability
   Young measure $\nu$ on $(0, T) \times \mathbb{T}^d$.

3. **Lean Refutation, Repair & Witnesses (`Papers/arxiv_2412_09590/WeakDMVConvergence.lean`, `VanishingViscosityLimit.lean`):**
   - **Counterexample theorem:**
     `Papers.arxiv_2412_09590.erratum_remark_3_1_vacuum_escape_false`
   - **Adjusted formulation:**
     `Papers.arxiv_2412_09590.exists_weakDissipativeMeasureValuedSol_of_tight` (adds state-space
     tightness `MeasureTheory.IsTightMapSeq` on $(0, T) \times \mathbb{T}^d$; in **Theorem 2.1**,
     tightness is discharged automatically from $0 < c_\varrho \le \varrho_k$ via
     `isTightMapSeq_mkState_of_lower_density`).
   - **Premise-valid witness:**
     `Papers.arxiv_2412_09590.shear_viscous_family_hypotheses_nonvacuous`.

---

### Note 4: Sign and $1/2$-Factor Corrections in Section 4.1 Relative Energy Remainder Terms (Eqs. (4.9) and (4.12))

1. **Source Location:**
   Section 4.1 (*Relative energy inequality*), Eqs. (4.7), (4.9), and (4.12).
   In `main.tex`, Eqs. (4.9) and (4.12) flip the minus sign on the relative pressure divergence term
   $-\int_0^\tau \int_{\mathbb{T}^d} \langle \nu_{t,x}; p(s \mid r(t,x)) \rangle \operatorname{div}\mathbf{U}(t,x)\,dx\,dt$
   from Eq. (4.7) (writing $+$ instead of $-$), and Eq. (4.12) omits the factor $1/2$ on the
   $I_4$ remainder moved from the left-hand side (while the Theorem 2.2 display also writes
   $(\tau, x)$ instead of $(t, x)$ inside the time integral of the nonlocal dissipation term).

2. **Lean Repair (`Papers/arxiv_2412_09590/RelativeEnergyIdentity.lean`):**
   `reTermI2` preserves the exact minus sign from Eq. (4.7), `reTermI4` preserves the exact factor
   $-1/2$, and `nonlocalRelDiss` integrates over $t \in (0, \tau)$.

---

### Note 5: Smooth-Solution Regularity Clarification (`IsSmoothEulerAlignmentSol` vs. Eq. (2.15))

1. **Source Location:**
   Section 2, Theorem 2.2, Eq. (2.15), and Section 4.1, Eqs. (4.2)–(4.3) and (4.8).
   While Eq. (2.15) states $r, \nabla r, \mathbf{U}, \nabla\mathbf{U} \in C([0, T] \times \mathbb{T}^d)$,
   $\partial_t \mathbf{U} \in L^\infty(0, T; C(\mathbb{T}^d; \mathbb{R}^d))$, and $r > 0$, the relative
   energy derivation in Eqs. (4.2)–(4.3) tests the continuity equation against $\frac{1}{2}|\mathbf{U}|^2$
   and $P'(r)$ (which requires $C^1([0, T] \times \mathbb{T}^d)$ test functions) and the principal-value
   alignment integral in Eq. (4.8) for $\lambda \in (0, 1)$ uses second-order spatial regularity of $\mathbf{U}$.

2. **Lean Specification (`Papers/arxiv_2412_09590/Defs.lean`):**
   `IsSmoothEulerAlignmentSol` specifies `IsC1SpaceTime` ($C^1([0, T] \times \mathbb{T}^d)$) for both
   $r$ and $\mathbf{U}$, together with `IsC2Torus` and a uniform $C^2$ bound (`U_c2`, `U_c2_bdd`) for
   $\mathbf{U}(t)$.

## Source & Attribution

- **Title:** *Dissipative measure-valued solutions and weak-strong uniqueness for the Euler
  alignment system*
- **Authors:** Abhishek Chaudhary, Ujjwal Koley, Emil Wiedemann
- **Source:** [arXiv:2412.09590](https://arxiv.org/abs/2412.09590) (`v1`), Journal of Evolution
  Equations **25** (2025), Article 45, DOI:
  [https://doi.org/10.1007/s00028-025-01150-1](https://doi.org/10.1007/s00028-025-01150-1)
- **Source License:** [CC0 1.0 Universal (Public Domain Dedication)](https://creativecommons.org/publicdomain/zero/1.0/)
  (provided without warranties; see
  [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Adaptation Notice:** Adapted (AI-generated Lean 4 formalization) from the above work. All
  definitions, theorems, counterexamples, and proofs were formalized in Lean 4; no endorsement by
  the original authors is implied.
- **Umbrella Module:** `Papers.arxiv_2412_09590` (`Papers/arxiv-2412.09590.lean`)
- **Namespace:** `Papers.arxiv_2412_09590`

## TeX-to-Lean Correspondence

| Paper Item | TeX Section / Equations | Lean Declarations (`Papers.arxiv_2412_09590`) | Module |
|:--- |:--- |:--- |:--- |
| **Definition 2.1** (Viscous dissipative weak solution) | Definition 2.1, Eqs. (2.2)–(2.4) | `IsViscousDissipativeWeakSol` | `Defs.lean` |
| **Definition 2.2** (Binary tensor Young measure) | Definition 2.2 | `binaryTensorYoungMeasure` | `Defs.lean` |
| **Remark 2.1** (Symmetry & marginal consistency) | Remark 2.1 | `binaryTensorYoungMeasure_symmetry`, `binaryTensorYoungMeasure_consistency` | `Defs.lean` |
| **Definition 2.3** (Weak & dissipative measure-valued solution) | Definition 2.3, Eqs. (2.5)–(2.13) | `IsWeakDissipativeMeasureValuedSol`, `IsDissipativeMeasureValuedSol`, `IsDissipativeMeasureValuedSol.support_binaryTensor_subset` | `Defs.lean` |
| **Remark 2.2** ($L^2$ velocity bound from positive lower density) | Remark 2.2, Eq. (2.14) | `IsDissipativeMeasureValuedSol.vel_sq_bdd` | `Defs.lean` |
| **Theorem 2.1** (Convergence to a DMV solution) | Theorem 2.1, Section 3 (Eqs. (3.1)–(3.26)) | `exists_dissipativeMeasureValuedSol`, `exists_dissipativeMeasureValuedSol_of_lower_density`, `shear_viscous_family_hypotheses_nonvacuous` | `VanishingViscosityLimit.lean` |
| **Remark 3.1** (Tight weak DMV convergence vs. vacuum escape) | Section 3, Remark 3.1 | `exists_weakDissipativeMeasureValuedSol_of_tight`, `erratum_remark_3_1_vacuum_escape_false` | `WeakDMVConvergence.lean` |
| **Theorem 2.2** (Relative energy & weak-strong uniqueness) | Theorem 2.2, Section 4 (Eqs. (4.1)–(4.36) and Section 4.2) | `relative_energy_inequality`, `weak_strong_uniqueness_estimate`, `weak_strong_uniqueness`, `shear_isSmoothEulerAlignmentSol`, `shear_isDissipativeMeasureValuedSol` | `WeakStrongUniqueness.lean`, `WitnessesAndErrata.lean` |

## Reusable `PaperLib` Foundations

| Module | Main Results |
|:--- |:--- |
| `PaperLib/Analysis/CalculusOfVariations/TightYoungMeasure.lean` | Tight map sequences (`MeasureTheory.IsTightMapSeq`), Ball–Prokhorov sequential Young-measure compactness on general locally compact second-countable spaces (`MeasureTheory.exists_subseq_youngMeasure_of_isTightMapSeq`), closed support inclusion, non-negative continuous lower semicontinuity, and uniform $L^p$ moment representation. |
| `PaperLib/Analysis/CalculusOfVariations/TensorYoungMeasure.lean` | Fiberwise binary product Young measures (`MeasureTheory.fiberBinaryTensorMeasure`), symmetry, marginal projection consistency, separate-variable joint weak convergence, non-negative joint lower semicontinuity, and oscillatory failure of diagonal weak multiplicativity. |

## Paper Module Architecture (`Papers/arxiv-2412.09590/`)

| Module | Scope |
|:--- |:--- |
| `Defs.lean` | Periodic torus $\mathbb{T}^d = (\mathbb{R}/2\pi\mathbb{Z})^d$, $C^1$/$C^2$/$C^\infty$ calculus, periodized fractional kernel $K_\lambda$, state space $U = [0,\infty) \times \mathbb{R}^d$, Definitions 2.1–2.3, Remarks 2.1–2.2, and `IsSmoothEulerAlignmentSol`. |
| `PressurePotential.lean` | Isentropic pressure potential $P(\varrho) = \varrho^\gamma/(\gamma-1)$, relative pressure potential, global three-regime coercivity (`exists_relativePressurePotential_coercive`), and Note 1 refutation (`erratum_inverted_cutoff_coercivity_false`). |
| `PeriodicTorusKernel.lean` | Centered fundamental domain $(-\pi,\pi]^d$, torus partial derivatives, integration by parts, and off-diagonal periodized kernel continuity/bounds. |
| `FractionalKernel.lean` | Self-adjointness of $(-\Delta)^m$ and periodized fractional alignment kernel integrability (`integrable_rpow_mul_periodicFracKernel`, `inv_rpow_sqrt_pi_le_periodicFracKernel`). |
| `FractionalAlignment.lean` | Smooth fractional alignment commutator and energy identities, plus strictly positive nonlocal dissipation for non-constant modes. |
| `TorusCompactness.lean` | Countable dense stone-Weierstrass/trigonometric test families on $\mathbb{T}^d$ and Helly–Bray monotone-function subsequence extraction on $[0, T]$. |
| `ShearEigenmode.lean` | Exact $d$-dimensional ($d \ge 2$) non-stationary sinusoidal shear eigenmode solutions of the viscous and inviscid Euler alignment systems with strictly positive nonlocal dissipation. |
| `WitnessesAndErrata.lean` | Joint non-vacuity witnesses (`shear_isSmoothEulerAlignmentSol`, `shear_isDissipativeMeasureValuedSol`, `constEq_isDissipativeMeasureValuedSol`) and Note 2 refutation (`erratum_unnormalized_mean_compatibility_false`). |
| `RelativeEnergyBounds.lean` | Fiberwise and space-time Carathéodory integrability and quadratic coercivity bounds for the relative energy functional $\mathcal{E}([\nu,\mathcal{D}] \mid (r,\mathbf{U}))$. |
| `RelativeEnergyIdentity.lean` | Space-time test-function expansion and algebraic rearrangement of the relative energy identity (Eq. (4.16)). |
| `RelativeEnergyInequality.lean` | Flux absorption, nonlocal alignment absorption, and the differential/integral relative energy inequality (Section 4.1). |
| `WeakStrongUniqueness.lean` | Gronwall closure, stability estimate (`weak_strong_uniqueness_estimate`), and **Theorem 2.2** (`weak_strong_uniqueness`: $\nu_{t,x} = \delta_{(r(t,x),\mathbf{U}(t,x))}$ a.e. and $\mathcal{D} = 0$ a.e.). |
| `NonlocalLimit.lean` | Uniform a priori bounds (Eqs. (3.1)–(3.4)), smooth Fourier-mode approximations on $\mathbb{T}^d$, and viscous vanishing estimates. |
| `ViscousTimeEqui.lean` | Lebesgue differentiation on $(0,T)$ and dual $C^\infty(\mathbb{T}^d)$ equicontinuity of viscous density and momentum slices. |
| `YoungCWeakLimit.lean` | Joint $C_w([0,T]; L^1(\mathbb{T}^d))$ + tight Young-measure subsequence extraction (`ViscousYoungCWeakLimit`) and moment integrability. |
| `RegFracKernel.lean` | Truncated fractional kernel $K_{\lambda,\eta}$, singularity tail control, and density-weighted Hölder estimates. |
| `NonlocalDissipationLSC.lean` | Lower semicontinuity of the singular nonlocal alignment dissipation functional (Eq. (3.18)). |
| `NonlocalMomentumLimit.lean` | Truncated-kernel weak convergence and singular tail vanishing for the nonlocal alignment force (Eqs. (3.7)–(3.17)). |
| `NonlocalAlignmentLimit.lean` | Binary-tensor density moment convergence and public nonlocal limit interface. |
| `DefectExtraction.lean` | Helly–Bray extraction of the total energy defect $D_{\mathrm{tot}}(t)$ and entrywise Reynolds-pressure defect measures on $C(\mathbb{T}^d)$. |
| `DefectDisintegration.lean` | Radon–Nikodym disintegration of the matrix-valued defect into $m_R(t,\cdot)\,\mu_m(t)$ (Eqs. (2.8), (3.18), (3.22)) and trace dominance $\mu_m(t)(\mathbb{T}^d) \le 2 d\,\mathcal{D}(t)$. |
| `VanishingViscosityPassage.lean` | Continuity equation limit passage (Eq. (2.7)) and smooth-spatial momentum limit passage. |
| `MomentumLimitPassage.lean` | Uniform $C^1([0,T]\times\mathbb{T}^d)$ approximation and full momentum equation limit passage (Eq. (2.9)). |
| `WeakDMVConvergence.lean` | Repaired tight weak DMV convergence (`exists_weakDissipativeMeasureValuedSol_of_tight`) and Note 3 vacuum-escape refutation (`erratum_remark_3_1_vacuum_escape_false`). |
| `VanishingViscosityLimit.lean` | Support lower bound (Eq. (3.26)), compatibility inequality (Eq. (3.24)), and **Theorem 2.1** (`exists_dissipativeMeasureValuedSol`). |
