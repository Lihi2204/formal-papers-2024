# Conceptual Problems in Quantum Squeezing (`arXiv:2406.06529v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bogdan Mielnik and Jesús Fuentes, *Conceptual Problems in Quantum Squeezing* (`arXiv:2406.06529v1`), inside `namespace Papers.arxiv_2406_06529`.

## Formalization Notes

The notes below record four statement discrepancies identified in the compiled source manuscript `manuscript.tex` of Bogdan Mielnik and Jesús Fuentes, *Conceptual Problems in Quantum Squeezing* (`arXiv:2406.06529v1`), together with the corresponding Lean 4 counterexamples and amended theorems in `namespace Papers.arxiv_2406_06529` (all verified under standard Lean axioms).

---

### 1. Section 3 (`\label{sec:optics}`, `manuscript.tex:123, 127`) — Floquet Angle Range in Class I and Eigenvalue Sign in Class III

#### Source text (`arXiv:2406.06529v1`)
- **Item `I` (`manuscript.tex:123`)**: For a periodic potential $\beta(\mathrm{T} + \tau) = \beta(\tau)$ with monodromy trace $\Gamma = \mathrm{Tr}\, u(\mathrm{T} + \tau_0, \tau_0)$ satisfying $|\Gamma| < 2$, the monodromy matrix is stated to have eigenvalues $e^{i\sigma}$ and $e^{-i\sigma}$ with $\sigma \in \mathbb{R}$, $0 < \sigma < \frac{\pi}{2}$.
- **Item `III` (`manuscript.tex:127`)**: When $|\Gamma| > 2$, each single-period evolution matrix is stated to have real eigenvalues $\lambda^+ = e^\sigma$ and $\lambda^- = e^{-\sigma}$.

#### Note
1. **Class I angle range**: Since $\det u(\mathrm{T} + \tau_0, \tau_0) = 1$, the characteristic polynomial is $\lambda^2 - \Gamma \lambda + 1 = 0$, so $e^{i\sigma} + e^{-i\sigma} = 2\cos\sigma = \Gamma$. As $\Gamma$ varies over $(-2, 2)$, $\sigma = \arccos(\Gamma/2)$ ranges over $(0, \pi)$ rather than $(0, \pi/2)$: in particular $\sigma = \pi/2$ when $\Gamma = 0$, and $\sigma \in (\pi/2, \pi)$ whenever $-2 < \Gamma < 0$.
2. **Class III eigenvalue sign**: When $|\Gamma| > 2$, the roots of $\lambda^2 - \Gamma \lambda + 1 = 0$ satisfy $\lambda^+ + \lambda^- = \Gamma$ and $\lambda^+ \lambda^- = 1$. For $\Gamma > 2$, both eigenvalues are positive ($e^{\pm\sigma} > 0$), whereas for $\Gamma < -2$, both eigenvalues are strictly negative ($\lambda^\pm = -e^{\pm\sigma} < 0$, i.e. $\mathrm{sgn}(\Gamma)\, e^{\pm\sigma}$ with $\sigma = \mathrm{arccosh}(|\Gamma|/2) > 0$).

#### Counterexamples and amended statements in Lean
- **Class I counterexamples**:
  - `Papers.arxiv_2406_06529.erratum2a_classI_pi_div_two` (`ErrataRegularityAndFloquet.lean`): constant unit harmonic potential $\beta \equiv 1$ on period $\mathrm{T} = \pi/2$ has $\Gamma = 0$ ($|\Gamma| < 2$) and monodromy eigenvalues $\pm i = e^{\pm i\pi/2}$, admitting no eigenvector with eigenvalue $e^{i\sigma}$ for any $\sigma \in (0, \pi/2)$.
  - `Papers.arxiv_2406_06529.erratum2a_classI_three_pi_div_four` (`ErrataRegularityAndFloquet.lean`): $\beta \equiv 1$ on period $\mathrm{T} = 3\pi/4$ has $\Gamma = -\sqrt{2} \in (-2, 0)$ and eigenvalues $e^{\pm i 3\pi/4}$.
- **Class III negative-branch counterexample**:
  - `Papers.arxiv_2406_06529.erratum2b_classIII_negative_eigenvalues` (`ErrataRegularityAndFloquet.lean`): the smooth $\pi$-periodic Hill potential `negClassIIIPotential` realizes $\Gamma = -2\cosh\pi < -2$ ($|\Gamma| > 2$) with strictly negative monodromy eigenvalues $-e^{-\pi} < 0$ and $-e^\pi < 0$ (contrasted with `classIII_pos_const_neg_one` on the $\Gamma > 2$ branch).
- **Amended statements**: `Papers.arxiv_2406_06529.classI_eigenvalues_and_eigenvectors` (with `floquetAngle Γ ∈ Set.Ioo 0 Real.pi`) and `Papers.arxiv_2406_06529.classIII_eigenvalue_identities`, `classIII_eigenvalues_and_eigenvectors`, and `classIII_iterated_periods_and_exp_growth` (incorporating `floquetHyperbolicSign Γ = ±1`), together with `classIII_lct_squeezing` (scaling the canonical row-eigenvector observables for any real monodromy eigenvalue `μ : ℝ`, covering both signs `± exp(±σ)`) in `FloquetClassification.lean`.

---

### 2. Section 4 (`\label{sec:mathieu}`, `manuscript.tex:163` vs `\eqref{eq:10}`) — Inline Physical Period Factor `(2π)²`

#### Source text (`arXiv:2406.06529v1`)
In `manuscript.tex:163`, for dimensionless time $\tau = \omega t$ and oscillating trap voltage $\Phi(t) = \Phi_0 + \Phi_1 \cos(\omega t)$ of physical period $\mathrm{T} = 2\pi/\omega$ (`manuscript.tex:169`), the inline prose writes $\beta(\tau) = e\Phi(t)\mathrm{T}^2/(r_0^2 m) = \beta_0 + 2\beta_1\cos\tau$, immediately followed by displayed Eq. (4) (`\eqref{eq:10}`, `manuscript.tex:166`):
$$\frac{e\Phi_0}{\omega^2 r_0^2 m} = \beta_0, \qquad \frac{e\Phi_1}{\omega^2 r_0^2 m} = 2\beta_1.$$

#### Note
Under $t = \tau/\omega$ and $\mathrm{T} = 2\pi/\omega$, one has $1/\omega^2 = (\mathrm{T}/(2\pi))^2$, so the inline expression $e\Phi(t)\mathrm{T}^2/(r_0^2 m)$ equals $(2\pi)^2(\beta_0 + 2\beta_1\cos\tau)$ rather than $\beta_0 + 2\beta_1\cos\tau$, whereas displayed Eq. `\eqref{eq:10}` (and the subsequent numerical voltage estimates at lines 169–172) uses the exact $1/\omega^2 = (\mathrm{T}/(2\pi))^2$ scaling.

#### Counterexample and amended statements in Lean
- **Counterexample & scaling identity**: `Papers.arxiv_2406_06529.erratum3a_physical_scaling_period_mismatch` (`ErrataRegularityAndFloquet.lean`).
- **Amended physical-unit equivalence (following `\eqref{eq:10}`)**: `Papers.arxiv_2406_06529.physicalPaulPotential`, `physicalPaulODE_iff_paulODE`, `physicalPaul_secondDeriv_iff`, `physicalPaul_propagator_eq`, and `physicalPaul_tenfold_voltage_scaling` (`PaulTrapSqueezing.lean`).

---

### 3. Section 4 (`\label{sec:mathieu}`, `manuscript.tex:158` and `\eqref{eq:9}`) — Rational Parameter Approximation `(4π / 13, 11π / 41)` for `u_s`

#### Source text (`arXiv:2406.06529v1`)
Equation (3) (`\eqref{eq:9}`, `manuscript.tex:148–155`) displays four numerical Paul-trap evolution matrices $u = u(5\pi/2, \pi/2)$ for $\beta(\tau) = \beta_0 + 2\beta_1\cos\tau$, concluding with the pure coordinate-squeezing matrix $u_s = \mathrm{diag}(0.227, 4.394)$, and the unnumbered display at `manuscript.tex:158` reports the corresponding amplitude pair $(\beta_0, \beta_1) = (4\pi/13, 11\pi/41)$.

#### Note
Because the unstable Paul-trap propagator over $[\pi/2, 5\pi/2]$ is exponentially sensitive to $(\beta_0, \beta_1)$, the two-digit rational multiple-of-$\pi$ rounding $(4\pi/13, 11\pi/41)$ does not lie on the intersection of the off-diagonal vanishing curves $u_{12} = 0$ and $u_{21} = 0$: integrating $d u / d\tau = \Lambda(\tau) u$ at $(\beta_0, \beta_1) = (4\pi/13, 11\pi/41)$ yields $u_{11} < -1/4$, $u_{12} < -9/5$, $u_{21} > 19/20$, and $u_{22} > 79/20$.

#### Certified enclosure and structural theorems in Lean
- **Certified ODE interval disproof**: `Papers.arxiv_2406_06529.erratum3b_paul_eq9_parameter_discrepancy` (`ErrataPaulTrapBounds.lean`) establishes rigorous degree-10 Taylor + energy-Grönwall bounds on `paulPropagator (4 * Real.pi / 13) (11 * Real.pi / 41)`, proving non-membership in `paulUpperOffDiagZeroSet`, `paulLowerOffDiagZeroSet`, and `paulPureSqueezingSet` as well as `U ≠ Matrix.diagonal ![227 / 1000, 4394 / 1000]`.
- **Exact curve and intersection theorems**: `Papers.arxiv_2406_06529.paulUpperOffDiagZero_shear_and_heisenberg` and `Papers.arxiv_2406_06529.paulPureSqueezing_lct_and_inverted_squeezing` (`PaulTrapSqueezing.lean`) formalize the exact lower-triangular shear and pure/inverted quantum squeezing properties at all points of `paulUpperOffDiagZeroSet` and `paulPureSqueezingSet`.

---

### 4. Section 6 (`\label{sec:soft}`, Lemma 2, `manuscript.tex:240–245`) — Regularity Across Simple Zeros and Vanishing of `\beta'(\tau)`

#### Source text (`arXiv:2406.06529v1`)
Lemma 2 (`manuscript.tex:240–251`) considers the inverse Hill potential
$$\beta(\tau) = -\frac{\theta''(\tau)}{2\theta(\tau)} + \frac{[\theta'(\tau)/2]^2 - 1}{\theta(\tau)^2}$$
(`manuscript.tex:234`, Eq. (13) / `\eqref{beta}`) on $[-T, T]$ for a continuous, at least three times differentiable function $\theta$, stating that the listed conditions ensure both continuity and differentiability of $\beta$, with item `i.` requiring $\theta'(\tau) = \pm 2$ whenever $\theta(\tau) = 0$ and item `ii.` asserting that $\theta'''(\tau) = 0 \implies \beta'(\tau) = 0$.

#### Note
1. **`C³` continuity versus `C⁴` differentiability at simple zeros**: Since $\theta$ enters the denominator of `\eqref{beta}` to second order, cancelling the removable singularity at a simple zero $\theta(\tau_0) = 0$ with $\theta'(\tau_0) = \pm 2$ consumes three derivatives of $\theta$ to yield continuity ($\lim_{\tau \to \tau_0,\, \tau \neq \tau_0} \beta(\tau) = -\theta'''(\tau_0)/(4\theta'(\tau_0))$) and requires $C^4$ regularity at $\tau_0$ to ensure differentiability of the regularized potential $\beta$, with $\beta'(\tau_0) = (-\theta'(\tau_0)\theta^{(4)}(\tau_0) + \theta''(\tau_0)\theta'''(\tau_0))/24$. A globally $C^3$ odd trajectory $\theta$ with $\theta'(0) = 2$ can generate a globally continuous even potential $\beta$ that fails to be differentiable at $\tau = 0$.
2. **Item `ii.` (`\theta'''(\tau) = 0 \implies \beta'(\tau) = 0`)**: Differentiating $\theta^2 \beta = -\frac{1}{2}\theta\theta'' + \frac{1}{4}(\theta')^2 - 1$ wherever $\theta(\tau) \neq 0$ yields the identity
   $$\theta(\tau)\beta'(\tau) + 2\theta'(\tau)\beta(\tau) = -\frac{1}{2}\theta'''(\tau).$$
   Consequently, at a point where $\theta(\tau) \neq 0$ and $\theta'''(\tau) = 0$, one has $\beta'(\tau) = -2\theta'(\tau)\beta(\tau)/\theta(\tau)$, which vanishes if and only if $\theta'(\tau) = 0$ or $\beta(\tau) = 0$. Even at a simple zero $\theta(\tau_0) = 0$ with $\theta'''(\tau_0) = 0$, $\beta'(\tau_0) = -\theta'(\tau_0)\theta^{(4)}(\tau_0)/24$ vanishes automatically when $\theta$ is odd and $C^4$, but need not vanish when $\theta$ is not odd about $\tau_0$.

#### Counterexamples and amended statements in Lean
- **`C³` non-differentiability counterexample**: `Papers.arxiv_2406_06529.erratum1d_c3_continuous_not_differentiable` (`ErrataRegularityAndFloquet.lean`, using `ODE.inverseHillC3SharpGlobalWitness` and `ODE.inverseHillC3SharpWitness`).
- **Item `ii.` counterexamples**:
  - `Papers.arxiv_2406_06529.erratum1a_smooth_even_one` (`ErrataRegularityAndFloquet.lean`): globally $C^\infty$ odd polynomial $\theta(\tau) = 2\tau - \tau^3/6 + \tau^5/60$ (`ODE.inverseHillPolyWitnessB`) inducing a globally $C^\infty$ even potential $\beta$ with $\theta(1) \neq 0$ and $\theta'''(1) = 0$, yet $\beta'(1) \neq 0$.
  - `Papers.arxiv_2406_06529.erratum1b_smooth_even_sqrt_two` and `lemma2_part_ii_false_even_smooth` (`ErrataRegularityAndFloquet.lean`): globally $C^\infty$ odd polynomial $\theta(\tau) = 2\tau - \tau^3/6 + \tau^5/120$ at $\tau = \sqrt{2}$.
  - `Papers.arxiv_2406_06529.erratum1c_zero_point_nonOdd` (`ErrataRegularityAndFloquet.lean`): non-odd $C^\infty$ trajectory $\theta(\tau) = 2\tau + \tau^4$ on $[-1, 1]$ with $\theta(0) = 0$, $\theta'(0) = 2$, and $\theta'''(0) = 0$, yet $\beta'(0) = -2 \neq 0$ (contrasted with `odd_c4_deriv_regularizedInverseHillPotential_zero`).
- **Amended statements**: `Papers.arxiv_2406_06529.inverseHill_slope_at_zero_of_continuousAt`, `inverseHill_conservation_law`, `deriv_regularizedInverseHillPotential_eq_zero_iff`, `hasDerivAt_regularizedInverseHillPotential_at_zero`, and `symmetricHill_squeezedFourier_at_critical_of_potential` (`SqueezedFourierAndToeplitz.lean`), together with `Papers.arxiv_2406_06529.lemma2_c4_differentiable_and_repaired_ii` (`ErrataRegularityAndFloquet.lean`).

## Source & Attribution

- **Title**: *Conceptual Problems in Quantum Squeezing*
- **Author(s)**: Bogdan Mielnik, Jesús Fuentes
- **Copyright**: Copyright © 2024 Bogdan Mielnik, Jesús Fuentes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.06529 (`arXiv:2406.06529v1`); arXiv quant-ph (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized version**: `arXiv:2406.06529v1` (`manuscript.tex` and Figure 1 `maps.pdf`).
- **Mathematical scope**: Covers all mathematical definitions, differential and matrix identities, classification statements, lemmas, and smooth quantum-control constructions across Sections 2–6 of `arXiv:2406.06529v1`, together with amended statements and concrete counterexamples for four compiled statement discrepancies documented in `## Formalization Notes`.
- **Non-theorematic prose**: Section 1 is a qualitative historical overview of quantum control and demolition-free measurement, and Section 7 (`\label{sec:imperfections}`, including the rotating-cylinder magnetostatic estimate `\eqref{eq:28}`) discusses experimental apparatus geometry, current propagation, synchronization, and unmodeled perturbations without stating mathematical theorems; both are outside formal theorem scope.

## Canonical Mathematical Carriers

Every definition and theorem is stated on shared canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- **Quantum observables & metaplectic representation**: Unbounded self-adjoint position and momentum operators `MeasureTheory.positionOp` and `MeasureTheory.momentumOp` on `Lp ℂ 2 (volume : Measure ℝ)` with Schwartz core `𝓢(ℝ, ℂ)`, Hermite-basis irreducibility (`MeasureTheory.exists_eq_exp_I_mul_of_heisenberg_eq`), and the unitary linear canonical transform `MeasureTheory.lct1DLIE : SL(2, ℝ) → (Lp ℂ 2 →ₗᵢ⋆[ℂ] Lp ℂ 2)` (`PaperLib.Analysis.UnboundedOperator.HeisenbergAlgebra`, `PaperLib.Analysis.LinearCanonicalTransform.OneDim`).
- **Quantum states**: Trace-class operators `TauCeti.TraceClassEnd (Lp ℂ 2)` and mixed/pure density operators `TauCeti.IsDensityState` evolved by `TauCeti.unitaryConjCLM` (`PaperLib.Analysis.OperatorIdeal.LindbladSemigroup.CompletelyPositive`).
- **Hill propagators, Floquet theory & Toeplitz inverse problem**: Companion generator `Matrix.hillCompanionMatrix`, two-parameter linear propagator `TauCeti.linearPropagator`, periodic monodromy `TauCeti.monodromyOp`, Hill discriminant `TauCeti.hillDiscriminant`, `2 × 2` Toeplitz predicate `Matrix.IsToeplitz`, and symmetric-interval inverse Hill potential `ODE.regularizedInverseHillPotential` (`PaperLib.Analysis.ODE.Floquet`, `PaperLib.Analysis.Toeplitz.Basic`, `PaperLib.Analysis.ODE.InverseHill`, `PaperLib.Analysis.ODE.InverseHillRegularity`, `PaperLib.Analysis.ODE.InverseHillReconstruction`).

## Module Map & Source Correspondence

| Module | Source section (`manuscript.tex`) | Principal formalized content |
|:--- |:--- |:--- |
| `Papers/arxiv_2406_06529/EvolutionDuality.lean` | Section 2 (`\label{sec:duality}`, Eqs. `\eqref{eq:2}`–`\eqref{eq:3}`, Lemma 1) | Symplectic propagator `hillEvolutionMatrix` / `hillEvolutionSL2`, classical trajectory correspondence `eq_hillEvolutionMatrix_mulVec`, Heisenberg covariance `lct1DLIE_hillEvolution_symm_positionOp_toLp` / `lct1DLIE_hillEvolution_symm_momentumOp_toLp`, Lemma 1 phase uniqueness `exists_eq_exp_I_mul_of_heisenberg_eq` and `exists_eq_exp_I_mul_lct1DLIE_hillEvolution`, and density-state equivalence `unitaryConjCLM_eq_on_densityStates_iff`. |
| `Papers/arxiv_2406_06529/FloquetClassification.lean` | Section 3 & Section 4 (`manuscript.tex:142`) | Periodic monodromy `hillMonodromy`, trace invariance `trace_hillMonodromy_eq`, Floquet trichotomy `FloquetRegime` (`classI_eigenvalues_and_eigenvectors`, `classI_ladder_conjugation`, `classII_eigenvalue`, `classII_periodic_iff`, `classII_antiperiodic_iff`, `classIII_eigenvalues_and_eigenvectors`, `classIII_iterated_periods_and_exp_growth`, `classIII_lct_squeezing`), and symmetric-interval Toeplitz obstruction `isToeplitz_linearPropagator_of_symm` / `symmetric_interval_no_pure_squeezing`. |
| `Papers/arxiv_2406_06529/PaulTrapSqueezing.lean` | Section 4 (`\label{sec:mathieu}`, Figure 1 `maps.pdf`, Eqs. `\eqref{eq:9}`–`\eqref{eq:10}`) | Dimensionless Paul-trap potential `paulPotential` on `[π/2, 5π/2]`, Strutt stability/threshold/squeezing sets (`strutt_floquetRegime_iff`), off-diagonal vanishing loci `paulUpperOffDiagZeroSet` (`u_{12} = 0`, red curve) and `paulLowerOffDiagZeroSet` (`u_{21} = 0`, blue curve), lower-triangular shear squeezing `paulUpperOffDiagZero_shear_and_heisenberg`, pure and inverted squeezing `paulPureSqueezing_lct_and_inverted_squeezing`, and physical voltage scaling `physicalPaulODE_iff_paulODE` / `physicalPaul_tenfold_voltage_scaling`. |
| `Papers/arxiv_2406_06529/SqueezedFourierAndToeplitz.lean` | Section 5 (`\label{sec:fourier}`, Eqs. `\eqref{sprot}`–`\eqref{squeeze}`) & Section 6 (`\label{sec:soft}`, Eqs. `\eqref{eq:12}`–`\eqref{beta}`, Lemma 2) | Constant-stiffness oscillator rotations `linearPropagator_const_hillCompanion`, squeezed Fourier gates `squeezedFourierMatrix` and two-step composition `harmonicRotationMatrix_squeezed_mul` / `twoStep_constantHill_leftOrderedProd`, palindromic Toeplitz products `isToeplitz_and_det_palindromicProd`, symmetric-interval anti-commutator ODE `symmetricHill_antiComm_ode` and inverse Hill reconstruction `symmetricHill_inverse_hill_potential` / `symmetricHill_forward_from_inverse`, Lemma 2 (`inverseHill_slope_at_zero_of_continuousAt`, `inverseHill_conservation_law`, `symmetricHill_squeezedFourier_at_critical_of_potential`), and smooth two-pulse pure quantum squeezing `softSqueezePotential_quantum_squeezing`. |
| `Papers/arxiv_2406_06529/ErrataRegularityAndFloquet.lean` | Sections 3, 4 & 6 (`## Formalization Notes` Items 1, 2, 4) | Compiling counterexamples and adjusted formulations for Class I Floquet angles (`erratum2a_classI_pi_div_two`, `erratum2a_classI_three_pi_div_four`), Class III negative eigenvalues (`erratum2b_classIII_negative_eigenvalues`), inline physical period scaling (`erratum3a_physical_scaling_period_mismatch`), and Lemma 2 `C³` vs `C⁴` differentiability and `β'(τ)` vanishing (`erratum1a_smooth_even_one`, `erratum1d_c3_continuous_not_differentiable`, `lemma2_c4_differentiable_and_repaired_ii`). |
| `Papers/arxiv_2406_06529/ErrataPaulTrapBounds.lean` | Section 4 (`manuscript.tex:158`, `## Formalization Notes` Item 3) | Certified Taylor–Grönwall ODE enclosure `erratum3b_paul_eq9_parameter_discrepancy` proving that `paulPropagator (4π/13) (11π/41)` lies off both off-diagonal vanishing curves and does not equal `diag(0.227, 4.394)`. |
