# Classical Integrability in the Presence of a Cosmological Constant (`arXiv:2404.18247v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Classical integrability in the presence of a cosmological constant: analytic and machine learning results*
- **Author(s)**: Gabriel Lopes Cardoso, Damián Mayorga Peña, Suresh Nampuri
- **Copyright**: Copyright © 2024 Gabriel Lopes Cardoso, Damián Mayorga Peña, Suresh Nampuri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.18247 (`arXiv:2404.18247v3`); DOI: https://doi.org/10.1002/prop.202400267; Fortschr. Phys. 2025, 2400267
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization verifies all analytic definitions, derivations, Lax pair constructions, symplectic Hamilton–Lagrange reductions, asymptotic flat limits, and conserved-current theorems in `fortschr.tex` (`arXiv:2404.18247v3`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **2D Dimensional Reduction, Appendix A Variations, and Flat EOMs (Section 2, Appendix A)**: 2D Hodge star algebra (`lam^2 = 1`), Maurer–Cartan zero-curvature and variation identities, scalar target-space variation (`L₂ → ∇^μ(rhot A_μ) = rhot G`) and trace contraction, curved-2D metric variations (Appendix A) and specialization to flat-metric EOMs, independence of the `(v, v)` Einstein equation, 2D solvability and consistency identities, and reduction to the `rhot = h(ρ) g(v)` solution subspace with `V = 0` integration (`FieldEquations2D.lean`, `Subspace2D.lean`).
- **Breitenlohner–Maison and Modified Linear Systems (Section 3)**: spectral parameter `τ` curve derivatives, dual-coordinate Hodge star Cauchy–Riemann and harmonicity equations (`λ ∂_ρ² rhot₀ + ∂_v² rhot₀ = 0`), `V = 0` Breitenlohner–Maison Lax pair compatibility, `V ≠ 0` modified Lax pair compatibility retaining the exact `[A_ρ, Ω]` commutator residual, and `SL(2, ℝ)/SO(2)` coset realizations for `AdS₄`-Schwarzschild and `AdS₄` alongside their `Filter.Tendsto` `L → +∞` and `m → 0⁺` flat limits (`ModifiedBMSystem.lean`, `CosetExamples2D.lean`).
- **1D Effective Action, 4D–2D Bridge, and Canonical Integrability (Section 4)**: 4D-to-1D effective action reduction on `EuclideanSpace ℝ (Fin (2 + N))` via `TauCeti` Lagrangian action and Euler–Lagrange equations, equivalence with the 4D radial equations under `H_total = β`, full consistency bridge from the 4D equations to the 2D subspace equations, canonical diagonal Lax pairs and trace invariants, `V = 0` closed-form integration, conserved scalar currents `Π_I`, shifted/symplectic-pullback Poisson involution (`{Π_I, Π_J} = 0`), Minkowski and general asymptotic regularizations, and differential linear independence (`Reduction1D.lean`, `Integrability1D.lean`).
- **Analytic 1D Lax Pairs and Symplectic Models (Section 5, Section 6, Appendix B)**: `GL(n, ℝ)` and scaling gauge invariance of matrix Lax equations, parametric `2 × 2` Lax families (including Family I and Family II for general potentials), the no-scalar model (`3 × 3` Lax pair, differential independence of `(H, P_A)`, translation symmetry mapping `AdS₄` to `AdS₄`-Schwarzschild, and rescaled `4 × 4` decoupling for `h₀ = 0`), the one-scalar model (`(A, B, C)` reduction, conserved currents `J` and `Π`, `h₀ = 0` Liouville integrability and linear independence, and `{J_asymp, Π_reg} ≠ 0` non-commutativity on `Q₀ = h₁ = 0`), and the limiting cases `h₁ = 0` (`6 × 6` Lax pair), `h₀ = 0`, and `Q₀ = 0` with integral Poisson brackets and differential linear independence (`AnalyticLax1D.lean`, `OneScalarModel.lean`, `OneScalarLimits.lean`).

**Scope Boundaries**:
- **Empirical ML experiments (Sections 6–7, Appendix C)**: TensorFlow neural-network loss training runs and empirical Mathematica/TensorFlow polynomial regression weights are computational training experiments rather than mathematical theorems; the underlying mathematical Lax gauge-invariance statement (Eq. (132) in Section 6) is formalized in full in [`Papers/arxiv_2404_18247/AnalyticLax1D.lean`](Papers/arxiv_2404_18247/AnalyticLax1D.lean).
- **Source Discrepancies**: Four mathematical statement discrepancies in `arXiv:2404.18247v3` are documented with machine-checked counterexamples and sharp repairs in [Formalization Notes](#formalization-notes) and [`Papers/arxiv_2404_18247/Errata.lean`](Papers/arxiv_2404_18247/Errata.lean).

## Module Map

- [`Papers/arxiv_2404_18247.lean`](Papers/arxiv_2404_18247/) — Root module re-exporting all 11 submodules.
- [`Papers/arxiv_2404_18247/Defs.lean`](Papers/arxiv_2404_18247/Defs.lean) — Shared 2D Hodge star, curvature, flat and curved 2D field equation records, Breitenlohner–Maison spectral curve and differential operators, `SL(2, ℝ)/SO(2)` coset matrix, and 1D Lagrangians and Hamiltonians.
- [`Papers/arxiv_2404_18247/FieldEquations2D.lean`](Papers/arxiv_2404_18247/FieldEquations2D.lean) — 2D Hodge star, Maurer–Cartan identities, scalar contraction and Appendix A scalar/metric variations, curved-to-flat reduction, and flat EOM solvability (Section 2, Appendix A).
- [`Papers/arxiv_2404_18247/Subspace2D.lean`](Papers/arxiv_2404_18247/Subspace2D.lean) — Separated `rhot = h(ρ) g(v)` ansatz, `2Σ` integration, `V = 0` current `A_ρ = C / h`, and basis normalization/sign repair (Section 2.1, Note #1).
- [`Papers/arxiv_2404_18247/ModifiedBMSystem.lean`](Papers/arxiv_2404_18247/ModifiedBMSystem.lean) — Spectral curve PDE relations, dual-coordinate harmonicity, and `V = 0` / modified `V ≠ 0` BM Lax pairs (Sections 3.1–3.2, Note #2).
- [`Papers/arxiv_2404_18247/CosetExamples2D.lean`](Papers/arxiv_2404_18247/CosetExamples2D.lean) — `SL(2, ℝ)/SO(2)` `AdS₄`-Schwarzschild and `AdS₄` realizations and `Filter.Tendsto` `L → +∞` and `m → 0⁺` flat limits (Section 3.3).
- [`Papers/arxiv_2404_18247/Reduction1D.lean`](Papers/arxiv_2404_18247/Reduction1D.lean) — `N`-scalar 1D bulk Lagrangian, Euler–Lagrange and `H = β` equivalence, and 4D-to-2D subspace consistency bridge (Section 4).
- [`Papers/arxiv_2404_18247/Integrability1D.lean`](Papers/arxiv_2404_18247/Integrability1D.lean) — Canonical diagonal Lax pairs, `V = 0` integration, `Π_I` currents, shifted/pullback involution, Minkowski and general regularizations, and linear independence (Section 4).
- [`Papers/arxiv_2404_18247/AnalyticLax1D.lean`](Papers/arxiv_2404_18247/AnalyticLax1D.lean) — Lax gauge invariance (Section 6), parametric `2 × 2` Lax families (Appendix B), no-scalar `2 × 2`, `3 × 3`, and `4 × 4` Lax pairs, differential independence, and translation symmetry (Section 5.1, Appendix B).
- [`Papers/arxiv_2404_18247/OneScalarModel.lean`](Papers/arxiv_2404_18247/OneScalarModel.lean) — One-scalar `(A, B, C)` reduction, Legendre transform, Hamilton's equations, currents `J` and `Π`, `h₀ = 0` Liouville integrability, and `{J_asymp, Π_reg} ≠ 0` (Section 5.2).
- [`Papers/arxiv_2404_18247/OneScalarLimits.lean`](Papers/arxiv_2404_18247/OneScalarLimits.lean) — Appendix B limiting cases `h₁ = 0` (`6 × 6`), `h₀ = 0` (`J₂ = -P_C`), and `Q₀ = 0` (`J₃` factor `2`), including integral Poisson brackets and linear independence (Appendix B, Notes #3–#4).
- [`Papers/arxiv_2404_18247/Errata.lean`](Papers/arxiv_2404_18247/Errata.lean) — Machine-checked counterexamples for the four source statement discrepancies.
- [Formalization Notes](#formalization-notes) — Detailed documentation of source discrepancies and repairs.

## Formalization Notes

This section records mathematical statement discrepancies identified in
`arXiv:2404.18247v3` during formalization,
together with machine-checked counterexamples and repairs verified in
[`Papers/arxiv_2404_18247/Errata.lean`](Papers/arxiv_2404_18247/Errata.lean),
[`Papers/arxiv_2404_18247/Subspace2D.lean`](Papers/arxiv_2404_18247/Subspace2D.lean),
[`Papers/arxiv_2404_18247/ModifiedBMSystem.lean`](Papers/arxiv_2404_18247/ModifiedBMSystem.lean), and
[`Papers/arxiv_2404_18247/OneScalarLimits.lean`](Papers/arxiv_2404_18247/OneScalarLimits.lean).

### 1. Subspace Basis Normalization and Sign Error (Section 2.1, Eqs. (26)–(28))

- **Compiled source location**: Section 2.1, Eqs. (26)–(28).
- **Discrepancy**: For $\mathcal{V} = 0$, $\lambda, \alpha \in \{\pm 1\}$, Eq. (26) gives
  $$2(\partial_\rho h)^2 - 2\lambda\alpha h^2 - \frac{1}{4}\operatorname{Tr}(C^2) = 0$$
  for real solutions $h = a_1 h_1 + a_2 h_2$ of $\partial_\rho^2 h = \lambda\alpha h$ (Eq. (27)).
  1. The text immediately preceding Eq. (27) imposes the basis normalization $h_1^2 + \lambda\alpha h_2^2 = 1$. In fact, **no** pair of real $C^2$ solutions $(h_1, h_2)$ of $h_i'' = \lambda\alpha h_i$ can satisfy $h_1^2 + \lambda\alpha h_2^2 = 1$ on $\mathbb{R}$, both when $\lambda\alpha = +1$ (since $(h_1^2 + h_2^2)'' = 2((h_1')^2 + (h_2')^2 + h_1^2 + h_2^2) \ge 2 > 0$) and when $\lambda\alpha = -1$ (since every nonzero solution of $h_1'' = -h_1$ vanishes at some $\rho_0 \in \mathbb{R}$, yielding $-h_2(\rho_0)^2 \le 0 < 1$). For instance, the standard trigonometric basis $(\cos\rho, \sin\rho)$ satisfies $\cos^2\rho + \sin^2\rho = 1$ and fails $\cos^2\rho - \sin^2\rho = 1$ at $\rho = \pi/2$.
  2. With the corrected normalization $h_1^2 - \lambda\alpha h_2^2 = 1$, taking $(\cosh\rho, \sinh\rho)$ when $\lambda\alpha = +1$ yields
     $$2(\partial_\rho h)^2 - 2\lambda\alpha h^2 = 2(a_2^2 - a_1^2),$$
     with the opposite sign from $2(a_1^2 - \lambda\alpha a_2^2)$ in Eq. (28) (evaluating to $-2 \ne 2$ at $a_1 = 1, a_2 = 0$).
- **Counterexample & Repair**:
  - `erratum1_basis_impossible_pos` and `erratum1_basis_impossible_neg` in [`Errata.lean`](Papers/arxiv_2404_18247/Errata.lean) (together with `not_exists_real_basis_sum_sq_eq_one` in [`Subspace2D.lean`](Papers/arxiv_2404_18247/Subspace2D.lean)) rule out any real $C^2$ basis satisfying $h_1^2 + \lambda\alpha h_2^2 = 1$; `erratum1_cos_sin_counterexample` exhibits $(\cos, \sin)$ at $\rho = \pi/2$; and `erratum1_cosh_sinh_sign_counterexample` refutes Eq. (28) for $(\cosh, \sinh)$ at $(a_1, a_2) = (1, 0)$.
  - `subsol_basis_quadratic_of_sq_sub`, `subsol_trig_basis_trace_constraint`, and `subsol_hyperbolic_basis_trace_constraint` in [`Subspace2D.lean`](Papers/arxiv_2404_18247/Subspace2D.lean) establish the repaired identity under $h_1^2 - \lambda\alpha h_2^2 = 1$ ($2(a_1^2 + a_2^2)$ for $\lambda\alpha = -1$ and $2(a_2^2 - a_1^2)$ for $\lambda\alpha = +1$), while `subsol_basis_quadratic_of_sq_sub_swapped` and `subsol_hyperbolic_swapped_basis_trace_constraint` show that ordering the hyperbolic basis as $(h_1, h_2) = (\sinh, \cosh)$ ($h_2^2 - \lambda\alpha h_1^2 = 1$) recovers $2(a_1^2 - a_2^2)$.

### 2. Omitted `[A_ρ, Ω]` Commutator in Modified Breitenlohner–Maison Compatibility (Section 3.2, Eqs. (52)–(58))

- **Compiled source location**: Section 3.2, Eqs. (52)–(58).
- **Discrepancy**: For $\mathcal{L} = -\partial_v + \tau (\partial_\rho + A_\rho(\rho))$ and $\mathcal{M} = \lambda \partial_\rho + \tau \partial_v + \Omega(\rho)$ (Eq. (50)), $[\tau D_\rho, \Omega] X = \tau (\partial_\rho \Omega) X + \tau [A_\rho, \Omega] X$. Eqs. (52)–(53) omit the non-Abelian commutator term $\tau [A_\rho, \Omega] X$, leading in Eq. (57) to $\frac{\tau}{h_0}\partial_\rho[h_0(\Omega - \lambda A_\rho)] X = 0$ and concluding in Eq. (58) that $\Omega = \lambda (A_\rho - C / h_0)$ satisfies compatibility for an arbitrary constant matrix $C$. Whenever $[A_\rho, \Omega] \ne 0$ (equivalently $[A_\rho, C] \ne 0$), compatibility fails and no invertible $C^2$ eigenmatrix $X$ exists.
- **Counterexample & Repair**:
  - [`Errata.lean`](Papers/arxiv_2404_18247/Errata.lean) constructs an explicit symmetric `SL(2, ℝ)/SO(2)` coset matrix `M(ρ) = cosetMatrixSL2 1 ρ` (`det M = 1`, `M.IsSymm`, `A_ρ(ρ) = M(ρ)⁻¹ ∂_ρ M(ρ) = [[ρ, 1], [1 - ρ², -ρ]]`), constant traceless matrix `C = [[1, 0], [0, -1]]`, `h₀(ρ) = e^ρ`, `Ω(ρ) = A_ρ(ρ) - e^{-ρ} C` ($\lambda = 1$, satisfying Eq. (58) and $\partial_\rho[h_0(\Omega - \lambda A_\rho)] = 0$ identically by `erratum2_deriv_zero`), and spectral parameter $\tau$ built from harmonic dual coordinates `rhot₀(ρ, v) = e^ρ cos v`, `vt₀(ρ, v) = e^ρ sin v`. Evaluated at the interior point `(ρ, v) = (1, 0)` (`ρ = 1 > 0`, `rhot₀(1, 0) = e > 0`; standing assumptions verified in `erratum2_standing_assumptions`), `[A_ρ(1), Ω(1)] = [[0, 2 e⁻¹], [0, 0]] ≠ 0` (`erratum2_commutator_ne_zero`), `erratum2_printed_609_false` proves that `[ℒ, ℳ] 1` differs from printed Eq. (53) by `τ [A_ρ, Ω] ≠ 0`, and `erratum2_no_invertible_solution` proves no invertible $C^2$ eigenmatrix $X$ solves $\mathcal{L} X = \mathcal{M} X = 0$ in any neighborhood of `(1, 0)`.
  - [`ModifiedBMSystem.lean`](Papers/arxiv_2404_18247/ModifiedBMSystem.lean) establishes the exact compatibility equation retaining $\tau [A_\rho, \Omega] X$ (`modBmLaxCommutator_offShell`, `modBmLax_compatibility_exact`) and proves that $\partial_\rho[h_0(\Omega - \lambda A_\rho)] = 0$ holds on-shell if and only if $[A_\rho, \Omega] = 0$ (`modBmLax_deriv_zero_iff_commute`, `modBm_omega_eq_of_commute`).

### 3. Missing Factor `2` in `Q₀ = 0` Conserved Current `J₃` (Appendix B)

- **Compiled source location**: Appendix B ($Q_0 = 0$ limit).
- **Discrepancy**: From the $Q_0 = 0$ action in Appendix B,
  $$L_{Q_0=0} = \frac{1}{3}(\hat{\mathcal{A}}')^2 - \frac{1}{3}(\hat{\mathcal{B}}')^2 + (\phi')^2 - e^{-2\hat{\mathcal{B}}}\!\left(h_0 h_1 + \frac{1}{2}(h_0 e^\phi + h_1 e^{-\phi})^2\right),$$
  the canonical momentum is $P_{\hat{\mathcal{B}}} = -\frac{2}{3}\hat{\mathcal{B}}'$ (printed with a minor subscript typo $\mathcal{B}'$ in Appendix B) and Hamilton's equation is $P_{\hat{\mathcal{B}}}' = 2 e^{-2\hat{\mathcal{B}}} (h_0 h_1 + \frac{1}{2}(h_0 e^\phi + h_1 e^{-\phi})^2)$. The printed expression for $J_3$ omits the factor of $2$ in front of the integral.
- **Counterexample & Repair**:
  - `erratum3_trajectory_onShell` and `erratum3_current_counterexample` in [`Errata.lean`](Papers/arxiv_2404_18247/Errata.lean) instantiate the full Euler–Lagrange equations and zero-energy constraint $H_{Q_0=0} = 0$ for $(h_0, h_1) = (1, 1)$ on $(0, \infty)$ via $(\hat{\mathcal{A}}, \hat{\mathcal{B}}, \phi)(R) = (0, \log(3R), 0)$, proving that the printed `erratum3J3Paper` has derivative $1/(3R^2) \ne 0$ and `erratum3J3Paper 2 ≠ erratum3J3Paper 1`, whereas `oneScalarQ0ZeroJ3` (carrying the factor $2$) has derivative $0$ and is constant.
  - `oneScalarQ0Zero_erratum_witness` in [`OneScalarLimits.lean`](Papers/arxiv_2404_18247/OneScalarLimits.lean) gives a second global Hamiltonian witness for $(h_0, h_1) = (1, -1)$ on $\mathbb{R}$ via $\hat{\mathcal{B}}(R) = \log(\sqrt{3}\cosh R)$, and `oneScalarQ0Zero_currents` proves conservation of `oneScalarQ0ZeroJ3` for general $(h_0, h_1)$.

### 4. Sign Error in `h₀ = 0` Current Identification `J₂ = P_C` (Appendix B)

- **Compiled source location**: Appendix B ($h_0 = 0$ limit) and Section 5.2, Eqs. (117) and (119).
- **Discrepancy**: In the $h_0 = 0$ limit of Appendix B, the rescaled coordinates are $\mathcal{A} = U + \varphi$, $\tilde{\mathcal{B}} = U - \varphi$, $\psi$ with $dR = e^{-2\psi}\,dr$, giving $J_2 = \partial_R \tilde{\mathcal{B}} = e^{2\psi}(U' - \varphi')$. Meanwhile, the one-scalar `(A, B, C)` map in Section 5.2, Eq. (117), sets $A = e^{U+\varphi+\psi}$, $B = e^{-U-\varphi+\psi}$, $C = -U + \varphi + \psi$, whose canonical momentum in Eq. (119) is
  $$P_C = A B C' - \frac{1}{2}(AB)' = e^{2\psi}(-U' + \varphi' + \psi') - e^{2\psi}\psi' = e^{2\psi}(\varphi' - U') = -J_2.$$
  Appendix B states that "$J_2$ is precisely the current $P_C$", whereas $J_2 = -P_C$ identically across the entire configuration space.
- **Counterexample & Repair**:
  - `oneScalarH0ZeroJ2_eq_neg_PC` in [`OneScalarLimits.lean`](Papers/arxiv_2404_18247/OneScalarLimits.lean) proves the general identity $e^{2\psi}\,\partial_R \tilde{\mathcal{B}} = -P_C$ everywhere on `Config3 × Config3`.
  - `erratum4_trajectory_onShell` and `erratum4_J2_eq_neg_PC_counterexample` in [`Errata.lean`](Papers/arxiv_2404_18247/Errata.lean) exhibit an explicit global $H_{h_0=0} = 0$ on-shell trajectory for $(Q_0, h_0, h_1) = (0, 0, 1)$ on $(0, \infty)$ via $(\mathcal{A}, \tilde{\mathcal{B}}, \psi)(R) = (2R + L(R), R, R + L(R))$ with $L(R) = \log(\sqrt{3}/\sinh(\sqrt{3}R))$, proving pullback to positive $(A, B, C)$ coordinates solving $H_{ABC} = 0$ with $J_2 = 1$ and $P_C = -1$, so $J_2 = -P_C \ne P_C$.
