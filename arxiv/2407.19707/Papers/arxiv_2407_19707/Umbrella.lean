module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Luthfi Shahab, Hadi Susanto,
   "Neural networks for bifurcation and linear stability analysis of steady states in partial
   differential equations", arXiv:2407.19707, https://arxiv.org/abs/2407.19707. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19707.Asymptotics
public import Papers.arxiv_2407_19707.Burgers
public import Papers.arxiv_2407_19707.BurgersAsymptotics
public import Papers.arxiv_2407_19707.FiniteDifference
public import Papers.arxiv_2407_19707.NeuralNetworks
public import Papers.arxiv_2407_19707.SteadyStates

/-!
# Neural Networks for Bifurcation and Linear Stability Analysis of Steady States in PDEs

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
analytical, numerical-discretization, neural-network, and perturbative stability results in
Muhammad Luthfi Shahab and Hadi Susanto, *Neural networks for bifurcation and linear stability
analysis of steady states in partial differential equations* (`arXiv:2407.19707`, 2025).

## Scope

* **Formalized under standard Lean axioms**:
  * Section 2 (`SteadyStates.lean`, `Burgers.lean`): 1D and $d$-dimensional Bratu equations, 1D
    analytic family, rational bounds and analytic-family multiplicity around $C^* \approx 3.5138$,
    1D viscous Burgers equations with Dirichlet and mixed Neumann–Dirichlet boundary conditions,
    turning-point correspondence and analytic-family multiplicity, linearized PDE variations,
    exponential-mode reduction, and Rayleigh quotients.
  * Section 3 (`FiniteDifference.lean`): uniform-grid centered finite difference stencils, 1D/2D
    Bratu discrete systems, exact Fréchet Jacobians and unknown counts (`99`, `9801`), 1D viscous
    Burgers discretizations with Dirichlet and forward-difference mixed boundary conditions, and
    $O(h^2)$ / $O(h)$ truncation consistency bounds.
  * Section 4 (`NeuralNetworks.lean`): feedforward `C^∞` smoothness (`tanh`, `sigmoid`, Gaussian),
    two-hidden-layer realization, uniform-hidden-layer parameter count `(p + 1) q + (l - 1)(q + 1) q
    + (q + 1)` with Section 5 architecture counts (`46`, `151`, `1341`), NN1 collocation loss,
    exact sinusoidal/polynomial Dirichlet boundary-enforcing multipliers, NN2 pseudo-arclength
    continuation system/loss, NN3 Rayleigh quotient composite trapezoidal convergence ($O(h^2)$)
    and loss, and Sturm–Liouville nodeless ground-state maximality.
  * Appendix A (`Asymptotics.lean`, `BurgersAsymptotics.lean`): 1D Bratu and 1D mixed-BC viscous
    Burgers asymptotic eigenvalue expansions through second order ($O(\omega^6)$ and $O(c^3)$
    residual bounds), Burgers viscosity scaling symmetry, refutation of the finite two-mode
    ansatz claimed for `w_2` in `\label{l21}`, and the repaired polynomial-trigonometric `w_2`.
* **Out of scope**: global uniqueness/non-existence among arbitrary $C^2$ 1D BVP solutions
  outside the closed-form analytic families, MATLAB R2022b / `fsolve` Levenberg–Marquardt
  optimization runs, runtime timings, empirical MSE tables/plots in Section 5, and unproved
  empirical 2D Bratu multiplicity / critical-parameter claims ($C^* \approx 6.808124423$).

## Main declarations

* `Papers.arxiv_2407_19707.bratuAsympC_eq_bratuParamCurve`,
  `Papers.arxiv_2407_19707.bratuAsympU_eq_bratuAnalyticSol1D`,
  `Papers.arxiv_2407_19707.bratuAsymp_eigenResidual1D_bound`: direct bridges identifying the
  asymptotic Bratu definitions with `SteadyStates` definitions and `bratuEigenResidual1D`.
* `Papers.arxiv_2407_19707.burgersAsympSteady_eq_burgersAnalyticSolMixed`,
  `Papers.arxiv_2407_19707.burgersAsymp_eigenResidual_bound`,
  `Papers.arxiv_2407_19707.bratuRayleighQuotient1D_eq_nn3RayleighExact1D`: direct bridges
  identifying the asymptotic Burgers definitions with `Burgers` definitions and connecting the 1D
  Rayleigh quotients across `SteadyStates`, `Burgers`, and `NeuralNetworks`.

## Source correspondence

* `main.tex` (`arXiv:2407.19707`):
  * Section 2: `Papers.arxiv_2407_19707.SteadyStates`,
    `Papers.arxiv_2407_19707.Burgers`.
  * Section 3: `Papers.arxiv_2407_19707.FiniteDifference`.
  * Section 4 & Section 5 architecture counts:
    `Papers.arxiv_2407_19707.NeuralNetworks`.
  * Appendix A: `Papers.arxiv_2407_19707.Asymptotics`,
    `Papers.arxiv_2407_19707.BurgersAsymptotics`.

## Formalization Notes

* In Appendix A, the two-mode ansatz
  $\sum_{j=1}^2 (K_j \sin((2j-1)\pi x/2) + L_j \cos((2j-1)\pi x/2))$ cannot solve the
  inhomogeneous second-order Burgers ODE $\mathcal{L} w_2 = f_2$. See
  `README.md#formalization-notes` and `not_exists_burgersAsympW2_twoMode` / `burgersAsympW2`.
-/

@[expose] public section

namespace Papers.arxiv_2407_19707

/-- Identity between the asymptotic Bratu parameter map `bratuAsympC` and `bratuParamCurve`. -/
theorem bratuAsympC_eq_bratuParamCurve : bratuAsympC = bratuParamCurve := by
  ext ω
  rw [bratuAsympC_def, bratuParamCurve_apply]

/-- Identity between the asymptotic Bratu steady state `bratuAsympU` and `bratuAnalyticSol1D`. -/
theorem bratuAsympU_eq_bratuAnalyticSol1D : bratuAsympU = bratuAnalyticSol1D := by
  ext ω x
  rw [bratuAsympU_def, bratuAnalyticSol1D_apply]

/-- Identity between the zeroth-order Bratu operator residual and `bratuAsympRhs0 = 0`. -/
theorem bratuAsympW0_op_eq_rhs0 (x : ℝ) : bratuAsympOp bratuAsympW0 x = bratuAsympRhs0 x :=
  bratuAsympW0_op_eq x

/-- The three-term 1D Bratu asymptotic expansion achieves the $O(\omega^6)$ residual bound for
`bratuEigenResidual1D` evaluated at the exact steady state `bratuAnalyticSol1D ω` and parameter
`bratuParamCurve ω`. -/
theorem bratuAsymp_eigenResidual1D_bound :
    ∃ C₀ ≥ 0, ∀ ω, |ω| ≤ 1 → ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |bratuEigenResidual1D (bratuParamCurve ω) (bratuAnalyticSol1D ω) (bratuAsympApproxW ω)
          (bratuAsympApproxLam ω) x| ≤
        C₀ * |ω| ^ 6 := by
  simpa only [← bratuAsympC_eq_bratuParamCurve, ← bratuAsympU_eq_bratuAnalyticSol1D,
    bratuEigenResidual1D_apply] using bratuAsymp_residual_bound

/-- Identity between the unit-viscosity Burgers steady-state profile `burgersAsympSteady` and
`burgersAnalyticSolMixed 1`. -/
theorem burgersAsympSteady_eq_burgersAnalyticSolMixed :
    burgersAsympSteady = burgersAnalyticSolMixed 1 := by
  ext c x
  rw [burgersAsympSteady_def, burgersAnalyticSolMixed_apply, mul_one]

/-- Identity between the zeroth-order Burgers operator residual and `burgersAsympRhs0 = 0`. -/
theorem burgersAsympW0_op_eq_rhs0 (x : ℝ) :
    burgersAsympOp burgersAsympW0 x = burgersAsympRhs0 x :=
  burgersAsympW0_op_eq x

/-- The three-term 1D Burgers asymptotic expansion achieves the $O(c^3)$ residual bound for
`burgersEigenResidual 1` evaluated at the exact mixed-BC steady state `burgersAnalyticSolMixed 1 c`.
-/
theorem burgersAsymp_eigenResidual_bound :
    ∃ C₁ ≥ 0, ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |burgersEigenResidual 1 (burgersAnalyticSolMixed 1 c) (burgersAsympApproxW c)
          (burgersAsympApproxLam c) x| ≤
        C₁ * c ^ 3 := by
  simpa only [← burgersAsympSteady_eq_burgersAnalyticSolMixed, burgersEigenResidual_apply,
    one_mul] using burgersAsymp_residual_bound

/-- The 1D Bratu Rayleigh quotient coincides with `nn3RayleighExact1D` for the Bratu linearized
spatial operator. -/
theorem bratuRayleighQuotient1D_eq_nn3RayleighExact1D (C : ℝ) (u v : ℝ → ℝ) :
    bratuRayleighQuotient1D C u v =
      nn3RayleighExact1D (fun w x ↦ deriv (deriv w) x + C * Real.exp (u x) * w x) v := by
  rw [bratuRayleighQuotient1D_def, nn3RayleighExact1D_def]
  have hden : (∫ x in (0 : ℝ)..1, v x ^ 2) = ∫ x in (0 : ℝ)..1, v x * v x :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hden]

/-- The 1D viscous Burgers Rayleigh quotient coincides with `nn3RayleighExact1D` for the Burgers
linearized spatial operator. -/
theorem burgersRayleighQuotient_eq_nn3RayleighExact1D (ν : ℝ) (u v : ℝ → ℝ) :
    burgersRayleighQuotient ν u v =
      nn3RayleighExact1D (fun w x ↦ ν * deriv (deriv w) x - u x * deriv w x - deriv u x * w x) v :=
  by
  rw [burgersRayleighQuotient_def, nn3RayleighExact1D_def]
  have hden : (∫ x in (0 : ℝ)..1, v x ^ 2) = ∫ x in (0 : ℝ)..1, v x * v x :=
    intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hden]

end Papers.arxiv_2407_19707
