module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bahia Hadj Ali, Ania Adil, Fazia Bedouhene,
   "Modulating function-based fast convergent observer for the Coupled Tanks system",
   arXiv:2412.18471 (v1), https://arxiv.org/abs/2412.18471. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_18471.Observer

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Repaired Fast-Convergence Theorems and Joint Non-Vacuity Witnesses

This module completes the formalization of Section 3.2 of Bahia Hadj Ali, Ania Adil, and Fazia
Bedouhene, *"Modulating function-based fast convergent observer for the Coupled Tanks system"*
(`arXiv:2412.18471v1`), proving the repaired finite-time `κ`-fast and exact-fast convergence
theorems and intended-domain witnesses under standard Lean axioms.

## Main declarations

* **Transformed-coordinate growth and Lyapunov–Grönwall bound**:
  `IsTransformedDriftApproximation`, `isTransformedDriftApproximation_of_transformedDrift`,
  `isTransformedDriftApproximation_of_bounded`, `isTransformedDriftApproximation_zero`, and
  `transformedError_sq_le`.
* **Sharp finite-time bound `repairedKappa` and transformed-coordinate convergence**:
  `repairedKappa`, `repairedKappa_pos`, `norm_sub_observerStateEstimate_le_repairedKappa`,
  `kappaFastConvergence_transformed`, and `uniformKappaFastConvergence_transformed`.
* **Original-coordinate (`z`-space) convergence and exact-fast specialization**:
  `kappaFastConvergence_boundedDrift`, `postActivation_transformedError_sq_le`,
  `repairedPostActivationKappa`, `kappaFastConvergence_from_activation`,
  `kappaFastConvergence_from_activation_expModulating`,
  `exactFastConvergence_zero_init_matched`, and `exactFastConvergence_from_activation`.
* **Decay-rate comparison and joint intended-domain non-vacuity witness**:
  `literalLyapunovDecayRate_pos_not_implies_lyapunovDecayRate_pos` and
  `exists_fin_two_observer_witness`.

## Source correspondence

Corresponds to `moad.tex`, Section 3.2 (Theorem 1 and its proof):
* Transformed-error Grönwall inequality (`\|\tilde{e}(t)\|^2` bound in the proof of Theorem 1):
  `transformedError_sq_le`.
* Repaired Theorem 1 in transformed coordinates and initial-condition-independent uniform `κ`:
  `repairedKappa`, `kappaFastConvergence_transformed`, `uniformKappaFastConvergence_transformed`.
* Repaired Theorem 1 under Assumption 1(2) in `z`-coordinates:
  `kappaFastConvergence_boundedDrift`, `kappaFastConvergence_from_activation`,
  `kappaFastConvergence_from_activation_expModulating`.
* Exact-fast (`\kappa = 0`) specialization (Definition 1 and end of proof of Theorem 1):
  `exactFastConvergence_zero_init_matched`, `exactFastConvergence_from_activation`.

## Formalization Notes

* In Theorem 1 of `moad.tex`, the denominator of
  `(\gamma_f^2 + \gamma_g^2) / \lambda_{\max}(\mathcal{P})` omits the square on
  `\lambda_{\max}(\mathcal{P})` (`literalLyapunovDecayRate_pos_not_implies_lyapunovDecayRate_pos`).
* Theorem 1 states `\kappa` as the squared error bound (`\tau_{t_a} = \max \|T^{-1}\|` in the
  theorem vs `\max \|T^{-1}\|^2` in the proof) without taking the square root, and uses
  `1 - e^{-\varpi(t_a - t_0)}` in place of `1` as an upper bound for `1 - e^{-\varpi(t - t_0)}`
  when `t \ge t_a`; `repairedKappa` restores the square root and sharp upper bound.
* The `z`-coordinate Lipschitz constants `\gamma_f, \gamma_g` propagate to `\tilde{a}, \tilde{b}`
  on `[t_a, \infty)` via `\tau_{t_a} \gamma_f, \tau_{t_a} \gamma_g`
  (`kappaFastConvergence_from_activation`), or directly on `[t_0, \infty)` when
  `\gamma_f = \gamma_g = 0` (`kappaFastConvergence_boundedDrift`).
-/

public section

open Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2412_18471

/-! ### 1. Transformed-Coordinate Drift Growth and Lyapunov–Grönwall Error Bound -/

section TransformedErrorBound

/-- Two-point quadratic approximation condition between a plant nonlinearity
`f : EuclideanSpace ℝ (Fin n) → ℝ` and a transformed-coordinate observer drift map
`aTilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ`: `0 ≤ γ`, `0 ≤ δ`, and for all `t > t₀` and all
`z, ξ ∈ ℝⁿ`, `(f z - aTilde t ξ)^2 ≤ γ^2 * ‖T_n(μ(t)) z - ξ‖^2 + δ^2`. -/
def IsTransformedDriftApproximation (n : ℕ) (t₀ : ℝ) (μ : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (aTilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ δ : ℝ) : Prop :=
  0 ≤ γ ∧ 0 ≤ δ ∧
    ∀ t > t₀, ∀ z ξ : EuclideanSpace ℝ (Fin n),
      (f z - aTilde t ξ) ^ 2 ≤
        γ ^ 2 *
          ‖WithLp.toLp 2 (modulatingMatrix n (modulatingJet t₀ μ t) *ᵥ z.ofLp) - ξ‖ ^ 2 +
          δ ^ 2

/-- Definitional unfolding of `IsTransformedDriftApproximation`. -/
theorem isTransformedDriftApproximation_def (n : ℕ) (t₀ : ℝ) (μ : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (aTilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (γ δ : ℝ) :
    IsTransformedDriftApproximation n t₀ μ f aTilde γ δ =
      (0 ≤ γ ∧ 0 ≤ δ ∧
        ∀ t > t₀, ∀ z ξ : EuclideanSpace ℝ (Fin n),
          (f z - aTilde t ξ) ^ 2 ≤
            γ ^ 2 *
              ‖WithLp.toLp 2 (modulatingMatrix n (modulatingJet t₀ μ t) *ᵥ z.ofLp) - ξ‖ ^ 2 +
              δ ^ 2) := by rfl

/-- Characterization of `IsTransformedDriftApproximation`. -/
@[simp, grind =]
theorem isTransformedDriftApproximation_iff {n : ℕ} {t₀ : ℝ} {μ : ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {aTilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {γ δ : ℝ} :
    IsTransformedDriftApproximation n t₀ μ f aTilde γ δ ↔
      0 ≤ γ ∧ 0 ≤ δ ∧
        ∀ t > t₀, ∀ z ξ : EuclideanSpace ℝ (Fin n),
          (f z - aTilde t ξ) ^ 2 ≤
            γ ^ 2 *
              ‖WithLp.toLp 2 (modulatingMatrix n (modulatingJet t₀ μ t) *ᵥ z.ofLp) - ξ‖ ^ 2 +
              δ ^ 2 := by rfl

/-- When `transformedDrift n t₀ μ f t` satisfies `IsNonnegAffineBound` in `ξ` with constants
`(γ, δ)` for all `t > t₀`, it satisfies `IsTransformedDriftApproximation`. -/
theorem isTransformedDriftApproximation_of_transformedDrift {n : ℕ} (hn : 1 ≤ n)
    {t₀ : ℝ} {μ : ℝ → ℝ} {M : ℕ → ℝ} (hμ : IsModulatingFunction n t₀ μ M)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {γ δ : ℝ} (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hf : ∀ t > t₀, IsNonnegAffineBound (transformedDrift n t₀ μ f t) γ δ) :
    IsTransformedDriftApproximation n t₀ μ f (transformedDrift n t₀ μ f) γ δ := by
  refine ⟨hγ, hδ, fun t ht z ξ ↦ ?_⟩
  have hd0 : modulatingJet t₀ μ t 0 ≠ 0 := by
    rw [modulatingJet_zero]
    exact hμ.ne_zero ht
  have hunit : IsUnit (modulatingMatrix n (modulatingJet t₀ μ t)) :=
    (isUnit_modulatingMatrix_iff hn _).2 hd0
  have hdet : IsUnit (modulatingMatrix n (modulatingJet t₀ μ t)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hunit
  have hfz :
      f z =
        transformedDrift n t₀ μ f t
          (WithLp.toLp 2 (modulatingMatrix n (modulatingJet t₀ μ t) *ᵥ z.ofLp)) := by
    rw [transformedDrift_apply, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [hfz]
  exact (hf t ht).sq_sub_le _ ξ

/-- Any nonlinearity `f` with zero Lipschitz slope `IsNonnegAffineBound f 0 δ` induces
`IsTransformedDriftApproximation` with constants `(0, δ)` on `transformedDrift`. -/
theorem isTransformedDriftApproximation_of_bounded {n : ℕ} (t₀ : ℝ) (μ : ℝ → ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {δ : ℝ} (hf : IsNonnegAffineBound f 0 δ) :
    IsTransformedDriftApproximation n t₀ μ f (transformedDrift n t₀ μ f) 0 δ := by
  refine ⟨le_rfl, hf.2.1, fun t _ z ξ ↦ ?_⟩
  rw [transformedDrift_apply]
  have h :=
    hf.sq_sub_le z (WithLp.toLp 2 ((modulatingMatrix n (modulatingJet t₀ μ t))⁻¹ *ᵥ ξ.ofLp))
  simpa using h

/-- An unknown nonlinearity bounded uniformly by `|f z| ≤ δ` (`0 ≤ δ`) satisfies
`IsTransformedDriftApproximation` against the zero observer drift `aTilde = 0`. -/
theorem isTransformedDriftApproximation_zero {n : ℕ} (t₀ : ℝ) (μ : ℝ → ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (hf : ∀ z, |f z| ≤ δ) :
    IsTransformedDriftApproximation n t₀ μ f 0 0 δ := by
  refine ⟨le_rfl, hδ, fun _ _ z _ ↦ ?_⟩
  have hsq : |f z| ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hf z) 2
  simpa [sq_abs] using hsq

/-- **Transformed-coordinate Lyapunov–Grönwall error bound**: for all `t ≥ t₀`, the squared
transformed observer error `‖ξ(t) - ξHat(t)‖^2` decays exponentially from `‖ξHat(t₀)‖^2` to the
steady-state ball `(M 0 * (δₐ^2 + δ_b^2)) / (ϖ * λ_min(P))`, with zero dependence on `z(t₀)`. -/
theorem transformedError_sq_le {n : ℕ} (hn : 1 ≤ n) {t₀ : ℝ} {μ : ℝ → ℝ} {M : ℕ → ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {aTilde bTilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Matrix (Fin n) (Fin 1) ℝ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → ℝ} {z ξHat : ℝ → EuclideanSpace ℝ (Fin n)}
    {Mᵤ γₐ δₐ γ_b δ_b : ℝ}
    (hμ : IsModulatingFunction n t₀ μ M)
    (hz : IsBrunovskySystemTrajectory n t₀ f g u z)
    (hu : IsBoundedInputFrom t₀ u Mᵤ)
    (hξHat : IsModulatingObserverTrajectory n t₀ μ aTilde bTilde K u (outputOf z) ξHat)
    (hP : P.PosDef) (hQ : Q.PosDef)
    (hlyap : (brunovskyA n - K * brunovskyC n)ᵀ * P + P * (brunovskyA n - K * brunovskyC n) = -Q)
    (ha : IsTransformedDriftApproximation n t₀ μ f aTilde γₐ δₐ)
    (hb : IsTransformedDriftApproximation n t₀ μ g bTilde γ_b δ_b)
    (hϖ : 0 < lyapunovDecayRate (M 0) Mᵤ γₐ γ_b (eigenMax hn P hP.isHermitian)
      (eigenMin hn Q hQ.isHermitian))
    {t : ℝ} (ht : t₀ ≤ t) :
    ‖transformedState n t₀ μ z t - ξHat t‖ ^ 2 ≤
      (eigenMax hn P hP.isHermitian / eigenMin hn P hP.isHermitian) * ‖ξHat t₀‖ ^ 2 *
        Real.exp
          (-lyapunovDecayRate (M 0) Mᵤ γₐ γ_b (eigenMax hn P hP.isHermitian)
              (eigenMin hn Q hQ.isHermitian) * (t - t₀)) +
      (M 0 * (δₐ ^ 2 + δ_b ^ 2) /
        (lyapunovDecayRate (M 0) Mᵤ γₐ γ_b (eigenMax hn P hP.isHermitian)
            (eigenMin hn Q hQ.isHermitian) *
          eigenMin hn P hP.isHermitian)) *
        (1 - Real.exp
          (-lyapunovDecayRate (M 0) Mᵤ γₐ γ_b (eigenMax hn P hP.isHermitian)
              (eigenMin hn Q hQ.isHermitian) * (t - t₀))) := by
  set lamMaxP := eigenMax hn P hP.isHermitian
  set lamMinP := eigenMin hn P hP.isHermitian
  set lamMinQ := eigenMin hn Q hQ.isHermitian
  set ϖ := lyapunovDecayRate (M 0) Mᵤ γₐ γ_b lamMaxP lamMinQ
  have hlamMinP_pos : 0 < lamMinP := eigenMin_pos_of_posDef hn hP
  set e : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ transformedState n t₀ μ z s - ξHat s
  set e' : ℝ → Fin n → ℝ := fun s ↦
    (brunovskyA n - K * brunovskyC n) *ᵥ (e s).ofLp +
      (μ s * ((f (z s) - aTilde s (ξHat s)) + (g (z s) - bTilde s (ξHat s)) * u s)) •
        fun i ↦ brunovskyB0 n i 0
  set V : ℝ → ℝ := fun s ↦ (e s).ofLp ⬝ᵥ P *ᵥ (e s).ofLp
  set V' : ℝ → ℝ := fun s ↦ 2 * ((e s).ofLp ⬝ᵥ P *ᵥ e' s)
  have he_cont : ContinuousOn e (Set.Ici t₀) := continuousOn_observerError hn hμ hz hξHat
  have hV_deriv : ∀ s ≥ t₀, HasDerivWithinAt V (V' s) (Set.Ici t₀) s := fun s hs ↦
    hasDerivWithinAt_quadraticForm hP.isHermitian
      (hasDerivWithinAt_observerError_of_z hn hμ hz hξHat hs)
  have hV_cont : ContinuousOn V (Set.Ici t₀) := fun s hs ↦ (hV_deriv s hs).continuousWithinAt
  have hV_bound : ∀ s ≥ t₀, V' s ≤ -ϖ * V s + M 0 * (δₐ ^ 2 + δ_b ^ 2) := by
    intro s hs
    rcases eq_or_lt_of_le hs with rfl | hgt
    · have hμ0 : μ t₀ = 0 := hμ.apply_t0
      have he'0 : e' t₀ = (brunovskyA n - K * brunovskyC n) *ᵥ (e t₀).ofLp +
          (μ t₀ * ((0 : ℝ) + (0 : ℝ) * u t₀)) • fun i ↦ brunovskyB0 n i 0 := by
        dsimp [e']
        rw [hμ0, zero_mul, zero_mul]
      exact lyapunov_deriv_bound hn hP hQ hlyap he'0 (hμ.abs_le le_rfl) (hu.abs_le le_rfl)
        (by rw [sq, mul_zero]; positivity) (by rw [sq, mul_zero]; positivity) hϖ.le
    · have hΔa : (f (z s) - aTilde s (ξHat s)) ^ 2 ≤ γₐ ^ 2 * ‖e s‖ ^ 2 + δₐ ^ 2 := by
        simpa only [e, transformedState_def] using ha.2.2 s hgt (z s) (ξHat s)
      have hΔb : (g (z s) - bTilde s (ξHat s)) ^ 2 ≤ γ_b ^ 2 * ‖e s‖ ^ 2 + δ_b ^ 2 := by
        simpa only [e, transformedState_def] using hb.2.2 s hgt (z s) (ξHat s)
      exact lyapunov_deriv_bound hn hP hQ hlyap rfl (hμ.abs_le hs) (hu.abs_le hs)
        hΔa hΔb hϖ.le
  have hgr := gronwall_inhomogeneous_exp hV_cont hV_deriv hϖ hV_bound ht
  have he0_norm : ‖e t₀‖ = ‖ξHat t₀‖ := by
    dsimp [e]
    rw [transformedState_t0_eq_zero hμ z, zero_sub, norm_neg]
  have hV0_le : V t₀ ≤ lamMaxP * ‖ξHat t₀‖ ^ 2 := by
    simpa only [he0_norm] using le_eigenMax_mul_norm_sq hn hP.isHermitian (e t₀)
  have hVt_ge : lamMinP * ‖e t‖ ^ 2 ≤ V t := eigenMin_mul_norm_sq_le hn hP.isHermitian (e t)
  have hexp_pos : 0 < Real.exp (-ϖ * (t - t₀)) := Real.exp_pos _
  have hVt_le :
      lamMinP * ‖e t‖ ^ 2 ≤
        lamMaxP * ‖ξHat t₀‖ ^ 2 * Real.exp (-ϖ * (t - t₀)) +
          (M 0 * (δₐ ^ 2 + δ_b ^ 2) / ϖ) * (1 - Real.exp (-ϖ * (t - t₀))) := by
    have h1 := mul_le_mul_of_nonneg_right hV0_le hexp_pos.le
    linarith
  rw [← le_div_iff₀' hlamMinP_pos] at hVt_le
  refine hVt_le.trans (le_of_eq ?_)
  field_simp [hlamMinP_pos.ne', hϖ.ne']

end TransformedErrorBound

/-! ### 2. Repaired Bound `repairedKappa` and Transformed-Coordinate Fast Convergence -/

section RepairedKappa

/-- Repaired finite-time state-estimation error bound `κ` at activation time `tₐ`, given by
`τ_{tₐ} * √((λ_max(P)/λ_min(P)) * initNorm^2 * exp(-ϖ*(tₐ - t₀)) + M₀*(δₐ^2 + δ_b^2)/(ϖ*λ_min(P)))`
where `τ_{tₐ} = inverseTransformSup n t₀ tₐ μ`. -/
noncomputable def repairedKappa (n : ℕ) (t₀ tₐ : ℝ) (μ : ℝ → ℝ)
    (M₀ δₐ δ_b ϖ lamMinP lamMaxP initNorm : ℝ) : ℝ :=
  inverseTransformSup n t₀ tₐ μ *
    Real.sqrt
      ((lamMaxP / lamMinP) * initNorm ^ 2 * Real.exp (-ϖ * (tₐ - t₀)) +
        M₀ * (δₐ ^ 2 + δ_b ^ 2) / (ϖ * lamMinP))

/-- Definitional unfolding of `repairedKappa`. -/
theorem repairedKappa_def (n : ℕ) (t₀ tₐ : ℝ) (μ : ℝ → ℝ)
    (M₀ δₐ δ_b ϖ lamMinP lamMaxP initNorm : ℝ) :
    repairedKappa n t₀ tₐ μ M₀ δₐ δ_b ϖ lamMinP lamMaxP initNorm =
      inverseTransformSup n t₀ tₐ μ *
        Real.sqrt
          ((lamMaxP / lamMinP) * initNorm ^ 2 * Real.exp (-ϖ * (tₐ - t₀)) +
            M₀ * (δₐ ^ 2 + δ_b ^ 2) / (ϖ * lamMinP)) := by rfl

/-- Evaluation of `repairedKappa`. -/
@[simp, grind =]
theorem repairedKappa_apply (n : ℕ) (t₀ tₐ : ℝ) (μ : ℝ → ℝ)
    (M₀ δₐ δ_b ϖ lamMinP lamMaxP initNorm : ℝ) :
    repairedKappa n t₀ tₐ μ M₀ δₐ δ_b ϖ lamMinP lamMaxP initNorm =
      inverseTransformSup n t₀ tₐ μ *
        Real.sqrt
          ((lamMaxP / lamMinP) * initNorm ^ 2 * Real.exp (-ϖ * (tₐ - t₀)) +
            M₀ * (δₐ ^ 2 + δ_b ^ 2) / (ϖ * lamMinP)) := by rfl

/-- Strict positivity of `repairedKappa` whenever at least one of `δₐ`, `δ_b`, or `initNorm` is
nonzero. -/
theorem repairedKappa_pos {n : ℕ} (hn : 1 ≤ n) {t₀ tₐ : ℝ} {μ : ℝ → ℝ} {M : ℕ → ℝ}
    {δₐ δ_b ϖ lamMinP lamMaxP initNorm : ℝ}
    (hμ : IsModulatingFunction n t₀ μ M) (htₐ : t₀ < tₐ)
    (hbdd : BddAbove ((fun s ↦ ‖(modulatingMatrix n (modulatingJet t₀ μ s))⁻¹‖) '' Set.Ici tₐ))
    (hϖ : 0 < ϖ) (hlamMinP : 0 < lamMinP) (hlamMaxP : 0 < lamMaxP)
    (hpos : 0 < δₐ ∨ 0 < δ_b ∨ initNorm ≠ 0) :
    0 < repairedKappa n t₀ tₐ μ (M 0) δₐ δ_b ϖ lamMinP lamMaxP initNorm := by
  rw [repairedKappa_def]
  have hτ : 0 < inverseTransformSup n t₀ tₐ μ := inverseTransformSup_pos hn hμ htₐ hbdd
  have hM0 : 0 < M 0 := hμ.M_zero_pos
  refine mul_pos hτ (Real.sqrt_pos.mpr ?_)
  rcases hpos with hδa | hδb | hinit
  · have h1 : 0 ≤ (lamMaxP / lamMinP) * initNorm ^ 2 * Real.exp (-ϖ * (tₐ - t₀)) := by positivity
    have h2 : 0 < M 0 * (δₐ ^ 2 + δ_b ^ 2) / (ϖ * lamMinP) := by positivity
    linarith
  · have h1 : 0 ≤ (lamMaxP / lamMinP) * initNorm ^ 2 * Real.exp (-ϖ * (tₐ - t₀)) := by positivity
    have h2 : 0 < M 0 * (δₐ ^ 2 + δ_b ^ 2) / (ϖ * lamMinP) := by positivity
    linarith
  · have hinit_sq : 0 < initNorm ^ 2 := sq_pos_of_ne_zero hinit
    have h1 : 0 < (lamMaxP / lamMinP) * initNorm ^ 2 * Real.exp (-ϖ * (tₐ - t₀)) := by positivity
    have h2 : 0 ≤ M 0 * (δₐ ^ 2 + δ_b ^ 2) / (ϖ * lamMinP) := by positivity
    linarith

/-- Monotonicity of `repairedKappa` in the initial-norm bound `initNorm` on `[0, ∞)`. -/
theorem repairedKappa_mono_initNorm {n : ℕ} {t₀ tₐ : ℝ} {μ : ℝ → ℝ}
    {M₀ δₐ δ_b ϖ lamMinP lamMaxP r₁ r₂ : ℝ}
    (hbdd : BddAbove ((fun s ↦ ‖(modulatingMatrix n (modulatingJet t₀ μ s))⁻¹‖) '' Set.Ici tₐ))
    (hlamMinP : 0 < lamMinP) (hlamMaxP : 0 < lamMaxP) (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    repairedKappa n t₀ tₐ μ M₀ δₐ δ_b ϖ lamMinP lamMaxP r₁ ≤
      repairedKappa n t₀ tₐ μ M₀ δₐ δ_b ϖ lamMinP lamMaxP r₂ := by
  rw [repairedKappa_def, repairedKappa_def]
  have hτ_nn : 0 ≤ inverseTransformSup n t₀ tₐ μ :=
    le_trans (norm_nonneg _) (le_inverseTransformSup le_rfl hbdd)
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hτ_nn
  have hsq : r₁ ^ 2 ≤ r₂ ^ 2 := pow_le_pow_left₀ hr₁ hr 2
  have hcoeff : 0 ≤ lamMaxP / lamMinP := by positivity
  have hexp : 0 ≤ Real.exp (-ϖ * (tₐ - t₀)) := (Real.exp_pos _).le
  have hmul : (lamMaxP / lamMinP) * r₁ ^ 2 * Real.exp (-ϖ * (tₐ - t₀)) ≤
      (lamMaxP / lamMinP) * r₂ ^ 2 * Real.exp (-ϖ * (tₐ - t₀)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq hcoeff) hexp
  linarith

/-- Post-activation state-estimation error bound `‖z(t) - zHat(t)‖ ≤ repairedKappa ...` for all
`t ≥ tₐ > t₀` (including the `κ = 0` exact-fast case). -/
theorem norm_sub_observerStateEstimate_le_repairedKappa {n : ℕ} (hn : 1 ≤ n) {t₀ tₐ : ℝ}
    {μ : ℝ → ℝ} {M : ℕ → ℝ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {aTilde bTilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Matrix (Fin n) (Fin 1) ℝ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → ℝ} {z ξHat : ℝ → EuclideanSpace ℝ (Fin n)}
    {Mᵤ γₐ δₐ γ_b δ_b : ℝ}
    (hμ : IsModulatingFunction n t₀ μ M) (htₐ : t₀ < tₐ)
    (hbdd : BddAbove ((fun s ↦ ‖(modulatingMatrix n (modulatingJet t₀ μ s))⁻¹‖) '' Set.Ici tₐ))
    (hz : IsBrunovskySystemTrajectory n t₀ f g u z)
    (hu : IsBoundedInputFrom t₀ u Mᵤ)
    (hξHat : IsModulatingObserverTrajectory n t₀ μ aTilde bTilde K u (outputOf z) ξHat)
    (hP : P.PosDef) (hQ : Q.PosDef)
    (hlyap : (brunovskyA n - K * brunovskyC n)ᵀ * P + P * (brunovskyA n - K * brunovskyC n) = -Q)
    (ha : IsTransformedDriftApproximation n t₀ μ f aTilde γₐ δₐ)
    (hb : IsTransformedDriftApproximation n t₀ μ g bTilde γ_b δ_b)
    (hϖ : 0 < lyapunovDecayRate (M 0) Mᵤ γₐ γ_b (eigenMax hn P hP.isHermitian)
      (eigenMin hn Q hQ.isHermitian))
    {t : ℝ} (ht : tₐ ≤ t) :
    ‖z t - observerStateEstimate n t₀ tₐ μ ξHat t‖ ≤
      repairedKappa n t₀ tₐ μ (M 0) δₐ δ_b
        (lyapunovDecayRate (M 0) Mᵤ γₐ γ_b (eigenMax hn P hP.isHermitian)
          (eigenMin hn Q hQ.isHermitian))
        (eigenMin hn P hP.isHermitian) (eigenMax hn P hP.isHermitian) ‖ξHat t₀‖ := by
  have ht0 : t₀ < t := lt_of_lt_of_le htₐ ht
  have hnorm_le := norm_sub_observerStateEstimate_le (t₀ := t₀) hn (hμ.ne_zero ht0) z ξHat ht
  have hτ_le := le_inverseTransformSup ht hbdd
  have hτ_nn : 0 ≤ inverseTransformSup n t₀ tₐ μ := le_trans (norm_nonneg _) hτ_le
  set lamMaxP := eigenMax hn P hP.isHermitian
  set lamMinP := eigenMin hn P hP.isHermitian
  set ϖ := lyapunovDecayRate (M 0) Mᵤ γₐ γ_b lamMaxP (eigenMin hn Q hQ.isHermitian)
  have hlamMaxP_pos : 0 < lamMaxP := eigenMax_pos_of_posDef hn hP
  have hlamMinP_pos : 0 < lamMinP := eigenMin_pos_of_posDef hn hP
  have hM0_pos : 0 < M 0 := hμ.M_zero_pos
  have herr_sq :=
    transformedError_sq_le hn hμ hz hu hξHat hP hQ hlyap ha hb hϖ ht0.le
  have hexp_le : Real.exp (-ϖ * (t - t₀)) ≤ Real.exp (-ϖ * (tₐ - t₀)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hone_sub_le : 1 - Real.exp (-ϖ * (t - t₀)) ≤ 1 := by
    linarith [Real.exp_pos (-ϖ * (t - t₀))]
  have hrad_le :
      ‖transformedState n t₀ μ z t - ξHat t‖ ^ 2 ≤
        (lamMaxP / lamMinP) * ‖ξHat t₀‖ ^ 2 * Real.exp (-ϖ * (tₐ - t₀)) +
          M 0 * (δₐ ^ 2 + δ_b ^ 2) / (ϖ * lamMinP) := by
    have h1 : (lamMaxP / lamMinP) * ‖ξHat t₀‖ ^ 2 * Real.exp (-ϖ * (t - t₀)) ≤
        (lamMaxP / lamMinP) * ‖ξHat t₀‖ ^ 2 * Real.exp (-ϖ * (tₐ - t₀)) :=
      mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have h2 : (M 0 * (δₐ ^ 2 + δ_b ^ 2) / (ϖ * lamMinP)) * (1 - Real.exp (-ϖ * (t - t₀))) ≤
        M 0 * (δₐ ^ 2 + δ_b ^ 2) / (ϖ * lamMinP) :=
      mul_le_of_le_one_right (by positivity) hone_sub_le
    linarith
  have herr_le :
      ‖transformedState n t₀ μ z t - ξHat t‖ ≤
        Real.sqrt
          ((lamMaxP / lamMinP) * ‖ξHat t₀‖ ^ 2 * Real.exp (-ϖ * (tₐ - t₀)) +
            M 0 * (δₐ ^ 2 + δ_b ^ 2) / (ϖ * lamMinP)) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hrad_le
  rw [repairedKappa_def]
  exact hnorm_le.trans (mul_le_mul hτ_le herr_le (norm_nonneg _) hτ_nn)

/-- **Repaired transformed-coordinate `κ`-fast convergence**: whenever
`0 < δₐ ∨ 0 < δ_b ∨ ξHat t₀ ≠ 0`, the delayed state estimate `observerStateEstimate n t₀ tₐ μ ξHat`
is `κ`-fast convergent to `z` at prescribed finite time `tₐ > t₀` with `κ = repairedKappa ...`. -/
theorem kappaFastConvergence_transformed {n : ℕ} (hn : 1 ≤ n) {t₀ tₐ : ℝ}
    {μ : ℝ → ℝ} {M : ℕ → ℝ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {aTilde bTilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Matrix (Fin n) (Fin 1) ℝ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → ℝ} {z ξHat : ℝ → EuclideanSpace ℝ (Fin n)}
    {Mᵤ γₐ δₐ γ_b δ_b : ℝ}
    (hμ : IsModulatingFunction n t₀ μ M) (htₐ : t₀ < tₐ)
    (hbdd : BddAbove ((fun s ↦ ‖(modulatingMatrix n (modulatingJet t₀ μ s))⁻¹‖) '' Set.Ici tₐ))
    (hz : IsBrunovskySystemTrajectory n t₀ f g u z)
    (hu : IsBoundedInputFrom t₀ u Mᵤ)
    (hξHat : IsModulatingObserverTrajectory n t₀ μ aTilde bTilde K u (outputOf z) ξHat)
    (hP : P.PosDef) (hQ : Q.PosDef)
    (hlyap : (brunovskyA n - K * brunovskyC n)ᵀ * P + P * (brunovskyA n - K * brunovskyC n) = -Q)
    (ha : IsTransformedDriftApproximation n t₀ μ f aTilde γₐ δₐ)
    (hb : IsTransformedDriftApproximation n t₀ μ g bTilde γ_b δ_b)
    (hϖ : 0 < lyapunovDecayRate (M 0) Mᵤ γₐ γ_b (eigenMax hn P hP.isHermitian)
      (eigenMin hn Q hQ.isHermitian))
    (hpos : 0 < δₐ ∨ 0 < δ_b ∨ ξHat t₀ ≠ 0) :
    IsKappaFastConvergent t₀ tₐ
      (repairedKappa n t₀ tₐ μ (M 0) δₐ δ_b
        (lyapunovDecayRate (M 0) Mᵤ γₐ γ_b (eigenMax hn P hP.isHermitian)
          (eigenMin hn Q hQ.isHermitian))
        (eigenMin hn P hP.isHermitian) (eigenMax hn P hP.isHermitian) ‖ξHat t₀‖)
      z (observerStateEstimate n t₀ tₐ μ ξHat) := by
  refine ⟨htₐ.le, ?_, fun t ht ↦ ?_⟩
  · refine repairedKappa_pos hn hμ htₐ hbdd hϖ (eigenMin_pos_of_posDef hn hP)
      (eigenMax_pos_of_posDef hn hP) ?_
    rcases hpos with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (norm_ne_zero_iff.mpr h3))
  · exact norm_sub_observerStateEstimate_le_repairedKappa hn hμ htₐ hbdd hz hu hξHat hP hQ
      hlyap ha hb hϖ ht

/-- **Initial-condition-independent uniform `κ`-fast convergence**: across the family of all plant
trajectories `z` (with completely arbitrary initial state `z(t₀) ∈ ℝⁿ`) and all observer
trajectories `ξHat` satisfying `‖ξHat(t₀)‖ ≤ R`, the estimation error is uniformly bounded by a
single constant `κ = repairedKappa ... R > 0` for all `t ≥ tₐ`. -/
theorem uniformKappaFastConvergence_transformed {n : ℕ} (hn : 1 ≤ n) {t₀ tₐ : ℝ}
    {μ : ℝ → ℝ} {M : ℕ → ℝ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {aTilde bTilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Matrix (Fin n) (Fin 1) ℝ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → ℝ} {Mᵤ γₐ δₐ γ_b δ_b R : ℝ}
    (hμ : IsModulatingFunction n t₀ μ M) (htₐ : t₀ < tₐ)
    (hbdd : BddAbove ((fun s ↦ ‖(modulatingMatrix n (modulatingJet t₀ μ s))⁻¹‖) '' Set.Ici tₐ))
    (hu : IsBoundedInputFrom t₀ u Mᵤ)
    (hP : P.PosDef) (hQ : Q.PosDef)
    (hlyap : (brunovskyA n - K * brunovskyC n)ᵀ * P + P * (brunovskyA n - K * brunovskyC n) = -Q)
    (ha : IsTransformedDriftApproximation n t₀ μ f aTilde γₐ δₐ)
    (hb : IsTransformedDriftApproximation n t₀ μ g bTilde γ_b δ_b)
    (hϖ : 0 < lyapunovDecayRate (M 0) Mᵤ γₐ γ_b (eigenMax hn P hP.isHermitian)
      (eigenMin hn Q hQ.isHermitian))
    (hpos : 0 < δₐ ∨ 0 < δ_b ∨ 0 < R) :
    IsUniformKappaFastConvergent t₀ tₐ
      (fun (p : { p : (ℝ → EuclideanSpace ℝ (Fin n)) × (ℝ → EuclideanSpace ℝ (Fin n)) //
          IsBrunovskySystemTrajectory n t₀ f g u p.1 ∧
          IsModulatingObserverTrajectory n t₀ μ aTilde bTilde K u (outputOf p.1) p.2 ∧
          ‖p.2 t₀‖ ≤ R }) t ↦
        p.1.1 t - observerStateEstimate n t₀ tₐ μ p.1.2 t) := by
  set lamMaxP := eigenMax hn P hP.isHermitian
  set lamMinP := eigenMin hn P hP.isHermitian
  set ϖ := lyapunovDecayRate (M 0) Mᵤ γₐ γ_b lamMaxP (eigenMin hn Q hQ.isHermitian)
  have hlamMaxP : 0 < lamMaxP := eigenMax_pos_of_posDef hn hP
  have hlamMinP : 0 < lamMinP := eigenMin_pos_of_posDef hn hP
  refine ⟨htₐ.le, repairedKappa n t₀ tₐ μ (M 0) δₐ δ_b ϖ lamMinP lamMaxP R, ?_, fun p t ht ↦ ?_⟩
  · refine repairedKappa_pos hn hμ htₐ hbdd hϖ hlamMinP hlamMaxP ?_
    rcases hpos with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3.ne')
  · have hstep := norm_sub_observerStateEstimate_le_repairedKappa hn hμ htₐ hbdd p.2.1 hu p.2.2.1
      hP hQ hlyap ha hb hϖ ht
    exact hstep.trans
      (repairedKappa_mono_initNorm hbdd hlamMinP hlamMaxP (norm_nonneg _) p.2.2.2)

end RepairedKappa

/-! ### 3. Original-Coordinate (`z`-Space) Fast-Convergence and Exact-Fast Theorems -/

section OriginalCoordinateConvergence

/-- **`z`-coordinate `κ`-fast convergence for bounded-oscillation nonlinearities**
(`γ_f = γ_g = 0`): when `f, g` satisfy `IsNonnegAffineBound f 0 δf` and
`IsNonnegAffineBound g 0 δg`, the matched transformed-drift observer achieves
`IsKappaFastConvergent` from `t₀` on `[tₐ, ∞)` whenever
`lyapunovDecayRate (M 0) Mᵤ 0 0 λ_max(P) λ_min(Q) > 0` and `0 < δf ∨ 0 < δg ∨ ξHat t₀ ≠ 0`. -/
theorem kappaFastConvergence_boundedDrift {n : ℕ} (hn : 1 ≤ n) {t₀ tₐ : ℝ}
    {μ : ℝ → ℝ} {M : ℕ → ℝ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Matrix (Fin n) (Fin 1) ℝ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → ℝ} {z ξHat : ℝ → EuclideanSpace ℝ (Fin n)}
    {Mᵤ δf δg : ℝ}
    (hμ : IsModulatingFunction n t₀ μ M) (htₐ : t₀ < tₐ)
    (hbdd : BddAbove ((fun s ↦ ‖(modulatingMatrix n (modulatingJet t₀ μ s))⁻¹‖) '' Set.Ici tₐ))
    (hz : IsBrunovskySystemTrajectory n t₀ f g u z)
    (hf : IsNonnegAffineBound f 0 δf) (hg : IsNonnegAffineBound g 0 δg)
    (hu : IsBoundedInputFrom t₀ u Mᵤ)
    (hξHat : IsModulatingObserverTrajectory n t₀ μ
      (transformedDrift n t₀ μ f) (transformedDrift n t₀ μ g) K u (outputOf z) ξHat)
    (hP : P.PosDef) (hQ : Q.PosDef)
    (hlyap : (brunovskyA n - K * brunovskyC n)ᵀ * P + P * (brunovskyA n - K * brunovskyC n) = -Q)
    (hϖ : 0 < lyapunovDecayRate (M 0) Mᵤ 0 0 (eigenMax hn P hP.isHermitian)
      (eigenMin hn Q hQ.isHermitian))
    (hpos : 0 < δf ∨ 0 < δg ∨ ξHat t₀ ≠ 0) :
    IsKappaFastConvergent t₀ tₐ
      (repairedKappa n t₀ tₐ μ (M 0) δf δg
        (lyapunovDecayRate (M 0) Mᵤ 0 0 (eigenMax hn P hP.isHermitian)
          (eigenMin hn Q hQ.isHermitian))
        (eigenMin hn P hP.isHermitian) (eigenMax hn P hP.isHermitian) ‖ξHat t₀‖)
      z (observerStateEstimate n t₀ tₐ μ ξHat) :=
  kappaFastConvergence_transformed hn hμ htₐ hbdd hz hu hξHat hP hQ hlyap
    (isTransformedDriftApproximation_of_bounded t₀ μ hf)
    (isTransformedDriftApproximation_of_bounded t₀ μ hg) hϖ hpos

/-- **Post-activation Lyapunov–Grönwall decay in `z`-coordinates**: for full affine-Lipschitz
bounds `IsNonnegAffineBound f γf δf` and `IsNonnegAffineBound g γg δg` in `z`-coordinates, let
`τ = inverseTransformSup n t₀ tₐ μ`. Whenever `BddAbove` holds on `[tₐ, ∞)` and
`ϖₐ = lyapunovDecayRate (M 0) Mᵤ (τ * γf) (τ * γg) λ_max(P) λ_min(Q) > 0`, the transformed error
decays exponentially on `[tₐ, ∞)` from its activation-time value `ẽ(tₐ)`. -/
theorem postActivation_transformedError_sq_le {n : ℕ} (hn : 1 ≤ n) {t₀ tₐ : ℝ}
    {μ : ℝ → ℝ} {M : ℕ → ℝ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Matrix (Fin n) (Fin 1) ℝ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → ℝ} {z ξHat : ℝ → EuclideanSpace ℝ (Fin n)}
    {Mᵤ γf δf γg δg : ℝ}
    (hμ : IsModulatingFunction n t₀ μ M) (htₐ : t₀ < tₐ)
    (hbdd : BddAbove ((fun s ↦ ‖(modulatingMatrix n (modulatingJet t₀ μ s))⁻¹‖) '' Set.Ici tₐ))
    (hz : IsBrunovskySystemTrajectory n t₀ f g u z)
    (hf : IsNonnegAffineBound f γf δf) (hg : IsNonnegAffineBound g γg δg)
    (hu : IsBoundedInputFrom t₀ u Mᵤ)
    (hξHat : IsModulatingObserverTrajectory n t₀ μ
      (transformedDrift n t₀ μ f) (transformedDrift n t₀ μ g) K u (outputOf z) ξHat)
    (hP : P.PosDef) (hQ : Q.PosDef)
    (hlyap : (brunovskyA n - K * brunovskyC n)ᵀ * P + P * (brunovskyA n - K * brunovskyC n) = -Q)
    (hϖ : 0 < lyapunovDecayRate (M 0) Mᵤ
      (inverseTransformSup n t₀ tₐ μ * γf) (inverseTransformSup n t₀ tₐ μ * γg)
      (eigenMax hn P hP.isHermitian) (eigenMin hn Q hQ.isHermitian))
    {t : ℝ} (ht : tₐ ≤ t) :
    let τ := inverseTransformSup n t₀ tₐ μ
    let ϖₐ := lyapunovDecayRate (M 0) Mᵤ (τ * γf) (τ * γg)
      (eigenMax hn P hP.isHermitian) (eigenMin hn Q hQ.isHermitian)
    ‖transformedState n t₀ μ z t - ξHat t‖ ^ 2 ≤
      (eigenMax hn P hP.isHermitian / eigenMin hn P hP.isHermitian) *
        ‖transformedState n t₀ μ z tₐ - ξHat tₐ‖ ^ 2 * Real.exp (-ϖₐ * (t - tₐ)) +
      (M 0 * (δf ^ 2 + δg ^ 2) / (ϖₐ * eigenMin hn P hP.isHermitian)) *
        (1 - Real.exp (-ϖₐ * (t - tₐ))) := by
  dsimp only
  set τ := inverseTransformSup n t₀ tₐ μ
  set lamMaxP := eigenMax hn P hP.isHermitian
  set lamMinP := eigenMin hn P hP.isHermitian
  set lamMinQ := eigenMin hn Q hQ.isHermitian
  set ϖₐ := lyapunovDecayRate (M 0) Mᵤ (τ * γf) (τ * γg) lamMaxP lamMinQ
  have hlamMinP_pos : 0 < lamMinP := eigenMin_pos_of_posDef hn hP
  set e : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ transformedState n t₀ μ z s - ξHat s
  set e' : ℝ → Fin n → ℝ := fun s ↦
    (brunovskyA n - K * brunovskyC n) *ᵥ (e s).ofLp +
      (μ s *
        ((f (z s) - transformedDrift n t₀ μ f s (ξHat s)) +
          (g (z s) - transformedDrift n t₀ μ g s (ξHat s)) * u s)) •
        fun i ↦ brunovskyB0 n i 0
  set V : ℝ → ℝ := fun s ↦ (e s).ofLp ⬝ᵥ P *ᵥ (e s).ofLp
  set V' : ℝ → ℝ := fun s ↦ 2 * ((e s).ofLp ⬝ᵥ P *ᵥ e' s)
  have hsub_Ici : Set.Ici tₐ ⊆ Set.Ici t₀ := Set.Ici_subset_Ici.mpr htₐ.le
  have hV_deriv : ∀ s ≥ tₐ, HasDerivWithinAt V (V' s) (Set.Ici tₐ) s := fun s hs ↦
    (hasDerivWithinAt_quadraticForm hP.isHermitian
      (hasDerivWithinAt_observerError_of_z hn hμ hz hξHat (htₐ.le.trans hs))).mono hsub_Ici
  have hV_cont : ContinuousOn V (Set.Ici tₐ) := fun s hs ↦ (hV_deriv s hs).continuousWithinAt
  have hV_bound : ∀ s ≥ tₐ, V' s ≤ -ϖₐ * V s + M 0 * (δf ^ 2 + δg ^ 2) := by
    intro s hs
    have hs0 : t₀ < s := lt_of_lt_of_le htₐ hs
    have hτ_le : ‖(modulatingMatrix n (modulatingJet t₀ μ s))⁻¹‖ ≤ τ :=
      le_inverseTransformSup hs hbdd
    have hτ_nn : 0 ≤ τ := le_trans (norm_nonneg _) hτ_le
    set zHat_s : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 ((modulatingMatrix n (modulatingJet t₀ μ s))⁻¹ *ᵥ (ξHat s).ofLp)
    have hz_sub : ‖z s - zHat_s‖ ≤ τ * ‖e s‖ := by
      have h1 := norm_sub_observerStateEstimate_le (t₀ := t₀) hn (hμ.ne_zero hs0) z ξHat hs
      rw [observerStateEstimate_of_le hs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hτ_le (norm_nonneg _))
    have hz_sq : ‖z s - zHat_s‖ ^ 2 ≤ (τ * ‖e s‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hz_sub 2
    have hΔa : (f (z s) - transformedDrift n t₀ μ f s (ξHat s)) ^ 2 ≤
        (τ * γf) ^ 2 * ‖e s‖ ^ 2 + δf ^ 2 := by
      rw [transformedDrift_apply]
      calc (f (z s) - f zHat_s) ^ 2
          ≤ γf ^ 2 * ‖z s - zHat_s‖ ^ 2 + δf ^ 2 := hf.sq_sub_le (z s) zHat_s
        _ ≤ γf ^ 2 * (τ * ‖e s‖) ^ 2 + δf ^ 2 := by
            gcongr
        _ = (τ * γf) ^ 2 * ‖e s‖ ^ 2 + δf ^ 2 := by ring
    have hΔb : (g (z s) - transformedDrift n t₀ μ g s (ξHat s)) ^ 2 ≤
        (τ * γg) ^ 2 * ‖e s‖ ^ 2 + δg ^ 2 := by
      rw [transformedDrift_apply]
      calc (g (z s) - g zHat_s) ^ 2
          ≤ γg ^ 2 * ‖z s - zHat_s‖ ^ 2 + δg ^ 2 := hg.sq_sub_le (z s) zHat_s
        _ ≤ γg ^ 2 * (τ * ‖e s‖) ^ 2 + δg ^ 2 := by
            gcongr
        _ = (τ * γg) ^ 2 * ‖e s‖ ^ 2 + δg ^ 2 := by ring
    exact lyapunov_deriv_bound hn hP hQ hlyap rfl (hμ.abs_le hs0.le) (hu.abs_le hs0.le)
      hΔa hΔb hϖ.le
  have hgr := gronwall_inhomogeneous_exp hV_cont hV_deriv hϖ hV_bound ht
  have hVta_le : V tₐ ≤ lamMaxP * ‖e tₐ‖ ^ 2 :=
    le_eigenMax_mul_norm_sq hn hP.isHermitian (e tₐ)
  have hVt_ge : lamMinP * ‖e t‖ ^ 2 ≤ V t := eigenMin_mul_norm_sq_le hn hP.isHermitian (e t)
  have hexp_pos : 0 < Real.exp (-ϖₐ * (t - tₐ)) := Real.exp_pos _
  have hVt_le :
      lamMinP * ‖e t‖ ^ 2 ≤
        lamMaxP * ‖e tₐ‖ ^ 2 * Real.exp (-ϖₐ * (t - tₐ)) +
          (M 0 * (δf ^ 2 + δg ^ 2) / ϖₐ) * (1 - Real.exp (-ϖₐ * (t - tₐ))) := by
    have h1 := mul_le_mul_of_nonneg_right hVta_le hexp_pos.le
    linarith
  rw [← le_div_iff₀' hlamMinP_pos] at hVt_le
  refine hVt_le.trans (le_of_eq ?_)
  field_simp [hlamMinP_pos.ne', hϖ.ne']
  ring

/-- Sharp post-activation error bound `κ` for full `z`-coordinate affine-Lipschitz nonlinearities:
`τ_{tₐ} * √((λ_max(P) / λ_min(P)) * errTaNorm^2 + M₀ * (δf^2 + δg^2) / (ϖₐ * λ_min(P)))`. -/
noncomputable def repairedPostActivationKappa (n : ℕ) (t₀ tₐ : ℝ) (μ : ℝ → ℝ)
    (M₀ δf δg ϖₐ lamMinP lamMaxP errTaNorm : ℝ) : ℝ :=
  inverseTransformSup n t₀ tₐ μ *
    Real.sqrt ((lamMaxP / lamMinP) * errTaNorm ^ 2 + M₀ * (δf ^ 2 + δg ^ 2) / (ϖₐ * lamMinP))

/-- Definitional unfolding of `repairedPostActivationKappa`. -/
theorem repairedPostActivationKappa_def (n : ℕ) (t₀ tₐ : ℝ) (μ : ℝ → ℝ)
    (M₀ δf δg ϖₐ lamMinP lamMaxP errTaNorm : ℝ) :
    repairedPostActivationKappa n t₀ tₐ μ M₀ δf δg ϖₐ lamMinP lamMaxP errTaNorm =
      inverseTransformSup n t₀ tₐ μ *
        Real.sqrt
          ((lamMaxP / lamMinP) * errTaNorm ^ 2 + M₀ * (δf ^ 2 + δg ^ 2) / (ϖₐ * lamMinP)) := by
  rfl

/-- Evaluation of `repairedPostActivationKappa`. -/
@[simp, grind =]
theorem repairedPostActivationKappa_apply (n : ℕ) (t₀ tₐ : ℝ) (μ : ℝ → ℝ)
    (M₀ δf δg ϖₐ lamMinP lamMaxP errTaNorm : ℝ) :
    repairedPostActivationKappa n t₀ tₐ μ M₀ δf δg ϖₐ lamMinP lamMaxP errTaNorm =
      inverseTransformSup n t₀ tₐ μ *
        Real.sqrt
          ((lamMaxP / lamMinP) * errTaNorm ^ 2 + M₀ * (δf ^ 2 + δg ^ 2) / (ϖₐ * lamMinP)) := by
  rfl

/-- **Full `z`-coordinate `κ`-fast convergence from activation time `tₐ`**: under
`IsAffineLipschitzBound f γf δf` and `IsAffineLipschitzBound g γg δg` (`γf, δf, γg, δg > 0`),
whenever `‖T_n(μ(t))⁻¹‖` is bounded above on `[tₐ, ∞)` by `τ = inverseTransformSup n t₀ tₐ μ` and
`ϖₐ = lyapunovDecayRate (M 0) Mᵤ (τ * γf) (τ * γg) λ_max(P) λ_min(Q) > 0`, the observer achieves
`IsKappaFastConvergent` on `[tₐ, ∞)` alongside the explicit exponential Grönwall bound. -/
theorem kappaFastConvergence_from_activation {n : ℕ} (hn : 1 ≤ n) {t₀ tₐ : ℝ}
    {μ : ℝ → ℝ} {M : ℕ → ℝ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Matrix (Fin n) (Fin 1) ℝ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → ℝ} {z ξHat : ℝ → EuclideanSpace ℝ (Fin n)}
    {Mᵤ γf δf γg δg : ℝ}
    (hμ : IsModulatingFunction n t₀ μ M) (htₐ : t₀ < tₐ)
    (hbdd : BddAbove ((fun s ↦ ‖(modulatingMatrix n (modulatingJet t₀ μ s))⁻¹‖) '' Set.Ici tₐ))
    (hz : IsBrunovskySystemTrajectory n t₀ f g u z)
    (hf : IsAffineLipschitzBound f γf δf) (hg : IsAffineLipschitzBound g γg δg)
    (hu : IsBoundedInputFrom t₀ u Mᵤ)
    (hξHat : IsModulatingObserverTrajectory n t₀ μ
      (transformedDrift n t₀ μ f) (transformedDrift n t₀ μ g) K u (outputOf z) ξHat)
    (hP : P.PosDef) (hQ : Q.PosDef)
    (hlyap : (brunovskyA n - K * brunovskyC n)ᵀ * P + P * (brunovskyA n - K * brunovskyC n) = -Q)
    (hϖ : 0 < lyapunovDecayRate (M 0) Mᵤ
      (inverseTransformSup n t₀ tₐ μ * γf) (inverseTransformSup n t₀ tₐ μ * γg)
      (eigenMax hn P hP.isHermitian) (eigenMin hn Q hQ.isHermitian)) :
    let τ := inverseTransformSup n t₀ tₐ μ
    let ϖₐ := lyapunovDecayRate (M 0) Mᵤ (τ * γf) (τ * γg)
      (eigenMax hn P hP.isHermitian) (eigenMin hn Q hQ.isHermitian)
    (∀ t ≥ tₐ,
      ‖z t - observerStateEstimate n t₀ tₐ μ ξHat t‖ ^ 2 ≤
        τ ^ 2 *
          ((eigenMax hn P hP.isHermitian / eigenMin hn P hP.isHermitian) *
              ‖transformedState n t₀ μ z tₐ - ξHat tₐ‖ ^ 2 * Real.exp (-ϖₐ * (t - tₐ)) +
            (M 0 * (δf ^ 2 + δg ^ 2) / (ϖₐ * eigenMin hn P hP.isHermitian)) *
              (1 - Real.exp (-ϖₐ * (t - tₐ))))) ∧
    IsKappaFastConvergent t₀ tₐ
      (repairedPostActivationKappa n t₀ tₐ μ (M 0) δf δg ϖₐ
        (eigenMin hn P hP.isHermitian) (eigenMax hn P hP.isHermitian)
        ‖transformedState n t₀ μ z tₐ - ξHat tₐ‖)
      z (observerStateEstimate n t₀ tₐ μ ξHat) := by
  dsimp only
  set τ := inverseTransformSup n t₀ tₐ μ
  set lamMaxP := eigenMax hn P hP.isHermitian
  set lamMinP := eigenMin hn P hP.isHermitian
  set ϖₐ := lyapunovDecayRate (M 0) Mᵤ (τ * γf) (τ * γg) lamMaxP (eigenMin hn Q hQ.isHermitian)
  have hτ_pos : 0 < τ := inverseTransformSup_pos hn hμ htₐ hbdd
  have hM0_pos : 0 < M 0 := hμ.M_zero_pos
  have hlamMaxP : 0 < lamMaxP := eigenMax_pos_of_posDef hn hP
  have hlamMinP : 0 < lamMinP := eigenMin_pos_of_posDef hn hP
  have hδf_pos : 0 < δf := hf.2.1
  have hdecay : ∀ t ≥ tₐ,
      ‖z t - observerStateEstimate n t₀ tₐ μ ξHat t‖ ^ 2 ≤
        τ ^ 2 *
          ((lamMaxP / lamMinP) *
              ‖transformedState n t₀ μ z tₐ - ξHat tₐ‖ ^ 2 * Real.exp (-ϖₐ * (t - tₐ)) +
            (M 0 * (δf ^ 2 + δg ^ 2) / (ϖₐ * lamMinP)) * (1 - Real.exp (-ϖₐ * (t - tₐ)))) := by
    intro t ht
    have ht0 : t₀ < t := lt_of_lt_of_le htₐ ht
    have hnorm := norm_sub_observerStateEstimate_le (t₀ := t₀) hn (hμ.ne_zero ht0) z ξHat ht
    have hτ_le := le_inverseTransformSup ht hbdd
    have hprod : ‖z t - observerStateEstimate n t₀ tₐ μ ξHat t‖ ≤
        τ * ‖transformedState n t₀ μ z t - ξHat t‖ :=
      hnorm.trans (mul_le_mul_of_nonneg_right hτ_le (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hprod 2
    rw [mul_pow] at hsq
    have herr := postActivation_transformedError_sq_le hn hμ htₐ hbdd hz
      hf.isNonnegAffineBound hg.isNonnegAffineBound hu hξHat hP hQ hlyap hϖ ht
    exact hsq.trans (mul_le_mul_of_nonneg_left herr (sq_nonneg τ))
  refine ⟨hdecay, htₐ.le, ?_, fun t ht ↦ ?_⟩
  · rw [repairedPostActivationKappa_def]
    refine mul_pos hτ_pos (Real.sqrt_pos.mpr ?_)
    have h1 : 0 ≤ (lamMaxP / lamMinP) * ‖transformedState n t₀ μ z tₐ - ξHat tₐ‖ ^ 2 := by
      positivity
    have h2 : 0 < M 0 * (δf ^ 2 + δg ^ 2) / (ϖₐ * lamMinP) := by positivity
    linarith
  · have hsq := hdecay t ht
    have hexp_le : Real.exp (-ϖₐ * (t - tₐ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    have hone_sub : 1 - Real.exp (-ϖₐ * (t - tₐ)) ≤ 1 := by
      linarith [Real.exp_pos (-ϖₐ * (t - tₐ))]
    have hinner :
        (lamMaxP / lamMinP) *
            ‖transformedState n t₀ μ z tₐ - ξHat tₐ‖ ^ 2 * Real.exp (-ϖₐ * (t - tₐ)) +
          (M 0 * (δf ^ 2 + δg ^ 2) / (ϖₐ * lamMinP)) * (1 - Real.exp (-ϖₐ * (t - tₐ))) ≤
        (lamMaxP / lamMinP) * ‖transformedState n t₀ μ z tₐ - ξHat tₐ‖ ^ 2 +
          M 0 * (δf ^ 2 + δg ^ 2) / (ϖₐ * lamMinP) := by
      have ha_le := mul_le_of_le_one_right
        (by positivity : 0 ≤ (lamMaxP / lamMinP) * ‖transformedState n t₀ μ z tₐ - ξHat tₐ‖ ^ 2)
        hexp_le
      have hb_le := mul_le_of_le_one_right
        (by positivity : 0 ≤ M 0 * (δf ^ 2 + δg ^ 2) / (ϖₐ * lamMinP)) hone_sub
      linarith
    have htot :
        ‖z t - observerStateEstimate n t₀ tₐ μ ξHat t‖ ^ 2 ≤
          repairedPostActivationKappa n t₀ tₐ μ (M 0) δf δg ϖₐ lamMinP lamMaxP
            ‖transformedState n t₀ μ z tₐ - ξHat tₐ‖ ^ 2 := by
      rw [repairedPostActivationKappa_def, mul_pow,
        Real.sq_sqrt (by positivity)]
      exact hsq.trans (mul_le_mul_of_nonneg_left hinner (sq_nonneg τ))
    have hκ_nn :
        0 ≤ repairedPostActivationKappa n t₀ tₐ μ (M 0) δf δg ϖₐ lamMinP lamMaxP
          ‖transformedState n t₀ μ z tₐ - ξHat tₐ‖ := by
      rw [repairedPostActivationKappa_def]
      exact mul_nonneg hτ_pos.le (Real.sqrt_nonneg _)
    exact (sq_le_sq₀ (norm_nonneg _) hκ_nn).mp htot

/-- Specialization of `kappaFastConvergence_from_activation` to the canonical exponential
modulating function `expModulating n t₀`, discharging `BddAbove` automatically for any `tₐ > t₀`.
-/
theorem kappaFastConvergence_from_activation_expModulating {n : ℕ} (hn : 1 ≤ n) {t₀ tₐ : ℝ}
    {M : ℕ → ℝ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Matrix (Fin n) (Fin 1) ℝ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → ℝ} {z ξHat : ℝ → EuclideanSpace ℝ (Fin n)}
    {Mᵤ γf δf γg δg : ℝ}
    (hμ : IsModulatingFunction n t₀ (expModulating n t₀) M) (htₐ : t₀ < tₐ)
    (hz : IsBrunovskySystemTrajectory n t₀ f g u z)
    (hf : IsAffineLipschitzBound f γf δf) (hg : IsAffineLipschitzBound g γg δg)
    (hu : IsBoundedInputFrom t₀ u Mᵤ)
    (hξHat : IsModulatingObserverTrajectory n t₀ (expModulating n t₀)
      (transformedDrift n t₀ (expModulating n t₀) f)
      (transformedDrift n t₀ (expModulating n t₀) g) K u (outputOf z) ξHat)
    (hP : P.PosDef) (hQ : Q.PosDef)
    (hlyap : (brunovskyA n - K * brunovskyC n)ᵀ * P + P * (brunovskyA n - K * brunovskyC n) = -Q)
    (hϖ : 0 < lyapunovDecayRate (M 0) Mᵤ
      (inverseTransformSup n t₀ tₐ (expModulating n t₀) * γf)
      (inverseTransformSup n t₀ tₐ (expModulating n t₀) * γg)
      (eigenMax hn P hP.isHermitian) (eigenMin hn Q hQ.isHermitian)) :
    let τ := inverseTransformSup n t₀ tₐ (expModulating n t₀)
    let ϖₐ := lyapunovDecayRate (M 0) Mᵤ (τ * γf) (τ * γg)
      (eigenMax hn P hP.isHermitian) (eigenMin hn Q hQ.isHermitian)
    IsKappaFastConvergent t₀ tₐ
      (repairedPostActivationKappa n t₀ tₐ (expModulating n t₀) (M 0) δf δg ϖₐ
        (eigenMin hn P hP.isHermitian) (eigenMax hn P hP.isHermitian)
        ‖transformedState n t₀ (expModulating n t₀) z tₐ - ξHat tₐ‖)
      z (observerStateEstimate n t₀ tₐ (expModulating n t₀) ξHat) :=
  (kappaFastConvergence_from_activation hn hμ htₐ
    (bddAbove_inverseTransformSup_expModulating hn htₐ) hz hf hg hu hξHat hP hQ hlyap hϖ).2

/-- **Exact-fast convergence (`κ = 0`) for zero observer initialization and matched**
**nonlinearities**: when `ξHat t₀ = 0` and `(f, aTilde)` and `(g, bTilde)` have zero additive
offset (`δₐ = δ_b = 0`), the delayed state estimate recovers `z(t)` identically
(`‖z t - zHat t‖ = 0`) for all `t ≥ tₐ > t₀` regardless of `z(t₀)`. -/
theorem exactFastConvergence_zero_init_matched {n : ℕ} (hn : 1 ≤ n) {t₀ tₐ : ℝ}
    {μ : ℝ → ℝ} {M : ℕ → ℝ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {aTilde bTilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Matrix (Fin n) (Fin 1) ℝ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → ℝ} {z ξHat : ℝ → EuclideanSpace ℝ (Fin n)}
    {Mᵤ γₐ γ_b : ℝ}
    (hμ : IsModulatingFunction n t₀ μ M) (htₐ : t₀ < tₐ)
    (hz : IsBrunovskySystemTrajectory n t₀ f g u z)
    (hu : IsBoundedInputFrom t₀ u Mᵤ)
    (hξHat : IsModulatingObserverTrajectory n t₀ μ aTilde bTilde K u (outputOf z) ξHat)
    (hinit : ξHat t₀ = 0)
    (hP : P.PosDef) (hQ : Q.PosDef)
    (hlyap : (brunovskyA n - K * brunovskyC n)ᵀ * P + P * (brunovskyA n - K * brunovskyC n) = -Q)
    (ha : IsTransformedDriftApproximation n t₀ μ f aTilde γₐ 0)
    (hb : IsTransformedDriftApproximation n t₀ μ g bTilde γ_b 0)
    (hϖ : 0 < lyapunovDecayRate (M 0) Mᵤ γₐ γ_b (eigenMax hn P hP.isHermitian)
      (eigenMin hn Q hQ.isHermitian)) :
    IsExactFastConvergent t₀ tₐ z (observerStateEstimate n t₀ tₐ μ ξHat) := by
  refine ⟨htₐ.le, fun t ht ↦ ?_⟩
  have ht0 : t₀ < t := lt_of_lt_of_le htₐ ht
  have herr_sq := transformedError_sq_le hn hμ hz hu hξHat hP hQ hlyap ha hb hϖ ht0.le
  rw [hinit, norm_zero] at herr_sq
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero,
    zero_div] at herr_sq
  have herr0 : ‖transformedState n t₀ μ z t - ξHat t‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (transformedState n t₀ μ z t - ξHat t)])
      (norm_nonneg _)
  have hnorm_le := norm_sub_observerStateEstimate_le (t₀ := t₀) hn (hμ.ne_zero ht0) z ξHat ht
  rw [herr0, mul_zero] at hnorm_le
  exact le_antisymm hnorm_le (norm_nonneg _)

/-- **Post-activation exact-fast convergence (`κ = 0`) in `z`-coordinates**: when `f, g` are
globally Lipschitz (`δf = δg = 0`) and the transformed error vanishes at `tₐ`, the state estimate
agrees identically with `z` for all `t ≥ tₐ`. -/
theorem exactFastConvergence_from_activation {n : ℕ} (hn : 1 ≤ n) {t₀ tₐ : ℝ}
    {μ : ℝ → ℝ} {M : ℕ → ℝ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Matrix (Fin n) (Fin 1) ℝ} {P Q : Matrix (Fin n) (Fin n) ℝ}
    {u : ℝ → ℝ} {z ξHat : ℝ → EuclideanSpace ℝ (Fin n)}
    {Mᵤ γf γg : ℝ}
    (hμ : IsModulatingFunction n t₀ μ M) (htₐ : t₀ < tₐ)
    (hbdd : BddAbove ((fun s ↦ ‖(modulatingMatrix n (modulatingJet t₀ μ s))⁻¹‖) '' Set.Ici tₐ))
    (hz : IsBrunovskySystemTrajectory n t₀ f g u z)
    (hf : IsNonnegAffineBound f γf 0) (hg : IsNonnegAffineBound g γg 0)
    (hu : IsBoundedInputFrom t₀ u Mᵤ)
    (hξHat : IsModulatingObserverTrajectory n t₀ μ
      (transformedDrift n t₀ μ f) (transformedDrift n t₀ μ g) K u (outputOf z) ξHat)
    (hta_eq : transformedState n t₀ μ z tₐ = ξHat tₐ)
    (hP : P.PosDef) (hQ : Q.PosDef)
    (hlyap : (brunovskyA n - K * brunovskyC n)ᵀ * P + P * (brunovskyA n - K * brunovskyC n) = -Q)
    (hϖ : 0 < lyapunovDecayRate (M 0) Mᵤ
      (inverseTransformSup n t₀ tₐ μ * γf) (inverseTransformSup n t₀ tₐ μ * γg)
      (eigenMax hn P hP.isHermitian) (eigenMin hn Q hQ.isHermitian)) :
    IsExactFastConvergent t₀ tₐ z (observerStateEstimate n t₀ tₐ μ ξHat) := by
  refine ⟨htₐ.le, fun t ht ↦ ?_⟩
  have ht0 : t₀ < t := lt_of_lt_of_le htₐ ht
  have herr_sq := postActivation_transformedError_sq_le hn hμ htₐ hbdd hz hf hg hu hξHat
    hP hQ hlyap hϖ ht
  dsimp only at herr_sq
  rw [hta_eq, sub_self, norm_zero] at herr_sq
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul, add_zero,
    zero_div] at herr_sq
  have herr0 : ‖transformedState n t₀ μ z t - ξHat t‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (transformedState n t₀ μ z t - ξHat t)])
      (norm_nonneg _)
  have hnorm_le := norm_sub_observerStateEstimate_le (t₀ := t₀) hn (hμ.ne_zero ht0) z ξHat ht
  rw [herr0, mul_zero] at hnorm_le
  exact le_antisymm hnorm_le (norm_nonneg _)

end OriginalCoordinateConvergence

/-! ### 4. Decay-Rate Comparison and Joint Intended-Domain Non-Vacuity Witness -/

section ComparisonAndWitness

/-- **Unsquared vs. squared `λ_max(P)` denominator comparison**: there exist strictly positive
parameters `M₀, Mᵤ, γₐ, γ_b, lamMaxP, lamMinQ > 0` (with `lamMaxP < 1`) for which
`0 < literalLyapunovDecayRate M₀ Mᵤ γₐ γ_b lamMaxP lamMinQ` holds while the repaired decay rate
`lyapunovDecayRate M₀ Mᵤ γₐ γ_b lamMaxP lamMinQ` is strictly negative. -/
theorem literalLyapunovDecayRate_pos_not_implies_lyapunovDecayRate_pos :
    ∃ M₀ Mᵤ γₐ γ_b lamMaxP lamMinQ : ℝ,
      0 < M₀ ∧ 0 < Mᵤ ∧ 0 < γₐ ∧ 0 < γ_b ∧ 0 < lamMaxP ∧ lamMaxP < 1 ∧ 0 < lamMinQ ∧
      0 < literalLyapunovDecayRate M₀ Mᵤ γₐ γ_b lamMaxP lamMinQ ∧
      lyapunovDecayRate M₀ Mᵤ γₐ γ_b lamMaxP lamMinQ < 0 := by
  refine ⟨1, 1, 1, 1, 1 / 2, 2, ?_⟩
  norm_num [literalLyapunovDecayRate_apply, lyapunovDecayRate_apply]

private noncomputable def witF (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / 2 - (1 / 4000 : ℝ) * Real.sin (w 0)

private noncomputable def witG (w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + (1 / 2000 : ℝ) * Real.sin (w 0)

private noncomputable def witU (_t : ℝ) : ℝ := 1 / 2

private noncomputable def witZ (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![t ^ 2 / 2, t]

private noncomputable def witErr (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![t * Real.exp (-t), (1 + t) * Real.exp (-t)]

private noncomputable def witXiHat (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  transformedState 2 0 (expModulating 2 0) witZ t - witErr t

private noncomputable def witK : Matrix (Fin 2) (Fin 1) ℝ := !![2; 1]

private noncomputable def witP : Matrix (Fin 2) (Fin 2) ℝ := !![1 / 10, -1 / 20; -1 / 20, 1 / 10]

private noncomputable def witQ : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 10, -1 / 10; -1 / 10, 1 / 10]

private lemma fin_two_ne_zero_iff (x : Fin 2 → ℝ) :
    x ≠ 0 ↔ 0 < x 0 ^ 2 + x 1 ^ 2 := by
  constructor
  · intro hx
    by_contra hle
    push Not at hle
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)
  · intro hpos hx0
    subst hx0
    simp at hpos

private lemma witP_posDef : witP.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [witP]
  · have hpos := (fin_two_ne_zero_iff x).1 hx
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, witP, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0 - x 1)]

private lemma witQ_posDef : witQ.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [witQ]
  · have hpos := (fin_two_ne_zero_iff x).1 hx
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, witQ, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    by_cases hx0 : x 0 = 0
    · rw [hx0] at hpos ⊢
      nlinarith
    · have hx0sq : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hx0
      nlinarith [sq_nonneg (x 0 - x 1)]

private lemma wit_lyapunov :
    (brunovskyA 2 - witK * brunovskyC 2)ᵀ * witP + witP * (brunovskyA 2 - witK * brunovskyC 2) =
      -witQ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.neg_apply, Fin.sum_univ_two, Fin.sum_univ_one, witK, witP, witQ, brunovskyA_apply,
      brunovskyC_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    norm_num

private lemma exists_unit_inner_eq_eig_fin_two {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : B.IsHermitian) (k : Fin (Fintype.card (Fin 2))) :
    ∃ u : EuclideanSpace ℝ (Fin 2), ‖u‖ = 1 ∧ ⟪u, B.toEuclideanLin u⟫_ℝ = hB.eigenvalues₀ k := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hB
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  refine ⟨b k, b.orthonormal.1 k, ?_⟩
  have heig : B.toEuclideanLin (b k) = hB.eigenvalues₀ k • b k :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace k
  rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow, mul_one]

private lemma inner_fin_two (B : Matrix (Fin 2) (Fin 2) ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, B.toEuclideanLin u⟫_ℝ =
      u 0 * (B 0 0 * u 0 + B 0 1 * u 1) + u 1 * (B 1 0 * u 0 + B 1 1 * u 1) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fin.sum_univ_two,
    RCLike.inner_apply, conj_trivial]
  ring

private lemma wit_eigen_bounds (hP : witP.PosDef) (hQ : witQ.PosDef) :
    (1 / 20 : ℝ) ≤ eigenMin (by omega : 1 ≤ 2) witP hP.isHermitian ∧
    eigenMax (by omega : 1 ≤ 2) witP hP.isHermitian ≤ 3 / 20 ∧
    (1 / 20 : ℝ) ≤ eigenMin (by omega : 1 ≤ 2) witQ hQ.isHermitian := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eigenMin_def]
    obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_inner_eq_eig_fin_two hP.isHermitian _
    have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
      simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using this
    rw [← hu_eq, inner_fin_two]
    simp only [witP, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (u 0 - u 1)]
  · rw [eigenMax_def]
    obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_inner_eq_eig_fin_two hP.isHermitian _
    have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
      simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using this
    rw [← hu_eq, inner_fin_two]
    simp only [witP, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (u 0 + u 1)]
  · rw [eigenMin_def]
    obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_inner_eq_eig_fin_two hQ.isHermitian _
    have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have : ‖u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
      simpa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] using this
    rw [← hu_eq, inner_fin_two]
    simp only [witQ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (2 * u 0 - u 1), sq_nonneg (u 0)]

private lemma wit_tau_le_twelve :
    inverseTransformSup 2 0 1 (expModulating 2 0) ≤ 12 := by
  rw [inverseTransformSup_def]
  refine csSup_le ⟨‖(modulatingMatrix 2 (modulatingJet 0 (expModulating 2 0) 1))⁻¹‖,
    1, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  have ht1 : 1 ≤ t := ht
  set d : ℕ → ℝ := modulatingJet 0 (expModulating 2 0) t
  have ht0 : 0 ≤ t := by linarith
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hexp_neg1 : Real.exp (-1 : ℝ) < 1 / 2 := by
    rw [Real.exp_neg]
    exact (inv_lt_iff_one_lt_mul₀ (Real.exp_pos 1)).2 (by linarith)
  have hexp_lt : Real.exp (-t) < 1 / 2 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr (by linarith)) hexp_neg1
  have hd0_eq : d 0 = (1 - Real.exp (-t)) ^ 2 := by
    simp [d, expModulating_apply]
  have hd1_eq : d 1 = 2 * Real.exp (-t) * (1 - Real.exp (-t)) := by
    have hmod := isModulatingFunction_expModulating (by omega : 1 ≤ 2) 0
    have heq := hmod.iteratedDerivWithin_eq_iteratedDeriv (by omega : 1 ≤ 2) (by linarith : 0 < t)
    dsimp [d]
    rw [modulatingJet_apply, heq, iteratedDeriv_expModulating_eq_sum 2 1 0 t,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hexp2 : Real.exp (-(2 * t)) = Real.exp (-t) ^ 2 := by
      rw [show -(2 * t) = (-t) + (-t) by ring, Real.exp_add, sq]
    norm_num [Nat.choose]
    rw [hexp2]
    ring
  have hd0_gt : (1 / 4 : ℝ) < d 0 := by rw [hd0_eq]; nlinarith
  have hd0_ne : d 0 ≠ 0 := by linarith
  have hd1_nn : 0 ≤ d 1 := by rw [hd1_eq]; nlinarith
  have hd1_le : d 1 ≤ 1 / 2 := by rw [hd1_eq]; nlinarith [sq_nonneg (Real.exp (-t) - 1 / 2)]
  have hinv_mat : (modulatingMatrix 2 d)⁻¹ = !![1 / d 0, 0; d 1 / d 0 ^ 2, 1 / d 0] := by
    refine Matrix.inv_eq_right_inv ?_
    rw [modulatingMatrix_two]
    ext r c
    fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    · field_simp
    · field_simp; ring
    · field_simp
  have hinv_d0 : 1 / d 0 ≤ 4 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hsub_le : d 1 / d 0 ^ 2 ≤ 8 := by
    rw [div_le_iff₀ (by positivity)]
    have : (1 / 16 : ℝ) ≤ d 0 ^ 2 := by nlinarith
    nlinarith
  have hinv_sq : (1 / d 0) ^ 2 ≤ 16 := by nlinarith [show 0 ≤ 1 / d 0 by positivity]
  have hsub_sq : (d 1 / d 0 ^ 2) ^ 2 ≤ 64 := by nlinarith [show 0 ≤ d 1 / d 0 ^ 2 by positivity]
  change ‖(modulatingMatrix 2 d)⁻¹‖ ≤ 12
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, mul_pow,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hc0 : (Matrix.toEuclideanCLM (𝕜 := ℝ) (modulatingMatrix 2 d)⁻¹ x) 0 = (1 / d 0) * x 0 := by
    rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, hinv_mat]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hc1 : (Matrix.toEuclideanCLM (𝕜 := ℝ) (modulatingMatrix 2 d)⁻¹ x) 1 =
      (d 1 / d 0 ^ 2) * x 0 + (1 / d 0) * x 1 := by
    rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply, hinv_mat]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hc0, hc1]
  have h0_sq : ((1 / d 0) * x 0) ^ 2 ≤ 16 * x 0 ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hinv_sq (sq_nonneg _)
  have ha : ((d 1 / d 0 ^ 2) * x 0) ^ 2 ≤ 64 * x 0 ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hsub_sq (sq_nonneg _)
  have h1_sq : ((d 1 / d 0 ^ 2) * x 0 + (1 / d 0) * x 1) ^ 2 ≤
      2 * (64 * x 0 ^ 2 + 16 * x 1 ^ 2) := by
    nlinarith [sq_nonneg ((d 1 / d 0 ^ 2) * x 0 - (1 / d 0) * x 1)]
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]

private lemma hasDerivAt_mul_sq_at_zero {g : ℝ → ℝ} {M : ℝ}
    (hg : ∀ s, |g s| ≤ M) :
    HasDerivAt (fun s ↦ g s * (s ^ 2 / 2)) 0 0 := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, sub_zero, smul_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hM : 0 < max M 1 := by positivity
  have hrad : 0 < 2 * c / max M 1 := div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hc) hM
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hrad] with s hs
  rw [Metric.mem_ball, dist_zero_right] at hs
  have h0 : g s * (s ^ 2 / 2) - g 0 * (0 ^ 2 / 2) = g s * (s ^ 2 / 2) := by ring
  have habs : |g s * (s ^ 2 / 2)| = |g s| * (|s| ^ 2 / 2) := by
    rw [abs_mul, abs_div, abs_pow]
    norm_num
  rw [h0, Real.norm_eq_abs, Real.norm_eq_abs, habs]
  have hg_le : |g s| ≤ max M 1 := (hg s).trans (le_max_left M 1)
  have hs_le : |s| ≤ 2 * c / max M 1 := le_of_lt hs
  have hprod : |g s| * (|s| ^ 2 / 2) ≤ max M 1 * ((2 * c / max M 1) * |s| / 2) := by
    refine mul_le_mul hg_le ?_ (by positivity) hM.le
    have : |s| ^ 2 ≤ (2 * c / max M 1) * |s| := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hs_le (abs_nonneg s)
    linarith
  have hsimp : max M 1 * ((2 * c / max M 1) * |s| / 2) = c * |s| := by
    field_simp [hM.ne']
  linarith

private lemma wit_isBrunovskyTrajectory :
    IsBrunovskySystemTrajectory 2 0 witF witG witU witZ := by
  intro t _
  rw [hasDerivAt_pi, Fin.forall_fin_two]
  constructor
  · have hd : HasDerivAt (fun s : ℝ ↦ (witZ s).ofLp 0) t t := by
      simpa [witZ] using ((hasDerivAt_pow 2 t).div_const 2)
    have hrhs : (brunovskyA 2 *ᵥ (witZ t).ofLp + psiVec 2 witF witG (witZ t) (witU t)) 0 = t := by
      simp [brunovskyA_mulVec_apply, psiVec_apply, witZ]
    exact hd.congr_deriv hrhs.symm
  · have hd : HasDerivAt (fun s : ℝ ↦ (witZ s).ofLp 1) 1 t := by
      simpa [witZ] using hasDerivAt_id' t
    have hrhs : (brunovskyA 2 *ᵥ (witZ t).ofLp + psiVec 2 witF witG (witZ t) (witU t)) 1 = 1 := by
      simp only [Pi.add_apply, brunovskyA_mulVec_apply, psiVec_apply]
      norm_num [witF, witG, witU]
      ring
    exact hd.congr_deriv hrhs.symm

private lemma witKC_mulVec_apply (v : Fin 2 → ℝ) (i : Fin 2) :
    ((witK * brunovskyC 2) *ᵥ v) i = witK i 0 * v 0 := by
  change dotProduct ((witK * brunovskyC 2) i) v = witK i 0 * v 0
  rw [dotProduct, Fin.sum_univ_two, Matrix.mul_apply, Matrix.mul_apply,
    Fin.sum_univ_one, Fin.sum_univ_one, brunovskyC_apply, brunovskyC_apply]
  norm_num

private lemma hasDerivAt_witErr (t : ℝ) :
    HasDerivAt (fun s ↦ (witErr s).ofLp)
      ((brunovskyA 2 - witK * brunovskyC 2) *ᵥ (witErr t).ofLp) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  rw [hasDerivAt_pi, Fin.forall_fin_two]
  constructor
  · have hd0 : HasDerivAt (fun s ↦ (witErr s).ofLp 0) ((1 - t) * Real.exp (-t)) t := by
      change HasDerivAt (fun s ↦ s * Real.exp (-s)) ((1 - t) * Real.exp (-t)) t
      exact ((hasDerivAt_id' t).mul hexp).congr_deriv (by ring)
    have hrhs : ((brunovskyA 2 - witK * brunovskyC 2) *ᵥ (witErr t).ofLp) 0 =
        (1 - t) * Real.exp (-t) := by
      rw [Matrix.sub_mulVec, Pi.sub_apply, brunovskyA_mulVec_apply, witKC_mulVec_apply]
      simp only [witK, witErr, Fin.val_zero, Matrix.of_apply, Matrix.cons_val_zero]
      norm_num
      ring
    exact hd0.congr_deriv hrhs.symm
  · have hd1 : HasDerivAt (fun s ↦ (witErr s).ofLp 1) (-t * Real.exp (-t)) t := by
      change HasDerivAt (fun s ↦ (1 + s) * Real.exp (-s)) (-t * Real.exp (-t)) t
      exact (((hasDerivAt_id' t).const_add 1).mul hexp).congr_deriv (by ring)
    have hrhs : ((brunovskyA 2 - witK * brunovskyC 2) *ᵥ (witErr t).ofLp) 1 =
        -t * Real.exp (-t) := by
      rw [Matrix.sub_mulVec, Pi.sub_apply, brunovskyA_mulVec_apply, witKC_mulVec_apply]
      simp only [witK, witErr, Fin.val_one, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      norm_num
    exact hd1.congr_deriv hrhs.symm

private lemma hasDerivAt_transformedState_witZ_zero :
    HasDerivAt (fun s ↦ (transformedState 2 0 (expModulating 2 0) witZ s).ofLp) 0 0 := by
  let μ := expModulating 2 0
  have hμ_diff : HasDerivAt μ 0 0 := by
    have h1 := ((contDiff_expModulating 2 0).differentiable (by simp) (0 : ℝ)).hasDerivAt
    rw [← iteratedDeriv_one, iteratedDeriv_expModulating_eq_zero_of_lt (by omega : 1 < 2) 0] at h1
    exact h1
  rw [hasDerivAt_pi, Fin.forall_fin_two]
  constructor
  · have hfn : (fun s ↦ (transformedState 2 0 (expModulating 2 0) witZ s).ofLp 0) =
        fun s ↦ μ s * (s ^ 2 / 2) := by
      ext s
      rw [transformedState_ofLp, modulatingMatrix_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [witZ, μ]
    rw [hfn, Pi.zero_apply]
    have hsq_diff : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) 0 0 :=
      ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).congr_deriv (by norm_num)
    exact (hμ_diff.mul hsq_diff).congr_deriv (by norm_num)
  · have hfn : (fun s ↦ (transformedState 2 0 (expModulating 2 0) witZ s).ofLp 1) =
        fun s ↦ (-modulatingJet 0 μ s 1) * (s ^ 2 / 2) + μ s * s := by
      ext s
      rw [transformedState_ofLp, modulatingMatrix_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      simp [witZ, μ]
    rw [hfn, Pi.zero_apply]
    have hjet_bdd : ∀ s, |-modulatingJet 0 μ s 1| ≤ expModulatingBound 2 1 := by
      intro s
      rw [abs_neg, modulatingJet_apply, iteratedDerivWithin_succ]
      by_cases hs : 0 ≤ s
      · have hmod := isModulatingFunction_expModulating (by omega : 1 ≤ 2) 0
        rw [← iteratedDerivWithin_succ]
        exact hmod.abs_iteratedDerivWithin_le (by omega) hs
      · have hnot : s ∉ closure (Set.Ici (0 : ℝ)) := by
          rw [closure_Ici]
          exact hs
        rw [derivWithin_zero_of_notMem_closure hnot, abs_zero]
        exact (isModulatingFunction_expModulating (by omega : 1 ≤ 2) 0).M_nonneg (by omega)
    have hd_first := hasDerivAt_mul_sq_at_zero hjet_bdd
    have hμ0 : μ 0 = 0 := by simp [μ, expModulating_apply]
    have hd_second : HasDerivAt (fun s : ℝ ↦ μ s * s) 0 0 :=
      (hμ_diff.mul (hasDerivAt_id' (0 : ℝ))).congr_deriv (by simp [hμ0])
    exact (hd_first.add hd_second).congr_deriv (by norm_num)

private lemma wit_isObserverTrajectory :
    IsModulatingObserverTrajectory 2 0 (expModulating 2 0)
      (transformedDrift 2 0 (expModulating 2 0) witF)
      (transformedDrift 2 0 (expModulating 2 0) witG)
      witK witU (outputOf witZ) witXiHat := by
  let μ := expModulating 2 0
  let yHat : ℝ → ℝ := fun t ↦ outputOf witZ t - (witErr t).ofLp 0 / μ t
  have h0 : transformedState 2 0 (expModulating 2 0) witZ 0 = 0 :=
    transformedState_t0_eq_zero (isModulatingFunction_expModulating (by omega : 1 ≤ 2) 0) witZ
  have hxi0 : witXiHat 0 = -witErr 0 := by rw [witXiHat, h0, zero_sub]
  refine IsModulatingObserverTrajectory.of_yHat (yHat := yHat) ?_ ?_ ?_
  · intro _
    rw [hxi0]
    simp [witErr]
  · intro _ t ht
    rcases eq_or_lt_of_le ht with rfl | hgt
    · rw [hxi0]
      simp [witErr, expModulating_apply]
    · have hμt : μ t ≠ 0 := expModulating_ne_zero_of_gt 2 hgt
      have hξ0 : transformedState 2 0 μ witZ t 0 = μ t * outputOf witZ t :=
        transformedState_coord_zero (by omega : 1 ≤ 2) 0 μ witZ t
      change transformedState 2 0 μ witZ t 0 - (witErr t).ofLp 0 =
        μ t * (outputOf witZ t - (witErr t).ofLp 0 / μ t)
      rw [hξ0]
      field_simp [hμt]
  · intro t ht
    have herr := hasDerivAt_witErr t
    have hy_diff : μ t * (outputOf witZ t - yHat t) = (witErr t).ofLp 0 := by
      rcases eq_or_lt_of_le ht with rfl | hgt
      · simp [μ, expModulating_apply, witErr]
      · have hμt : μ t ≠ 0 := expModulating_ne_zero_of_gt 2 hgt
        dsimp [yHat]
        field_simp [hμt]
        ring
    have hkc : (witK * brunovskyC 2) *ᵥ (witErr t).ofLp =
        (μ t * (outputOf witZ t - yHat t)) • fun i ↦ witK i 0 := by
      rw [hy_diff]
      ext i
      rw [witKC_mulVec_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    rcases eq_or_lt_of_le ht with rfl | hgt
    · have hξ0_deriv := hasDerivAt_transformedState_witZ_zero
      have hsub : HasDerivAt (fun s ↦ (witXiHat s).ofLp)
          (0 - (brunovskyA 2 - witK * brunovskyC 2) *ᵥ (witErr 0).ofLp) 0 := hξ0_deriv.sub herr
      have hμ0 : expModulating 2 0 0 = 0 := by simp [expModulating_apply]
      have hout0 : outputOf witZ 0 = 0 := by simp [outputOf_apply, witZ]
      have hrhs :
          (0 : Fin 2 → ℝ) - (brunovskyA 2 - witK * brunovskyC 2) *ᵥ (witErr 0).ofLp =
          brunovskyA 2 *ᵥ (witXiHat 0).ofLp +
            outputOf witZ 0 • modulatingBAlpha 2 (modulatingJet 0 (expModulating 2 0) 0) +
            (expModulating 2 0 0 *
              (transformedDrift 2 0 (expModulating 2 0) witF 0 (witXiHat 0) +
                transformedDrift 2 0 (expModulating 2 0) witG 0 (witXiHat 0) * witU 0)) •
              (fun i ↦ brunovskyB0 2 i 0) +
            (expModulating 2 0 0 * (outputOf witZ 0 - yHat 0)) • fun i ↦ witK i 0 := by
        have hkc0 : (witK * brunovskyC 2) *ᵥ (witErr 0).ofLp =
            (expModulating 2 0 0 * (outputOf witZ 0 - yHat 0)) • fun i ↦ witK i 0 := hkc
        rw [← hkc0, hout0, zero_smul, add_zero, hμ0, zero_mul, zero_smul, add_zero,
          zero_sub, hxi0, WithLp.ofLp_neg, Matrix.mulVec_neg, Matrix.sub_mulVec]
        ext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
        ring
      exact hrhs ▸ hsub
    · have hξ_deriv := hasDerivAt_transformedState (by omega : 1 ≤ 2)
        (isModulatingFunction_expModulating (by omega : 1 ≤ 2) 0) wit_isBrunovskyTrajectory hgt
      have hsub : HasDerivAt (fun s ↦ (witXiHat s).ofLp) _ t := hξ_deriv.sub herr
      have hcancel : ∀ w₁ w₂ : EuclideanSpace ℝ (Fin 2),
          witF w₁ + witG w₁ * witU t = witF w₂ + witG w₂ * witU t := by
        intro w₁ w₂
        dsimp [witF, witG, witU]
        ring
      have hdrift_eq :
          transformedDrift 2 0 μ witF t (transformedState 2 0 μ witZ t) +
            transformedDrift 2 0 μ witG t (transformedState 2 0 μ witZ t) * witU t =
          transformedDrift 2 0 μ witF t (witXiHat t) +
            transformedDrift 2 0 μ witG t (witXiHat t) * witU t := by
        simp only [transformedDrift_apply]
        exact hcancel _ _
      have hrhs :
          (brunovskyA 2 *ᵥ (transformedState 2 0 μ witZ t).ofLp +
              outputOf witZ t • modulatingBAlpha 2 (modulatingJet 0 μ t) +
              (μ t *
                (transformedDrift 2 0 μ witF t (transformedState 2 0 μ witZ t) +
                  transformedDrift 2 0 μ witG t (transformedState 2 0 μ witZ t) * witU t)) •
                fun i ↦ brunovskyB0 2 i 0) -
            (brunovskyA 2 - witK * brunovskyC 2) *ᵥ (witErr t).ofLp =
          brunovskyA 2 *ᵥ (witXiHat t).ofLp +
            outputOf witZ t • modulatingBAlpha 2 (modulatingJet 0 μ t) +
            (μ t *
              (transformedDrift 2 0 μ witF t (witXiHat t) +
                transformedDrift 2 0 μ witG t (witXiHat t) * witU t)) •
              (fun i ↦ brunovskyB0 2 i 0) +
            (μ t * (outputOf witZ t - yHat t)) • fun i ↦ witK i 0 := by
        rw [hdrift_eq, ← hkc, Matrix.sub_mulVec]
        simp only [witXiHat, WithLp.ofLp_sub, Matrix.mulVec_sub]
        ext i
        simp only [Pi.sub_apply, Pi.add_apply]
        ring
      exact hrhs ▸ hsub

/-- **Joint intended-domain non-vacuity witness on `Fin 2`**: there exist genuinely nonlinear
functions `(f, g)` satisfying `IsAffineLipschitzBound`, a bounded input `u`, a time-varying
system trajectory `z` (`z 0 ≠ z 1`, `f (z 0) ≠ f (z 1)`, `g (z 0) ≠ g (z 1)`), gain `K`,
positive-definite Lyapunov matrices `P, Q`, and a modulating observer trajectory `ξHat` with
`ξHat 0 ≠ 0` such that `0 < lyapunovDecayRate ...` and `IsKappaFastConvergent` hold jointly. -/
theorem exists_fin_two_observer_witness :
    ∃ (f g : EuclideanSpace ℝ (Fin 2) → ℝ) (u : ℝ → ℝ)
      (K : Matrix (Fin 2) (Fin 1) ℝ) (P Q : Matrix (Fin 2) (Fin 2) ℝ)
      (hP : P.PosDef) (hQ : Q.PosDef)
      (z ξHat : ℝ → EuclideanSpace ℝ (Fin 2)) (κ : ℝ),
      IsBrunovskySystemTrajectory 2 0 f g u z ∧
      IsAffineLipschitzBound f (1 / 4000) (1 / 100) ∧
      IsAffineLipschitzBound g (1 / 2000) (1 / 100) ∧
      IsBoundedInputFrom 0 u (1 / 2) ∧
      IsModulatingFunction 2 0 (expModulating 2 0) (expModulatingTightBound 2) ∧
      (brunovskyA 2 - K * brunovskyC 2)ᵀ * P + P * (brunovskyA 2 - K * brunovskyC 2) = -Q ∧
      IsModulatingObserverTrajectory 2 0 (expModulating 2 0)
        (transformedDrift 2 0 (expModulating 2 0) f)
        (transformedDrift 2 0 (expModulating 2 0) g) K u (outputOf z) ξHat ∧
      0 < lyapunovDecayRate (expModulatingTightBound 2 0) (1 / 2)
        (inverseTransformSup 2 0 1 (expModulating 2 0) * (1 / 4000))
        (inverseTransformSup 2 0 1 (expModulating 2 0) * (1 / 2000))
        (eigenMax (by omega : 1 ≤ 2) P hP.isHermitian)
        (eigenMin (by omega : 1 ≤ 2) Q hQ.isHermitian) ∧
      IsKappaFastConvergent 0 1 κ z (observerStateEstimate 2 0 1 (expModulating 2 0) ξHat) ∧
      ξHat 0 ≠ 0 ∧ z 0 ≠ z 1 ∧ f (z 0) ≠ f (z 1) ∧ g (z 0) ≠ g (z 1) := by
  have hP : witP.PosDef := witP_posDef
  have hQ : witQ.PosDef := witQ_posDef
  have hμ := isModulatingFunction_expModulating_tight (by omega : 1 ≤ 2) 0
  have hf_lip : IsAffineLipschitzBound witF (1 / 4000) (1 / 100) := by
    refine ⟨by norm_num, by norm_num, fun z₁ z₂ ↦ ?_⟩
    have hsin : |Real.sin (z₁ 0) - Real.sin (z₂ 0)| ≤ |z₁ 0 - z₂ 0| :=
      Real.abs_sin_sub_sin_le (z₁ 0) (z₂ 0)
    have hcoord : |z₁ 0 - z₂ 0| ≤ ‖z₁ - z₂‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z₁ - z₂) 0
    have habs : |witF z₁ - witF z₂| ≤ (1 / 4000 : ℝ) * ‖z₁ - z₂‖ := by
      have hsub : witF z₁ - witF z₂ = -(1 / 4000 : ℝ) * (Real.sin (z₁ 0) - Real.sin (z₂ 0)) := by
        dsimp [witF]; ring
      rw [hsub, abs_mul, abs_neg, abs_of_pos (by norm_num)]
      exact mul_le_mul_of_nonneg_left (hsin.trans hcoord) (by norm_num)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs, mul_pow] at hsq
    linarith [ (by positivity : (0 : ℝ) ≤ (1 / 100 : ℝ) ^ 2) ]
  have hg_lip : IsAffineLipschitzBound witG (1 / 2000) (1 / 100) := by
    refine ⟨by norm_num, by norm_num, fun z₁ z₂ ↦ ?_⟩
    have hsin : |Real.sin (z₁ 0) - Real.sin (z₂ 0)| ≤ |z₁ 0 - z₂ 0| :=
      Real.abs_sin_sub_sin_le (z₁ 0) (z₂ 0)
    have hcoord : |z₁ 0 - z₂ 0| ≤ ‖z₁ - z₂‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (z₁ - z₂) 0
    have habs : |witG z₁ - witG z₂| ≤ (1 / 2000 : ℝ) * ‖z₁ - z₂‖ := by
      have hsub : witG z₁ - witG z₂ = (1 / 2000 : ℝ) * (Real.sin (z₁ 0) - Real.sin (z₂ 0)) := by
        dsimp [witG]; ring
      rw [hsub, abs_mul, abs_of_pos (by norm_num)]
      exact mul_le_mul_of_nonneg_left (hsin.trans hcoord) (by norm_num)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs, mul_pow] at hsq
    linarith [ (by positivity : (0 : ℝ) ≤ (1 / 100 : ℝ) ^ 2) ]
  have hu_bdd : IsBoundedInputFrom 0 witU (1 / 2) := ⟨by norm_num, fun _ _ ↦ by simp [witU]⟩
  have hϖ_pos :
      0 < lyapunovDecayRate (expModulatingTightBound 2 0) (1 / 2)
        (inverseTransformSup 2 0 1 (expModulating 2 0) * (1 / 4000))
        (inverseTransformSup 2 0 1 (expModulating 2 0) * (1 / 2000))
        (eigenMax (by omega : 1 ≤ 2) witP hP.isHermitian)
        (eigenMin (by omega : 1 ≤ 2) witQ hQ.isHermitian) := by
    obtain ⟨hPmin, hPmax, hQmin⟩ := wit_eigen_bounds hP hQ
    set lamMaxP := eigenMax (by omega : 1 ≤ 2) witP hP.isHermitian
    set lamMinQ := eigenMin (by omega : 1 ≤ 2) witQ hQ.isHermitian
    set τ := inverseTransformSup 2 0 1 (expModulating 2 0)
    have hPmax_ge : (1 / 20 : ℝ) ≤ lamMaxP :=
      hPmin.trans (eigenMin_le_eigenMax (by omega : 1 ≤ 2) hP.isHermitian)
    have hPmax_pos : 0 < lamMaxP := by linarith
    have hτ_nn : 0 ≤ τ :=
      (inverseTransformSup_pos (by omega : 1 ≤ 2) hμ (by norm_num : (0 : ℝ) < 1)
        (bddAbove_inverseTransformSup_expModulating (by omega : 1 ≤ 2) (by norm_num))).le
    have hτ_le : τ ≤ 12 := wit_tau_le_twelve
    have hτ_sq : τ ^ 2 ≤ 144 := by nlinarith
    have hdiv1 : (1 / 3 : ℝ) ≤ lamMinQ / lamMaxP := (le_div_iff₀ hPmax_pos).mpr (by linarith)
    have hnum_le : (τ * (1 / 4000 : ℝ)) ^ 2 + (τ * (1 / 2000 : ℝ)) ^ 2 ≤ 45 / 1000000 := by
      nlinarith
    have hdiv2 : ((τ * (1 / 4000 : ℝ)) ^ 2 + (τ * (1 / 2000 : ℝ)) ^ 2) / lamMaxP ≤
        900 / 1000000 := by
      rw [div_le_iff₀ hPmax_pos]
      nlinarith
    rw [lyapunovDecayRate_apply]
    have hM0 : expModulatingTightBound 2 0 = 1 := by simp [expModulatingTightBound_apply]
    rw [hM0, one_mul]
    have hexpand :
        lamMaxP * (1 + (1 / 2 : ℝ) ^ 2 +
            ((τ * (1 / 4000 : ℝ)) ^ 2 + (τ * (1 / 2000 : ℝ)) ^ 2) / lamMaxP ^ 2) =
          lamMaxP * (5 / 4) +
            ((τ * (1 / 4000 : ℝ)) ^ 2 + (τ * (1 / 2000 : ℝ)) ^ 2) / lamMaxP := by
      field_simp [hPmax_pos.ne']
      ring
    rw [hexpand]
    linarith
  have hconv := kappaFastConvergence_from_activation_expModulating (by omega : 1 ≤ 2) hμ
    (by norm_num : (0 : ℝ) < 1) wit_isBrunovskyTrajectory hf_lip hg_lip hu_bdd
    wit_isObserverTrajectory hP hQ wit_lyapunov hϖ_pos
  refine ⟨witF, witG, witU, witK, witP, witQ, hP, hQ, witZ, witXiHat, _,
    wit_isBrunovskyTrajectory, hf_lip, hg_lip, hu_bdd, hμ, wit_lyapunov,
    wit_isObserverTrajectory, hϖ_pos, hconv, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h0
    have hξ0 : transformedState 2 0 (expModulating 2 0) witZ 0 = 0 :=
      transformedState_t0_eq_zero hμ witZ
    simp [witXiHat, hξ0, witErr] at h1
  · intro h01
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h01
    simp [witZ] at h1
  · intro hf01
    have hsin_pos : 0 < Real.sin (1 / 2 : ℝ) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    have hf0 : witF (witZ 0) = 1 / 2 := by
      change 1 / 2 - (1 / 4000 : ℝ) * Real.sin ((0 : ℝ) ^ 2 / 2) = 1 / 2
      simp
    have hf1 : witF (witZ 1) = 1 / 2 - (1 / 4000 : ℝ) * Real.sin (1 / 2) := by
      change 1 / 2 - (1 / 4000 : ℝ) * Real.sin ((1 : ℝ) ^ 2 / 2) = _
      norm_num
    rw [hf0, hf1] at hf01
    linarith
  · intro hg01
    have hsin_pos : 0 < Real.sin (1 / 2 : ℝ) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    have hg0 : witG (witZ 0) = 1 := by
      change 1 + (1 / 2000 : ℝ) * Real.sin ((0 : ℝ) ^ 2 / 2) = 1
      simp
    have hg1 : witG (witZ 1) = 1 + (1 / 2000 : ℝ) * Real.sin (1 / 2) := by
      change 1 + (1 / 2000 : ℝ) * Real.sin ((1 : ℝ) ^ 2 / 2) = _
      norm_num
    rw [hg0, hg1] at hg01
    linarith

end ComparisonAndWitness

end Papers.arxiv_2412_18471
