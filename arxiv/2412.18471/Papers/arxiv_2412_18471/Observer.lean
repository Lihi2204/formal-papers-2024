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

public import PaperLib.Analysis.Matrix.RayleighBound
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2412_18471.Preliminaries
public import Papers.arxiv_2412_18471.Transformation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Modulating-Function-Based Observer Dynamics and Lyapunov Estimates

This module formalizes the transformed observer equations, activation-time criterion, inverse
transformation supremum, and quadratic Lyapunov derivative estimates in Section 3.2 of Bahia Hadj
Ali, Ania Adil, and Fazia Bedouhene, *"Modulating function-based fast convergent observer for the
Coupled Tanks system"* (`arXiv:2412.18471v1`), under standard Lean axioms.

## Main declarations

* **Transformed system and observer equations**: `IsModulatingFunction.M_zero_pos`,
  `modulatingJet`, `transformedState`, `transformedDrift`, `modulatingH`, `lemma1_modulatingH_eq`,
  `hasDerivWithinAt_transformedState`, `hasDerivAt_transformedState`,
  `hasDerivAt_transformedState_eq_modulatingGH`, `IsModulatingObserverTrajectory`,
  `observerStateEstimate`, `hasDerivWithinAt_observerError`, `hasDerivAt_observerError`, and
  `continuousOn_observerError`.
* **Activation time and inverse-transformation supremum**: `det_modulatingMatrix_expModulating`,
  `det_modulatingMatrix_expModulating_gt_iff`, `det_modulatingMatrix_expModulating_gt_of_gt`,
  `inverseTransformSup`, `le_inverseTransformSup`, `inverseTransformSup_pos`,
  `bddAbove_inverseTransformSup_of_det_ge`, and `bddAbove_inverseTransformSup_expModulating`.
* **Spectral Rayleigh helpers and inhomogeneous Grönwall estimate**: `eigenMax`, `eigenMin`,
  `eigenMin_mul_norm_sq_le`, `le_eigenMax_mul_norm_sq`, `gronwall_inhomogeneous_exp`,
  `hasDerivWithinAt_quadraticForm`, `lyapunovDecayRate`, `literalLyapunovDecayRate`, and
  `lyapunov_deriv_bound`.

## Source correspondence

Corresponds to `moad.tex`, Section 3.1 (Lemma 1 `H_n`) and
Section 3.2:
* Transformed ODE and output injection (`\eqref{eq:xi}`, Lemma 1 `H_n`, `\eqref{eq:refor G_n}`,
  `\eqref{equ:dot-xi}`): `transformedState`, `transformedDrift`, `modulatingH`,
  `lemma1_modulatingH_eq`, `hasDerivAt_transformedState`,
  `hasDerivAt_transformedState_eq_modulatingGH`.
* Observer ODE (`\eqref{equ:dot-hatxi}`) and delayed state estimate (`\eqref{eq:hat z}`):
  `IsModulatingObserverTrajectory`, `observerStateEstimate`, `hasDerivAt_observerError`.
* Activation time (`\eqref{eq:t_a}`) and post-activation inverse norm bound `\tau_{t_a}`:
  `det_modulatingMatrix_expModulating_gt_iff`, `inverseTransformSup`,
  `bddAbove_inverseTransformSup_of_det_ge`, `bddAbove_inverseTransformSup_expModulating`.
* Decay rate `\varpi` and Lyapunov differential inequality: `lyapunovDecayRate`,
  `literalLyapunovDecayRate`, `gronwall_inhomogeneous_exp`, `lyapunov_deriv_bound`.

## Formalization Notes

* In Theorem 1 of `moad.tex`, the denominator of
  `(\gamma_f^2 + \gamma_g^2) / \lambda_{\max}(\mathcal{P})` omits the square on
  `\lambda_{\max}(\mathcal{P})` needed to factor `\lambda_{\max}(\mathcal{P})` out of the
  Young-inequality bound (`literalLyapunovDecayRate` vs `lyapunovDecayRate`).
-/

public section

open Filter Set Matrix
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2412_18471

/-! ### 1. Modulating Jets, Transformed State, and Transformed Drift -/

section TransformedSystem

/-- For every `n`-th order modulating function, the zeroth bound constant `M 0` is strictly
positive. -/
theorem IsModulatingFunction.M_zero_pos {n : ℕ} {t₀ : ℝ} {μ : ℝ → ℝ} {M : ℕ → ℝ}
    (hμ : IsModulatingFunction n t₀ μ M) : 0 < M 0 :=
  lt_of_lt_of_le (abs_pos.mpr (hμ.ne_zero (by linarith : t₀ < t₀ + 1)))
    (hμ.abs_le (by linarith : t₀ ≤ t₀ + 1))

/-- The `k`-th right-sided derivative jet `μ^{(k)}(t)` of a modulating function `μ` on
`[t₀, ∞)`. -/
noncomputable def modulatingJet (t₀ : ℝ) (μ : ℝ → ℝ) (t : ℝ) (k : ℕ) : ℝ :=
  iteratedDerivWithin k μ (Set.Ici t₀) t

/-- Definitional unfolding of `modulatingJet`. -/
theorem modulatingJet_def (t₀ : ℝ) (μ : ℝ → ℝ) (t : ℝ) (k : ℕ) :
    modulatingJet t₀ μ t k = iteratedDerivWithin k μ (Set.Ici t₀) t := by rfl

/-- Evaluation of `modulatingJet`. -/
@[simp, grind =]
theorem modulatingJet_apply (t₀ : ℝ) (μ : ℝ → ℝ) (t : ℝ) (k : ℕ) :
    modulatingJet t₀ μ t k = iteratedDerivWithin k μ (Set.Ici t₀) t := by rfl

/-- The zeroth entry of `modulatingJet` is `μ t`. -/
theorem modulatingJet_zero (t₀ : ℝ) (μ : ℝ → ℝ) (t : ℝ) :
    modulatingJet t₀ μ t 0 = μ t := by
  rw [modulatingJet_apply, iteratedDerivWithin_zero]

/-- On `[t₀, ∞)`, every jet entry `k < n` of a modulating function has right-sided derivative
`modulatingJet t₀ μ t (k + 1)` within `[t₀, ∞)`. -/
theorem hasDerivWithinAt_modulatingJet {n : ℕ} {t₀ t : ℝ} {μ : ℝ → ℝ} {M : ℕ → ℝ}
    (hμ : IsModulatingFunction n t₀ μ M) (ht : t₀ ≤ t) {k : ℕ} (hk : k < n) :
    HasDerivWithinAt (fun s ↦ modulatingJet t₀ μ s k) (modulatingJet t₀ μ t (k + 1))
      (Set.Ici t₀) t := by
  have hdiff : DifferentiableOn ℝ (iteratedDerivWithin k μ (Set.Ici t₀)) (Set.Ici t₀) :=
    hμ.contDiffOn.differentiableOn_iteratedDerivWithin (Nat.cast_lt.mpr hk) (uniqueDiffOn_Ici t₀)
  have hdat := (hdiff t ht).hasDerivWithinAt
  simpa only [modulatingJet_apply, iteratedDerivWithin_succ] using hdat

/-- At any strict interior time `t > t₀`, every jet entry `k < n` has ordinary derivative
`modulatingJet t₀ μ t (k + 1)`. -/
theorem hasDerivAt_modulatingJet {n : ℕ} {t₀ t : ℝ} {μ : ℝ → ℝ} {M : ℕ → ℝ}
    (hμ : IsModulatingFunction n t₀ μ M) (ht : t₀ < t) {k : ℕ} (hk : k < n) :
    HasDerivAt (fun s ↦ modulatingJet t₀ μ s k) (modulatingJet t₀ μ t (k + 1)) t :=
  (hasDerivWithinAt_modulatingJet hμ ht.le hk).hasDerivAt (Ici_mem_nhds ht)

/-- The modulating transformed state `ξ(t) = T_n(μ(t)) z(t)` in `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def transformedState (n : ℕ) (t₀ : ℝ) (μ : ℝ → ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (modulatingMatrix n (modulatingJet t₀ μ t) *ᵥ (z t).ofLp)

/-- Definitional unfolding of `transformedState`. -/
theorem transformedState_def (n : ℕ) (t₀ : ℝ) (μ : ℝ → ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    transformedState n t₀ μ z t =
      WithLp.toLp 2 (modulatingMatrix n (modulatingJet t₀ μ t) *ᵥ (z t).ofLp) := by rfl

/-- Underlying coordinate vector of `transformedState`. -/
@[simp, grind =]
theorem transformedState_ofLp (n : ℕ) (t₀ : ℝ) (μ : ℝ → ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (transformedState n t₀ μ z t).ofLp =
      modulatingMatrix n (modulatingJet t₀ μ t) *ᵥ (z t).ofLp := by rfl

/-- Coordinate evaluation of `transformedState`. -/
theorem transformedState_apply (n : ℕ) (t₀ : ℝ) (μ : ℝ → ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin n) :
    transformedState n t₀ μ z t i =
      (modulatingMatrix n (modulatingJet t₀ μ t) *ᵥ (z t).ofLp) i := by rfl

/-- At the initial time `t₀`, `transformedState` vanishes identically for any trajectory `z`. -/
theorem transformedState_t0_eq_zero {n : ℕ} {t₀ : ℝ} {μ : ℝ → ℝ} {M : ℕ → ℝ}
    (hμ : IsModulatingFunction n t₀ μ M) (z : ℝ → EuclideanSpace ℝ (Fin n)) :
    transformedState n t₀ μ z t₀ = 0 := by
  ext i
  have hmat : modulatingMatrix n (modulatingJet t₀ μ t₀) = 0 :=
    modulatingMatrix_eq_zero_of_forall_lt fun k hk ↦ by
      rw [modulatingJet_apply]
      exact hμ.iteratedDerivWithin_t0_eq_zero hk
  simp [transformedState_apply, hmat]

/-- For `1 ≤ n`, the first coordinate of `transformedState` satisfies `ξ₁(t) = μ(t) y(t)`. -/
theorem transformedState_coord_zero {n : ℕ} (hn : 1 ≤ n) (t₀ : ℝ) (μ : ℝ → ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    transformedState n t₀ μ z t ⟨0, hn⟩ = μ t * outputOf z t := by
  rw [transformedState_apply, modulatingMatrix_mulVec_zero hn, modulatingJet_zero,
    outputOf_apply, dite_eq_left (by omega : 0 < n)]

/-- Transformed drift nonlinearity `f(T_n(μ(t))⁻¹ ξ)`. -/
noncomputable def transformedDrift (n : ℕ) (t₀ : ℝ) (μ : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f (WithLp.toLp 2 ((modulatingMatrix n (modulatingJet t₀ μ t))⁻¹ *ᵥ ξ.ofLp))

/-- Definitional unfolding of `transformedDrift`. -/
theorem transformedDrift_def (n : ℕ) (t₀ : ℝ) (μ : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    transformedDrift n t₀ μ f t ξ =
      f (WithLp.toLp 2 ((modulatingMatrix n (modulatingJet t₀ μ t))⁻¹ *ᵥ ξ.ofLp)) := by rfl

/-- Evaluation of `transformedDrift`. -/
@[simp, grind =]
theorem transformedDrift_apply (n : ℕ) (t₀ : ℝ) (μ : ℝ → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    transformedDrift n t₀ μ f t ξ =
      f (WithLp.toLp 2 ((modulatingMatrix n (modulatingJet t₀ μ t))⁻¹ *ᵥ ξ.ofLp)) := by rfl

/-- On the transformed state `ξ(t) = T_n(μ(t)) z(t)`, `transformedDrift` recovers `f(z(t))`
whenever `1 ≤ n` and `μ(t) ≠ 0`. -/
theorem transformedDrift_transformedState {n : ℕ} (hn : 1 ≤ n) {t₀ t : ℝ} {μ : ℝ → ℝ}
    (hμt : μ t ≠ 0) (f : EuclideanSpace ℝ (Fin n) → ℝ) (z : ℝ → EuclideanSpace ℝ (Fin n)) :
    transformedDrift n t₀ μ f t (transformedState n t₀ μ z t) = f (z t) := by
  rw [transformedDrift_apply, transformedState_ofLp, Matrix.mulVec_mulVec]
  have hd0 : modulatingJet t₀ μ t 0 ≠ 0 := by
    rw [modulatingJet_zero]
    exact hμt
  have hunit : IsUnit (modulatingMatrix n (modulatingJet t₀ μ t)) :=
    (isUnit_modulatingMatrix_iff hn _).2 hd0
  have hdet : IsUnit (modulatingMatrix n (modulatingJet t₀ μ t)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hunit
  rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

private lemma brunovskyB0_col_eq_single {n : ℕ} (hn : 1 ≤ n) :
    (fun i : Fin n ↦ brunovskyB0 n i 0) =
      Pi.single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (1 : ℝ) := by
  ext i
  rw [brunovskyB0_apply, Pi.single_apply]
  by_cases hi : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  · subst hi
    rw [ite_eq_left (by dsimp; omega), ite_eq_left rfl]
  · have hne : (i : ℕ) + 1 ≠ n := fun heq ↦ hi (Fin.ext (by dsimp; omega))
    rw [ite_eq_right hne, ite_eq_right hi]

/-- Transformed nonlinear input vector
`H_n(μ(t), ξ, u) = T_n(μ(t)) *ᵥ Ψ(T_n(μ(t))⁻¹ *ᵥ ξ, u)`. -/
noncomputable def modulatingH (n : ℕ) (t₀ : ℝ) (μ : ℝ → ℝ)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    Fin n → ℝ :=
  modulatingMatrix n (modulatingJet t₀ μ t) *ᵥ
    psiVec n f g (WithLp.toLp 2 ((modulatingMatrix n (modulatingJet t₀ μ t))⁻¹ *ᵥ ξ.ofLp)) u

/-- Definitional unfolding of `modulatingH`. -/
theorem modulatingH_def (n : ℕ) (t₀ : ℝ) (μ : ℝ → ℝ)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    modulatingH n t₀ μ f g t ξ u =
      modulatingMatrix n (modulatingJet t₀ μ t) *ᵥ
        psiVec n f g
          (WithLp.toLp 2 ((modulatingMatrix n (modulatingJet t₀ μ t))⁻¹ *ᵥ ξ.ofLp)) u := by rfl

/-- Entrywise evaluation of `modulatingH`. -/
@[simp, grind =]
theorem modulatingH_apply (n : ℕ) (t₀ : ℝ) (μ : ℝ → ℝ)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (u : ℝ)
    (i : Fin n) :
    modulatingH n t₀ μ f g t ξ u i =
      (modulatingMatrix n (modulatingJet t₀ μ t) *ᵥ
        psiVec n f g
          (WithLp.toLp 2 ((modulatingMatrix n (modulatingJet t₀ μ t))⁻¹ *ᵥ ξ.ofLp)) u) i := by rfl

/-- Explicit single-entry formula for `modulatingH`: for `1 ≤ n`, `modulatingH` is supported in
the last coordinate with value `μ(t) * (transformedDrift f + transformedDrift g * u)`. -/
theorem lemma1_modulatingH_eq {n : ℕ} (hn : 1 ≤ n) (t₀ : ℝ) (μ : ℝ → ℝ)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) (u : ℝ) :
    modulatingH n t₀ μ f g t ξ u =
      (μ t * (transformedDrift n t₀ μ f t ξ + transformedDrift n t₀ μ g t ξ * u)) •
        fun i ↦ brunovskyB0 n i 0 := by
  rw [modulatingH_def, psiVec_eq_mulVec, brunovskyB0_col_eq_single hn,
    modulatingMatrix_mulVec_lastSingle hn, modulatingJet_zero, transformedDrift_apply,
    transformedDrift_apply]

private lemma col0_mulVec_eq_smul_output {n : ℕ} (hn : 1 ≤ n) (d : ℕ → ℝ)
    (z : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (Matrix.of fun r (c : Fin n) ↦ if (c : ℕ) = 0 then modulatingBAlpha n d r else 0) *ᵥ
        (z t).ofLp =
      outputOf z t • modulatingBAlpha n d := by
  ext r
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single ⟨0, hn⟩]
  · simp only [Matrix.of_apply, ↓reduceIte, Pi.smul_apply, smul_eq_mul, outputOf_apply]
    rw [dite_eq_left (by omega : 0 < n)]
    exact mul_comm _ (z t ⟨0, hn⟩)
  · intro c _ hc
    have hc0 : (c : ℕ) ≠ 0 := fun h ↦ hc (Fin.ext h)
    rw [Matrix.of_apply, ite_eq_right_iff.2 (fun h ↦ absurd h hc0), zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

private lemma hasDerivWithinAt_modulatingMatrix_mulVec {n : ℕ} {μ : ℝ → ℝ} {t₀ t : ℝ}
    {z : ℝ → Fin n → ℝ} {z' : Fin n → ℝ} {M : ℕ → ℝ}
    (hμ : IsModulatingFunction n t₀ μ M) (ht : t₀ ≤ t)
    (hz : HasDerivWithinAt z z' (Set.Ici t₀) t) :
    HasDerivWithinAt (fun s ↦ modulatingMatrix n (modulatingJet t₀ μ s) *ᵥ z s)
      (modulatingMatrix n (fun k ↦ modulatingJet t₀ μ t (k + 1)) *ᵥ z t +
        modulatingMatrix n (modulatingJet t₀ μ t) *ᵥ z') (Set.Ici t₀) t := by
  rw [hasDerivWithinAt_pi]
  intro r
  have hentry : ∀ c : Fin n,
      HasDerivWithinAt (fun s ↦ modulatingMatrix n (modulatingJet t₀ μ s) r c)
        (modulatingMatrix n (fun k ↦ modulatingJet t₀ μ t (k + 1)) r c) (Set.Ici t₀) t := by
    intro c
    simp only [modulatingMatrix_apply]
    split_ifs with hcr
    · have hlt : (r : ℕ) - (c : ℕ) < n := by
        have := r.isLt
        omega
      exact (hasDerivWithinAt_modulatingJet hμ ht hlt).const_mul _
    · exact hasDerivWithinAt_const t _ 0
  have hrow : HasDerivWithinAt
      (fun s ↦ ∑ c : Fin n, modulatingMatrix n (modulatingJet t₀ μ s) r c * z s c)
      (∑ c : Fin n,
        (modulatingMatrix n (fun k ↦ modulatingJet t₀ μ t (k + 1)) r c * z t c +
          modulatingMatrix n (modulatingJet t₀ μ t) r c * z' c)) (Set.Ici t₀) t :=
    HasDerivWithinAt.fun_sum fun c _ ↦
      (hentry c).mul (hasDerivWithinAt_pi.mp hz c)
  simpa only [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, Pi.add_apply] using hrow

/-- Right-sided derivative of `transformedState` at any `t ≥ t₀` in terms of `f(z(t))` and
`g(z(t))` (without requiring `t > t₀`). -/
theorem hasDerivWithinAt_transformedState_of_z {n : ℕ} (hn : 1 ≤ n) {t₀ t : ℝ} {μ : ℝ → ℝ}
    {M : ℕ → ℝ} {f g : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ → ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin n)} (hμ : IsModulatingFunction n t₀ μ M)
    (hz : IsBrunovskySystemTrajectory n t₀ f g u z) (ht : t₀ ≤ t) :
    HasDerivWithinAt (fun s ↦ (transformedState n t₀ μ z s).ofLp)
      (brunovskyA n *ᵥ (transformedState n t₀ μ z t).ofLp +
        outputOf z t • modulatingBAlpha n (modulatingJet t₀ μ t) +
        (μ t * (f (z t) + g (z t) * u t)) • fun i ↦ brunovskyB0 n i 0)
      (Set.Ici t₀) t := by
  have hbase := hasDerivWithinAt_modulatingMatrix_mulVec hμ ht (hz.hasDerivAt ht).hasDerivWithinAt
  have hcomm := modulatingMatrix_deriv_add_mul_superdiagonalShift_eq n (modulatingJet t₀ μ t)
  have hB0 := brunovskyB0_col_eq_single hn
  have hpsi : psiVec n f g (z t) (u t) =
      (f (z t) + g (z t) * u t) • Pi.single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (1 : ℝ) := by
    rw [psiVec_eq_mulVec, hB0]
  have heq :
      modulatingMatrix n (fun k ↦ modulatingJet t₀ μ t (k + 1)) *ᵥ (z t).ofLp +
        modulatingMatrix n (modulatingJet t₀ μ t) *ᵥ
          (brunovskyA n *ᵥ (z t).ofLp + psiVec n f g (z t) (u t)) =
      brunovskyA n *ᵥ (transformedState n t₀ μ z t).ofLp +
        outputOf z t • modulatingBAlpha n (modulatingJet t₀ μ t) +
        (μ t * (f (z t) + g (z t) * u t)) • fun i ↦ brunovskyB0 n i 0 := by
    rw [Matrix.mulVec_add, ← add_assoc, Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
    rw [brunovskyA_def, hcomm, Matrix.add_mulVec, ← Matrix.mulVec_mulVec,
      col0_mulVec_eq_smul_output hn, hpsi, modulatingMatrix_mulVec_lastSingle hn,
      modulatingJet_zero, hB0]
    rfl
  simpa only [transformedState_ofLp, heq] using hbase

/-- Right-sided derivative of `transformedState` at any `t ≥ t₀` in terms of `transformedDrift`
(valid at `t = t₀` as well as `t > t₀`). -/
theorem hasDerivWithinAt_transformedState {n : ℕ} (hn : 1 ≤ n) {t₀ t : ℝ} {μ : ℝ → ℝ}
    {M : ℕ → ℝ} {f g : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ → ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin n)} (hμ : IsModulatingFunction n t₀ μ M)
    (hz : IsBrunovskySystemTrajectory n t₀ f g u z) (ht : t₀ ≤ t) :
    HasDerivWithinAt (fun s ↦ (transformedState n t₀ μ z s).ofLp)
      (brunovskyA n *ᵥ (transformedState n t₀ μ z t).ofLp +
        outputOf z t • modulatingBAlpha n (modulatingJet t₀ μ t) +
        (μ t *
          (transformedDrift n t₀ μ f t (transformedState n t₀ μ z t) +
            transformedDrift n t₀ μ g t (transformedState n t₀ μ z t) * u t)) •
          fun i ↦ brunovskyB0 n i 0)
      (Set.Ici t₀) t := by
  have hbase := hasDerivWithinAt_transformedState_of_z hn hμ hz ht
  rcases eq_or_lt_of_le ht with rfl | hgt
  · have hμ0 : μ t₀ = 0 := hμ.apply_t0
    simpa only [hμ0, zero_mul] using hbase
  · have hμt : μ t ≠ 0 := hμ.ne_zero hgt
    rw [transformedDrift_transformedState hn hμt f z,
      transformedDrift_transformedState hn hμt g z]
    exact hbase

/-- At any strict interior time `t > t₀`, `transformedState` satisfies the transformed Brunovsky
ODE with output injection `y(t) • B_α(μ^(·)(t))`. -/
theorem hasDerivAt_transformedState {n : ℕ} (hn : 1 ≤ n) {t₀ t : ℝ} {μ : ℝ → ℝ}
    {M : ℕ → ℝ} {f g : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ → ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin n)} (hμ : IsModulatingFunction n t₀ μ M)
    (hz : IsBrunovskySystemTrajectory n t₀ f g u z) (ht : t₀ < t) :
    HasDerivAt (fun s ↦ (transformedState n t₀ μ z s).ofLp)
      (brunovskyA n *ᵥ (transformedState n t₀ μ z t).ofLp +
        outputOf z t • modulatingBAlpha n (modulatingJet t₀ μ t) +
        (μ t *
          (transformedDrift n t₀ μ f t (transformedState n t₀ μ z t) +
            transformedDrift n t₀ μ g t (transformedState n t₀ μ z t) * u t)) •
          fun i ↦ brunovskyB0 n i 0)
      t :=
  (hasDerivWithinAt_transformedState hn hμ hz ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- At any strict interior time `t > t₀`, `transformedState` satisfies the compact `(G_n, H_n)`
differential equation `ξ'(t) = G_n(μ(t)) *ᵥ ξ(t) + H_n(μ(t), ξ(t), u(t))`. -/
theorem hasDerivAt_transformedState_eq_modulatingGH {n : ℕ} (hn : 1 ≤ n) {t₀ t : ℝ}
    {μ : ℝ → ℝ} {M : ℕ → ℝ} {f g : EuclideanSpace ℝ (Fin n) → ℝ} {u : ℝ → ℝ}
    {z : ℝ → EuclideanSpace ℝ (Fin n)} (hμ : IsModulatingFunction n t₀ μ M)
    (hz : IsBrunovskySystemTrajectory n t₀ f g u z) (ht : t₀ < t) :
    HasDerivAt (fun s ↦ (transformedState n t₀ μ z s).ofLp)
      (modulatingG n (modulatingJet t₀ μ t) *ᵥ (transformedState n t₀ μ z t).ofLp +
        modulatingH n t₀ μ f g t (transformedState n t₀ μ z t) (u t)) t := by
  have hd0 : modulatingJet t₀ μ t 0 ≠ 0 := by
    rw [modulatingJet_zero]
    exact hμ.ne_zero ht
  have hξ0 : (transformedState n t₀ μ z t).ofLp ⟨0, hn⟩ =
      modulatingJet t₀ μ t 0 * outputOf z t := by
    rw [modulatingJet_zero]
    exact transformedState_coord_zero hn t₀ μ z t
  rw [modulatingG_mulVec_eq_add_smul hn (modulatingJet t₀ μ t) hd0 _ (outputOf z t) hξ0,
    ← brunovskyA_def, lemma1_modulatingH_eq hn]
  exact hasDerivAt_transformedState hn hμ hz ht

end TransformedSystem

/-! ### 2. Observer Equations, State Estimate, and Error Dynamics -/

section ObserverAndError

/-- A curve `ξHat : ℝ → EuclideanSpace ℝ (Fin n)` is a trajectory on `[t₀, ∞)` of the
modulating-function-based observer with drift approximations `(aTilde, bTilde)`, gain `K`,
input `u`, and measured output `y` if `ξHat(t₀)₀ = 0` (when `0 < n`), there exists an output
estimate `yHat` satisfying `ξHat(t)₀ = μ(t) * yHat(t)` for `t ≥ t₀`, and `ξHat` satisfies the
compact observer ODE on `[t₀, ∞)`. The remaining initial coordinates `ξHat(t₀)_j` (`j ≥ 1`) are
unconstrained. -/
def IsModulatingObserverTrajectory (n : ℕ) (t₀ : ℝ) (μ : ℝ → ℝ)
    (aTilde bTilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (K : Matrix (Fin n) (Fin 1) ℝ)
    (u y : ℝ → ℝ) (ξHat : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ h : 0 < n, ξHat t₀ ⟨0, h⟩ = 0) ∧
    ∃ yHat : ℝ → ℝ,
      (∀ h : 0 < n, ∀ t ≥ t₀, ξHat t ⟨0, h⟩ = μ t * yHat t) ∧
      ∀ t ≥ t₀,
        HasDerivAt (fun s ↦ (ξHat s).ofLp)
          (brunovskyA n *ᵥ (ξHat t).ofLp +
            y t • modulatingBAlpha n (modulatingJet t₀ μ t) +
            (μ t * (aTilde t (ξHat t) + bTilde t (ξHat t) * u t)) •
              (fun i ↦ brunovskyB0 n i 0) +
            (μ t * (y t - yHat t)) • fun i ↦ K i 0) t

/-- Definitional unfolding of `IsModulatingObserverTrajectory`. -/
theorem isModulatingObserverTrajectory_def (n : ℕ) (t₀ : ℝ) (μ : ℝ → ℝ)
    (aTilde bTilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ) (K : Matrix (Fin n) (Fin 1) ℝ)
    (u y : ℝ → ℝ) (ξHat : ℝ → EuclideanSpace ℝ (Fin n)) :
    IsModulatingObserverTrajectory n t₀ μ aTilde bTilde K u y ξHat =
      ((∀ h : 0 < n, ξHat t₀ ⟨0, h⟩ = 0) ∧
        ∃ yHat : ℝ → ℝ,
          (∀ h : 0 < n, ∀ t ≥ t₀, ξHat t ⟨0, h⟩ = μ t * yHat t) ∧
          ∀ t ≥ t₀,
            HasDerivAt (fun s ↦ (ξHat s).ofLp)
              (brunovskyA n *ᵥ (ξHat t).ofLp +
                y t • modulatingBAlpha n (modulatingJet t₀ μ t) +
                (μ t * (aTilde t (ξHat t) + bTilde t (ξHat t) * u t)) •
                  (fun i ↦ brunovskyB0 n i 0) +
                (μ t * (y t - yHat t)) • fun i ↦ K i 0) t) := by rfl

/-- Characterization of `IsModulatingObserverTrajectory`. -/
@[simp, grind =]
theorem isModulatingObserverTrajectory_iff {n : ℕ} {t₀ : ℝ} {μ : ℝ → ℝ}
    {aTilde bTilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {K : Matrix (Fin n) (Fin 1) ℝ}
    {u y : ℝ → ℝ} {ξHat : ℝ → EuclideanSpace ℝ (Fin n)} :
    IsModulatingObserverTrajectory n t₀ μ aTilde bTilde K u y ξHat ↔
      (∀ h : 0 < n, ξHat t₀ ⟨0, h⟩ = 0) ∧
        ∃ yHat : ℝ → ℝ,
          (∀ h : 0 < n, ∀ t ≥ t₀, ξHat t ⟨0, h⟩ = μ t * yHat t) ∧
          ∀ t ≥ t₀,
            HasDerivAt (fun s ↦ (ξHat s).ofLp)
              (brunovskyA n *ᵥ (ξHat t).ofLp +
                y t • modulatingBAlpha n (modulatingJet t₀ μ t) +
                (μ t * (aTilde t (ξHat t) + bTilde t (ξHat t) * u t)) •
                  (fun i ↦ brunovskyB0 n i 0) +
                (μ t * (y t - yHat t)) • fun i ↦ K i 0) t := by rfl

/-- Constructor for `IsModulatingObserverTrajectory` given an explicit output-estimate curve
`yHat`. -/
theorem IsModulatingObserverTrajectory.of_yHat {n : ℕ} {t₀ : ℝ} {μ : ℝ → ℝ}
    {aTilde bTilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {K : Matrix (Fin n) (Fin 1) ℝ}
    {u y yHat : ℝ → ℝ} {ξHat : ℝ → EuclideanSpace ℝ (Fin n)}
    (h0 : ∀ h : 0 < n, ξHat t₀ ⟨0, h⟩ = 0)
    (hyHat : ∀ h : 0 < n, ∀ t ≥ t₀, ξHat t ⟨0, h⟩ = μ t * yHat t)
    (hode : ∀ t ≥ t₀,
      HasDerivAt (fun s ↦ (ξHat s).ofLp)
        (brunovskyA n *ᵥ (ξHat t).ofLp +
          y t • modulatingBAlpha n (modulatingJet t₀ μ t) +
          (μ t * (aTilde t (ξHat t) + bTilde t (ξHat t) * u t)) •
            (fun i ↦ brunovskyB0 n i 0) +
          (μ t * (y t - yHat t)) • fun i ↦ K i 0) t) :
    IsModulatingObserverTrajectory n t₀ μ aTilde bTilde K u y ξHat :=
  ⟨h0, yHat, hyHat, hode⟩

/-- Delayed state estimate `zHat(t)` in original coordinates: `0` for `t < tₐ`, and
`T_n(μ(t))⁻¹ ξHat(t)` for `t ≥ tₐ`. -/
noncomputable def observerStateEstimate (n : ℕ) (t₀ tₐ : ℝ) (μ : ℝ → ℝ)
    (ξHat : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  if t < tₐ then 0 else
    WithLp.toLp 2 ((modulatingMatrix n (modulatingJet t₀ μ t))⁻¹ *ᵥ (ξHat t).ofLp)

/-- Definitional unfolding of `observerStateEstimate`. -/
theorem observerStateEstimate_def (n : ℕ) (t₀ tₐ : ℝ) (μ : ℝ → ℝ)
    (ξHat : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    observerStateEstimate n t₀ tₐ μ ξHat t =
      if t < tₐ then 0 else
        WithLp.toLp 2 ((modulatingMatrix n (modulatingJet t₀ μ t))⁻¹ *ᵥ (ξHat t).ofLp) := by rfl

/-- Before the activation time `tₐ`, `observerStateEstimate` vanishes. -/
theorem observerStateEstimate_of_lt {n : ℕ} {t₀ tₐ t : ℝ} {μ : ℝ → ℝ}
    {ξHat : ℝ → EuclideanSpace ℝ (Fin n)} (ht : t < tₐ) :
    observerStateEstimate n t₀ tₐ μ ξHat t = 0 :=
  ite_eq_left ht

/-- At or after the activation time `tₐ`, `observerStateEstimate` equals
`T_n(μ(t))⁻¹ ξHat(t)`. -/
theorem observerStateEstimate_of_le {n : ℕ} {t₀ tₐ t : ℝ} {μ : ℝ → ℝ}
    {ξHat : ℝ → EuclideanSpace ℝ (Fin n)} (ht : tₐ ≤ t) :
    observerStateEstimate n t₀ tₐ μ ξHat t =
      WithLp.toLp 2 ((modulatingMatrix n (modulatingJet t₀ μ t))⁻¹ *ᵥ (ξHat t).ofLp) :=
  ite_eq_right (not_lt_of_ge ht)

/-- Relation between the original estimation error `z(t) - zHat(t)` and the transformed error
`eTilde(t) = ξ(t) - ξHat(t)` for `t ≥ tₐ` when `1 ≤ n` and `μ(t) ≠ 0`. -/
theorem sub_observerStateEstimate_of_le {n : ℕ} (hn : 1 ≤ n) {t₀ tₐ t : ℝ} {μ : ℝ → ℝ}
    (hμt : μ t ≠ 0) (z ξHat : ℝ → EuclideanSpace ℝ (Fin n)) (ht : tₐ ≤ t) :
    z t - observerStateEstimate n t₀ tₐ μ ξHat t =
      WithLp.toLp 2
        ((modulatingMatrix n (modulatingJet t₀ μ t))⁻¹ *ᵥ
          (transformedState n t₀ μ z t - ξHat t).ofLp) := by
  rw [observerStateEstimate_of_le ht]
  have hd0 : modulatingJet t₀ μ t 0 ≠ 0 := by
    rw [modulatingJet_zero]
    exact hμt
  have hunit : IsUnit (modulatingMatrix n (modulatingJet t₀ μ t)) :=
    (isUnit_modulatingMatrix_iff hn _).2 hd0
  have hdet : IsUnit (modulatingMatrix n (modulatingJet t₀ μ t)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 hunit
  apply (WithLp.equiv 2 (Fin n → ℝ)).injective
  change (z t).ofLp - (modulatingMatrix n (modulatingJet t₀ μ t))⁻¹ *ᵥ (ξHat t).ofLp =
    (modulatingMatrix n (modulatingJet t₀ μ t))⁻¹ *ᵥ
      ((transformedState n t₀ μ z t).ofLp - (ξHat t).ofLp)
  rw [transformedState_ofLp, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Norm bound `‖z(t) - zHat(t)‖ ≤ ‖T_n(μ(t))⁻¹‖ * ‖ξ(t) - ξHat(t)‖` for `t ≥ tₐ`. -/
theorem norm_sub_observerStateEstimate_le {n : ℕ} (hn : 1 ≤ n) {t₀ tₐ t : ℝ} {μ : ℝ → ℝ}
    (hμt : μ t ≠ 0) (z ξHat : ℝ → EuclideanSpace ℝ (Fin n)) (ht : tₐ ≤ t) :
    ‖z t - observerStateEstimate n t₀ tₐ μ ξHat t‖ ≤
      ‖(modulatingMatrix n (modulatingJet t₀ μ t))⁻¹‖ *
        ‖transformedState n t₀ μ z t - ξHat t‖ := by
  rw [sub_observerStateEstimate_of_le hn hμt z ξHat ht]
  exact (modulatingMatrix n (modulatingJet t₀ μ t))⁻¹.l2_opNorm_mulVec _

private lemma kc_mulVec_sub_eq_smul_col0 {n : ℕ} (hn : 1 ≤ n) (K : Matrix (Fin n) (Fin 1) ℝ)
    (v : Fin n → ℝ) :
    (K * brunovskyC n) *ᵥ v = (v ⟨0, hn⟩) • fun i ↦ K i 0 := by
  ext i
  rw [← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    brunovskyC_mulVec_apply, dite_eq_left (by omega : 0 < n), Pi.smul_apply, smul_eq_mul]
  ring

/-- Right-sided derivative of the transformed observer error `eTilde(t) = ξ(t) - ξHat(t)` at any
`t ≥ t₀` in terms of `f(z(t)) - aTilde(t, ξHat(t))` and `g(z(t)) - bTilde(t, ξHat(t))`. -/
theorem hasDerivWithinAt_observerError_of_z {n : ℕ} (hn : 1 ≤ n) {t₀ t : ℝ} {μ : ℝ → ℝ}
    {M : ℕ → ℝ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {aTilde bTilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Matrix (Fin n) (Fin 1) ℝ} {u : ℝ → ℝ} {z ξHat : ℝ → EuclideanSpace ℝ (Fin n)}
    (hμ : IsModulatingFunction n t₀ μ M)
    (hz : IsBrunovskySystemTrajectory n t₀ f g u z)
    (hξHat : IsModulatingObserverTrajectory n t₀ μ aTilde bTilde K u (outputOf z) ξHat)
    (ht : t₀ ≤ t) :
    HasDerivWithinAt (fun s ↦ (transformedState n t₀ μ z s - ξHat s).ofLp)
      ((brunovskyA n - K * brunovskyC n) *ᵥ (transformedState n t₀ μ z t - ξHat t).ofLp +
        (μ t *
          ((f (z t) - aTilde t (ξHat t)) + (g (z t) - bTilde t (ξHat t)) * u t)) •
          fun i ↦ brunovskyB0 n i 0)
      (Set.Ici t₀) t := by
  rcases hξHat with ⟨_, yHat, hyHat, hode⟩
  have hξ := hasDerivWithinAt_transformedState_of_z hn hμ hz ht
  have hξH : HasDerivWithinAt (fun s ↦ (ξHat s).ofLp) _ (Set.Ici t₀) t :=
    (hode t ht).hasDerivWithinAt
  have hsub := hξ.sub hξH
  have hy_sub : (transformedState n t₀ μ z t - ξHat t).ofLp ⟨0, hn⟩ =
      μ t * (outputOf z t - yHat t) := by
    have h1 : transformedState n t₀ μ z t ⟨0, hn⟩ = μ t * outputOf z t :=
      transformedState_coord_zero hn t₀ μ z t
    have h2 : ξHat t ⟨0, hn⟩ = μ t * yHat t := hyHat (by omega) t ht
    change transformedState n t₀ μ z t ⟨0, hn⟩ - ξHat t ⟨0, hn⟩ = _
    rw [h1, h2]
    ring
  have hrhs :
      (brunovskyA n *ᵥ (transformedState n t₀ μ z t).ofLp +
          outputOf z t • modulatingBAlpha n (modulatingJet t₀ μ t) +
          (μ t * (f (z t) + g (z t) * u t)) • fun i ↦ brunovskyB0 n i 0) -
        (brunovskyA n *ᵥ (ξHat t).ofLp +
          outputOf z t • modulatingBAlpha n (modulatingJet t₀ μ t) +
          (μ t * (aTilde t (ξHat t) + bTilde t (ξHat t) * u t)) •
            (fun i ↦ brunovskyB0 n i 0) +
          (μ t * (outputOf z t - yHat t)) • fun i ↦ K i 0) =
      (brunovskyA n - K * brunovskyC n) *ᵥ (transformedState n t₀ μ z t - ξHat t).ofLp +
        (μ t *
          ((f (z t) - aTilde t (ξHat t)) + (g (z t) - bTilde t (ξHat t)) * u t)) •
          fun i ↦ brunovskyB0 n i 0 := by
    rw [Matrix.sub_mulVec, kc_mulVec_sub_eq_smul_col0 hn, hy_sub, WithLp.ofLp_sub,
      Matrix.mulVec_sub]
    ext i
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  change HasDerivWithinAt (fun s ↦ (transformedState n t₀ μ z s).ofLp - (ξHat s).ofLp) _
    (Set.Ici t₀) t
  rwa [← hrhs]

/-- Right-sided derivative of the transformed observer error `eTilde(t) = ξ(t) - ξHat(t)` at any
`t ≥ t₀` in terms of `transformedDrift`. -/
theorem hasDerivWithinAt_observerError {n : ℕ} (hn : 1 ≤ n) {t₀ t : ℝ} {μ : ℝ → ℝ}
    {M : ℕ → ℝ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {aTilde bTilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Matrix (Fin n) (Fin 1) ℝ} {u : ℝ → ℝ} {z ξHat : ℝ → EuclideanSpace ℝ (Fin n)}
    (hμ : IsModulatingFunction n t₀ μ M)
    (hz : IsBrunovskySystemTrajectory n t₀ f g u z)
    (hξHat : IsModulatingObserverTrajectory n t₀ μ aTilde bTilde K u (outputOf z) ξHat)
    (ht : t₀ ≤ t) :
    HasDerivWithinAt (fun s ↦ (transformedState n t₀ μ z s - ξHat s).ofLp)
      ((brunovskyA n - K * brunovskyC n) *ᵥ (transformedState n t₀ μ z t - ξHat t).ofLp +
        (μ t *
          ((transformedDrift n t₀ μ f t (transformedState n t₀ μ z t) - aTilde t (ξHat t)) +
            (transformedDrift n t₀ μ g t (transformedState n t₀ μ z t) - bTilde t (ξHat t)) *
              u t)) •
          fun i ↦ brunovskyB0 n i 0)
      (Set.Ici t₀) t := by
  have hbase := hasDerivWithinAt_observerError_of_z hn hμ hz hξHat ht
  rcases eq_or_lt_of_le ht with rfl | hgt
  · have hμ0 : μ t₀ = 0 := hμ.apply_t0
    simpa only [hμ0, zero_mul] using hbase
  · have hμt : μ t ≠ 0 := hμ.ne_zero hgt
    rw [transformedDrift_transformedState hn hμt f z,
      transformedDrift_transformedState hn hμt g z]
    exact hbase

/-- Classical derivative of the transformed observer error `eTilde(t) = ξ(t) - ξHat(t)` at any
strict interior time `t > t₀`. -/
theorem hasDerivAt_observerError {n : ℕ} (hn : 1 ≤ n) {t₀ t : ℝ} {μ : ℝ → ℝ}
    {M : ℕ → ℝ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {aTilde bTilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Matrix (Fin n) (Fin 1) ℝ} {u : ℝ → ℝ} {z ξHat : ℝ → EuclideanSpace ℝ (Fin n)}
    (hμ : IsModulatingFunction n t₀ μ M)
    (hz : IsBrunovskySystemTrajectory n t₀ f g u z)
    (hξHat : IsModulatingObserverTrajectory n t₀ μ aTilde bTilde K u (outputOf z) ξHat)
    (ht : t₀ < t) :
    HasDerivAt (fun s ↦ (transformedState n t₀ μ z s - ξHat s).ofLp)
      ((brunovskyA n - K * brunovskyC n) *ᵥ (transformedState n t₀ μ z t - ξHat t).ofLp +
        (μ t *
          ((transformedDrift n t₀ μ f t (transformedState n t₀ μ z t) - aTilde t (ξHat t)) +
            (transformedDrift n t₀ μ g t (transformedState n t₀ μ z t) - bTilde t (ξHat t)) *
              u t)) •
          fun i ↦ brunovskyB0 n i 0)
      t :=
  (hasDerivWithinAt_observerError hn hμ hz hξHat ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Continuity of the transformed observer error `eTilde(t) = ξ(t) - ξHat(t)` on `[t₀, ∞)`. -/
theorem continuousOn_observerError {n : ℕ} (hn : 1 ≤ n) {t₀ : ℝ} {μ : ℝ → ℝ} {M : ℕ → ℝ}
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} {aTilde bTilde : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {K : Matrix (Fin n) (Fin 1) ℝ} {u : ℝ → ℝ} {z ξHat : ℝ → EuclideanSpace ℝ (Fin n)}
    (hμ : IsModulatingFunction n t₀ μ M)
    (hz : IsBrunovskySystemTrajectory n t₀ f g u z)
    (hξHat : IsModulatingObserverTrajectory n t₀ μ aTilde bTilde K u (outputOf z) ξHat) :
    ContinuousOn (fun s ↦ transformedState n t₀ μ z s - ξHat s) (Set.Ici t₀) := by
  have hcont_lp : ContinuousOn (fun s ↦ (transformedState n t₀ μ z s - ξHat s).ofLp)
      (Set.Ici t₀) :=
    fun t ht ↦ (hasDerivWithinAt_observerError_of_z hn hμ hz hξHat ht).continuousWithinAt
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_continuousOn hcont_lp

end ObserverAndError

/-! ### 3. Activation Time Formula and Inverse-Transformation Supremum -/

section ActivationTime

/-- Determinant of the transformation matrix for `expModulating n t₀`:
`det T_n(μ(t)) = (1 - exp(-(t - t₀))) ^ (n ^ 2)`. -/
theorem det_modulatingMatrix_expModulating (n : ℕ) (t₀ t : ℝ) :
    (modulatingMatrix n (modulatingJet t₀ (expModulating n t₀) t)).det =
      (1 - Real.exp (-(t - t₀))) ^ (n ^ 2) := by
  rw [det_modulatingMatrix, modulatingJet_zero, expModulating_apply, ← pow_mul, sq]

/-- Exact activation-time criterion for `expModulating n t₀`: for `1 ≤ n`, `0 < ε < 1`, and
`t₀ ≤ t`, `det T_n(μ(t)) > ε` holds if and only if
`t > t₀ - Real.log (1 - ε ^ ((n ^ 2 : ℝ)⁻¹))`. -/
theorem det_modulatingMatrix_expModulating_gt_iff {n : ℕ} (hn : 1 ≤ n) {ε t₀ t : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (ht : t₀ ≤ t) :
    ε < (modulatingMatrix n (modulatingJet t₀ (expModulating n t₀) t)).det ↔
      t₀ - Real.log (1 - ε ^ ((n ^ 2 : ℝ)⁻¹)) < t := by
  rw [det_modulatingMatrix_expModulating]
  set p : ℕ := n ^ 2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by
    have : 1 ≤ p := Nat.one_le_pow 2 n hn
    exact_mod_cast this
  have hpinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr hp_pos
  set a : ℝ := 1 - Real.exp (-(t - t₀))
  have ha_nonneg : 0 ≤ a := by
    have hexp : Real.exp (-(t - t₀)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have hp_iff : ε < a ^ p ↔ ε ^ ((p : ℝ)⁻¹) < a := by
    constructor
    · intro h
      have hap : 0 < a := by
        by_contra hle
        have ha0 : a = 0 := le_antisymm (not_lt.mp hle) ha_nonneg
        have hp_ne : p ≠ 0 := by positivity
        rw [ha0, zero_pow hp_ne] at h
        linarith
      have h' : ε < a ^ (p : ℝ) := by simpa only [Real.rpow_natCast] using h
      have hrpow := Real.rpow_lt_rpow hε0.le h' hpinv_pos
      rwa [Real.rpow_rpow_inv hap.le hp_pos.ne'] at hrpow
    · intro h
      have hpow := Real.rpow_lt_rpow (Real.rpow_nonneg hε0.le _) h hp_pos
      rw [Real.rpow_inv_rpow hε0.le hp_pos.ne', Real.rpow_natCast] at hpow
      exact hpow
  have hbase_lt : ε ^ ((p : ℝ)⁻¹) < 1 := Real.rpow_lt_one hε0.le hε1 hpinv_pos
  have hlog_pos : 0 < 1 - ε ^ ((p : ℝ)⁻¹) := sub_pos.mpr hbase_lt
  rw [hp_iff]
  change ε ^ ((p : ℝ)⁻¹) < 1 - Real.exp (-(t - t₀)) ↔ _
  rw [lt_sub_iff_add_lt', ← lt_sub_iff_add_lt]
  have hexp_iff : Real.exp (-(t - t₀)) < 1 - ε ^ ((p : ℝ)⁻¹) ↔
      -(t - t₀) < Real.log (1 - ε ^ ((p : ℝ)⁻¹)) := by
    conv_lhs => rw [← Real.exp_log hlog_pos]
    exact Real.exp_lt_exp
  rw [hexp_iff]
  have hp_cast : (p : ℝ) = (n : ℝ) ^ 2 := by
    dsimp [p]
    push_cast
    rfl
  rw [hp_cast]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Any activation time `tₐ > t₀ - Real.log (1 - ε ^ ((n ^ 2 : ℝ)⁻¹))` satisfies `t₀ < tₐ` and
guarantees `det T_n(μ(t)) > ε` for all `t ≥ tₐ`. -/
theorem det_modulatingMatrix_expModulating_gt_of_gt {n : ℕ} (hn : 1 ≤ n) {ε t₀ tₐ t : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (htₐ : t₀ - Real.log (1 - ε ^ ((n ^ 2 : ℝ)⁻¹)) < tₐ) (ht : tₐ ≤ t) :
    t₀ < tₐ ∧ ε < (modulatingMatrix n (modulatingJet t₀ (expModulating n t₀) t)).det := by
  have hp_pos : (0 : ℝ) < ((n ^ 2 : ℕ) : ℝ) := by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n hn
    exact_mod_cast this
  have hbase_pos : 0 < ε ^ ((n ^ 2 : ℝ)⁻¹) := Real.rpow_pos_of_pos hε0 _
  have hbase_lt : ε ^ ((n ^ 2 : ℝ)⁻¹) < 1 := by
    simpa using Real.rpow_lt_one hε0.le hε1 (inv_pos.mpr hp_pos)
  have hlog_neg : Real.log (1 - ε ^ ((n ^ 2 : ℝ)⁻¹)) < 0 :=
    Real.log_neg (by linarith) (by linarith)
  have ht0_lt : t₀ < tₐ := by linarith
  refine ⟨ht0_lt, ?_⟩
  exact (det_modulatingMatrix_expModulating_gt_iff hn hε0 hε1 (ht0_lt.le.trans ht)).2
    (lt_of_lt_of_le htₐ ht)

/-- Post-activation supremum `τ_{tₐ} = sup_{t ≥ tₐ} ‖T_n(μ(t))⁻¹‖` of the Euclidean operator
norm of the inverse modulating transformation matrix on `[tₐ, ∞)`. -/
noncomputable def inverseTransformSup (n : ℕ) (t₀ tₐ : ℝ) (μ : ℝ → ℝ) : ℝ :=
  sSup ((fun t ↦ ‖(modulatingMatrix n (modulatingJet t₀ μ t))⁻¹‖) '' Set.Ici tₐ)

/-- Definitional unfolding of `inverseTransformSup`. -/
theorem inverseTransformSup_def (n : ℕ) (t₀ tₐ : ℝ) (μ : ℝ → ℝ) :
    inverseTransformSup n t₀ tₐ μ =
      sSup ((fun t ↦ ‖(modulatingMatrix n (modulatingJet t₀ μ t))⁻¹‖) '' Set.Ici tₐ) := by rfl

/-- Pointwise operator-norm bound `‖T_n(μ(t))⁻¹‖ ≤ inverseTransformSup n t₀ tₐ μ` for `t ≥ tₐ`
whenever the post-activation inverse norm family is bounded above. -/
theorem le_inverseTransformSup {n : ℕ} {t₀ tₐ t : ℝ} {μ : ℝ → ℝ} (ht : tₐ ≤ t)
    (hbdd : BddAbove
      ((fun s ↦ ‖(modulatingMatrix n (modulatingJet t₀ μ s))⁻¹‖) '' Set.Ici tₐ)) :
    ‖(modulatingMatrix n (modulatingJet t₀ μ t))⁻¹‖ ≤ inverseTransformSup n t₀ tₐ μ := by
  rw [inverseTransformSup_def]
  exact le_csSup hbdd ⟨t, ht, rfl⟩

/-- Strict positivity `0 < inverseTransformSup n t₀ tₐ μ` for `1 ≤ n` and `t₀ < tₐ` whenever
the post-activation inverse norm family is bounded above. -/
theorem inverseTransformSup_pos {n : ℕ} (hn : 1 ≤ n) {t₀ tₐ : ℝ} {μ : ℝ → ℝ} {M : ℕ → ℝ}
    (hμ : IsModulatingFunction n t₀ μ M) (htₐ : t₀ < tₐ)
    (hbdd : BddAbove
      ((fun s ↦ ‖(modulatingMatrix n (modulatingJet t₀ μ s))⁻¹‖) '' Set.Ici tₐ)) :
    0 < inverseTransformSup n t₀ tₐ μ := by
  set T : Matrix (Fin n) (Fin n) ℝ := modulatingMatrix n (modulatingJet t₀ μ tₐ)
  have hd0 : modulatingJet t₀ μ tₐ 0 ≠ 0 := by
    rw [modulatingJet_zero]
    exact hμ.ne_zero htₐ
  have hunit : IsUnit T := (isUnit_modulatingMatrix_iff hn _).2 hd0
  have hdet : IsUnit T.det := (Matrix.isUnit_iff_isUnit_det _).1 hunit
  have hinv_ne : T⁻¹ ≠ 0 := by
    intro h0
    have hmul : T * T⁻¹ = 1 := Matrix.mul_nonsing_inv T hdet
    rw [h0, Matrix.mul_zero] at hmul
    have hentry := congrFun (congrFun hmul ⟨0, hn⟩) ⟨0, hn⟩
    simp at hentry
  exact lt_of_lt_of_le (norm_pos_iff.mpr hinv_ne) (le_inverseTransformSup le_rfl hbdd)

private lemma abs_det_le_of_abs_le {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {K : ℝ}
    (hB : ∀ i j, |B i j| ≤ K) :
    |B.det| ≤ (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * K ^ n := by
  rw [Matrix.det_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      |Equiv.Perm.sign σ • ∏ i : Fin n, B (σ i) i| ≤ K ^ n := fun σ ↦ by
    have hsign : |Equiv.Perm.sign σ • ∏ i : Fin n, B (σ i) i| =
        |∏ i : Fin n, B (σ i) i| := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
    rw [hsign, Finset.abs_prod]
    calc ∏ i : Fin n, |B (σ i) i|
        ≤ ∏ _i : Fin n, K := by
          gcongr with i
          exact hB (σ i) i
      _ = K ^ n := by simp
  calc ∑ σ : Equiv.Perm (Fin n), |Equiv.Perm.sign σ • ∏ i : Fin n, B (σ i) i|
      ≤ ∑ _σ : Equiv.Perm (Fin n), K ^ n := Finset.sum_le_sum fun σ _ ↦ hterm σ
    _ = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * K ^ n := by simp

private lemma l2_opNorm_le_of_abs_le {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C) :
    ‖A‖ ≤ (n : ℝ) ^ 2 * C := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  have hrow : ∀ i : Fin n,
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A x i) ^ 2 ≤ ((n : ℝ) * C * ‖x‖) ^ 2 := fun i ↦ by
    have habs : |Matrix.toEuclideanCLM (𝕜 := ℝ) A x i| ≤ (n : ℝ) * C * ‖x‖ := by
      have happly : Matrix.toEuclideanCLM (𝕜 := ℝ) A x i = ∑ j : Fin n, A i j * x j := by
        rw [Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
        rfl
      rw [happly]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : Fin n, |A i j * x j|
          ≤ ∑ _j : Fin n, C * ‖x‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (hA i j)
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j) (abs_nonneg _) hC
        _ = (n : ℝ) * C * ‖x‖ := by simp [mul_assoc]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · norm_num
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
      nlinarith
  calc ∑ i : Fin n, (Matrix.toEuclideanCLM (𝕜 := ℝ) A x i) ^ 2
      ≤ ∑ _i : Fin n, ((n : ℝ) * C * ‖x‖) ^ 2 := Finset.sum_le_sum fun i _ ↦ hrow i
    _ = (n : ℝ) * ((n : ℝ) * C * ‖x‖) ^ 2 := by simp
    _ ≤ (n : ℝ) ^ 2 * ((n : ℝ) * C * ‖x‖) ^ 2 :=
        mul_le_mul_of_nonneg_right hn_le (sq_nonneg _)
    _ = ((n : ℝ) ^ 2 * C * ‖x‖) ^ 2 := by ring

/-- If a modulating function `μ` satisfies a uniform positive determinant lower bound
`ε ≤ |det T_n(μ(t))|` for all `t ≥ tₐ > t₀`, then `‖T_n(μ(t))⁻¹‖` is bounded above on `[tₐ, ∞)`.
-/
theorem bddAbove_inverseTransformSup_of_det_ge {n : ℕ} {t₀ tₐ : ℝ} {μ : ℝ → ℝ} {M : ℕ → ℝ}
    (hμ : IsModulatingFunction n t₀ μ M) (htₐ : t₀ < tₐ)
    (hdet : ∃ ε > 0, ∀ t ≥ tₐ, ε ≤ |(modulatingMatrix n (modulatingJet t₀ μ t)).det|) :
    BddAbove ((fun t ↦ ‖(modulatingMatrix n (modulatingJet t₀ μ t))⁻¹‖) '' Set.Ici tₐ) := by
  obtain ⟨ε, hε, hdet_ge⟩ := hdet
  set S : ℝ := ∑ k ∈ Finset.range (n + 1), |M k|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  set K : ℝ := max 1 ((2 : ℝ) ^ n * S)
  have hK_nn : 0 ≤ K := le_trans zero_le_one (le_max_left _ _)
  set C_adj : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * K ^ n
  have hC_adj_nn : 0 ≤ C_adj := by positivity
  set C_inv : ℝ := ε⁻¹ * C_adj
  have hC_inv_nn : 0 ≤ C_inv := by positivity
  refine ⟨(n : ℝ) ^ 2 * C_inv, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have ht0 : t₀ ≤ t := htₐ.le.trans ht
  set A : Matrix (Fin n) (Fin n) ℝ := modulatingMatrix n (modulatingJet t₀ μ t)
  have hA_entry : ∀ r c : Fin n, |A r c| ≤ K := fun r c ↦ by
    by_cases hcr : (c : ℕ) ≤ (r : ℕ)
    · have hr := r.isLt
      have hchoose :
          (Nat.choose (n - 1 - (c : ℕ)) ((r : ℕ) - (c : ℕ)) : ℝ) ≤ (2 : ℝ) ^ n := by
        have h1 := Nat.choose_le_two_pow (n - 1 - (c : ℕ)) ((r : ℕ) - (c : ℕ))
        have h2 : 2 ^ (n - 1 - (c : ℕ)) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast h1.trans h2
      have hjet : |modulatingJet t₀ μ t ((r : ℕ) - (c : ℕ))| ≤ S := by
        have hle_M : |modulatingJet t₀ μ t ((r : ℕ) - (c : ℕ))| ≤ M ((r : ℕ) - (c : ℕ)) :=
          hμ.abs_iteratedDerivWithin_le (by omega) ht0
        have hM_le_S : |M ((r : ℕ) - (c : ℕ))| ≤ S :=
          Finset.single_le_sum (f := fun k ↦ |M k|) (fun _ _ ↦ abs_nonneg _)
            (Finset.mem_range.mpr (by omega))
        exact hle_M.trans ((le_abs_self _).trans hM_le_S)
      have heq := modulatingMatrix_apply_eq_choose n (modulatingJet t₀ μ t) hcr
      dsimp [A]
      rw [heq, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _)]
      exact (mul_le_mul hchoose hjet (abs_nonneg _) (by positivity)).trans (le_max_right _ _)
    · dsimp [A]
      rw [modulatingMatrix_apply_of_lt _ (Nat.lt_of_not_ge hcr), abs_zero]
      exact hK_nn
  have hadj_entry : ∀ i j : Fin n, |A.adjugate i j| ≤ C_adj := fun i j ↦ by
    rw [Matrix.adjugate_apply]
    refine abs_det_le_of_abs_le fun r c ↦ ?_
    rw [Matrix.updateRow_apply]
    split_ifs with hrj
    · rw [Pi.single_apply]
      split_ifs
      · rw [abs_one]
        exact le_max_left 1 ((2 : ℝ) ^ n * S)
      · rw [abs_zero]
        exact hK_nn
    · exact hA_entry r c
  have hinv_entry : ∀ i j : Fin n, |A⁻¹ i j| ≤ C_inv := fun i j ↦ by
    have hdet_pos : 0 < |A.det| := lt_of_lt_of_le hε (hdet_ge t ht)
    have hinv_le : |A.det|⁻¹ ≤ ε⁻¹ := inv_anti₀ hε (hdet_ge t ht)
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', abs_mul, abs_inv]
    exact mul_le_mul hinv_le (hadj_entry i j) (abs_nonneg _) (inv_nonneg.mpr hε.le)
  exact l2_opNorm_le_of_abs_le hC_inv_nn hinv_entry

/-- For the canonical exponential modulating function `expModulating n t₀` with `1 ≤ n` and any
activation time `tₐ > t₀`, `‖T_n(μ(t))⁻¹‖` is unconditionally bounded above on `[tₐ, ∞)`. -/
theorem bddAbove_inverseTransformSup_expModulating {n : ℕ} (hn : 1 ≤ n) {t₀ tₐ : ℝ}
    (htₐ : t₀ < tₐ) :
    BddAbove
      ((fun t ↦ ‖(modulatingMatrix n (modulatingJet t₀ (expModulating n t₀) t))⁻¹‖) ''
        Set.Ici tₐ) := by
  refine bddAbove_inverseTransformSup_of_det_ge (isModulatingFunction_expModulating hn t₀) htₐ
    ⟨(1 - Real.exp (-(tₐ - t₀))) ^ (n ^ 2), ?_, fun t ht ↦ ?_⟩
  · have hexp : Real.exp (-(tₐ - t₀)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    exact pow_pos (sub_pos.mpr hexp) (n ^ 2)
  · rw [det_modulatingMatrix_expModulating]
    have hexp_ta : Real.exp (-(tₐ - t₀)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have hexp_le : Real.exp (-(t - t₀)) ≤ Real.exp (-(tₐ - t₀)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hpow : (1 - Real.exp (-(tₐ - t₀))) ^ (n ^ 2) ≤ (1 - Real.exp (-(t - t₀))) ^ (n ^ 2) :=
      pow_le_pow_left₀ (by linarith) (by linarith) (n ^ 2)
    exact hpow.trans (le_abs_self _)

end ActivationTime

/-! ### 4. Spectral Rayleigh Helpers, Decay Rates, and Inhomogeneous Grönwall -/

section SpectralAndGronwall

/-- Largest eigenvalue `λ_max(P)` of a real symmetric `n × n` matrix `P` (`1 ≤ n`). -/
noncomputable def eigenMax {n : ℕ} (hn : 1 ≤ n) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.IsHermitian) : ℝ :=
  hP.eigenvalues₀ ⟨0, by simp; omega⟩

/-- Definitional unfolding of `eigenMax`. -/
theorem eigenMax_def {n : ℕ} (hn : 1 ≤ n) (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.IsHermitian) :
    eigenMax hn P hP = hP.eigenvalues₀ ⟨0, by simp; omega⟩ := by rfl

/-- Smallest eigenvalue `λ_min(P)` of a real symmetric `n × n` matrix `P` (`1 ≤ n`). -/
noncomputable def eigenMin {n : ℕ} (hn : 1 ≤ n) (P : Matrix (Fin n) (Fin n) ℝ)
    (hP : P.IsHermitian) : ℝ :=
  hP.eigenvalues₀ ⟨Fintype.card (Fin n) - 1, Nat.sub_lt (by simp; omega) Nat.one_pos⟩

/-- Definitional unfolding of `eigenMin`. -/
theorem eigenMin_def {n : ℕ} (hn : 1 ≤ n) (P : Matrix (Fin n) (Fin n) ℝ) (hP : P.IsHermitian) :
    eigenMin hn P hP =
      hP.eigenvalues₀ ⟨Fintype.card (Fin n) - 1, Nat.sub_lt (by simp; omega) Nat.one_pos⟩ := by
  rfl

/-- `λ_min(P) ≤ λ_max(P)` for every real symmetric `n × n` matrix (`1 ≤ n`). -/
theorem eigenMin_le_eigenMax {n : ℕ} (hn : 1 ≤ n) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) :
    eigenMin hn P hP ≤ eigenMax hn P hP := by
  have : NeZero (Fintype.card (Fin n)) := ⟨by simp; omega⟩
  exact hP.eigenvalues₀_antitone (Fin.zero_le _)

/-- Every positive definite matrix has strictly positive smallest eigenvalue `λ_min(P) > 0`. -/
theorem eigenMin_pos_of_posDef {n : ℕ} (hn : 1 ≤ n) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) :
    0 < eigenMin hn P hP.isHermitian := by
  rw [eigenMin_def, ← hP.isHermitian.eigenvalues_apply_equivOfCardEq]
  exact hP.eigenvalues_pos _

/-- Every positive definite matrix has strictly positive largest eigenvalue `λ_max(P) > 0`. -/
theorem eigenMax_pos_of_posDef {n : ℕ} (hn : 1 ≤ n) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) :
    0 < eigenMax hn P hP.isHermitian :=
  (eigenMin_pos_of_posDef hn hP).trans_le (eigenMin_le_eigenMax hn hP.isHermitian)

/-- Lower Rayleigh bound `λ_min(P) * ‖x‖^2 ≤ xᵀ P x`. -/
theorem eigenMin_mul_norm_sq_le {n : ℕ} (hn : 1 ≤ n) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    eigenMin hn P hP * ‖x‖ ^ 2 ≤ x.ofLp ⬝ᵥ P *ᵥ x.ofLp := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hinner : ⟪x, P.toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ P *ᵥ x.ofLp := by
    simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM P x x
  rw [← hinner, eigenMin_def]
  exact hP.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin x

/-- Upper Rayleigh bound `xᵀ P x ≤ λ_max(P) * ‖x‖^2`. -/
theorem le_eigenMax_mul_norm_sq {n : ℕ} (hn : 1 ≤ n) {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    x.ofLp ⬝ᵥ P *ᵥ x.ofLp ≤ eigenMax hn P hP * ‖x‖ ^ 2 := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hinner : ⟪x, P.toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ P *ᵥ x.ofLp := by
    simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM P x x
  rw [← hinner, eigenMax_def]
  exact hP.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq x

/-- Cauchy–Schwarz + spectral norm bound `|xᵀ P y| ≤ λ_max(P) * ‖x‖ * ‖y‖` for positive
semidefinite `P`. -/
theorem abs_dotProduct_mulVec_le_eigenMax_mul_norm {n : ℕ} (hn : 1 ≤ n)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef) (x y : EuclideanSpace ℝ (Fin n)) :
    |x.ofLp ⬝ᵥ P *ᵥ y.ofLp| ≤ eigenMax hn P hP.isHermitian * ‖x‖ * ‖y‖ := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hinner : ⟪x, P.toEuclideanLin y⟫_ℝ = x.ofLp ⬝ᵥ P *ᵥ y.ofLp := by
    simpa only [Matrix.toEuclideanCLM_apply] using Matrix.inner_toEuclideanCLM P x y
  rw [← hinner]
  calc |⟪x, P.toEuclideanLin y⟫_ℝ|
      ≤ ‖x‖ * ‖P.toEuclideanLin y‖ := abs_real_inner_le_norm x (P.toEuclideanLin y)
    _ ≤ ‖x‖ * (eigenMax hn P hP.isHermitian * ‖y‖) :=
        mul_le_mul_of_nonneg_left
          (hP.norm_toEuclideanLin_le_eigenvalues₀_zero_mul_norm y) (norm_nonneg x)
    _ = eigenMax hn P hP.isHermitian * ‖x‖ * ‖y‖ := by ring

/-- Repaired exponential decay rate `ϖ*` for the Lyapunov–Grönwall estimate:
`λ_min(Q) / λ_max(P) - M₀ * λ_max(P) * (1 + Mᵤ^2 + (γₐ^2 + γ_b^2) / λ_max(P)^2)`. -/
noncomputable def lyapunovDecayRate (M₀ Mᵤ γₐ γ_b lamMaxP lamMinQ : ℝ) : ℝ :=
  lamMinQ / lamMaxP - M₀ * lamMaxP * (1 + Mᵤ ^ 2 + (γₐ ^ 2 + γ_b ^ 2) / lamMaxP ^ 2)

/-- Definitional unfolding of `lyapunovDecayRate`. -/
theorem lyapunovDecayRate_def (M₀ Mᵤ γₐ γ_b lamMaxP lamMinQ : ℝ) :
    lyapunovDecayRate M₀ Mᵤ γₐ γ_b lamMaxP lamMinQ =
      lamMinQ / lamMaxP - M₀ * lamMaxP * (1 + Mᵤ ^ 2 + (γₐ ^ 2 + γ_b ^ 2) / lamMaxP ^ 2) := by
  rfl

/-- Evaluation of `lyapunovDecayRate`. -/
@[simp, grind =]
theorem lyapunovDecayRate_apply (M₀ Mᵤ γₐ γ_b lamMaxP lamMinQ : ℝ) :
    lyapunovDecayRate M₀ Mᵤ γₐ γ_b lamMaxP lamMinQ =
      lamMinQ / lamMaxP - M₀ * lamMaxP * (1 + Mᵤ ^ 2 + (γₐ ^ 2 + γ_b ^ 2) / lamMaxP ^ 2) := by
  rfl

/-- Unsquared-denominator decay-rate formula
`λ_min(Q) / λ_max(P) - M₀ * λ_max(P) * (1 + Mᵤ^2 + (γₐ^2 + γ_b^2) / λ_max(P))` (with `λ_max(P)`
in place of `λ_max(P)^2` under `γₐ^2 + γ_b^2`), retained for comparison with
`lyapunovDecayRate`. -/
noncomputable def literalLyapunovDecayRate (M₀ Mᵤ γₐ γ_b lamMaxP lamMinQ : ℝ) : ℝ :=
  lamMinQ / lamMaxP - M₀ * lamMaxP * (1 + Mᵤ ^ 2 + (γₐ ^ 2 + γ_b ^ 2) / lamMaxP)

/-- Definitional unfolding of `literalLyapunovDecayRate`. -/
theorem literalLyapunovDecayRate_def (M₀ Mᵤ γₐ γ_b lamMaxP lamMinQ : ℝ) :
    literalLyapunovDecayRate M₀ Mᵤ γₐ γ_b lamMaxP lamMinQ =
      lamMinQ / lamMaxP - M₀ * lamMaxP * (1 + Mᵤ ^ 2 + (γₐ ^ 2 + γ_b ^ 2) / lamMaxP) := by rfl

/-- Evaluation of `literalLyapunovDecayRate`. -/
@[simp, grind =]
theorem literalLyapunovDecayRate_apply (M₀ Mᵤ γₐ γ_b lamMaxP lamMinQ : ℝ) :
    literalLyapunovDecayRate M₀ Mᵤ γₐ γ_b lamMaxP lamMinQ =
      lamMinQ / lamMaxP - M₀ * lamMaxP * (1 + Mᵤ ^ 2 + (γₐ ^ 2 + γ_b ^ 2) / lamMaxP) := by rfl

/-- **Inhomogeneous differential Grönwall inequality**: if `V` is continuous on `[t₀, ∞)`,
right-differentiable within `[t₀, ∞)` with `V' t ≤ -ϖ * V t + C` for all `t ≥ t₀` (`ϖ > 0`),
then `V t ≤ V t₀ * exp (-ϖ * (t - t₀)) + (C / ϖ) * (1 - exp (-ϖ * (t - t₀)))` for all `t ≥ t₀`.
-/
theorem gronwall_inhomogeneous_exp {V V' : ℝ → ℝ} {t₀ ϖ C : ℝ}
    (hV_cont : ContinuousOn V (Set.Ici t₀))
    (hV_deriv : ∀ t ≥ t₀, HasDerivWithinAt V (V' t) (Set.Ici t₀) t)
    (hϖ : 0 < ϖ) (hbound : ∀ t ≥ t₀, V' t ≤ -ϖ * V t + C) {t : ℝ} (ht : t₀ ≤ t) :
    V t ≤ V t₀ * Real.exp (-ϖ * (t - t₀)) + (C / ϖ) * (1 - Real.exp (-ϖ * (t - t₀))) := by
  let W : ℝ → ℝ := fun s ↦ V s - C / ϖ
  have hW_cont : ContinuousOn W (Set.Icc t₀ t) :=
    (hV_cont.sub continuousOn_const).mono Icc_subset_Ici_self
  have hW_slope : ∀ x ∈ Set.Ico t₀ t, ∀ r, V' x < r →
      ∃ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (W z - W x) < r := fun x hx r hr ↦ by
    have hd : HasDerivWithinAt W (V' x) (Set.Ici x) x :=
      ((hV_deriv x hx.1).sub_const (C / ϖ)).mono (Set.Ici_subset_Ici.mpr hx.1)
    exact hd.liminf_right_slope_le hr
  have hW_bound : ∀ x ∈ Set.Ico t₀ t, V' x ≤ (-ϖ) * W x + 0 := fun x hx ↦ by
    have hbx := hbound x hx.1
    have hmul : (-ϖ) * (V x - C / ϖ) = -ϖ * V x + C := by
      field_simp [hϖ.ne']
      ring
    dsimp [W]
    linarith
  have hgr := le_gronwallBound_of_liminf_deriv_right_le hW_cont hW_slope le_rfl hW_bound t
    ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0] at hgr
  dsimp [W] at hgr
  linarith

/-- Right-sided derivative of the quadratic Lyapunov function `s ↦ e(s)ᵀ P e(s)` within `[t₀, ∞)`
for a symmetric matrix `P`. -/
theorem hasDerivWithinAt_quadraticForm {n : ℕ} {e : ℝ → EuclideanSpace ℝ (Fin n)}
    {e' : Fin n → ℝ} {t₀ t : ℝ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian)
    (he : HasDerivWithinAt (fun s ↦ (e s).ofLp) e' (Set.Ici t₀) t) :
    HasDerivWithinAt (fun s ↦ (e s).ofLp ⬝ᵥ P *ᵥ (e s).ofLp)
      (2 * ((e t).ofLp ⬝ᵥ P *ᵥ e')) (Set.Ici t₀) t := by
  have hmul : HasDerivWithinAt (fun s ↦ P *ᵥ (e s).ofLp) (P *ᵥ e') (Set.Ici t₀) t := by
    rw [hasDerivWithinAt_pi]
    intro i
    have hrow : HasDerivWithinAt (fun s ↦ ∑ j : Fin n, P i j * (e s).ofLp j)
        (∑ j : Fin n, P i j * e' j) (Set.Ici t₀) t :=
      HasDerivWithinAt.fun_sum fun j _ ↦ (hasDerivWithinAt_pi.mp he j).const_mul (P i j)
    simpa only [Matrix.mulVec, dotProduct] using hrow
  have hdot : HasDerivWithinAt (fun s ↦ ∑ i : Fin n, (e s).ofLp i * (P *ᵥ (e s).ofLp) i)
      (∑ i : Fin n, (e' i * (P *ᵥ (e t).ofLp) i + (e t).ofLp i * (P *ᵥ e') i))
      (Set.Ici t₀) t :=
    HasDerivWithinAt.fun_sum fun i _ ↦
      (hasDerivWithinAt_pi.mp he i).mul (hasDerivWithinAt_pi.mp hmul i)
  have hPt : Pᵀ = P := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.eq
  have hsymm : e' ⬝ᵥ P *ᵥ (e t).ofLp = (e t).ofLp ⬝ᵥ P *ᵥ e' := by
    calc e' ⬝ᵥ P *ᵥ (e t).ofLp
        = e' ᵥ* P ⬝ᵥ (e t).ofLp := Matrix.dotProduct_mulVec e' P (e t).ofLp
      _ = (Pᵀ *ᵥ e') ⬝ᵥ (e t).ofLp := by rw [Matrix.mulVec_transpose]
      _ = (P *ᵥ e') ⬝ᵥ (e t).ofLp := by rw [hPt]
      _ = (e t).ofLp ⬝ᵥ P *ᵥ e' := dotProduct_comm _ _
  have hsum : (∑ i : Fin n, (e' i * (P *ᵥ (e t).ofLp) i + (e t).ofLp i * (P *ᵥ e') i)) =
      2 * ((e t).ofLp ⬝ᵥ P *ᵥ e') := by
    rw [Finset.sum_add_distrib]
    change e' ⬝ᵥ P *ᵥ (e t).ofLp + (e t).ofLp ⬝ᵥ P *ᵥ e' = _
    rw [hsymm]
    ring
  simpa only [dotProduct, hsum] using hdot

private lemma quadratic_lyapunov_identity {n : ℕ} {M P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.IsHermitian) (hlyap : Mᵀ * P + P * M = -Q) (v : Fin n → ℝ) :
    2 * (v ⬝ᵥ P *ᵥ (M *ᵥ v)) = -(v ⬝ᵥ Q *ᵥ v) := by
  have hPt : Pᵀ = P := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.eq
  have hcomm : v ⬝ᵥ P *ᵥ (M *ᵥ v) = v ⬝ᵥ (Mᵀ * P) *ᵥ v := by
    calc v ⬝ᵥ P *ᵥ (M *ᵥ v)
        = v ᵥ* P ⬝ᵥ (M *ᵥ v) := Matrix.dotProduct_mulVec v P (M *ᵥ v)
      _ = (Pᵀ *ᵥ v) ⬝ᵥ (M *ᵥ v) := by rw [Matrix.mulVec_transpose]
      _ = (P *ᵥ v) ᵥ* M ⬝ᵥ v := by rw [hPt, Matrix.dotProduct_mulVec]
      _ = (Mᵀ *ᵥ (P *ᵥ v)) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = v ⬝ᵥ (Mᵀ * P) *ᵥ v := by rw [Matrix.mulVec_mulVec, dotProduct_comm]
  calc 2 * (v ⬝ᵥ P *ᵥ (M *ᵥ v))
      = v ⬝ᵥ P *ᵥ (M *ᵥ v) + v ⬝ᵥ P *ᵥ (M *ᵥ v) := two_mul _
    _ = v ⬝ᵥ (Mᵀ * P) *ᵥ v + v ⬝ᵥ (P * M) *ᵥ v := by
        nth_rw 1 [hcomm]
        rw [Matrix.mulVec_mulVec]
    _ = v ⬝ᵥ (Mᵀ * P + P * M) *ᵥ v := by
        rw [Matrix.add_mulVec, dotProduct_add]
    _ = -(v ⬝ᵥ Q *ᵥ v) := by
        rw [hlyap, Matrix.neg_mulVec, dotProduct_neg]

/-- **Lyapunov quadratic derivative bound**: given `V(t) = e(t)ᵀ P e(t)` where `e` satisfies the
perturbed linear error ODE `e' = (A - KC) e + μ (Δa + Δb u) B₀` and `(A - KC)ᵀ P + P(A - KC) = -Q`,
the derivative of `V` satisfies `V'(t) ≤ -ϖ* V(t) + M₀ (δₐ^2 + δ_b^2)` whenever `ϖ* ≥ 0`. -/
theorem lyapunov_deriv_bound {n : ℕ} (hn : 1 ≤ n) {e : EuclideanSpace ℝ (Fin n)}
    {e' : Fin n → ℝ} {P Q : Matrix (Fin n) (Fin n) ℝ} {K : Matrix (Fin n) (Fin 1) ℝ}
    {μt ut Δa Δb M₀ Mᵤ γₐ δₐ γ_b δ_b : ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef)
    (hlyap : (brunovskyA n - K * brunovskyC n)ᵀ * P + P * (brunovskyA n - K * brunovskyC n) = -Q)
    (he' : e' = (brunovskyA n - K * brunovskyC n) *ᵥ e.ofLp +
      (μt * (Δa + Δb * ut)) • fun i ↦ brunovskyB0 n i 0)
    (hμt : |μt| ≤ M₀) (hu : |ut| ≤ Mᵤ)
    (hΔa : Δa ^ 2 ≤ γₐ ^ 2 * ‖e‖ ^ 2 + δₐ ^ 2)
    (hΔb : Δb ^ 2 ≤ γ_b ^ 2 * ‖e‖ ^ 2 + δ_b ^ 2)
    (hϖ : 0 ≤ lyapunovDecayRate M₀ Mᵤ γₐ γ_b (eigenMax hn P hP.isHermitian)
      (eigenMin hn Q hQ.isHermitian)) :
    2 * (e.ofLp ⬝ᵥ P *ᵥ e') ≤
      -lyapunovDecayRate M₀ Mᵤ γₐ γ_b (eigenMax hn P hP.isHermitian)
          (eigenMin hn Q hQ.isHermitian) *
        (e.ofLp ⬝ᵥ P *ᵥ e.ofLp) + M₀ * (δₐ ^ 2 + δ_b ^ 2) := by
  set lamMaxP := eigenMax hn P hP.isHermitian
  set lamMinQ := eigenMin hn Q hQ.isHermitian
  set ϖ := lyapunovDecayRate M₀ Mᵤ γₐ γ_b lamMaxP lamMinQ
  have hlamMax_pos : 0 < lamMaxP := eigenMax_pos_of_posDef hn hP
  have hM₀ : 0 ≤ M₀ := le_trans (abs_nonneg μt) hμt
  set b0 : Fin n → ℝ := fun i ↦ brunovskyB0 n i 0
  set b0Vec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 b0
  have hb0_norm : ‖b0Vec‖ = 1 := by
    have hsingle : b0Vec = PiLp.single 2 ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ (1 : ℝ) := by
      apply (WithLp.equiv 2 (Fin n → ℝ)).injective
      exact brunovskyB0_col_eq_single hn
    rw [hsingle, PiLp.norm_single, Real.norm_eq_abs, abs_one]
  set s : ℝ := e.ofLp ⬝ᵥ P *ᵥ b0
  have hs_abs : |s| ≤ lamMaxP * ‖e‖ := by
    have h := abs_dotProduct_mulVec_le_eigenMax_mul_norm hn hP.posSemidef e b0Vec
    simpa only [s, hb0_norm, mul_one] using h
  have hs_sq : s ^ 2 ≤ lamMaxP ^ 2 * ‖e‖ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg s) hs_abs 2
    simpa only [sq_abs, mul_pow] using this
  have hsplit : 2 * (e.ofLp ⬝ᵥ P *ᵥ e') =
      -(e.ofLp ⬝ᵥ Q *ᵥ e.ofLp) + 2 * (μt * Δa) * s + 2 * (μt * (Δb * ut)) * s := by
    rw [he', Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
      mul_add, quadratic_lyapunov_identity hP.isHermitian hlyap e.ofLp]
    change -(e.ofLp ⬝ᵥ Q *ᵥ e.ofLp) + 2 * (μt * (Δa + Δb * ut) * s) = _
    ring
  have hQ_bound : -(e.ofLp ⬝ᵥ Q *ᵥ e.ofLp) ≤ -lamMinQ * ‖e‖ ^ 2 := by
    have := eigenMin_mul_norm_sq_le hn hQ.isHermitian e
    linarith
  have hya : 2 * (μt * Δa) * s ≤ |μt| * (s ^ 2 + Δa ^ 2) := by
    calc 2 * (μt * Δa) * s
        ≤ |2 * (μt * Δa) * s| := le_abs_self _
      _ = |μt| * (2 * |s| * |Δa|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two]
          ring
      _ ≤ |μt| * (s ^ 2 + Δa ^ 2) := by
          gcongr
          simpa only [sq_abs] using two_mul_le_add_sq |s| |Δa|
  have hyb : 2 * (μt * (Δb * ut)) * s ≤ |μt| * (ut ^ 2 * s ^ 2 + Δb ^ 2) := by
    calc 2 * (μt * (Δb * ut)) * s
        ≤ |2 * (μt * (Δb * ut)) * s| := le_abs_self _
      _ = |μt| * (2 * |ut * s| * |Δb|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_mul ut s]
          ring
      _ ≤ |μt| * (ut ^ 2 * s ^ 2 + Δb ^ 2) := by
          gcongr
          have h := two_mul_le_add_sq |ut * s| |Δb|
          simpa only [sq_abs, mul_pow] using h
  have hu_sq : ut ^ 2 ≤ Mᵤ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg ut) hu 2
  have hcross : 2 * (μt * Δa) * s + 2 * (μt * (Δb * ut)) * s ≤
      M₀ * (lamMaxP ^ 2 * (1 + Mᵤ ^ 2) + (γₐ ^ 2 + γ_b ^ 2)) * ‖e‖ ^ 2 +
        M₀ * (δₐ ^ 2 + δ_b ^ 2) := by
    have ha1 : |μt| * (s ^ 2 + Δa ^ 2) ≤
        M₀ * (lamMaxP ^ 2 * ‖e‖ ^ 2 + (γₐ ^ 2 * ‖e‖ ^ 2 + δₐ ^ 2)) :=
      mul_le_mul hμt (add_le_add hs_sq hΔa) (by positivity) hM₀
    have hb1 : |μt| * (ut ^ 2 * s ^ 2 + Δb ^ 2) ≤
        M₀ * (Mᵤ ^ 2 * (lamMaxP ^ 2 * ‖e‖ ^ 2) + (γ_b ^ 2 * ‖e‖ ^ 2 + δ_b ^ 2)) :=
      mul_le_mul hμt
        (add_le_add (mul_le_mul hu_sq hs_sq (sq_nonneg s) (sq_nonneg Mᵤ)) hΔb)
        (by positivity) hM₀
    linarith
  have hrate_eq : lamMinQ - M₀ * (lamMaxP ^ 2 * (1 + Mᵤ ^ 2) + (γₐ ^ 2 + γ_b ^ 2)) =
      ϖ * lamMaxP := by
    dsimp [ϖ, lyapunovDecayRate]
    field_simp [hlamMax_pos.ne']
  have hrate_mul :
      lamMinQ * ‖e‖ ^ 2 -
        M₀ * (lamMaxP ^ 2 * (1 + Mᵤ ^ 2) + (γₐ ^ 2 + γ_b ^ 2)) * ‖e‖ ^ 2 =
        ϖ * lamMaxP * ‖e‖ ^ 2 := by
    have hmul := congrArg (· * ‖e‖ ^ 2) hrate_eq
    linarith
  have hV_upper : ϖ * (e.ofLp ⬝ᵥ P *ᵥ e.ofLp) ≤ ϖ * lamMaxP * ‖e‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left (le_eigenMax_mul_norm_sq hn hP.isHermitian e) hϖ
    linarith
  linarith

end SpectralAndGronwall

end Papers.arxiv_2412_18471

