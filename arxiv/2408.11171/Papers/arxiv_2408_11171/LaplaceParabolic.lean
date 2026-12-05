module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deeksha Tomer, Bankim Chandra Mandal,
   "Dirichlet-Neumann and Neumann-Neumann Waveform Relaxation Methods for PDEs with Time Delay",
   arXiv:2408.11171 (v1), https://arxiv.org/abs/2408.11171v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11171.WaveDefs
public import Papers.arxiv_2408_11171.LaplaceBVP
public import PaperLib.Analysis.LaplaceTransform.BromwichDelay

import PaperLib.Analysis.ODE.ConstantCoeffBVP
import PaperLib.Analysis.LaplaceTransform.LerchLaplaceUniqueness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Laplace-Transform PDE-to-ODE Proofs for Parabolic DNWR and NNWR

Authentic Laplace-transform derivation of Section 2 (Theorems 1 and 2) of `arXiv:2408.11171v1`
for Dirichlet-Neumann and Neumann-Neumann waveform relaxation (DNWR and NNWR) applied to the
homogeneous parabolic reaction-diffusion delay PDE on `(-∞, L)` and `(L, ∞)`, proved in Lean with
standard axioms:

1. **Laplace-admissibility predicates**: `IsLaplaceAdmissibleParabolicLeft` on `(-∞, L]` and
   `IsLaplaceAdmissibleParabolicRight` on `[L, ∞)` with scalar-multiple and spatial-reflection
   closure lemmas.
2. **PDE-to-ODE reduction**: `laplace_parabolic_ode_left` and `laplace_parabolic_ode_right` derive
   `L[∂_{xx} u(x, ·)](s) = ω(s)^2 L[u(x, ·)](s)` from `parabolicDelayOp υ a₁ a₂ τ u x t = 0` via
   `LaplaceTransform.laplaceTransform_deriv_eq_of_zero` and
   `LaplaceTransform.laplaceTransform_sub_delay`.
3. **Unique spatial ODE BVP solutions**: `laplace_parabolic_dirichlet_left_eq`,
   `laplace_parabolic_dirichlet_right_eq`, `laplace_parabolic_neumann_left_eq`, and
   `laplace_parabolic_neumann_right_eq` solve the half-line BVPs via `ConstantCoeffBVP` uniqueness.
4. **Full DNWR and NNWR convergence via Lerch uniqueness**: `parabolic_dnwr_laplace_proof`,
   `parabolic_dnwr_laplace_linear_convergence`, `parabolic_dnwr_laplace_two_iter_convergence`,
   `parabolic_nnwr_laplace_proof`, `parabolic_nnwr_laplace_linear_convergence`, and
   `parabolic_nnwr_laplace_two_iter_convergence`. Bromwich non-vacuity witnesses live in
   `LaplaceParabolicExistence`.

## Source correspondence

* `templateArxiv.tex`: Section 2.1 (`\label{thm:thmdnwr}`,
  lines 170–220) and Section 2.2 (`\label{thm:thmnnwr}`, lines 277–349).
-/

public section

namespace Papers.arxiv_2408_11171

open Complex Filter MeasureTheory Set Topology

/-! ### 1. Laplace-Admissibility Predicates and Transfer Lemmas -/

/-- Laplace-transform admissibility predicate for a causal classical solution `u` of the
homogeneous parabolic delay PDE on the left half-line `(-∞, L]` with abscissa `s₀`. -/
def IsLaplaceAdmissibleParabolicLeft (υ a₁ a₂ τ L s₀ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ≤ L, ∀ t ≤ 0, u x t = 0) ∧ (∀ x < L, ∀ t > 0, parabolicDelayOp υ a₁ a₂ τ u x t = 0) ∧
  ∀ s ≥ s₀,
    (∀ x ≤ L, ContinuousOn (u x) (Ici 0) ∧
      IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖u x t‖) (Ioi 0)) ∧
    (∀ x < L, (∀ t > 0, HasDerivAt (u x) (timeDeriv u x t) t) ∧
      ContinuousOn (spatialDeriv2 u x) (Ioi 0) ∧
      IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖timeDeriv u x t‖) (Ioi 0) ∧
      IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖spatialDeriv2 u x t‖) (Ioi 0) ∧
      Tendsto (fun t ↦ Real.exp (-(s * t)) * u x t) atTop (𝓝 0)) ∧
    (ContinuousOn (boundarySpatialDeriv u (Iic L) L) (Ioi 0) ∧
      IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖boundarySpatialDeriv u (Iic L) L t‖)
        (Ioi 0)) ∧
    ContinuousOn (fun x ↦ LaplaceTransform.laplaceTransform (u x) (s : ℂ)) (Iic L) ∧
    (∀ x < L, HasDerivAt (fun y ↦ LaplaceTransform.laplaceTransform (u y) (s : ℂ))
      (LaplaceTransform.laplaceTransform (spatialDeriv u x) (s : ℂ)) x) ∧
    (∀ x < L, HasDerivAt (fun y ↦ LaplaceTransform.laplaceTransform (spatialDeriv u y) (s : ℂ))
      (LaplaceTransform.laplaceTransform (spatialDeriv2 u x) (s : ℂ)) x) ∧
    HasDerivWithinAt (fun y ↦ LaplaceTransform.laplaceTransform (u y) (s : ℂ))
      (LaplaceTransform.laplaceTransform (boundarySpatialDeriv u (Iic L) L) (s : ℂ)) (Iic L) L ∧
    Tendsto (fun x ↦ LaplaceTransform.laplaceTransform (u x) (s : ℂ)) atBot (𝓝 0)

/-- Definitional unfolding of `IsLaplaceAdmissibleParabolicLeft`. -/
theorem isLaplaceAdmissibleParabolicLeft_def (υ a₁ a₂ τ L s₀ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L s₀ u =
      ((∀ x ≤ L, ∀ t ≤ 0, u x t = 0) ∧
      (∀ x < L, ∀ t > 0, parabolicDelayOp υ a₁ a₂ τ u x t = 0) ∧
      ∀ s ≥ s₀,
        (∀ x ≤ L, ContinuousOn (u x) (Ici 0) ∧
          IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖u x t‖) (Ioi 0)) ∧
        (∀ x < L, (∀ t > 0, HasDerivAt (u x) (timeDeriv u x t) t) ∧
          ContinuousOn (spatialDeriv2 u x) (Ioi 0) ∧
          IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖timeDeriv u x t‖) (Ioi 0) ∧
          IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖spatialDeriv2 u x t‖) (Ioi 0) ∧
          Tendsto (fun t ↦ Real.exp (-(s * t)) * u x t) atTop (𝓝 0)) ∧
        (ContinuousOn (boundarySpatialDeriv u (Iic L) L) (Ioi 0) ∧
          IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖boundarySpatialDeriv u (Iic L) L t‖)
            (Ioi 0)) ∧
        ContinuousOn (fun x ↦ LaplaceTransform.laplaceTransform (u x) (s : ℂ)) (Iic L) ∧
        (∀ x < L, HasDerivAt (fun y ↦ LaplaceTransform.laplaceTransform (u y) (s : ℂ))
          (LaplaceTransform.laplaceTransform (spatialDeriv u x) (s : ℂ)) x) ∧
        (∀ x < L, HasDerivAt (fun y ↦ LaplaceTransform.laplaceTransform (spatialDeriv u y) (s : ℂ))
          (LaplaceTransform.laplaceTransform (spatialDeriv2 u x) (s : ℂ)) x) ∧
        HasDerivWithinAt (fun y ↦ LaplaceTransform.laplaceTransform (u y) (s : ℂ))
          (LaplaceTransform.laplaceTransform (boundarySpatialDeriv u (Iic L) L) (s : ℂ))
          (Iic L) L ∧
        Tendsto (fun x ↦ LaplaceTransform.laplaceTransform (u x) (s : ℂ)) atBot (𝓝 0)) := by rfl

/-- Characterization of `IsLaplaceAdmissibleParabolicLeft`. -/
@[simp, grind =]
theorem isLaplaceAdmissibleParabolicLeft_iff (υ a₁ a₂ τ L s₀ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L s₀ u ↔
      (∀ x ≤ L, ∀ t ≤ 0, u x t = 0) ∧
      (∀ x < L, ∀ t > 0, parabolicDelayOp υ a₁ a₂ τ u x t = 0) ∧
      ∀ s ≥ s₀,
        (∀ x ≤ L, ContinuousOn (u x) (Ici 0) ∧
          IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖u x t‖) (Ioi 0)) ∧
        (∀ x < L, (∀ t > 0, HasDerivAt (u x) (timeDeriv u x t) t) ∧
          ContinuousOn (spatialDeriv2 u x) (Ioi 0) ∧
          IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖timeDeriv u x t‖) (Ioi 0) ∧
          IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖spatialDeriv2 u x t‖) (Ioi 0) ∧
          Tendsto (fun t ↦ Real.exp (-(s * t)) * u x t) atTop (𝓝 0)) ∧
        (ContinuousOn (boundarySpatialDeriv u (Iic L) L) (Ioi 0) ∧
          IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖boundarySpatialDeriv u (Iic L) L t‖)
            (Ioi 0)) ∧
        ContinuousOn (fun x ↦ LaplaceTransform.laplaceTransform (u x) (s : ℂ)) (Iic L) ∧
        (∀ x < L, HasDerivAt (fun y ↦ LaplaceTransform.laplaceTransform (u y) (s : ℂ))
          (LaplaceTransform.laplaceTransform (spatialDeriv u x) (s : ℂ)) x) ∧
        (∀ x < L, HasDerivAt (fun y ↦ LaplaceTransform.laplaceTransform (spatialDeriv u y) (s : ℂ))
          (LaplaceTransform.laplaceTransform (spatialDeriv2 u x) (s : ℂ)) x) ∧
        HasDerivWithinAt (fun y ↦ LaplaceTransform.laplaceTransform (u y) (s : ℂ))
          (LaplaceTransform.laplaceTransform (boundarySpatialDeriv u (Iic L) L) (s : ℂ))
          (Iic L) L ∧
        Tendsto (fun x ↦ LaplaceTransform.laplaceTransform (u x) (s : ℂ)) atBot (𝓝 0) := by rfl

/-- Laplace-transform admissibility predicate for a causal classical solution `u` of the
homogeneous parabolic delay PDE on the right half-line `[L, ∞)` with abscissa `s₀`. -/
def IsLaplaceAdmissibleParabolicRight (υ a₁ a₂ τ L s₀ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x ≥ L, ∀ t ≤ 0, u x t = 0) ∧ (∀ x > L, ∀ t > 0, parabolicDelayOp υ a₁ a₂ τ u x t = 0) ∧
  ∀ s ≥ s₀,
    (∀ x ≥ L, ContinuousOn (u x) (Ici 0) ∧
      IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖u x t‖) (Ioi 0)) ∧
    (∀ x > L, (∀ t > 0, HasDerivAt (u x) (timeDeriv u x t) t) ∧
      ContinuousOn (spatialDeriv2 u x) (Ioi 0) ∧
      IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖timeDeriv u x t‖) (Ioi 0) ∧
      IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖spatialDeriv2 u x t‖) (Ioi 0) ∧
      Tendsto (fun t ↦ Real.exp (-(s * t)) * u x t) atTop (𝓝 0)) ∧
    (ContinuousOn (boundarySpatialDeriv u (Ici L) L) (Ioi 0) ∧
      IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖boundarySpatialDeriv u (Ici L) L t‖)
        (Ioi 0)) ∧
    ContinuousOn (fun x ↦ LaplaceTransform.laplaceTransform (u x) (s : ℂ)) (Ici L) ∧
    (∀ x > L, HasDerivAt (fun y ↦ LaplaceTransform.laplaceTransform (u y) (s : ℂ))
      (LaplaceTransform.laplaceTransform (spatialDeriv u x) (s : ℂ)) x) ∧
    (∀ x > L, HasDerivAt (fun y ↦ LaplaceTransform.laplaceTransform (spatialDeriv u y) (s : ℂ))
      (LaplaceTransform.laplaceTransform (spatialDeriv2 u x) (s : ℂ)) x) ∧
    HasDerivWithinAt (fun y ↦ LaplaceTransform.laplaceTransform (u y) (s : ℂ))
      (LaplaceTransform.laplaceTransform (boundarySpatialDeriv u (Ici L) L) (s : ℂ)) (Ici L) L ∧
    Tendsto (fun x ↦ LaplaceTransform.laplaceTransform (u x) (s : ℂ)) atTop (𝓝 0)

/-- Definitional unfolding of `IsLaplaceAdmissibleParabolicRight`. -/
theorem isLaplaceAdmissibleParabolicRight_def (υ a₁ a₂ τ L s₀ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsLaplaceAdmissibleParabolicRight υ a₁ a₂ τ L s₀ u =
      ((∀ x ≥ L, ∀ t ≤ 0, u x t = 0) ∧
      (∀ x > L, ∀ t > 0, parabolicDelayOp υ a₁ a₂ τ u x t = 0) ∧
      ∀ s ≥ s₀,
        (∀ x ≥ L, ContinuousOn (u x) (Ici 0) ∧
          IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖u x t‖) (Ioi 0)) ∧
        (∀ x > L, (∀ t > 0, HasDerivAt (u x) (timeDeriv u x t) t) ∧
          ContinuousOn (spatialDeriv2 u x) (Ioi 0) ∧
          IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖timeDeriv u x t‖) (Ioi 0) ∧
          IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖spatialDeriv2 u x t‖) (Ioi 0) ∧
          Tendsto (fun t ↦ Real.exp (-(s * t)) * u x t) atTop (𝓝 0)) ∧
        (ContinuousOn (boundarySpatialDeriv u (Ici L) L) (Ioi 0) ∧
          IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖boundarySpatialDeriv u (Ici L) L t‖)
            (Ioi 0)) ∧
        ContinuousOn (fun x ↦ LaplaceTransform.laplaceTransform (u x) (s : ℂ)) (Ici L) ∧
        (∀ x > L, HasDerivAt (fun y ↦ LaplaceTransform.laplaceTransform (u y) (s : ℂ))
          (LaplaceTransform.laplaceTransform (spatialDeriv u x) (s : ℂ)) x) ∧
        (∀ x > L, HasDerivAt (fun y ↦ LaplaceTransform.laplaceTransform (spatialDeriv u y) (s : ℂ))
          (LaplaceTransform.laplaceTransform (spatialDeriv2 u x) (s : ℂ)) x) ∧
        HasDerivWithinAt (fun y ↦ LaplaceTransform.laplaceTransform (u y) (s : ℂ))
          (LaplaceTransform.laplaceTransform (boundarySpatialDeriv u (Ici L) L) (s : ℂ))
          (Ici L) L ∧
        Tendsto (fun x ↦ LaplaceTransform.laplaceTransform (u x) (s : ℂ)) atTop (𝓝 0)) := by rfl

/-- Characterization of `IsLaplaceAdmissibleParabolicRight`. -/
@[simp, grind =]
theorem isLaplaceAdmissibleParabolicRight_iff (υ a₁ a₂ τ L s₀ : ℝ) (u : ℝ → ℝ → ℝ) :
    IsLaplaceAdmissibleParabolicRight υ a₁ a₂ τ L s₀ u ↔
      (∀ x ≥ L, ∀ t ≤ 0, u x t = 0) ∧
      (∀ x > L, ∀ t > 0, parabolicDelayOp υ a₁ a₂ τ u x t = 0) ∧
      ∀ s ≥ s₀,
        (∀ x ≥ L, ContinuousOn (u x) (Ici 0) ∧
          IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖u x t‖) (Ioi 0)) ∧
        (∀ x > L, (∀ t > 0, HasDerivAt (u x) (timeDeriv u x t) t) ∧
          ContinuousOn (spatialDeriv2 u x) (Ioi 0) ∧
          IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖timeDeriv u x t‖) (Ioi 0) ∧
          IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖spatialDeriv2 u x t‖) (Ioi 0) ∧
          Tendsto (fun t ↦ Real.exp (-(s * t)) * u x t) atTop (𝓝 0)) ∧
        (ContinuousOn (boundarySpatialDeriv u (Ici L) L) (Ioi 0) ∧
          IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖boundarySpatialDeriv u (Ici L) L t‖)
            (Ioi 0)) ∧
        ContinuousOn (fun x ↦ LaplaceTransform.laplaceTransform (u x) (s : ℂ)) (Ici L) ∧
        (∀ x > L, HasDerivAt (fun y ↦ LaplaceTransform.laplaceTransform (u y) (s : ℂ))
          (LaplaceTransform.laplaceTransform (spatialDeriv u x) (s : ℂ)) x) ∧
        (∀ x > L, HasDerivAt (fun y ↦ LaplaceTransform.laplaceTransform (spatialDeriv u y) (s : ℂ))
          (LaplaceTransform.laplaceTransform (spatialDeriv2 u x) (s : ℂ)) x) ∧
        HasDerivWithinAt (fun y ↦ LaplaceTransform.laplaceTransform (u y) (s : ℂ))
          (LaplaceTransform.laplaceTransform (boundarySpatialDeriv u (Ici L) L) (s : ℂ))
          (Ici L) L ∧
        Tendsto (fun x ↦ LaplaceTransform.laplaceTransform (u x) (s : ℂ)) atTop (𝓝 0) := by rfl

private lemma laplaceTransform_const_mul (c : ℝ) (f : ℝ → ℝ) (s : ℂ) :
    LaplaceTransform.laplaceTransform (fun t ↦ c * f t) s =
      (c : ℂ) * LaplaceTransform.laplaceTransform f s := by
  rw [LaplaceTransform.laplaceTransform_def, LaplaceTransform.laplaceTransform_def,
    ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by push_cast; ring

private lemma laplaceTransform_neg (f : ℝ → ℝ) (s : ℂ) :
    LaplaceTransform.laplaceTransform (fun t ↦ -f t) s =
      -LaplaceTransform.laplaceTransform f s := by
  simpa using laplaceTransform_const_mul (-1) f s

private lemma integrableOn_exp_neg_mul_norm_const_mul {f : ℝ → ℝ} {s : ℝ} (c : ℝ)
    (hf : IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖f t‖) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖c * f t‖) (Ioi 0) :=
  IntegrableOn.congr_fun (hf.const_mul ‖c‖)
    (fun t _ ↦ by rw [norm_mul]; ring) measurableSet_Ioi

private lemma timeDeriv_const_mul_fun (α : ℝ) (u : ℝ → ℝ → ℝ) (x : ℝ) :
    timeDeriv (fun y t ↦ α * u y t) x = fun t ↦ α * timeDeriv u x t :=
  funext (timeDeriv_const_mul α u x)

private lemma spatialDeriv_const_mul_fun (α : ℝ) (u : ℝ → ℝ → ℝ) (x : ℝ) :
    spatialDeriv (fun y t ↦ α * u y t) x = fun t ↦ α * spatialDeriv u x t :=
  funext (spatialDeriv_const_mul α u x)

private lemma spatialDeriv2_const_mul_fun (α : ℝ) (u : ℝ → ℝ → ℝ) (x : ℝ) :
    spatialDeriv2 (fun y t ↦ α * u y t) x = fun t ↦ α * spatialDeriv2 u x t :=
  funext (spatialDeriv2_const_mul α u x)

private lemma boundarySpatialDeriv_const_mul_fun (α : ℝ) (u : ℝ → ℝ → ℝ) (Ωbar : Set ℝ)
    (x : ℝ) :
    boundarySpatialDeriv (fun y t ↦ α * u y t) Ωbar x =
      fun t ↦ α * boundarySpatialDeriv u Ωbar x t :=
  funext (boundarySpatialDeriv_const_mul α u Ωbar x)

/-- Scalar multiplication preserves `IsLaplaceAdmissibleParabolicLeft`. -/
theorem isLaplaceAdmissibleParabolicLeft_const_mul {υ a₁ a₂ τ L s₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (c : ℝ) (hu : IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L s₀ u) :
    IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L s₀ (fun x t ↦ c * u x t) := by
  rw [isLaplaceAdmissibleParabolicLeft_iff] at hu ⊢
  rcases hu with ⟨hzero, hpde, hs⟩
  refine ⟨fun x hx t ht ↦ by rw [hzero x hx t ht, mul_zero], fun x hx t ht ↦ ?_, fun s hs₀ ↦ ?_⟩
  · rw [parabolicDelayOp_const_mul, hpde x hx t ht, mul_zero]
  · obtain ⟨hslice, hint, hbd, hcont_hat, hdx_hat, hdxx_hat, hbd_hat, htend_hat⟩ := hs s hs₀
    simp only [timeDeriv_const_mul_fun, spatialDeriv2_const_mul_fun,
      boundarySpatialDeriv_const_mul_fun, spatialDeriv_const_mul_fun, laplaceTransform_const_mul]
    exact ⟨fun x hx ↦ ⟨continuousOn_const.mul (hslice x hx).1,
        integrableOn_exp_neg_mul_norm_const_mul c (hslice x hx).2⟩,
      fun x hx ↦ ⟨fun t ht ↦ (hint x hx).1 t ht |>.const_mul c,
        continuousOn_const.mul (hint x hx).2.1,
        integrableOn_exp_neg_mul_norm_const_mul c (hint x hx).2.2.1,
        integrableOn_exp_neg_mul_norm_const_mul c (hint x hx).2.2.2.1,
        by simpa [mul_left_comm] using (hint x hx).2.2.2.2.const_mul c⟩,
      ⟨continuousOn_const.mul hbd.1, integrableOn_exp_neg_mul_norm_const_mul c hbd.2⟩,
      continuousOn_const.mul hcont_hat, fun x hx ↦ (hdx_hat x hx).const_mul (c : ℂ),
      fun x hx ↦ (hdxx_hat x hx).const_mul (c : ℂ), hbd_hat.const_mul (c : ℂ),
      by simpa using htend_hat.const_mul (c : ℂ)⟩

/-- Scalar multiplication preserves `IsLaplaceAdmissibleParabolicRight`. -/
theorem isLaplaceAdmissibleParabolicRight_const_mul {υ a₁ a₂ τ L s₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (c : ℝ) (hu : IsLaplaceAdmissibleParabolicRight υ a₁ a₂ τ L s₀ u) :
    IsLaplaceAdmissibleParabolicRight υ a₁ a₂ τ L s₀ (fun x t ↦ c * u x t) := by
  rw [isLaplaceAdmissibleParabolicRight_iff] at hu ⊢
  rcases hu with ⟨hzero, hpde, hs⟩
  refine ⟨fun x hx t ht ↦ by rw [hzero x hx t ht, mul_zero], fun x hx t ht ↦ ?_, fun s hs₀ ↦ ?_⟩
  · rw [parabolicDelayOp_const_mul, hpde x hx t ht, mul_zero]
  · obtain ⟨hslice, hint, hbd, hcont_hat, hdx_hat, hdxx_hat, hbd_hat, htend_hat⟩ := hs s hs₀
    simp only [timeDeriv_const_mul_fun, spatialDeriv2_const_mul_fun,
      boundarySpatialDeriv_const_mul_fun, spatialDeriv_const_mul_fun, laplaceTransform_const_mul]
    exact ⟨fun x hx ↦ ⟨continuousOn_const.mul (hslice x hx).1,
        integrableOn_exp_neg_mul_norm_const_mul c (hslice x hx).2⟩,
      fun x hx ↦ ⟨fun t ht ↦ (hint x hx).1 t ht |>.const_mul c,
        continuousOn_const.mul (hint x hx).2.1,
        integrableOn_exp_neg_mul_norm_const_mul c (hint x hx).2.2.1,
        integrableOn_exp_neg_mul_norm_const_mul c (hint x hx).2.2.2.1,
        by simpa [mul_left_comm] using (hint x hx).2.2.2.2.const_mul c⟩,
      ⟨continuousOn_const.mul hbd.1, integrableOn_exp_neg_mul_norm_const_mul c hbd.2⟩,
      continuousOn_const.mul hcont_hat, fun x hx ↦ (hdx_hat x hx).const_mul (c : ℂ),
      fun x hx ↦ (hdxx_hat x hx).const_mul (c : ℂ), hbd_hat.const_mul (c : ℂ),
      by simpa using htend_hat.const_mul (c : ℂ)⟩

/-- Spatial reflection across `x = L` maps a left Laplace-admissible parabolic solution to a
right Laplace-admissible parabolic solution. -/
theorem isLaplaceAdmissibleParabolicRight_reflectAt {υ a₁ a₂ τ L s₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L s₀ u) :
    IsLaplaceAdmissibleParabolicRight υ a₁ a₂ τ L s₀ (reflectAt L u) := by
  rw [isLaplaceAdmissibleParabolicLeft_iff] at hu
  rcases hu with ⟨hzero, hpde, hs⟩
  rw [isLaplaceAdmissibleParabolicRight_iff]
  have hrefl_slice : ∀ x : ℝ, reflectAt L u x = u (2 * L - x) := fun x ↦
    funext fun t ↦ reflectAt_apply L u x t
  have hrefl_time : ∀ x : ℝ, timeDeriv (reflectAt L u) x = timeDeriv u (2 * L - x) := fun x ↦
    funext fun t ↦ timeDeriv_reflectAt L u x t
  have hrefl_space1 : ∀ x : ℝ,
      spatialDeriv (reflectAt L u) x = fun t ↦ -spatialDeriv u (2 * L - x) t := fun x ↦
    funext fun t ↦ spatialDeriv_reflectAt L u x t
  have hrefl_space2 : ∀ x : ℝ, spatialDeriv2 (reflectAt L u) x = spatialDeriv2 u (2 * L - x) :=
    fun x ↦ funext fun t ↦ spatialDeriv2_reflectAt L u x t
  have hrefl_bd : boundarySpatialDeriv (reflectAt L u) (Ici L) L =
      fun t ↦ -boundarySpatialDeriv u (Iic L) L t :=
    funext fun t ↦ boundarySpatialDeriv_Ici_reflectAt L u t
  refine ⟨fun x hx t ht ↦ by rw [reflectAt_apply]; exact hzero (2 * L - x) (by linarith) t ht,
    fun x hx t ht ↦ ?_, fun s hs₀ ↦ ?_⟩
  · rw [parabolicDelayOp_reflectAt]; exact hpde (2 * L - x) (by linarith) t ht
  · obtain ⟨hslice, hint, hbd, hcont_hat, hdx_hat, hdxx_hat, hbd_hat, htend_hat⟩ := hs s hs₀
    have hrefl_deriv : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ 2 * L - z) (-1) y := fun y ↦ by
      simpa using (hasDerivAt_id' y).const_sub (2 * L)
    refine ⟨fun x hx ↦ by rw [hrefl_slice x]; exact hslice (2 * L - x) (by linarith),
      fun x hx ↦ by
        rw [hrefl_slice x, hrefl_time x, hrefl_space2 x]; exact hint (2 * L - x) (by linarith),
      ⟨by rw [hrefl_bd]; exact hbd.1.neg, by
        rw [hrefl_bd]; simpa using integrableOn_exp_neg_mul_norm_const_mul (-1) hbd.2⟩,
      ?_, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, ?_⟩
    · have heq : (fun x ↦ LaplaceTransform.laplaceTransform (reflectAt L u x) (s : ℂ)) =
          (fun y ↦ LaplaceTransform.laplaceTransform (u y) (s : ℂ)) ∘ (fun x ↦ 2 * L - x) :=
        funext fun x ↦ by rw [Function.comp_apply, hrefl_slice x]
      rw [heq]
      exact hcont_hat.comp (continuous_const.sub continuous_id).continuousOn
        (fun x (hx : L ≤ x) ↦ show 2 * L - x ≤ L by linarith)
    · have hfn : (fun y ↦ LaplaceTransform.laplaceTransform (reflectAt L u y) (s : ℂ)) =
          (fun y ↦ LaplaceTransform.laplaceTransform (u y) (s : ℂ)) ∘ fun x ↦ 2 * L - x :=
        funext fun y ↦ by rw [Function.comp_apply, hrefl_slice y]
      rw [hfn, hrefl_space1, laplaceTransform_neg]
      have hcomp := (hdx_hat (2 * L - x) (by linarith)).scomp x (hrefl_deriv x)
      simpa [Function.comp_def] using hcomp
    · have hfn : (fun y ↦
          LaplaceTransform.laplaceTransform (spatialDeriv (reflectAt L u) y) (s : ℂ)) =
          fun y ↦ -LaplaceTransform.laplaceTransform (spatialDeriv u (2 * L - y)) (s : ℂ) :=
        funext fun y ↦ by rw [hrefl_space1, laplaceTransform_neg]
      rw [hfn, hrefl_space2]
      have hcomp := ((hdxx_hat (2 * L - x) (by linarith)).scomp x (hrefl_deriv x)).neg
      rw [show -((fun y ↦ LaplaceTransform.laplaceTransform (spatialDeriv u y) (s : ℂ)) ∘
          fun x ↦ 2 * L - x) =
          fun y ↦ -LaplaceTransform.laplaceTransform (spatialDeriv u (2 * L - y)) (s : ℂ) from rfl]
        at hcomp
      simpa [Function.comp_def] using hcomp
    · have hfn : (fun y ↦ LaplaceTransform.laplaceTransform (reflectAt L u y) (s : ℂ)) =
          (fun y ↦ LaplaceTransform.laplaceTransform (u y) (s : ℂ)) ∘ fun x ↦ 2 * L - x :=
        funext fun y ↦ by rw [Function.comp_apply, hrefl_slice y]
      rw [hfn, hrefl_bd, laplaceTransform_neg]
      have hbd' : HasDerivWithinAt (fun y ↦ LaplaceTransform.laplaceTransform (u y) (s : ℂ))
          (LaplaceTransform.laplaceTransform (boundarySpatialDeriv u (Iic L) L) (s : ℂ))
          (Iic L) (2 * L - L) := by
        simpa only [show 2 * L - L = L by ring] using hbd_hat
      have hcomp := hbd'.scomp L ((hrefl_deriv L).hasDerivWithinAt (s := Ici L))
        (fun x hx ↦ Set.mem_Iic.mpr (by linarith [Set.mem_Ici.mp hx]))
      simpa [Function.comp_def] using hcomp
    · have heq : (fun x ↦ LaplaceTransform.laplaceTransform (reflectAt L u x) (s : ℂ)) =
          (fun y ↦ LaplaceTransform.laplaceTransform (u y) (s : ℂ)) ∘ (fun x ↦ 2 * L - x) :=
        funext fun x ↦ by rw [Function.comp_apply, hrefl_slice x]
      rw [heq]
      have htend_sub : Tendsto (fun x : ℝ ↦ 2 * L - x) atTop atBot := by
        rw [tendsto_atTop_atBot]
        intro b
        refine ⟨2 * L - b, fun x hx ↦ by linarith⟩
      exact htend_hat.comp htend_sub

/-- Odd spatial reflection `-reflectAt L u` maps a left Laplace-admissible parabolic solution to a
right Laplace-admissible parabolic solution. -/
theorem isLaplaceAdmissibleParabolicRight_neg_reflectAt {υ a₁ a₂ τ L s₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (hu : IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L s₀ u) :
    IsLaplaceAdmissibleParabolicRight υ a₁ a₂ τ L s₀ (fun x t ↦ -reflectAt L u x t) := by
  simpa using isLaplaceAdmissibleParabolicRight_const_mul (-1)
    (isLaplaceAdmissibleParabolicRight_reflectAt hu)

/-! ### 2. PDE-to-ODE Reduction in the Laplace Domain -/

private lemma re_parabolicDispersion_ofReal_pos {υ a₁ a₂ τ s : ℝ} (hυ : 0 < υ) (hτ : 0 ≤ τ)
    (hs : |a₁| + |a₂| + 1 ≤ s) :
    0 < (parabolicDispersion υ a₁ a₂ τ (s : ℂ)).re := by
  have hs_nn : 0 ≤ s := by linarith [abs_nonneg a₁, abs_nonneg a₂]
  have hexp_le : Real.exp (-(τ * s)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hτ hs_nn))
  have ha₂_le : -(a₂ * Real.exp (-(τ * s))) ≤ |a₂| := by
    calc -(a₂ * Real.exp (-(τ * s))) ≤ |a₂ * Real.exp (-(τ * s))| := neg_le_abs _
      _ = |a₂| * Real.exp (-(τ * s)) := by rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ |a₂| * 1 := mul_le_mul_of_nonneg_left hexp_le (abs_nonneg a₂)
      _ = |a₂| := mul_one _
  have hre : 1 ≤ ((s : ℂ) + (a₁ : ℂ) + (a₂ : ℂ) * Complex.exp (-(τ : ℂ) * (s : ℂ))).re := by
    rw [show (-(τ : ℂ) * (s : ℂ)) = ((-(τ * s) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero,
      sub_zero]
    linarith [neg_abs_le a₁]
  exact re_parabolicDispersion_pos hυ (Complex.mem_slitPlane_iff.mpr (Or.inl (by linarith)))

private lemma integrableOn_cexp_neg_mul_ofReal {f : ℝ → ℝ} {s : ℝ}
    (hmeas : AEStronglyMeasurable (fun t : ℝ ↦ (f t : ℂ)) (volume.restrict (Ioi 0)))
    (hf : IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖f t‖) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (f t : ℂ)) (Ioi 0) := by
  have hmeas' : AEStronglyMeasurable
      (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (f t : ℂ)) (volume.restrict (Ioi 0)) :=
    ((Continuous.continuousOn (by fun_prop)).aestronglyMeasurable measurableSet_Ioi).mul hmeas
  refine hf.mono' hmeas' ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.ofReal_re,
    Complex.norm_real, neg_mul]

private lemma integrableOn_cexp_neg_mul_of_continuousOn {f : ℝ → ℝ} {s : ℝ}
    (hcont : ContinuousOn f (Ioi 0))
    (hf : IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖f t‖) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (f t : ℂ)) (Ioi 0) :=
  integrableOn_cexp_neg_mul_ofReal
    ((Complex.continuous_ofReal.comp_continuousOn hcont).aestronglyMeasurable measurableSet_Ioi) hf

private lemma integrableOn_cexp_neg_mul_sub_delay {f : ℝ → ℝ} (τ s : ℝ)
    (hzero : ∀ t ≤ 0, f t = 0)
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (f t : ℂ)) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (f (t - τ) : ℂ)) (Ioi 0) := by
  have hind_int : Integrable
      (Set.indicator (Ioi (0 : ℝ)) (fun u : ℝ ↦ Complex.exp (-(s : ℂ) * (u : ℂ)) * (f u : ℂ)))
      volume := (integrable_indicator_iff measurableSet_Ioi).mpr hf
  have hind_shift : Integrable
      (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (τ : ℂ)) *
        Set.indicator (Ioi (0 : ℝ))
          (fun u : ℝ ↦ Complex.exp (-(s : ℂ) * (u : ℂ)) * (f u : ℂ)) (t - τ)) volume :=
    (hind_int.comp_sub_right τ).const_mul (Complex.exp (-(s : ℂ) * (τ : ℂ)))
  refine (hind_shift.integrableOn (s := Ioi 0)).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only
  by_cases ht : τ < t
  · rw [Set.indicator_of_mem (mem_Ioi.mpr (sub_pos.mpr ht)), ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  · rw [Set.indicator_of_notMem (mt mem_Ioi.mp (by linarith)), mul_zero,
      hzero (t - τ) (by linarith), Complex.ofReal_zero, mul_zero]

private lemma integrableOn_cexp_smul {f : ℝ → ℝ} {s : ℝ} (c : ℝ)
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (f t : ℂ)) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * ((c * f t : ℝ) : ℂ)) (Ioi 0) :=
  IntegrableOn.congr_fun (hf.const_mul (c : ℂ))
    (fun _ _ ↦ by push_cast; ring) measurableSet_Ioi

private lemma integrableOn_cexp_add {f g : ℝ → ℝ} {s : ℝ}
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (f t : ℂ)) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (g t : ℂ)) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * ((f t + g t : ℝ) : ℂ))
      (Ioi 0) :=
  IntegrableOn.congr_fun (hf.add hg)
    (fun _ _ ↦ by dsimp only [Pi.add_apply]; push_cast; ring) measurableSet_Ioi

private lemma integrableOn_cexp_sub {f g : ℝ → ℝ} {s : ℝ}
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (f t : ℂ)) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * (g t : ℂ)) (Ioi 0)) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-(s : ℂ) * (t : ℂ)) * ((f t - g t : ℝ) : ℂ))
      (Ioi 0) :=
  IntegrableOn.congr_fun (hf.sub hg)
    (fun _ _ ↦ by dsimp only [Pi.sub_apply]; push_cast; ring) measurableSet_Ioi

private lemma laplaceTransform_add {f g : ℝ → ℝ} {s : ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (g t : ℂ)) (Ioi 0)) :
    LaplaceTransform.laplaceTransform (fun t ↦ f t + g t) s =
      LaplaceTransform.laplaceTransform f s + LaplaceTransform.laplaceTransform g s := by
  rw [LaplaceTransform.laplaceTransform_def, LaplaceTransform.laplaceTransform_def,
    LaplaceTransform.laplaceTransform_def, ← integral_add hf hg]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by push_cast; ring

private lemma laplaceTransform_sub {f g : ℝ → ℝ} {s : ℂ}
    (hf : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (f t : ℂ)) (Ioi 0))
    (hg : IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (g t : ℂ)) (Ioi 0)) :
    LaplaceTransform.laplaceTransform (fun t ↦ f t - g t) s =
      LaplaceTransform.laplaceTransform f s - LaplaceTransform.laplaceTransform g s := by
  rw [LaplaceTransform.laplaceTransform_def, LaplaceTransform.laplaceTransform_def,
    LaplaceTransform.laplaceTransform_def, ← integral_sub hf hg]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by push_cast; ring

private lemma laplaceTransform_congr_Ioi {f g : ℝ → ℝ} (s : ℂ) (h : ∀ t > 0, f t = g t) :
    LaplaceTransform.laplaceTransform f s = LaplaceTransform.laplaceTransform g s := by
  rw [LaplaceTransform.laplaceTransform_def, LaplaceTransform.laplaceTransform_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [h t ht]

private lemma laplaceTransform_spatialDeriv2_of_pde {υ a₁ a₂ τ s : ℝ} {u : ℝ → ℝ → ℝ} {x : ℝ}
    (hυ : 0 < υ) (hτ : 0 ≤ τ) (hzero : ∀ t ≤ 0, u x t = 0)
    (hpde : ∀ t > 0, parabolicDelayOp υ a₁ a₂ τ u x t = 0)
    (hcont : ContinuousOn (u x) (Ici 0)) (hderiv : ∀ t > 0, HasDerivAt (u x) (timeDeriv u x t) t)
    (hcont_xx : ContinuousOn (spatialDeriv2 u x) (Ioi 0))
    (hu_int : IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖u x t‖) (Ioi 0))
    (hut_int : IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖timeDeriv u x t‖) (Ioi 0))
    (huxx_int : IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖spatialDeriv2 u x t‖) (Ioi 0))
    (htend : Tendsto (fun t ↦ Real.exp (-(s * t)) * u x t) atTop (𝓝 0)) :
    LaplaceTransform.laplaceTransform (spatialDeriv2 u x) (s : ℂ) =
      parabolicDispersion υ a₁ a₂ τ (s : ℂ) ^ 2 *
        LaplaceTransform.laplaceTransform (u x) (s : ℂ) := by
  have hu_c := integrableOn_cexp_neg_mul_of_continuousOn (hcont.mono Ioi_subset_Ici_self) hu_int
  have hmeas_ut : AEStronglyMeasurable (fun t : ℝ ↦ (timeDeriv u x t : ℂ))
      (volume.restrict (Ioi 0)) := by
    simp_rw [timeDeriv_apply]
    exact (Complex.continuous_ofReal.measurable.comp (measurable_deriv (u x))).aestronglyMeasurable
  have hut_c := integrableOn_cexp_neg_mul_ofReal hmeas_ut hut_int
  have huxx_c := integrableOn_cexp_neg_mul_of_continuousOn hcont_xx huxx_int
  have hud_c := integrableOn_cexp_neg_mul_sub_delay τ s hzero hu_c
  have hlap_t := LaplaceTransform.laplaceTransform_deriv_eq_of_zero (s := (s : ℂ))
    hcont hderiv (hzero 0 le_rfl) hu_int hut_int htend
  have hlap_d := LaplaceTransform.laplaceTransform_sub_delay (u x) hτ (s : ℂ) hzero hu_c
  have hpde_lap :
      LaplaceTransform.laplaceTransform (fun t ↦ parabolicDelayOp υ a₁ a₂ τ u x t) (s : ℂ) = 0 := by
    rw [LaplaceTransform.laplaceTransform_def]
    exact setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ by
      rw [hpde t ht, Complex.ofReal_zero, mul_zero]
  have hpde_expand :
      LaplaceTransform.laplaceTransform (fun t ↦ parabolicDelayOp υ a₁ a₂ τ u x t) (s : ℂ) =
        LaplaceTransform.laplaceTransform (timeDeriv u x) (s : ℂ) -
          (υ : ℂ) ^ 2 * LaplaceTransform.laplaceTransform (spatialDeriv2 u x) (s : ℂ) +
          (a₁ : ℂ) * LaplaceTransform.laplaceTransform (u x) (s : ℂ) +
          (a₂ : ℂ) * LaplaceTransform.laplaceTransform (fun t ↦ u x (t - τ)) (s : ℂ) := by
    simp_rw [parabolicDelayOp_apply]
    have h1 := integrableOn_cexp_sub hut_c (integrableOn_cexp_smul (υ ^ 2) huxx_c)
    have h2 := integrableOn_cexp_add h1 (integrableOn_cexp_smul a₁ hu_c)
    rw [laplaceTransform_add h2 (integrableOn_cexp_smul a₂ hud_c),
      laplaceTransform_add h1 (integrableOn_cexp_smul a₁ hu_c),
      laplaceTransform_sub hut_c (integrableOn_cexp_smul (υ ^ 2) huxx_c),
      laplaceTransform_const_mul (υ ^ 2), laplaceTransform_const_mul a₁,
      laplaceTransform_const_mul a₂]
    push_cast; ring
  rw [hpde_expand, hlap_t, hlap_d] at hpde_lap
  apply mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hυ.ne'))
  have hsq : (υ : ℂ) ^ 2 * parabolicDispersion υ a₁ a₂ τ (s : ℂ) ^ 2 =
      (s : ℂ) + (a₁ : ℂ) + (a₂ : ℂ) * Complex.exp (-(s : ℂ) * (τ : ℂ)) := by
    rw [parabolicDispersion_sq hυ.ne' a₁ a₂ τ (s : ℂ),
      show -(τ : ℂ) * (s : ℂ) = -(s : ℂ) * (τ : ℂ) by ring]
  calc (υ : ℂ) ^ 2 * LaplaceTransform.laplaceTransform (spatialDeriv2 u x) (s : ℂ)
      = ((s : ℂ) + (a₁ : ℂ) + (a₂ : ℂ) * Complex.exp (-(s : ℂ) * (τ : ℂ))) *
          LaplaceTransform.laplaceTransform (u x) (s : ℂ) := by linear_combination -hpde_lap
    _ = ((υ : ℂ) ^ 2 * parabolicDispersion υ a₁ a₂ τ (s : ℂ) ^ 2) *
          LaplaceTransform.laplaceTransform (u x) (s : ℂ) := by rw [hsq]
    _ = (υ : ℂ) ^ 2 * (parabolicDispersion υ a₁ a₂ τ (s : ℂ) ^ 2 *
          LaplaceTransform.laplaceTransform (u x) (s : ℂ)) := by ring

/-- **Step A (Left subdomain)**: For a left Laplace-admissible solution `u` of the homogeneous
parabolic delay PDE on `(-∞, L]`, taking the Laplace transform in time converts the delay PDE into
the spatial ODE `L[∂_{xx} u(x, ·)](s) = ω(s)^2 L[u(x, ·)](s)` for every `x < L`. -/
theorem laplace_parabolic_ode_left {υ a₁ a₂ τ L s₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (hυ : 0 < υ) (hτ : 0 ≤ τ)
    (hu : IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L s₀ u)
    {s : ℝ} (hs : max s₀ (|a₁| + |a₂| + 1) ≤ s) {x : ℝ} (hx : x < L) :
    LaplaceTransform.laplaceTransform (spatialDeriv2 u x) (s : ℂ) =
      parabolicDispersion υ a₁ a₂ τ (s : ℂ) ^ 2 *
        LaplaceTransform.laplaceTransform (u x) (s : ℂ) := by
  rcases hu with ⟨hzero, hpde, hlap⟩
  obtain ⟨hslice, hint, _⟩ := hlap s ((le_max_left _ _).trans hs)
  exact laplaceTransform_spatialDeriv2_of_pde hυ hτ (hzero x hx.le) (hpde x hx)
    (hslice x hx.le).1 (hint x hx).1 (hint x hx).2.1 (hslice x hx.le).2
    (hint x hx).2.2.1 (hint x hx).2.2.2.1 (hint x hx).2.2.2.2

/-- **Step A (Right subdomain)**: For a right Laplace-admissible solution `u` of the homogeneous
parabolic delay PDE on `[L, ∞)`, taking the Laplace transform in time converts the delay PDE into
the spatial ODE `L[∂_{xx} u(x, ·)](s) = ω(s)^2 L[u(x, ·)](s)` for every `x > L`. -/
theorem laplace_parabolic_ode_right {υ a₁ a₂ τ L s₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (hυ : 0 < υ) (hτ : 0 ≤ τ)
    (hu : IsLaplaceAdmissibleParabolicRight υ a₁ a₂ τ L s₀ u)
    {s : ℝ} (hs : max s₀ (|a₁| + |a₂| + 1) ≤ s) {x : ℝ} (hx : L < x) :
    LaplaceTransform.laplaceTransform (spatialDeriv2 u x) (s : ℂ) =
      parabolicDispersion υ a₁ a₂ τ (s : ℂ) ^ 2 *
        LaplaceTransform.laplaceTransform (u x) (s : ℂ) := by
  rcases hu with ⟨hzero, hpde, hlap⟩
  obtain ⟨hslice, hint, _⟩ := hlap s ((le_max_left _ _).trans hs)
  exact laplaceTransform_spatialDeriv2_of_pde hυ hτ (hzero x hx.le) (hpde x hx)
    (hslice x hx.le).1 (hint x hx).1 (hint x hx).2.1 (hslice x hx.le).2
    (hint x hx).2.2.1 (hint x hx).2.2.2.1 (hint x hx).2.2.2.2

/-! ### 3. Unique Spatial ODE BVP Solutions via `ConstantCoeffBVP` -/

private lemma hasDerivAt_cexp_mul_sub (c ω : ℂ) (L x : ℝ) :
    HasDerivAt (fun z : ℝ ↦ c * Complex.exp (ω * ((z : ℂ) - (L : ℂ))))
      (c * ω * Complex.exp (ω * ((x : ℂ) - (L : ℂ)))) x :=
  ((((hasDerivAt_id' (x : ℂ)).sub_const (L : ℂ)).const_mul ω).cexp.const_mul c).comp_ofReal
    |>.congr_deriv (by ring)

private lemma left_shift_ode_facts {υ a₁ a₂ τ L s₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (hυ : 0 < υ) (hτ : 0 ≤ τ) (hu : IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L s₀ u)
    {s : ℝ} (hs : max s₀ (|a₁| + |a₂| + 1) ≤ s) :
    let ω := parabolicDispersion υ a₁ a₂ τ (s : ℂ)
    let y := fun t : ℝ ↦ LaplaceTransform.laplaceTransform (u (t + L)) (s : ℂ)
    let y' := fun t : ℝ ↦ LaplaceTransform.laplaceTransform (spatialDeriv u (t + L)) (s : ℂ)
    0 < ω.re ∧ ContinuousOn y (Set.Iic 0) ∧ (∀ t < (0 : ℝ), HasDerivAt y (y' t) t) ∧
    (∀ t < (0 : ℝ), HasDerivAt y' (ω ^ 2 * y t) t) ∧ Tendsto y atBot (𝓝 0) := by
  have hω := re_parabolicDispersion_ofReal_pos hυ hτ ((le_max_right _ _).trans hs)
  have hu' := hu
  rw [isLaplaceAdmissibleParabolicLeft_iff] at hu'
  obtain ⟨_, _, hlap⟩ := hu'
  obtain ⟨_, _, _, hcont_hat, hdx_hat, hdxx_hat, _, htend_hat⟩ :=
    hlap s ((le_max_left _ _).trans hs)
  have hshift : ∀ t : ℝ, HasDerivAt (fun z : ℝ ↦ z + L) 1 t := fun t ↦
    (hasDerivAt_id' t).add_const L
  refine ⟨hω, hcont_hat.comp (continuous_id.add continuous_const).continuousOn
      fun t (ht : t ≤ 0) ↦ show t + L ≤ L by linarith,
    fun t ht ↦ ?_, fun t ht ↦ ?_,
    htend_hat.comp (tendsto_atBot_add_const_right atBot L tendsto_id)⟩
  · have hg := (hdx_hat (t + L) (by linarith)).scomp t (hshift t)
    simpa only [Function.comp_def, one_smul] using hg
  · have hode := laplace_parabolic_ode_left hυ hτ hu hs (x := t + L) (by linarith)
    have hg := (hdxx_hat (t + L) (by linarith)).scomp t (hshift t)
    simpa only [Function.comp_def, one_smul, hode] using hg

private lemma right_shift_ode_facts {υ a₁ a₂ τ L s₀ : ℝ} {u : ℝ → ℝ → ℝ}
    (hυ : 0 < υ) (hτ : 0 ≤ τ) (hu : IsLaplaceAdmissibleParabolicRight υ a₁ a₂ τ L s₀ u)
    {s : ℝ} (hs : max s₀ (|a₁| + |a₂| + 1) ≤ s) :
    let ω := parabolicDispersion υ a₁ a₂ τ (s : ℂ)
    let y := fun t : ℝ ↦ LaplaceTransform.laplaceTransform (u (t + L)) (s : ℂ)
    let y' := fun t : ℝ ↦ LaplaceTransform.laplaceTransform (spatialDeriv u (t + L)) (s : ℂ)
    0 < ω.re ∧ ContinuousOn y (Set.Ici 0) ∧ (∀ t : ℝ, 0 < t → HasDerivAt y (y' t) t) ∧
    (∀ t : ℝ, 0 < t → HasDerivAt y' (ω ^ 2 * y t) t) ∧ Tendsto y atTop (𝓝 0) := by
  have hω := re_parabolicDispersion_ofReal_pos hυ hτ ((le_max_right _ _).trans hs)
  have hu' := hu
  rw [isLaplaceAdmissibleParabolicRight_iff] at hu'
  obtain ⟨_, _, hlap⟩ := hu'
  obtain ⟨_, _, _, hcont_hat, hdx_hat, hdxx_hat, _, htend_hat⟩ :=
    hlap s ((le_max_left _ _).trans hs)
  have hshift : ∀ t : ℝ, HasDerivAt (fun z : ℝ ↦ z + L) 1 t := fun t ↦
    (hasDerivAt_id' t).add_const L
  refine ⟨hω, hcont_hat.comp (continuous_id.add continuous_const).continuousOn
      fun t (ht : 0 ≤ t) ↦ show L ≤ t + L by linarith,
    fun t ht ↦ ?_, fun t ht ↦ ?_,
    htend_hat.comp (tendsto_atTop_add_const_right atTop L tendsto_id)⟩
  · have hg := (hdx_hat (t + L) (by linarith)).scomp t (hshift t)
    simpa only [Function.comp_def, one_smul] using hg
  · have hode := laplace_parabolic_ode_right hυ hτ hu hs (x := t + L) (by linarith)
    have hg := (hdxx_hat (t + L) (by linarith)).scomp t (hshift t)
    simpa only [Function.comp_def, one_smul, hode] using hg

/-- **Step B (Left Dirichlet BVP)**: If `u` is left Laplace-admissible with interface trace
`u L t = h t` on `(0, ∞)`, then for every `s ≥ max s₀ (|a₁| + |a₂| + 1)`,
`L[u x](s) = halfLineDirichletLeft L (ω s) (L[h](s)) x` for all `x ≤ L`, and
`L[∂_x^- u(L, ·)](s) = ω s * L[h](s)`. -/
theorem laplace_parabolic_dirichlet_left_eq {υ a₁ a₂ τ L s₀ : ℝ}
    {h : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hυ : 0 < υ) (hτ : 0 ≤ τ)
    (hu : IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L s₀ u)
    (htrace : ∀ t > 0, u L t = h t) {s : ℝ} (hs : max s₀ (|a₁| + |a₂| + 1) ≤ s) :
    (∀ x ≤ L, LaplaceTransform.laplaceTransform (u x) (s : ℂ) =
      halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ (s : ℂ))
        (LaplaceTransform.laplaceTransform h (s : ℂ)) x) ∧
    LaplaceTransform.laplaceTransform (boundarySpatialDeriv u (Iic L) L) (s : ℂ) =
      parabolicDispersion υ a₁ a₂ τ (s : ℂ) * LaplaceTransform.laplaceTransform h (s : ℂ) := by
  obtain ⟨hω, hy_cont, hy_deriv, hy'_deriv, hy_tend⟩ := left_shift_ode_facts hυ hτ hu hs
  have hy_eq := ODE.eq_exp_of_tendsto_atBot_of_deriv_deriv_eq
    hω hy_cont hy_deriv hy'_deriv hy_tend
  have huL_eq := laplaceTransform_congr_Ioi (s : ℂ) htrace
  let ω := parabolicDispersion υ a₁ a₂ τ (s : ℂ)
  have hsol : ∀ x ≤ L, LaplaceTransform.laplaceTransform (u x) (s : ℂ) =
      halfLineDirichletLeft L ω (LaplaceTransform.laplaceTransform h (s : ℂ)) x := by
    intro x hx
    have h1 := hy_eq (x - L) (sub_nonpos.mpr hx)
    simp only [sub_add_cancel, zero_add, huL_eq, Complex.ofReal_sub] at h1
    rw [h1, halfLineDirichletLeft_apply]
  refine ⟨hsol, ?_⟩
  have hu' := hu
  rw [isLaplaceAdmissibleParabolicLeft_iff] at hu'
  have hbd_hat := (hu'.2.2 s ((le_max_left _ _).trans hs)).2.2.2.2.2.2.1
  have hf_deriv : HasDerivAt
      (halfLineDirichletLeft L ω (LaplaceTransform.laplaceTransform h (s : ℂ)))
      (ω * LaplaceTransform.laplaceTransform h (s : ℂ)) L := by
    simpa only [halfLineDirichletLeft_def, sub_self, mul_zero, Complex.exp_zero, mul_one,
      mul_comm _ ω] using
      hasDerivAt_cexp_mul_sub (LaplaceTransform.laplaceTransform h (s : ℂ)) ω L L
  exact (uniqueDiffWithinAt_Iic L).eq_deriv (Iic L) hbd_hat
    (hf_deriv.hasDerivWithinAt.congr (fun x hx ↦ hsol x hx) (hsol L le_rfl))

/-- **Step B (Right Dirichlet BVP)**: If `u` is right Laplace-admissible with interface trace
`u L t = h t` on `(0, ∞)`, then for every `s ≥ max s₀ (|a₁| + |a₂| + 1)`,
`L[u x](s) = halfLineDirichletRight L (ω s) (L[h](s)) x` for all `x ≥ L`, and
`L[∂_x^+ u(L, ·)](s) = -ω s * L[h](s)`. -/
theorem laplace_parabolic_dirichlet_right_eq {υ a₁ a₂ τ L s₀ : ℝ}
    {h : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hυ : 0 < υ) (hτ : 0 ≤ τ)
    (hu : IsLaplaceAdmissibleParabolicRight υ a₁ a₂ τ L s₀ u)
    (htrace : ∀ t > 0, u L t = h t) {s : ℝ} (hs : max s₀ (|a₁| + |a₂| + 1) ≤ s) :
    (∀ x ≥ L, LaplaceTransform.laplaceTransform (u x) (s : ℂ) =
      halfLineDirichletRight L (parabolicDispersion υ a₁ a₂ τ (s : ℂ))
        (LaplaceTransform.laplaceTransform h (s : ℂ)) x) ∧
    LaplaceTransform.laplaceTransform (boundarySpatialDeriv u (Ici L) L) (s : ℂ) =
      -parabolicDispersion υ a₁ a₂ τ (s : ℂ) * LaplaceTransform.laplaceTransform h (s : ℂ) := by
  obtain ⟨hω, hy_cont, hy_deriv, hy'_deriv, hy_tend⟩ := right_shift_ode_facts hυ hτ hu hs
  have hy_eq := ODE.eq_exp_neg_of_tendsto_atTop_of_deriv_deriv_eq
    hω hy_cont hy_deriv hy'_deriv hy_tend
  have huL_eq := laplaceTransform_congr_Ioi (s : ℂ) htrace
  let ω := parabolicDispersion υ a₁ a₂ τ (s : ℂ)
  have hsol : ∀ x ≥ L, LaplaceTransform.laplaceTransform (u x) (s : ℂ) =
      halfLineDirichletRight L ω (LaplaceTransform.laplaceTransform h (s : ℂ)) x := by
    intro x hx
    have h1 := hy_eq (x - L) (sub_nonneg.mpr hx)
    simp only [sub_add_cancel, zero_add, huL_eq, Complex.ofReal_sub] at h1
    rw [h1, halfLineDirichletRight_apply]
  refine ⟨hsol, ?_⟩
  have hu' := hu
  rw [isLaplaceAdmissibleParabolicRight_iff] at hu'
  have hbd_hat := (hu'.2.2 s ((le_max_left _ _).trans hs)).2.2.2.2.2.2.1
  have hf_deriv : HasDerivAt
      (halfLineDirichletRight L ω (LaplaceTransform.laplaceTransform h (s : ℂ)))
      (-ω * LaplaceTransform.laplaceTransform h (s : ℂ)) L := by
    simpa only [halfLineDirichletRight_def, sub_self, mul_zero, Complex.exp_zero, mul_one,
      mul_comm _ (-ω)] using
      hasDerivAt_cexp_mul_sub (LaplaceTransform.laplaceTransform h (s : ℂ)) (-ω) L L
  exact (uniqueDiffWithinAt_Ici L).eq_deriv (Ici L) hbd_hat
    (hf_deriv.hasDerivWithinAt.congr (fun x hx ↦ hsol x hx) (hsol L le_rfl))

/-- **Step B (Left Neumann BVP)**: If `u` is left Laplace-admissible with interface Neumann flux
`∂_x^- u(L, t) = flux t` on `(0, ∞)`, then for every `s ≥ max s₀ (|a₁| + |a₂| + 1)` and `x ≤ L`,
`L[u x](s) = (L[flux](s) / ω s) * Complex.exp (ω s * (x - L))`. -/
theorem laplace_parabolic_neumann_left_eq {υ a₁ a₂ τ L s₀ : ℝ}
    {flux : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hυ : 0 < υ) (hτ : 0 ≤ τ)
    (hu : IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L s₀ u)
    (hflux : ∀ t > 0, boundarySpatialDeriv u (Iic L) L t = flux t)
    {s : ℝ} (hs : max s₀ (|a₁| + |a₂| + 1) ≤ s) :
    ∀ x ≤ L, LaplaceTransform.laplaceTransform (u x) (s : ℂ) =
      (LaplaceTransform.laplaceTransform flux (s : ℂ) /
        parabolicDispersion υ a₁ a₂ τ (s : ℂ)) *
        Complex.exp (parabolicDispersion υ a₁ a₂ τ (s : ℂ) * ((x : ℂ) - (L : ℂ))) := by
  obtain ⟨hω, hy_cont, hy_deriv, hy'_deriv, hy_tend⟩ := left_shift_ode_facts hυ hτ hu hs
  have hu' := hu
  rw [isLaplaceAdmissibleParabolicLeft_iff] at hu'
  have hbd_hat := (hu'.2.2 s ((le_max_left _ _).trans hs)).2.2.2.2.2.2.1
  have hbd' : HasDerivWithinAt (fun y : ℝ ↦ LaplaceTransform.laplaceTransform (u y) (s : ℂ))
      (LaplaceTransform.laplaceTransform flux (s : ℂ)) (Iic L) (0 + L) := by
    simpa only [zero_add, laplaceTransform_congr_Ioi (s : ℂ) hflux] using hbd_hat
  have hshift : HasDerivWithinAt (fun z : ℝ ↦ z + L) (1 : ℝ) (Iic 0) 0 :=
    ((hasDerivAt_id' 0).add_const L).hasDerivWithinAt
  have hy_neu : HasDerivWithinAt (fun t : ℝ ↦ LaplaceTransform.laplaceTransform (u (t + L)) (s : ℂ))
      (LaplaceTransform.laplaceTransform flux (s : ℂ)) (Iic 0) 0 := by
    have hmap : MapsTo (fun z : ℝ ↦ z + L) (Iic 0) (Iic L) := fun t ht ↦ by
      change t ≤ 0 at ht; change t + L ≤ L; linarith
    simpa only [Function.comp_def, one_smul] using
      hbd'.scomp 0 hshift hmap
  have hy_eq := ODE.eq_exp_of_tendsto_atBot_of_hasDerivWithinAt_zero
    hω hy_cont hy_deriv hy'_deriv hy_tend hy_neu
  intro x hx
  simpa only [sub_add_cancel, Complex.ofReal_sub] using hy_eq (x - L) (sub_nonpos.mpr hx)

/-- **Step B (Right Neumann BVP)**: If `u` is right Laplace-admissible with interface Neumann flux
`∂_x^+ u(L, t) = flux t` on `(0, ∞)`, then for every `s ≥ max s₀ (|a₁| + |a₂| + 1)` and `x ≥ L`,
`L[u x](s) = (-L[flux](s) / ω s) * Complex.exp (-ω s * (x - L))`. -/
theorem laplace_parabolic_neumann_right_eq {υ a₁ a₂ τ L s₀ : ℝ}
    {flux : ℝ → ℝ} {u : ℝ → ℝ → ℝ} (hυ : 0 < υ) (hτ : 0 ≤ τ)
    (hu : IsLaplaceAdmissibleParabolicRight υ a₁ a₂ τ L s₀ u)
    (hflux : ∀ t > 0, boundarySpatialDeriv u (Ici L) L t = flux t)
    {s : ℝ} (hs : max s₀ (|a₁| + |a₂| + 1) ≤ s) :
    ∀ x ≥ L, LaplaceTransform.laplaceTransform (u x) (s : ℂ) =
      (-LaplaceTransform.laplaceTransform flux (s : ℂ) /
        parabolicDispersion υ a₁ a₂ τ (s : ℂ)) *
        Complex.exp (-parabolicDispersion υ a₁ a₂ τ (s : ℂ) * ((x : ℂ) - (L : ℂ))) := by
  obtain ⟨hω, hy_cont, hy_deriv, hy'_deriv, hy_tend⟩ := right_shift_ode_facts hυ hτ hu hs
  have hu' := hu
  rw [isLaplaceAdmissibleParabolicRight_iff] at hu'
  have hbd_hat := (hu'.2.2 s ((le_max_left _ _).trans hs)).2.2.2.2.2.2.1
  have hbd' : HasDerivWithinAt (fun y : ℝ ↦ LaplaceTransform.laplaceTransform (u y) (s : ℂ))
      (LaplaceTransform.laplaceTransform flux (s : ℂ)) (Ici L) (0 + L) := by
    simpa only [zero_add, laplaceTransform_congr_Ioi (s : ℂ) hflux] using hbd_hat
  have hshift : HasDerivWithinAt (fun z : ℝ ↦ z + L) (1 : ℝ) (Ici 0) 0 :=
    ((hasDerivAt_id' 0).add_const L).hasDerivWithinAt
  have hy_neu : HasDerivWithinAt (fun t : ℝ ↦ LaplaceTransform.laplaceTransform (u (t + L)) (s : ℂ))
      (LaplaceTransform.laplaceTransform flux (s : ℂ)) (Ici 0) 0 := by
    have hmap : MapsTo (fun z : ℝ ↦ z + L) (Ici 0) (Ici L) := fun t ht ↦ by
      change 0 ≤ t at ht; change L ≤ t + L; linarith
    simpa only [Function.comp_def, one_smul] using
      hbd'.scomp 0 hshift hmap
  have hy_eq := ODE.eq_exp_neg_of_tendsto_atTop_of_hasDerivWithinAt_zero
    hω hy_cont hy_deriv hy'_deriv hy_tend hy_neu
  intro x hx
  simpa only [sub_add_cancel, Complex.ofReal_sub] using hy_eq (x - L) (sub_nonneg.mpr hx)

/-! ### 4. Full Theorems 1 and 2 via Laplace Transform and Lerch Uniqueness -/

private lemma integrableOn_exp_neg_mul_of_norm {f : ℝ → ℝ} {s : ℝ}
    (hcont : ContinuousOn f (Ioi 0))
    (hf : IntegrableOn (fun t ↦ Real.exp (-(s * t)) * ‖f t‖) (Ioi 0)) :
    IntegrableOn (fun t ↦ Real.exp (-(s * t)) * f t) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable (fun t ↦ Real.exp (-(s * t)) * f t)
      (volume.restrict (Ioi 0)) :=
    ((Continuous.continuousOn (by fun_prop)).mul hcont).aestronglyMeasurable measurableSet_Ioi
  refine hf.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]

private lemma pow_mul_laplace_real_of_complex {h : ℕ → ℝ → ℝ} {ρ θ s : ℝ} {k : ℕ}
    (hc : LaplaceTransform.laplaceTransform (h k) (s : ℂ) =
      (1 - ρ * (θ : ℂ)) ^ k * LaplaceTransform.laplaceTransform (h 0) (s : ℂ)) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * h k t) =
      (1 - ρ * θ) ^ k * ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * h 0 t := by
  apply Complex.ofReal_injective
  have hof : ∀ j : ℕ, ((∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * h j t : ℝ) : ℂ) =
      LaplaceTransform.laplaceTransform (h j) (s : ℂ) := fun j ↦ by
    rw [LaplaceTransform.laplaceTransform_ofReal, LaplaceTransform.realLaplaceTransform_def]
    simp_rw [neg_mul]
  rw [hof k, hc, ← hof 0]
  push_cast
  ring

/-- **Theorem 1 (Parabolic DNWR via Laplace Transform + Lerch Uniqueness)**:
Starting from the PDE-level DNWR sequence on `(-∞, L)` and `(L, ∞)`, derives the exact
Laplace-domain subdomain formulas `halfLineDirichletLeft` and `halfLineDNWRNeumannRight`, proves
`L[h k](s) = (1 - 2θ)^k L[h 0](s)`, and recovers `h k t = (1 - 2θ)^k h 0 t` for all `t > 0`. -/
theorem parabolic_dnwr_laplace_proof {υ a₁ a₂ τ L s₀ θ : ℝ}
    {h : ℕ → ℝ → ℝ} {e₁ e₂ : ℕ → ℝ → ℝ → ℝ} (hυ : 0 < υ) (hτ : 0 ≤ τ)
    (hcont : ∀ k : ℕ, ContinuousOn (h k) (Ioi 0))
    (hint : ∀ k : ℕ, IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * ‖h k t‖) (Ioi 0))
    (he₁ : ∀ k : ℕ, IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L s₀ (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) L t = h k t)
    (he₂ : ∀ k : ℕ, IsLaplaceAdmissibleParabolicRight υ a₁ a₂ τ L s₀ (e₂ (k + 1)))
    (he₂_flux : ∀ k : ℕ, ∀ t > 0,
      boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t =
        boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t)
    (hupd : ∀ k : ℕ, ∀ t > 0, h (k + 1) t = dnwrUpdate θ (h k) (e₂ (k + 1) L) t) :
    (∀ s ≥ max s₀ (|a₁| + |a₂| + 1), ∀ k : ℕ,
      (∀ x ≤ L, LaplaceTransform.laplaceTransform (e₁ (k + 1) x) (s : ℂ) =
        halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ (s : ℂ))
          (LaplaceTransform.laplaceTransform (h k) (s : ℂ)) x) ∧
      (∀ x ≥ L, LaplaceTransform.laplaceTransform (e₂ (k + 1) x) (s : ℂ) =
        halfLineDNWRNeumannRight L (parabolicDispersion υ a₁ a₂ τ (s : ℂ))
          (LaplaceTransform.laplaceTransform (h k) (s : ℂ)) x) ∧
      LaplaceTransform.laplaceTransform (h k) (s : ℂ) =
        (1 - 2 * (θ : ℂ)) ^ k * LaplaceTransform.laplaceTransform (h 0) (s : ℂ)) ∧
    (∀ k : ℕ, ∀ t > 0, h k t = (1 - 2 * θ) ^ k * h 0 t) := by
  let s₁ : ℝ := max s₀ (|a₁| + |a₂| + 1)
  have hsub : ∀ s ≥ s₁, ∀ k : ℕ,
      (∀ x ≤ L, LaplaceTransform.laplaceTransform (e₁ (k + 1) x) (s : ℂ) =
        halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ (s : ℂ))
          (LaplaceTransform.laplaceTransform (h k) (s : ℂ)) x) ∧
      (∀ x ≥ L, LaplaceTransform.laplaceTransform (e₂ (k + 1) x) (s : ℂ) =
        halfLineDNWRNeumannRight L (parabolicDispersion υ a₁ a₂ τ (s : ℂ))
          (LaplaceTransform.laplaceTransform (h k) (s : ℂ)) x) := by
    intro s hs k
    have hω_ne : parabolicDispersion υ a₁ a₂ τ (s : ℂ) ≠ 0 := fun h0 ↦ by
      have hpos := re_parabolicDispersion_ofReal_pos hυ hτ ((le_max_right _ _).trans hs)
      rw [h0] at hpos; simp at hpos
    obtain ⟨he₁_sol, hflux₁⟩ := laplace_parabolic_dirichlet_left_eq hυ hτ (he₁ k) (he₁_trace k) hs
    have he₂_sol := laplace_parabolic_neumann_right_eq hυ hτ (he₂ k) (he₂_flux k) hs
    refine ⟨he₁_sol, fun x hx ↦ ?_⟩
    rw [he₂_sol x hx, hflux₁, halfLineDNWRNeumannRight_apply]
    field_simp [hω_ne]
  have hlap_iter : ∀ s ≥ s₁, ∀ k : ℕ,
      LaplaceTransform.laplaceTransform (h k) (s : ℂ) =
        (1 - 2 * (θ : ℂ)) ^ k * LaplaceTransform.laplaceTransform (h 0) (s : ℂ) := by
    intro s hs
    have hs₀ : s₀ ≤ s := (le_max_left _ _).trans hs
    refine laplace_parabolic_dnwr_iter L (parabolicDispersion υ a₁ a₂ τ (s : ℂ)) (θ : ℂ)
      (fun j ↦ LaplaceTransform.laplaceTransform (h j) (s : ℂ)) (fun k ↦ ?_)
    have he₂_trace := (hsub s hs k).2 L le_rfl
    have he₂' := he₂ k
    rw [isLaplaceAdmissibleParabolicRight_iff] at he₂'
    obtain ⟨hslice₂, _⟩ := he₂'.2.2 s hs₀
    have hk_c := integrableOn_cexp_neg_mul_of_continuousOn (hcont k)
      (integrableOn_exp_neg_mul_of_le (hint k) hs₀)
    have he₂_c := integrableOn_cexp_neg_mul_of_continuousOn
      ((hslice₂ L le_rfl).1.mono Ioi_subset_Ici_self) (hslice₂ L le_rfl).2
    rw [laplaceTransform_congr_Ioi (s : ℂ) fun t ht ↦ by rw [hupd k t ht, dnwrUpdate_apply]]
    rw [laplaceTransform_add (integrableOn_cexp_smul (1 - θ) hk_c)
        (integrableOn_cexp_smul θ he₂_c),
      laplaceTransform_const_mul (1 - θ), laplaceTransform_const_mul θ, he₂_trace]
    push_cast; ring
  refine ⟨fun s hs k ↦ ⟨(hsub s hs k).1, (hsub s hs k).2, hlap_iter s hs k⟩, fun k t ht ↦ ?_⟩
  have hs₀₁ : s₀ ≤ s₁ := le_max_left _ _
  exact eq_pow_mul_of_laplace_eq (hcont k) (hcont 0)
    (integrableOn_exp_neg_mul_of_norm (hcont k) (integrableOn_exp_neg_mul_of_le (hint k) hs₀₁))
    (integrableOn_exp_neg_mul_of_norm (hcont 0) (integrableOn_exp_neg_mul_of_le (hint 0) hs₀₁))
    (fun s hs ↦ pow_mul_laplace_real_of_complex (hlap_iter s hs k)) t ht

/-- **Theorem 2 (Parabolic NNWR via Laplace Transform + Lerch Uniqueness)**:
Starting from the PDE-level NNWR sequence on `(-∞, L)` and `(L, ∞)`, derives the exact
Laplace-domain subdomain formulas `halfLineDirichletLeft`, `halfLineDirichletRight`,
`halfLineNNWRNeumannLeft`, and `halfLineNNWRNeumannRight`, proves
`L[g k](s) = (1 - 4θ)^k L[g 0](s)`, and recovers `g k t = (1 - 4θ)^k g 0 t` for all `t > 0`. -/
theorem parabolic_nnwr_laplace_proof {υ a₁ a₂ τ L s₀ θ : ℝ}
    {g : ℕ → ℝ → ℝ} {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ} (hυ : 0 < υ) (hτ : 0 ≤ τ)
    (hcont : ∀ k : ℕ, ContinuousOn (g k) (Ioi 0))
    (hint : ∀ k : ℕ, IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * ‖g k t‖) (Ioi 0))
    (he₁ : ∀ k : ℕ, IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L s₀ (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) L t = g k t)
    (he₂ : ∀ k : ℕ, IsLaplaceAdmissibleParabolicRight υ a₁ a₂ τ L s₀ (e₂ (k + 1)))
    (he₂_trace : ∀ k : ℕ, ∀ t > 0, e₂ (k + 1) L t = g k t)
    (hφ₁ : ∀ k : ℕ, IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L s₀ (φ₁ (k + 1)))
    (hφ₁_flux : ∀ k : ℕ, ∀ t > 0,
      boundarySpatialDeriv (φ₁ (k + 1)) (Iic L) L t =
        boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
          boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t)
    (hφ₂ : ∀ k : ℕ, IsLaplaceAdmissibleParabolicRight υ a₁ a₂ τ L s₀ (φ₂ (k + 1)))
    (hφ₂_flux : ∀ k : ℕ, ∀ t > 0,
      boundarySpatialDeriv (φ₂ (k + 1)) (Ici L) L t =
        -(boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
          boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t))
    (hupd : ∀ k : ℕ, ∀ t > 0,
      g (k + 1) t = nnwrUpdate θ (g k) (φ₁ (k + 1) L) (φ₂ (k + 1) L) t) :
    (∀ s ≥ max s₀ (|a₁| + |a₂| + 1), ∀ k : ℕ,
      (∀ x ≤ L, LaplaceTransform.laplaceTransform (e₁ (k + 1) x) (s : ℂ) =
        halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ (s : ℂ))
          (LaplaceTransform.laplaceTransform (g k) (s : ℂ)) x) ∧
      (∀ x ≥ L, LaplaceTransform.laplaceTransform (e₂ (k + 1) x) (s : ℂ) =
        halfLineDirichletRight L (parabolicDispersion υ a₁ a₂ τ (s : ℂ))
          (LaplaceTransform.laplaceTransform (g k) (s : ℂ)) x) ∧
      (∀ x ≤ L, LaplaceTransform.laplaceTransform (φ₁ (k + 1) x) (s : ℂ) =
        halfLineNNWRNeumannLeft L (parabolicDispersion υ a₁ a₂ τ (s : ℂ))
          (LaplaceTransform.laplaceTransform (g k) (s : ℂ)) x) ∧
      (∀ x ≥ L, LaplaceTransform.laplaceTransform (φ₂ (k + 1) x) (s : ℂ) =
        halfLineNNWRNeumannRight L (parabolicDispersion υ a₁ a₂ τ (s : ℂ))
          (LaplaceTransform.laplaceTransform (g k) (s : ℂ)) x) ∧
      LaplaceTransform.laplaceTransform (g k) (s : ℂ) =
        (1 - 4 * (θ : ℂ)) ^ k * LaplaceTransform.laplaceTransform (g 0) (s : ℂ)) ∧
    (∀ k : ℕ, ∀ t > 0, g k t = (1 - 4 * θ) ^ k * g 0 t) := by
  let s₁ : ℝ := max s₀ (|a₁| + |a₂| + 1)
  have hsub : ∀ s ≥ s₁, ∀ k : ℕ,
      (∀ x ≤ L, LaplaceTransform.laplaceTransform (e₁ (k + 1) x) (s : ℂ) =
        halfLineDirichletLeft L (parabolicDispersion υ a₁ a₂ τ (s : ℂ))
          (LaplaceTransform.laplaceTransform (g k) (s : ℂ)) x) ∧
      (∀ x ≥ L, LaplaceTransform.laplaceTransform (e₂ (k + 1) x) (s : ℂ) =
        halfLineDirichletRight L (parabolicDispersion υ a₁ a₂ τ (s : ℂ))
          (LaplaceTransform.laplaceTransform (g k) (s : ℂ)) x) ∧
      (∀ x ≤ L, LaplaceTransform.laplaceTransform (φ₁ (k + 1) x) (s : ℂ) =
        halfLineNNWRNeumannLeft L (parabolicDispersion υ a₁ a₂ τ (s : ℂ))
          (LaplaceTransform.laplaceTransform (g k) (s : ℂ)) x) ∧
      (∀ x ≥ L, LaplaceTransform.laplaceTransform (φ₂ (k + 1) x) (s : ℂ) =
        halfLineNNWRNeumannRight L (parabolicDispersion υ a₁ a₂ τ (s : ℂ))
          (LaplaceTransform.laplaceTransform (g k) (s : ℂ)) x) := by
    intro s hs k
    have hs₀ : s₀ ≤ s := (le_max_left _ _).trans hs
    have hω_ne : parabolicDispersion υ a₁ a₂ τ (s : ℂ) ≠ 0 := fun h0 ↦ by
      have hpos := re_parabolicDispersion_ofReal_pos hυ hτ ((le_max_right _ _).trans hs)
      rw [h0] at hpos; simp at hpos
    obtain ⟨he₁_sol, hflux₁⟩ := laplace_parabolic_dirichlet_left_eq hυ hτ (he₁ k) (he₁_trace k) hs
    obtain ⟨he₂_sol, hflux₂⟩ := laplace_parabolic_dirichlet_right_eq hυ hτ (he₂ k) (he₂_trace k) hs
    have he₁' := he₁ k; rw [isLaplaceAdmissibleParabolicLeft_iff] at he₁'
    obtain ⟨_, _, hbd₁, _⟩ := he₁'.2.2 s hs₀
    have he₂' := he₂ k; rw [isLaplaceAdmissibleParabolicRight_iff] at he₂'
    obtain ⟨_, _, hbd₂, _⟩ := he₂'.2.2 s hs₀
    have hjump_lap : LaplaceTransform.laplaceTransform
        (fun t ↦ boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
          boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t) (s : ℂ) =
        2 * parabolicDispersion υ a₁ a₂ τ (s : ℂ) *
          LaplaceTransform.laplaceTransform (g k) (s : ℂ) := by
      rw [laplaceTransform_sub (integrableOn_cexp_neg_mul_of_continuousOn hbd₁.1 hbd₁.2)
        (integrableOn_cexp_neg_mul_of_continuousOn hbd₂.1 hbd₂.2), hflux₁, hflux₂]
      ring
    have hφ₁_sol := laplace_parabolic_neumann_left_eq hυ hτ (hφ₁ k) (hφ₁_flux k) hs
    have hφ₂_sol := laplace_parabolic_neumann_right_eq hυ hτ (hφ₂ k) (hφ₂_flux k) hs
    refine ⟨he₁_sol, he₂_sol, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [hφ₁_sol x hx, hjump_lap, halfLineNNWRNeumannLeft_apply]; field_simp [hω_ne]
    · rw [hφ₂_sol x hx, laplaceTransform_neg, hjump_lap, halfLineNNWRNeumannRight_apply]
      field_simp [hω_ne]
  have hlap_iter : ∀ s ≥ s₁, ∀ k : ℕ,
      LaplaceTransform.laplaceTransform (g k) (s : ℂ) =
        (1 - 4 * (θ : ℂ)) ^ k * LaplaceTransform.laplaceTransform (g 0) (s : ℂ) := by
    intro s hs
    have hs₀ : s₀ ≤ s := (le_max_left _ _).trans hs
    refine laplace_parabolic_nnwr_iter L (parabolicDispersion υ a₁ a₂ τ (s : ℂ)) (θ : ℂ)
      (fun j ↦ LaplaceTransform.laplaceTransform (g j) (s : ℂ)) (fun k ↦ ?_)
    have hφ₁_trace := (hsub s hs k).2.2.1 L le_rfl
    have hφ₂_trace := (hsub s hs k).2.2.2 L le_rfl
    have hφ₁' := hφ₁ k; rw [isLaplaceAdmissibleParabolicLeft_iff] at hφ₁'
    obtain ⟨hslice₁, _⟩ := hφ₁'.2.2 s hs₀
    have hφ₂' := hφ₂ k; rw [isLaplaceAdmissibleParabolicRight_iff] at hφ₂'
    obtain ⟨hslice₂, _⟩ := hφ₂'.2.2 s hs₀
    have hk_c := integrableOn_cexp_neg_mul_of_continuousOn (hcont k)
      (integrableOn_exp_neg_mul_of_le (hint k) hs₀)
    have hφ₁_c := integrableOn_cexp_neg_mul_of_continuousOn
      ((hslice₁ L le_rfl).1.mono Ioi_subset_Ici_self) (hslice₁ L le_rfl).2
    have hφ₂_c := integrableOn_cexp_neg_mul_of_continuousOn
      ((hslice₂ L le_rfl).1.mono Ioi_subset_Ici_self) (hslice₂ L le_rfl).2
    rw [laplaceTransform_congr_Ioi (s : ℂ) fun t ht ↦ by rw [hupd k t ht, nnwrUpdate_apply]]
    rw [laplaceTransform_sub hk_c
        (integrableOn_cexp_smul θ (integrableOn_cexp_add hφ₁_c hφ₂_c)),
      laplaceTransform_const_mul θ, laplaceTransform_add hφ₁_c hφ₂_c, hφ₁_trace, hφ₂_trace]
  refine ⟨fun s hs k ↦
    ⟨(hsub s hs k).1, (hsub s hs k).2.1, (hsub s hs k).2.2.1, (hsub s hs k).2.2.2,
      hlap_iter s hs k⟩, fun k t ht ↦ ?_⟩
  have hs₀₁ : s₀ ≤ s₁ := le_max_left _ _
  exact eq_pow_mul_of_laplace_eq (hcont k) (hcont 0)
    (integrableOn_exp_neg_mul_of_norm (hcont k) (integrableOn_exp_neg_mul_of_le (hint k) hs₀₁))
    (integrableOn_exp_neg_mul_of_norm (hcont 0) (integrableOn_exp_neg_mul_of_le (hint 0) hs₀₁))
    (fun s hs ↦ pow_mul_laplace_real_of_complex (hlap_iter s hs k)) t ht

/-- Linear convergence of parabolic DNWR for `0 < θ < 1` with `θ ≠ 1 / 2`, deduced from
`parabolic_dnwr_laplace_proof`. -/
theorem parabolic_dnwr_laplace_linear_convergence {υ a₁ a₂ τ L s₀ θ : ℝ}
    {h : ℕ → ℝ → ℝ} {e₁ e₂ : ℕ → ℝ → ℝ → ℝ} (hυ : 0 < υ) (hτ : 0 ≤ τ)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (hθ_ne : θ ≠ 1 / 2)
    (hcont : ∀ k : ℕ, ContinuousOn (h k) (Ioi 0))
    (hint : ∀ k : ℕ, IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * ‖h k t‖) (Ioi 0))
    (he₁ : ∀ k : ℕ, IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L s₀ (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) L t = h k t)
    (he₂ : ∀ k : ℕ, IsLaplaceAdmissibleParabolicRight υ a₁ a₂ τ L s₀ (e₂ (k + 1)))
    (he₂_flux : ∀ k : ℕ, ∀ t > 0,
      boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t =
        boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t)
    (hupd : ∀ k : ℕ, ∀ t > 0, h (k + 1) t = dnwrUpdate θ (h k) (e₂ (k + 1) L) t) :
    (0 < |1 - 2 * θ| ∧ |1 - 2 * θ| < 1) ∧
    (∀ k : ℕ, ∀ t > 0, |h k t| = |1 - 2 * θ| ^ k * |h 0 t|) ∧
    (∀ t > 0, Tendsto (fun k ↦ h k t) atTop (𝓝 0)) := by
  have heq := (parabolic_dnwr_laplace_proof hυ hτ hcont hint he₁ he₁_trace he₂ he₂_flux hupd).2
  have hlt := abs_one_sub_two_mul_lt_one hθ₀ hθ₁
  refine ⟨⟨abs_one_sub_two_mul_pos hθ_ne, hlt⟩,
    fun k t ht ↦ by rw [heq k t ht, abs_mul, abs_pow], fun t ht ↦ ?_⟩
  rw [show (fun k ↦ h k t) = fun k ↦ (1 - 2 * θ) ^ k * h 0 t from funext fun k ↦ heq k t ht]
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).mul_const (h 0 t)

/-- Finite two-iteration convergence of parabolic DNWR at `θ = 1 / 2`, deduced from
`parabolic_dnwr_laplace_proof`. -/
theorem parabolic_dnwr_laplace_two_iter_convergence {υ a₁ a₂ τ L s₀ θ : ℝ}
    {h : ℕ → ℝ → ℝ} {e₁ e₂ : ℕ → ℝ → ℝ → ℝ} (hυ : 0 < υ) (hτ : 0 ≤ τ)
    (hθ : θ = 1 / 2)
    (hcont : ∀ k : ℕ, ContinuousOn (h k) (Ioi 0))
    (hint : ∀ k : ℕ, IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * ‖h k t‖) (Ioi 0))
    (he₁ : ∀ k : ℕ, IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L s₀ (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) L t = h k t)
    (he₂ : ∀ k : ℕ, IsLaplaceAdmissibleParabolicRight υ a₁ a₂ τ L s₀ (e₂ (k + 1)))
    (he₂_flux : ∀ k : ℕ, ∀ t > 0,
      boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t =
        boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t)
    (hupd : ∀ k : ℕ, ∀ t > 0, h (k + 1) t = dnwrUpdate θ (h k) (e₂ (k + 1) L) t) :
    ∀ k ≥ 1, ∀ t > 0, h k t = 0 := by
  have heq := (parabolic_dnwr_laplace_proof hυ hτ hcont hint he₁ he₁_trace he₂ he₂_flux hupd).2
  intro k hk t ht
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [heq (m + 1) t ht, hθ, one_sub_two_mul_half, zero_pow (Nat.succ_ne_zero m), zero_mul]

/-- Linear convergence of parabolic NNWR for `0 < θ < 1 / 2` with `θ ≠ 1 / 4`, deduced from
`parabolic_nnwr_laplace_proof`. -/
theorem parabolic_nnwr_laplace_linear_convergence {υ a₁ a₂ τ L s₀ θ : ℝ}
    {h : ℕ → ℝ → ℝ} {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ} (hυ : 0 < υ) (hτ : 0 ≤ τ)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1 / 2) (hθ_ne : θ ≠ 1 / 4)
    (hcont : ∀ k : ℕ, ContinuousOn (h k) (Ioi 0))
    (hint : ∀ k : ℕ, IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * ‖h k t‖) (Ioi 0))
    (he₁ : ∀ k : ℕ, IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L s₀ (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) L t = h k t)
    (he₂ : ∀ k : ℕ, IsLaplaceAdmissibleParabolicRight υ a₁ a₂ τ L s₀ (e₂ (k + 1)))
    (he₂_trace : ∀ k : ℕ, ∀ t > 0, e₂ (k + 1) L t = h k t)
    (hφ₁ : ∀ k : ℕ, IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L s₀ (φ₁ (k + 1)))
    (hφ₁_flux : ∀ k : ℕ, ∀ t > 0,
      boundarySpatialDeriv (φ₁ (k + 1)) (Iic L) L t =
        boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
          boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t)
    (hφ₂ : ∀ k : ℕ, IsLaplaceAdmissibleParabolicRight υ a₁ a₂ τ L s₀ (φ₂ (k + 1)))
    (hφ₂_flux : ∀ k : ℕ, ∀ t > 0,
      boundarySpatialDeriv (φ₂ (k + 1)) (Ici L) L t =
        -(boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
          boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t))
    (hupd : ∀ k : ℕ, ∀ t > 0,
      h (k + 1) t = nnwrUpdate θ (h k) (φ₁ (k + 1) L) (φ₂ (k + 1) L) t) :
    (0 < |1 - 4 * θ| ∧ |1 - 4 * θ| < 1) ∧
    (∀ k : ℕ, ∀ t > 0, |h k t| = |1 - 4 * θ| ^ k * |h 0 t|) ∧
    (∀ t > 0, Tendsto (fun k ↦ h k t) atTop (𝓝 0)) := by
  have heq := (parabolic_nnwr_laplace_proof hυ hτ hcont hint he₁ he₁_trace he₂ he₂_trace
    hφ₁ hφ₁_flux hφ₂ hφ₂_flux hupd).2
  have hlt := abs_one_sub_four_mul_lt_one hθ₀ hθ₁
  refine ⟨⟨abs_one_sub_four_mul_pos hθ_ne, hlt⟩,
    fun k t ht ↦ by rw [heq k t ht, abs_mul, abs_pow], fun t ht ↦ ?_⟩
  rw [show (fun k ↦ h k t) = fun k ↦ (1 - 4 * θ) ^ k * h 0 t from funext fun k ↦ heq k t ht]
  simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).mul_const (h 0 t)

/-- Finite two-iteration convergence of parabolic NNWR at `θ = 1 / 4`, deduced from
`parabolic_nnwr_laplace_proof`. -/
theorem parabolic_nnwr_laplace_two_iter_convergence {υ a₁ a₂ τ L s₀ θ : ℝ}
    {h : ℕ → ℝ → ℝ} {e₁ e₂ φ₁ φ₂ : ℕ → ℝ → ℝ → ℝ} (hυ : 0 < υ) (hτ : 0 ≤ τ)
    (hθ : θ = 1 / 4)
    (hcont : ∀ k : ℕ, ContinuousOn (h k) (Ioi 0))
    (hint : ∀ k : ℕ, IntegrableOn (fun t ↦ Real.exp (-(s₀ * t)) * ‖h k t‖) (Ioi 0))
    (he₁ : ∀ k : ℕ, IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L s₀ (e₁ (k + 1)))
    (he₁_trace : ∀ k : ℕ, ∀ t > 0, e₁ (k + 1) L t = h k t)
    (he₂ : ∀ k : ℕ, IsLaplaceAdmissibleParabolicRight υ a₁ a₂ τ L s₀ (e₂ (k + 1)))
    (he₂_trace : ∀ k : ℕ, ∀ t > 0, e₂ (k + 1) L t = h k t)
    (hφ₁ : ∀ k : ℕ, IsLaplaceAdmissibleParabolicLeft υ a₁ a₂ τ L s₀ (φ₁ (k + 1)))
    (hφ₁_flux : ∀ k : ℕ, ∀ t > 0,
      boundarySpatialDeriv (φ₁ (k + 1)) (Iic L) L t =
        boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
          boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t)
    (hφ₂ : ∀ k : ℕ, IsLaplaceAdmissibleParabolicRight υ a₁ a₂ τ L s₀ (φ₂ (k + 1)))
    (hφ₂_flux : ∀ k : ℕ, ∀ t > 0,
      boundarySpatialDeriv (φ₂ (k + 1)) (Ici L) L t =
        -(boundarySpatialDeriv (e₁ (k + 1)) (Iic L) L t -
          boundarySpatialDeriv (e₂ (k + 1)) (Ici L) L t))
    (hupd : ∀ k : ℕ, ∀ t > 0,
      h (k + 1) t = nnwrUpdate θ (h k) (φ₁ (k + 1) L) (φ₂ (k + 1) L) t) :
    ∀ k ≥ 1, ∀ t > 0, h k t = 0 := by
  have heq := (parabolic_nnwr_laplace_proof hυ hτ hcont hint he₁ he₁_trace he₂ he₂_trace
    hφ₁ hφ₁_flux hφ₂ hφ₂_flux hupd).2
  intro k hk t ht
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [heq (m + 1) t ht, hθ, one_sub_four_mul_quarter, zero_pow (Nat.succ_ne_zero m), zero_mul]

end Papers.arxiv_2408_11171

end
