module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas A. Corbin, Boris Kramer, "Scalable
   Computation of $\mathcal{H}_\infty$ Energy Functions for Polynomial Control-Affine Systems",
   arXiv:2408.08970v1, https://arxiv.org/abs/2408.08970v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Optimization.Control.Riccati.ContinuousAlgebraic
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# $\mathcal{H}_\infty$ Balancing Energy Functions and HJB Verification

This module formalizes under standard Lean axioms the control-theoretic foundations of
$\mathcal{H}_\infty$ nonlinear balancing for continuous-time control-affine dynamical systems:

1. **Control-affine dynamical systems and admissible semi-infinite trajectories**:
   - `ControlAffineSystem`, controlled state velocity `ControlAffineSystem.vectorField`, and linear
     time-invariant specialization `ControlAffineSystem.linear`.
   - Euclidean squared-norm calculus `sqNormVec` with its bridge to `EuclideanSpace ℝ (Fin k)`.
   - Admissible past trajectories `IsPastTrajectory` on `(-∞, 0]` and admissible future trajectories
     `IsFutureTrajectory` on `[0, ∞)`.
2. **$\mathcal{H}_\infty$ past and future energy functions and limiting regimes**:
   - Gain parameter `etaOfGamma γ = 1 - γ⁻¹ ^ 2`, sign characterizations across `γ = 1`, and
     closed-loop (`γ → +∞`, `η → 1`) and open-loop (`γ → 1`, `η → 0`) limits.
   - Stage-cost integrals `pastCostFunctional`, `futureCostFunctional` and variational value
     functions `pastEnergy`, `futureEnergy` (`sInf` for `γ > 1`, `sSup` for `γ ≤ 1`), together with
     equilibrium zero-energy properties at the origin.
3. **Hamilton–Jacobi–Bellman PDEs, residuals, and completion-of-squares verification**:
   - Coordinate gradient `coordGrad`, Fréchet derivative representation, trajectory chain rule, and
     quadratic-form gradient identity.
   - Past and future HJB differential operators `pastHJBOp`, `futureHJBOp`, pointwise residuals
     `pastHJBResidual`, `futureHJBResidual`, optimal feedback laws `pastOptimalFeedback`,
     `futureOptimalFeedback`, and closed-loop vector fields `pastClosedLoopField`,
     `futureClosedLoopField`.
   - Finite-horizon `[a, b]` and improper `(-∞, 0]` / `[0, ∞)` completion-of-squares identities
     verifying that smooth HJB solutions bound all admissible costs and equal `pastEnergy` /
     `futureEnergy` when optimal feedback trajectories are admissible (for both `γ > 1` and
     `0 < γ < 1`).

## Main declarations

- `Papers.arxiv_2408_08970.ControlAffineSystem`,
  `Papers.arxiv_2408_08970.ControlAffineSystem.vectorField`,
  `Papers.arxiv_2408_08970.ControlAffineSystem.linear`,
  `Papers.arxiv_2408_08970.sqNormVec`,
  `Papers.arxiv_2408_08970.IsPastTrajectory`,
  `Papers.arxiv_2408_08970.IsFutureTrajectory`.
- `Papers.arxiv_2408_08970.etaOfGamma`,
  `Papers.arxiv_2408_08970.tendsto_etaOfGamma_atTop`,
  `Papers.arxiv_2408_08970.tendsto_etaOfGamma_one`,
  `Papers.arxiv_2408_08970.pastCostFunctional`,
  `Papers.arxiv_2408_08970.futureCostFunctional`,
  `Papers.arxiv_2408_08970.pastEnergy`,
  `Papers.arxiv_2408_08970.futureEnergy`.
- `Papers.arxiv_2408_08970.coordGrad`,
  `Papers.arxiv_2408_08970.pastHJBOp`,
  `Papers.arxiv_2408_08970.futureHJBOp`,
  `Papers.arxiv_2408_08970.pastHJBResidual`,
  `Papers.arxiv_2408_08970.futureHJBResidual`,
  `Papers.arxiv_2408_08970.pastClosedLoopField`,
  `Papers.arxiv_2408_08970.futureClosedLoopField`,
  `Papers.arxiv_2408_08970.pastCostFunctional_eq_add_residual`,
  `Papers.arxiv_2408_08970.pastEnergy_eq_of_pastHJBOp_eq_zero`,
  `Papers.arxiv_2408_08970.futureCostFunctional_eq_add_residual`,
  `Papers.arxiv_2408_08970.futureEnergy_eq_of_one_lt`,
  `Papers.arxiv_2408_08970.futureEnergy_eq_of_lt_one`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.08970v1`):
- Section II.B:
  - Eq. (3) (, lines 535–539): `ControlAffineSystem`,
    `ControlAffineSystem.vectorField`, `IsPastTrajectory`, `IsFutureTrajectory`.
  - Definition 2, Eqs. (4)–(5) (,
    , lines 544–557): `etaOfGamma`, `pastCostFunctional`,
    `futureCostFunctional`, `pastEnergySet`, `pastEnergy`, `futureEnergySet`, `futureEnergy`.
  - HJB PDEs, Eqs. (6)–(7), and Scherpen verification (,
    , lines 559–583): `coordGrad`, `pastHJBOp`, `futureHJBOp`,
    `pastClosedLoopField`, `futureClosedLoopField`, `pastCostFunctional_eq_add_residual`,
    `pastEnergy_eq_of_pastHJBOp_eq_zero`, `futureCostFunctional_eq_add_residual`,
    `futureEnergy_eq_of_one_lt`, `futureEnergy_eq_of_lt_one`.
  - Remark 1 (lines 584–593): `tendsto_etaOfGamma_atTop`, `tendsto_etaOfGamma_one`.
- Section IV.B (lines 1318–1330): `pastHJBResidual`, `futureHJBResidual`,
  `pastHJBResidual_eq_zero_iff`, `futureHJBResidual_eq_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2408_08970

/-! ### 1. Control-Affine Dynamical Systems, Euclidean Norms, and Admissible Trajectories -/

/-- A continuous-time control-affine dynamical system on `ℝⁿ` with `m`-dimensional control input
and `pOut`-dimensional output: `x' = f(x) + g(x) u`, `y = h(x)`. -/
@[ext]
structure ControlAffineSystem (n m pOut : ℕ) where
  /-- Autonomous state drift vector field `f : ℝⁿ → ℝⁿ`. -/
  drift : (Fin n → ℝ) → (Fin n → ℝ)
  /-- State-dependent control input matrix `g : ℝⁿ → ℝ^{n × m}`. -/
  inputMap : (Fin n → ℝ) → Matrix (Fin n) (Fin m) ℝ
  /-- State-to-output map `h : ℝⁿ → ℝ^{pOut}`. -/
  outputMap : (Fin n → ℝ) → (Fin pOut → ℝ)

/-- Controlled state velocity `f(x) + g(x) u` of a control-affine dynamical system. -/
def ControlAffineSystem.vectorField {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut)
    (x : Fin n → ℝ) (u : Fin m → ℝ) : Fin n → ℝ :=
  sys.drift x + sys.inputMap x *ᵥ u

/-- Definitional expansion of `ControlAffineSystem.vectorField`. -/
theorem ControlAffineSystem.vectorField_def {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) :
    sys.vectorField = fun x u ↦ sys.drift x + sys.inputMap x *ᵥ u := rfl

/-- Evaluation of `ControlAffineSystem.vectorField` at state `x` and control `u`. -/
@[simp, grind =]
theorem ControlAffineSystem.vectorField_apply {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut)
    (x : Fin n → ℝ) (u : Fin m → ℝ) :
    sys.vectorField x u = sys.drift x + sys.inputMap x *ᵥ u := rfl

/-- Linear time-invariant dynamical system `(A, B, C)` viewed as a `ControlAffineSystem`. -/
def ControlAffineSystem.linear {n m pOut : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin pOut) (Fin n) ℝ) :
    ControlAffineSystem n m pOut where
  drift x := A *ᵥ x
  inputMap _ := B
  outputMap x := C *ᵥ x

/-- Definitional expansion of `ControlAffineSystem.linear`. -/
theorem ControlAffineSystem.linear_def {n m pOut : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin pOut) (Fin n) ℝ) :
    ControlAffineSystem.linear A B C = ⟨fun x ↦ A *ᵥ x, fun _ ↦ B, fun x ↦ C *ᵥ x⟩ := rfl

@[simp, grind =]
theorem ControlAffineSystem.linear_drift {n m pOut : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin pOut) (Fin n) ℝ) (x : Fin n → ℝ) :
    (ControlAffineSystem.linear A B C).drift x = A *ᵥ x := rfl

@[simp, grind =]
theorem ControlAffineSystem.linear_inputMap {n m pOut : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin pOut) (Fin n) ℝ) (x : Fin n → ℝ) :
    (ControlAffineSystem.linear A B C).inputMap x = B := rfl

@[simp, grind =]
theorem ControlAffineSystem.linear_outputMap {n m pOut : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (C : Matrix (Fin pOut) (Fin n) ℝ) (x : Fin n → ℝ) :
    (ControlAffineSystem.linear A B C).outputMap x = C *ᵥ x := rfl

/-- Squared Euclidean norm `v ⬝ᵥ v` of a finite-dimensional real coordinate vector `v : Fin k → ℝ`.
-/
def sqNormVec {k : ℕ} (v : Fin k → ℝ) : ℝ := v ⬝ᵥ v

/-- Definitional formula for `sqNormVec`. -/
theorem sqNormVec_def {k : ℕ} (v : Fin k → ℝ) : sqNormVec v = v ⬝ᵥ v := rfl

@[simp, grind =]
theorem sqNormVec_zero {k : ℕ} : sqNormVec (0 : Fin k → ℝ) = 0 := dotProduct_zero 0

@[simp, grind =]
theorem sqNormVec_neg {k : ℕ} (v : Fin k → ℝ) : sqNormVec (-v) = sqNormVec v := by
  simp [sqNormVec]

theorem sqNormVec_smul {k : ℕ} (c : ℝ) (v : Fin k → ℝ) :
    sqNormVec (c • v) = c ^ 2 * sqNormVec v := by
  rw [sqNormVec, sqNormVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Nonnegativity of the Euclidean squared norm `sqNormVec`. -/
theorem sqNormVec_nonneg {k : ℕ} (v : Fin k → ℝ) : 0 ≤ sqNormVec v := by
  rw [sqNormVec_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- `sqNormVec v` vanishes if and only if `v = 0`. -/
@[simp, grind =]
theorem sqNormVec_eq_zero_iff {k : ℕ} {v : Fin k → ℝ} : sqNormVec v = 0 ↔ v = 0 :=
  dotProduct_self_eq_zero

/-- `sqNormVec v` is strictly positive if and only if `v ≠ 0`. -/
theorem sqNormVec_pos_iff {k : ℕ} {v : Fin k → ℝ} : 0 < sqNormVec v ↔ v ≠ 0 :=
  (sqNormVec_nonneg v).lt_iff_ne'.trans (not_congr sqNormVec_eq_zero_iff)

private lemma norm_toLp_sq_eq_dotProduct {k : ℕ} (v : Fin k → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k))‖ ^ 2 = v ⬝ᵥ v := by
  simpa [dotProduct, sq] using EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 v)

/-- `sqNormVec v` agrees with the squared `ℓ²` norm of `WithLp.toLp 2 v` in
`EuclideanSpace ℝ (Fin k)`. -/
theorem sqNormVec_eq_norm_toLp_sq {k : ℕ} (v : Fin k → ℝ) :
    sqNormVec v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k))‖ ^ 2 :=
  (norm_toLp_sq_eq_dotProduct v).symm

/-- A state-control pair `(x, u)` is an admissible past trajectory of `sys` reaching `x₀` at `t = 0`
from `x(-∞) = 0` if `x 0 = x₀`, `x(t) → 0` as `t → -∞`, `x` satisfies `x' = f(x) + g(x) u` within
`(-∞, 0]`, and both `‖u‖²` and `‖h(x)‖²` are integrable on `(-∞, 0]`. -/
def IsPastTrajectory {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (x₀ : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : Prop :=
  x 0 = x₀ ∧
    Tendsto x atBot (𝓝 0) ∧
    (∀ t ≤ 0, HasDerivWithinAt x (sys.vectorField (x t) (u t)) (Iic 0) t) ∧
    IntegrableOn (fun t ↦ u t ⬝ᵥ u t) (Iic 0) volume ∧
    IntegrableOn (fun t ↦ sys.outputMap (x t) ⬝ᵥ sys.outputMap (x t)) (Iic 0) volume

/-- Definitional expansion of `IsPastTrajectory`. -/
theorem isPastTrajectory_def {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (x₀ : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) :
    IsPastTrajectory sys x₀ x u =
      (x 0 = x₀ ∧ Tendsto x atBot (𝓝 0) ∧
        (∀ t ≤ 0, HasDerivWithinAt x (sys.vectorField (x t) (u t)) (Iic 0) t) ∧
        IntegrableOn (fun t ↦ u t ⬝ᵥ u t) (Iic 0) volume ∧
        IntegrableOn (fun t ↦ sys.outputMap (x t) ⬝ᵥ sys.outputMap (x t)) (Iic 0) volume) := rfl

/-- Characterization of `IsPastTrajectory`. -/
@[simp, grind =]
theorem isPastTrajectory_iff {n m pOut : ℕ} {sys : ControlAffineSystem n m pOut} {x₀ : Fin n → ℝ}
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} :
    IsPastTrajectory sys x₀ x u ↔
      x 0 = x₀ ∧ Tendsto x atBot (𝓝 0) ∧
        (∀ t ≤ 0, HasDerivWithinAt x (sys.vectorField (x t) (u t)) (Iic 0) t) ∧
        IntegrableOn (fun t ↦ u t ⬝ᵥ u t) (Iic 0) volume ∧
        IntegrableOn (fun t ↦ sys.outputMap (x t) ⬝ᵥ sys.outputMap (x t)) (Iic 0) volume :=
  Iff.rfl

/-- A state-control pair `(x, u)` is an admissible future trajectory of `sys` starting at `x₀` at
`t = 0` and decaying to `x(+∞) = 0` if `x 0 = x₀`, `x(t) → 0` as `t → +∞`, `x` satisfies
`x' = f(x) + g(x) u` within `[0, ∞)`, and both `‖u‖²` and `‖h(x)‖²` are integrable on `[0, ∞)`. -/
def IsFutureTrajectory {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (x₀ : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : Prop :=
  x 0 = x₀ ∧
    Tendsto x atTop (𝓝 0) ∧
    (∀ t ≥ 0, HasDerivWithinAt x (sys.vectorField (x t) (u t)) (Ici 0) t) ∧
    IntegrableOn (fun t ↦ u t ⬝ᵥ u t) (Ici 0) volume ∧
    IntegrableOn (fun t ↦ sys.outputMap (x t) ⬝ᵥ sys.outputMap (x t)) (Ici 0) volume

/-- Definitional expansion of `IsFutureTrajectory`. -/
theorem isFutureTrajectory_def {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (x₀ : Fin n → ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) :
    IsFutureTrajectory sys x₀ x u =
      (x 0 = x₀ ∧ Tendsto x atTop (𝓝 0) ∧
        (∀ t ≥ 0, HasDerivWithinAt x (sys.vectorField (x t) (u t)) (Ici 0) t) ∧
        IntegrableOn (fun t ↦ u t ⬝ᵥ u t) (Ici 0) volume ∧
        IntegrableOn (fun t ↦ sys.outputMap (x t) ⬝ᵥ sys.outputMap (x t)) (Ici 0) volume) := rfl

/-- Characterization of `IsFutureTrajectory`. -/
@[simp, grind =]
theorem isFutureTrajectory_iff {n m pOut : ℕ} {sys : ControlAffineSystem n m pOut} {x₀ : Fin n → ℝ}
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} :
    IsFutureTrajectory sys x₀ x u ↔
      x 0 = x₀ ∧ Tendsto x atTop (𝓝 0) ∧
        (∀ t ≥ 0, HasDerivWithinAt x (sys.vectorField (x t) (u t)) (Ici 0) t) ∧
        IntegrableOn (fun t ↦ u t ⬝ᵥ u t) (Ici 0) volume ∧
        IntegrableOn (fun t ↦ sys.outputMap (x t) ⬝ᵥ sys.outputMap (x t)) (Ici 0) volume :=
  Iff.rfl

/-- If `f(0) = 0` and `h(0) = 0`, the equilibrium pair `(0, 0)` is an admissible past trajectory
at `x₀ = 0`. -/
theorem isPastTrajectory_zero {n m pOut : ℕ} {sys : ControlAffineSystem n m pOut}
    (hf0 : sys.drift 0 = 0) (hh0 : sys.outputMap 0 = 0) :
    IsPastTrajectory sys 0 (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨rfl, tendsto_const_nhds, fun t _ ↦ ?_, by simp, by simp [hh0]⟩
  simpa [hf0] using (hasDerivAt_const t (0 : Fin n → ℝ)).hasDerivWithinAt

/-- If `f(0) = 0` and `h(0) = 0`, the equilibrium pair `(0, 0)` is an admissible future trajectory
at `x₀ = 0`. -/
theorem isFutureTrajectory_zero {n m pOut : ℕ} {sys : ControlAffineSystem n m pOut}
    (hf0 : sys.drift 0 = 0) (hh0 : sys.outputMap 0 = 0) :
    IsFutureTrajectory sys 0 (fun _ ↦ 0) (fun _ ↦ 0) := by
  refine ⟨rfl, tendsto_const_nhds, fun t _ ↦ ?_, by simp, by simp [hh0]⟩
  simpa [hf0] using (hasDerivAt_const t (0 : Fin n → ℝ)).hasDerivWithinAt

/-! ### 2. Gain Parameter `etaOfGamma`, Energy Functionals, and Limiting Regimes -/

/-- The $\mathcal{H}_\infty$ gain parameter `η = 1 - γ⁻¹ ^ 2` associated with attenuation level
`γ`. -/
noncomputable def etaOfGamma (γ : ℝ) : ℝ := 1 - γ⁻¹ ^ 2

/-- Definitional formula for `etaOfGamma`. -/
theorem etaOfGamma_def (γ : ℝ) : etaOfGamma γ = 1 - γ⁻¹ ^ 2 := rfl

@[simp, grind =]
theorem etaOfGamma_one : etaOfGamma 1 = 0 := by norm_num [etaOfGamma]

@[simp, grind =]
theorem etaOfGamma_neg (γ : ℝ) : etaOfGamma (-γ) = etaOfGamma γ := by simp [etaOfGamma]

/-- For `γ > 0`, `etaOfGamma γ > 0` if and only if `1 < γ`. -/
theorem etaOfGamma_pos_iff {γ : ℝ} (hγ : 0 < γ) : 0 < etaOfGamma γ ↔ 1 < γ := by
  rw [etaOfGamma_def, sub_pos, inv_pow]
  have hγ2 : 0 < γ ^ 2 := sq_pos_of_pos hγ
  rw [inv_lt_one_iff₀, one_lt_sq_iff₀ hγ.le]
  exact ⟨fun h ↦ h.resolve_left hγ2.not_ge, Or.inr⟩

/-- For `γ > 0`, `etaOfGamma γ < 0` if and only if `γ < 1`. -/
theorem etaOfGamma_neg_iff {γ : ℝ} (hγ : 0 < γ) : etaOfGamma γ < 0 ↔ γ < 1 := by
  rw [etaOfGamma_def, sub_neg, inv_pow, one_lt_inv_iff₀]
  exact ⟨fun h ↦ by nlinarith [h.2], fun h ↦ ⟨sq_pos_of_pos hγ, by nlinarith⟩⟩

/-- For `γ > 0`, `etaOfGamma γ = 0` if and only if `γ = 1`. -/
theorem etaOfGamma_eq_zero_iff {γ : ℝ} (hγ : 0 < γ) : etaOfGamma γ = 0 ↔ γ = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rcases lt_trichotomy γ 1 with hlt | rfl | hgt
  · exact absurd h ((etaOfGamma_neg_iff hγ).mpr hlt).ne
  · rfl
  · exact absurd h ((etaOfGamma_pos_iff hγ).mpr hgt).ne'

/-- For `γ > 0` with `γ ≠ 1`, `etaOfGamma γ` is nonzero. -/
theorem etaOfGamma_ne_zero {γ : ℝ} (hγ : 0 < γ) (hne : γ ≠ 1) : etaOfGamma γ ≠ 0 :=
  mt (etaOfGamma_eq_zero_iff hγ).mp hne

/-- For `1 ≤ γ`, `etaOfGamma γ` is nonnegative. -/
theorem etaOfGamma_nonneg_of_one_le {γ : ℝ} (hγ : 1 ≤ γ) : 0 ≤ etaOfGamma γ := by
  rcases hγ.eq_or_lt with rfl | hlt
  · simp
  · exact ((etaOfGamma_pos_iff (zero_lt_one.trans hlt)).mpr hlt).le

/-- For any nonzero `γ`, `etaOfGamma γ < 1`. -/
theorem etaOfGamma_lt_one {γ : ℝ} (hγ : γ ≠ 0) : etaOfGamma γ < 1 := by
  rw [etaOfGamma_def, sub_lt_self_iff]
  exact sq_pos_of_ne_zero (inv_ne_zero hγ)

/-- Closed-loop HJB balancing limit: as `γ → +∞`, `etaOfGamma γ → 1`. -/
theorem tendsto_etaOfGamma_atTop : Tendsto etaOfGamma atTop (𝓝 1) := by
  have hinv : Tendsto (fun γ : ℝ ↦ γ⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
  have heq : etaOfGamma = fun γ : ℝ ↦ (1 : ℝ) - γ⁻¹ ^ 2 := rfl
  rw [heq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv

/-- Open-loop balancing limit: as `γ → 1`, `etaOfGamma γ → 0`. -/
theorem tendsto_etaOfGamma_one : Tendsto etaOfGamma (𝓝 1) (𝓝 0) := by
  have hcont : ContinuousAt etaOfGamma 1 := by
    unfold etaOfGamma
    exact continuousAt_const.sub ((continuousAt_inv₀ one_ne_zero).pow 2)
  simpa [etaOfGamma_one] using hcont.tendsto

/-- Past $\mathcal{H}_\infty$ cost functional
`(1 / 2) * ∫_{-∞}^0 (η ‖h(x(t))‖² + ‖u(t)‖²) dt`. -/
noncomputable def pastCostFunctional {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (η : ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in Iic (0 : ℝ),
    (η * (sys.outputMap (x t) ⬝ᵥ sys.outputMap (x t)) + u t ⬝ᵥ u t)

/-- Definitional formula for `pastCostFunctional`. -/
theorem pastCostFunctional_def {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (η : ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) :
    pastCostFunctional sys η x u =
      (1 / 2 : ℝ) * ∫ t in Iic (0 : ℝ),
        (η * (sys.outputMap (x t) ⬝ᵥ sys.outputMap (x t)) + u t ⬝ᵥ u t) := rfl

/-- Future $\mathcal{H}_\infty$ cost functional
`(1 / 2) * ∫_0^∞ (‖h(x(t))‖² + ‖u(t)‖² / η) dt`. -/
noncomputable def futureCostFunctional {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (η : ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in Ici (0 : ℝ),
    ((sys.outputMap (x t) ⬝ᵥ sys.outputMap (x t)) + (u t ⬝ᵥ u t) / η)

/-- Definitional formula for `futureCostFunctional`. -/
theorem futureCostFunctional_def {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (η : ℝ)
    (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) :
    futureCostFunctional sys η x u =
      (1 / 2 : ℝ) * ∫ t in Ici (0 : ℝ),
        ((sys.outputMap (x t) ⬝ᵥ sys.outputMap (x t)) + (u t ⬝ᵥ u t) / η) := rfl

/-- Set of achievable past cost values at initial/terminal state `x₀` for gain `γ`. -/
def pastEnergySet {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (γ : ℝ)
    (x₀ : Fin n → ℝ) : Set ℝ :=
  {J : ℝ | ∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ),
    IsPastTrajectory sys x₀ x u ∧ J = pastCostFunctional sys (etaOfGamma γ) x u}

@[simp, grind =]
theorem mem_pastEnergySet_iff {n m pOut : ℕ} {sys : ControlAffineSystem n m pOut} {γ : ℝ}
    {x₀ : Fin n → ℝ} {J : ℝ} :
    J ∈ pastEnergySet sys γ x₀ ↔
      ∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ),
        IsPastTrajectory sys x₀ x u ∧ J = pastCostFunctional sys (etaOfGamma γ) x u := Iff.rfl

/-- Past $\mathcal{H}_\infty$ energy function `sInf (pastEnergySet sys γ x₀)`. -/
noncomputable def pastEnergy {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (γ : ℝ)
    (x₀ : Fin n → ℝ) : ℝ :=
  sInf (pastEnergySet sys γ x₀)

/-- Definitional formula for `pastEnergy`. -/
theorem pastEnergy_def {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (γ : ℝ)
    (x₀ : Fin n → ℝ) : pastEnergy sys γ x₀ = sInf (pastEnergySet sys γ x₀) := rfl

/-- Set of achievable future cost values starting from `x₀` for gain `γ`. -/
def futureEnergySet {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (γ : ℝ)
    (x₀ : Fin n → ℝ) : Set ℝ :=
  {J : ℝ | ∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ),
    IsFutureTrajectory sys x₀ x u ∧ J = futureCostFunctional sys (etaOfGamma γ) x u}

@[simp, grind =]
theorem mem_futureEnergySet_iff {n m pOut : ℕ} {sys : ControlAffineSystem n m pOut} {γ : ℝ}
    {x₀ : Fin n → ℝ} {J : ℝ} :
    J ∈ futureEnergySet sys γ x₀ ↔
      ∃ (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ),
        IsFutureTrajectory sys x₀ x u ∧ J = futureCostFunctional sys (etaOfGamma γ) x u := Iff.rfl

/-- Future $\mathcal{H}_\infty$ energy function, taking `sInf` when `1 < γ` (`η > 0`) and `sSup`
when `γ ≤ 1` (`η ≤ 0`). -/
noncomputable def futureEnergy {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (γ : ℝ)
    (x₀ : Fin n → ℝ) : ℝ :=
  if 1 < γ then sInf (futureEnergySet sys γ x₀) else sSup (futureEnergySet sys γ x₀)

/-- Definitional formula for `futureEnergy`. -/
theorem futureEnergy_def {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (γ : ℝ)
    (x₀ : Fin n → ℝ) :
    futureEnergy sys γ x₀ =
      if 1 < γ then sInf (futureEnergySet sys γ x₀) else sSup (futureEnergySet sys γ x₀) := rfl

theorem futureEnergy_of_one_lt {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) {γ : ℝ}
    (hγ : 1 < γ) (x₀ : Fin n → ℝ) :
    futureEnergy sys γ x₀ = sInf (futureEnergySet sys γ x₀) := by
  simp [futureEnergy_def, hγ]

theorem futureEnergy_of_le_one {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) {γ : ℝ}
    (hγ : γ ≤ 1) (x₀ : Fin n → ℝ) :
    futureEnergy sys γ x₀ = sSup (futureEnergySet sys γ x₀) := by
  simp [futureEnergy_def, hγ.not_gt]

/-- Along the equilibrium trajectory `(0, 0)` with `h(0) = 0`, the past cost vanishes. -/
theorem pastCostFunctional_zero {n m pOut : ℕ} {sys : ControlAffineSystem n m pOut} (η : ℝ)
    (hh0 : sys.outputMap 0 = 0) :
    pastCostFunctional sys η (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
  simp [pastCostFunctional_def, hh0]

/-- Along the equilibrium trajectory `(0, 0)` with `h(0) = 0`, the future cost vanishes. -/
theorem futureCostFunctional_zero {n m pOut : ℕ} {sys : ControlAffineSystem n m pOut} (η : ℝ)
    (hh0 : sys.outputMap 0 = 0) :
    futureCostFunctional sys η (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
  simp [futureCostFunctional_def, hh0]

/-- When `0 ≤ η`, `pastCostFunctional sys η x u` is nonnegative for all `(x, u)`. -/
theorem pastCostFunctional_nonneg {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) {η : ℝ}
    (hη : 0 ≤ η) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) :
    0 ≤ pastCostFunctional sys η x u := by
  rw [pastCostFunctional_def]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Iic fun t _ ↦ ?_)
  have hnn : ∀ {k : ℕ} (v : Fin k → ℝ), 0 ≤ v ⬝ᵥ v := fun v ↦
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  exact add_nonneg (mul_nonneg hη (hnn _)) (hnn _)

/-- When `0 ≤ η`, `futureCostFunctional sys η x u` is nonnegative for all `(x, u)`. -/
theorem futureCostFunctional_nonneg {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) {η : ℝ}
    (hη : 0 ≤ η) (x : ℝ → Fin n → ℝ) (u : ℝ → Fin m → ℝ) :
    0 ≤ futureCostFunctional sys η x u := by
  rw [futureCostFunctional_def]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ici fun t _ ↦ ?_)
  have hnn : ∀ {k : ℕ} (v : Fin k → ℝ), 0 ≤ v ⬝ᵥ v := fun v ↦
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  exact add_nonneg (hnn _) (div_nonneg (hnn _) hη)

/-- At an equilibrium `f(0) = 0`, `h(0) = 0`, `0` belongs to `pastEnergySet sys γ 0` and therefore
`pastEnergy sys γ 0 ≤ 0`. -/
theorem pastEnergy_zero_le {n m pOut : ℕ} {sys : ControlAffineSystem n m pOut} (γ : ℝ)
    (hf0 : sys.drift 0 = 0) (hh0 : sys.outputMap 0 = 0) :
    pastEnergy sys γ 0 ≤ 0 := by
  have hmem : (0 : ℝ) ∈ pastEnergySet sys γ 0 :=
    ⟨fun _ ↦ 0, fun _ ↦ 0, isPastTrajectory_zero hf0 hh0, (pastCostFunctional_zero _ hh0).symm⟩
  by_cases hbdd : BddBelow (pastEnergySet sys γ 0)
  · exact csInf_le hbdd hmem
  · simp [pastEnergy_def, Real.sInf_of_not_bddBelow hbdd]

/-- For `1 ≤ γ` at an equilibrium `f(0) = 0`, `h(0) = 0`, `0` is the least element of
`pastEnergySet sys γ 0`. -/
theorem isLeast_pastEnergySet_zero {n m pOut : ℕ} {sys : ControlAffineSystem n m pOut} {γ : ℝ}
    (hγ : 1 ≤ γ) (hf0 : sys.drift 0 = 0) (hh0 : sys.outputMap 0 = 0) :
    IsLeast (pastEnergySet sys γ 0) 0 := by
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ 0, isPastTrajectory_zero hf0 hh0,
    (pastCostFunctional_zero _ hh0).symm⟩, ?_⟩
  rintro J ⟨x, u, -, rfl⟩
  exact pastCostFunctional_nonneg sys (etaOfGamma_nonneg_of_one_le hγ) x u

/-- For `1 ≤ γ` at an equilibrium `f(0) = 0`, `h(0) = 0`, `pastEnergy sys γ 0 = 0`. -/
theorem pastEnergy_zero_eq_zero {n m pOut : ℕ} {sys : ControlAffineSystem n m pOut} {γ : ℝ}
    (hγ : 1 ≤ γ) (hf0 : sys.drift 0 = 0) (hh0 : sys.outputMap 0 = 0) :
    pastEnergy sys γ 0 = 0 :=
  (isLeast_pastEnergySet_zero hγ hf0 hh0).csInf_eq

/-- For `1 < γ` at an equilibrium `f(0) = 0`, `h(0) = 0`, `0` is the least element of
`futureEnergySet sys γ 0` and `futureEnergy sys γ 0 = 0`. -/
theorem futureEnergy_zero_eq_zero_of_one_lt {n m pOut : ℕ} {sys : ControlAffineSystem n m pOut}
    {γ : ℝ} (hγ : 1 < γ) (hf0 : sys.drift 0 = 0) (hh0 : sys.outputMap 0 = 0) :
    futureEnergy sys γ 0 = 0 := by
  rw [futureEnergy_of_one_lt sys hγ 0]
  have hleast : IsLeast (futureEnergySet sys γ 0) 0 := by
    refine ⟨⟨fun _ ↦ 0, fun _ ↦ 0, isFutureTrajectory_zero hf0 hh0,
      (futureCostFunctional_zero _ hh0).symm⟩, ?_⟩
    rintro J ⟨x, u, -, rfl⟩
    exact futureCostFunctional_nonneg sys (etaOfGamma_nonneg_of_one_le hγ.le) x u
  exact hleast.csInf_eq

/-! ### 3. Coordinate Gradient, HJB PDEs, Residuals, and Completion-of-Squares Verification -/

/-- Coordinate gradient `∇E(x) : Fin n → ℝ` of a scalar function `E : (Fin n → ℝ) → ℝ`. -/
noncomputable def coordGrad {n : ℕ} (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ fderiv ℝ E x (Pi.single i 1)

/-- Definitional expansion of `coordGrad`. -/
theorem coordGrad_def {n : ℕ} (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    coordGrad E x = fun i ↦ fderiv ℝ E x (Pi.single i 1) := rfl

@[simp, grind =]
theorem coordGrad_apply {n : ℕ} (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    coordGrad E x i = fderiv ℝ E x (Pi.single i 1) := rfl

/-- Every directional value `fderiv ℝ E x d` equals the dot product `coordGrad E x ⬝ᵥ d`. -/
theorem fderiv_apply_eq_coordGrad_dotProduct {n : ℕ} (E : (Fin n → ℝ) → ℝ) (x d : Fin n → ℝ) :
    fderiv ℝ E x d = coordGrad E x ⬝ᵥ d := by
  have hd : d = ∑ i : Fin n, d i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hd]
  rw [map_sum]
  simp only [dotProduct, coordGrad_apply, map_smul, smul_eq_mul, mul_comm]

/-- Equivalence between `HasFDerivAt` and coordinate gradient representation when `E` is
differentiable at `x`. -/
theorem hasFDerivAt_iff_coordGrad {n : ℕ} {E : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    {L : (Fin n → ℝ) →L[ℝ] ℝ} (hE : DifferentiableAt ℝ E x) :
    HasFDerivAt E L x ↔ ∀ d, L d = coordGrad E x ⬝ᵥ d := by
  constructor
  · intro hL d
    rw [← hL.fderiv]
    exact fderiv_apply_eq_coordGrad_dotProduct E x d
  · intro hL
    have heq : L = fderiv ℝ E x := by
      ext d
      rw [hL d, fderiv_apply_eq_coordGrad_dotProduct]
    rw [heq]
    exact hE.hasFDerivAt

/-- Chain rule along a curve with `HasDerivWithinAt`: if `x` has derivative `v` within `s` at `t`
and `E` is differentiable at `x t`, then `E ∘ x` has derivative `coordGrad E (x t) ⬝ᵥ v` within `s`
at `t`. -/
theorem hasDerivWithinAt_comp_eq_coordGrad_dotProduct {n : ℕ} {E : (Fin n → ℝ) → ℝ}
    {x : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {s : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x v s t) (hE : DifferentiableAt ℝ E (x t)) :
    HasDerivWithinAt (E ∘ x) (coordGrad E (x t) ⬝ᵥ v) s t :=
  (hE.hasFDerivAt.comp_hasDerivWithinAt t hx).congr_deriv
    (fderiv_apply_eq_coordGrad_dotProduct E (x t) v)

/-- Chain rule along a curve with `HasDerivAt`. -/
theorem hasDerivAt_comp_eq_coordGrad_dotProduct {n : ℕ} {E : (Fin n → ℝ) → ℝ}
    {x : ℝ → Fin n → ℝ} {v : Fin n → ℝ} {t : ℝ}
    (hx : HasDerivAt x v t) (hE : DifferentiableAt ℝ E (x t)) :
    HasDerivAt (E ∘ x) (coordGrad E (x t) ⬝ᵥ v) t :=
  (hE.hasFDerivAt.comp_hasDerivAt t hx).congr_deriv
    (fderiv_apply_eq_coordGrad_dotProduct E (x t) v)

private lemma dotProduct_mulVec_symm_fin {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (x y : Fin n → ℝ) : x ⬝ᵥ (P *ᵥ y) = y ⬝ᵥ (P *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← hP.eq, Matrix.vecMul_transpose, dotProduct_comm, hP.eq]

private lemma transpose_mulVec_dotProduct_fin {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (y : Fin m → ℝ) : (Mᵀ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (M *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.transpose_transpose]

private lemma dotProduct_self_nonneg_fin {k : ℕ} (v : Fin k → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Differentiability of a half-quadratic form `z ↦ (1 / 2) * (z ⬝ᵥ (P *ᵥ z))` on `Fin n → ℝ`. -/
theorem differentiable_half_quadForm {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    Differentiable ℝ (fun z : Fin n → ℝ ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (P *ᵥ z))) := by
  have hsum : (fun z : Fin n → ℝ ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (P *ᵥ z))) =
      fun z ↦ (1 / 2 : ℝ) * ∑ i : Fin n, z i * ∑ j : Fin n, P i j * z j := by
    ext z
    simp [dotProduct, Matrix.mulVec]
  rw [hsum]
  fun_prop

/-- Coordinate gradient of `(1 / 2) * (x ⬝ᵥ (P *ᵥ x))` for symmetric `P` equals `P *ᵥ x`. -/
theorem coordGrad_half_quadForm {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm)
    (x : Fin n → ℝ) :
    coordGrad (fun z : Fin n → ℝ ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (P *ᵥ z))) x = P *ᵥ x := by
  let E : (Fin n → ℝ) → ℝ := fun z ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (P *ᵥ z))
  ext i
  let e : Fin n → ℝ := Pi.single i 1
  let γ_curve : ℝ → Fin n → ℝ := fun s ↦ Function.update x i s
  have hγ : HasDerivAt γ_curve e (x i) :=
    hasDerivAt_pi.mpr fun j ↦ by
      by_cases hji : j = i
      · subst hji
        simpa only [γ_curve, e, Function.update_self, Pi.single_eq_same] using hasDerivAt_id' (x j)
      · simpa only [γ_curve, e, Function.update_of_ne hji, Pi.single_eq_of_ne hji] using
          hasDerivAt_const (x i) (x j)
  have hγ0 : γ_curve (x i) = x := Function.update_eq_self i x
  have hd1 : HasDerivAt (E ∘ γ_curve) (fderiv ℝ E x e) (x i) := by
    have h : HasFDerivAt E (fderiv ℝ E x) (γ_curve (x i)) := by
      rw [hγ0]
      exact (differentiable_half_quadForm P x).hasFDerivAt
    exact h.comp_hasDerivAt (x i) hγ
  have hd_quad := Matrix.hasDerivAt_update_quadForm (Pi_mat := fun _ ↦ P) (Pi_i := 0) x i hP
    (hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_const (x i) _)
  have hd2 : HasDerivAt (E ∘ γ_curve) ((P *ᵥ x) i) (x i) := by
    have hmul := hd_quad.const_mul (1 / 2 : ℝ)
    refine hmul.congr_deriv ?_
    simp
  change coordGrad E x i = (P *ᵥ x) i
  rw [coordGrad_apply]
  exact hd1.unique hd2

/-- Past $\mathcal{H}_\infty$ HJB operator
`∇E(x)ᵀ f(x) + (1 / 2) ‖g(x)ᵀ ∇E(x)‖² - (η / 2) ‖h(x)‖²`. -/
noncomputable def pastHJBOp {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (η : ℝ)
    (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  coordGrad E x ⬝ᵥ sys.drift x +
    (1 / 2 : ℝ) * (((sys.inputMap x)ᵀ *ᵥ coordGrad E x) ⬝ᵥ
      ((sys.inputMap x)ᵀ *ᵥ coordGrad E x)) -
    (η / 2) * (sys.outputMap x ⬝ᵥ sys.outputMap x)

/-- Definitional expansion of `pastHJBOp`. -/
theorem pastHJBOp_def {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (η : ℝ)
    (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    pastHJBOp sys η E x =
      coordGrad E x ⬝ᵥ sys.drift x +
        (1 / 2 : ℝ) * (((sys.inputMap x)ᵀ *ᵥ coordGrad E x) ⬝ᵥ
          ((sys.inputMap x)ᵀ *ᵥ coordGrad E x)) -
        (η / 2) * (sys.outputMap x ⬝ᵥ sys.outputMap x) := rfl

/-- Future $\mathcal{H}_\infty$ HJB operator
`∇E(x)ᵀ f(x) - (η / 2) ‖g(x)ᵀ ∇E(x)‖² + (1 / 2) ‖h(x)‖²`. -/
noncomputable def futureHJBOp {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (η : ℝ)
    (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  coordGrad E x ⬝ᵥ sys.drift x -
    (η / 2) * (((sys.inputMap x)ᵀ *ᵥ coordGrad E x) ⬝ᵥ
      ((sys.inputMap x)ᵀ *ᵥ coordGrad E x)) +
    (1 / 2 : ℝ) * (sys.outputMap x ⬝ᵥ sys.outputMap x)

/-- Definitional expansion of `futureHJBOp`. -/
theorem futureHJBOp_def {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (η : ℝ)
    (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    futureHJBOp sys η E x =
      coordGrad E x ⬝ᵥ sys.drift x -
        (η / 2) * (((sys.inputMap x)ᵀ *ᵥ coordGrad E x) ⬝ᵥ
          ((sys.inputMap x)ᵀ *ᵥ coordGrad E x)) +
        (1 / 2 : ℝ) * (sys.outputMap x ⬝ᵥ sys.outputMap x) := rfl

/-- Pointwise absolute HJB residual `|pastHJBOp sys η E x|` for the past energy PDE. -/
noncomputable def pastHJBResidual {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (η : ℝ)
    (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  |pastHJBOp sys η E x|

/-- Definitional expansion of `pastHJBResidual`. -/
theorem pastHJBResidual_def {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (η : ℝ)
    (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    pastHJBResidual sys η E x = |pastHJBOp sys η E x| := rfl

theorem pastHJBResidual_nonneg {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (η : ℝ)
    (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    0 ≤ pastHJBResidual sys η E x := abs_nonneg _

/-- The past HJB residual vanishes at `x` if and only if the past HJB PDE holds at `x`. -/
@[simp, grind =]
theorem pastHJBResidual_eq_zero_iff {n m pOut : ℕ} {sys : ControlAffineSystem n m pOut} {η : ℝ}
    {E : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} :
    pastHJBResidual sys η E x = 0 ↔ pastHJBOp sys η E x = 0 :=
  abs_eq_zero

/-- Pointwise absolute HJB residual `|futureHJBOp sys η E x|` for the future energy PDE. -/
noncomputable def futureHJBResidual {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (η : ℝ)
    (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  |futureHJBOp sys η E x|

/-- Definitional expansion of `futureHJBResidual`. -/
theorem futureHJBResidual_def {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (η : ℝ)
    (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    futureHJBResidual sys η E x = |futureHJBOp sys η E x| := rfl

theorem futureHJBResidual_nonneg {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut) (η : ℝ)
    (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    0 ≤ futureHJBResidual sys η E x := abs_nonneg _

/-- The future HJB residual vanishes at `x` if and only if the future HJB PDE holds at `x`. -/
@[simp, grind =]
theorem futureHJBResidual_eq_zero_iff {n m pOut : ℕ} {sys : ControlAffineSystem n m pOut} {η : ℝ}
    {E : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} :
    futureHJBResidual sys η E x = 0 ↔ futureHJBOp sys η E x = 0 :=
  abs_eq_zero

/-- Optimal feedback control law `u⁻*(x) = g(x)ᵀ ∇E(x)` for the past $\mathcal{H}_\infty$ energy
problem. -/
noncomputable def pastOptimalFeedback {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut)
    (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  (sys.inputMap x)ᵀ *ᵥ coordGrad E x

theorem pastOptimalFeedback_def {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut)
    (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    pastOptimalFeedback sys E x = (sys.inputMap x)ᵀ *ᵥ coordGrad E x := rfl

@[simp, grind =]
theorem pastOptimalFeedback_apply {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut)
    (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (j : Fin m) :
    pastOptimalFeedback sys E x j = ((sys.inputMap x)ᵀ *ᵥ coordGrad E x) j := rfl

/-- Optimal feedback control law `u⁺*(x) = -η • (g(x)ᵀ ∇E(x))` for the future $\mathcal{H}_\infty$
energy problem. -/
noncomputable def futureOptimalFeedback {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut)
    (η : ℝ) (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin m → ℝ :=
  -η • ((sys.inputMap x)ᵀ *ᵥ coordGrad E x)

theorem futureOptimalFeedback_def {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut)
    (η : ℝ) (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    futureOptimalFeedback sys η E x = -η • ((sys.inputMap x)ᵀ *ᵥ coordGrad E x) := rfl

@[simp, grind =]
theorem futureOptimalFeedback_apply {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut)
    (η : ℝ) (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (j : Fin m) :
    futureOptimalFeedback sys η E x j = (-η • ((sys.inputMap x)ᵀ *ᵥ coordGrad E x)) j := rfl

/-- Closed-loop reverse-time past HJB vector field `-f(x) - g(x) g(x)ᵀ ∇E(x)`. -/
noncomputable def pastClosedLoopField {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut)
    (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  -sys.drift x - sys.inputMap x *ᵥ ((sys.inputMap x)ᵀ *ᵥ coordGrad E x)

/-- Definitional expansion of `pastClosedLoopField`. -/
theorem pastClosedLoopField_def {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut)
    (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    pastClosedLoopField sys E x =
      -sys.drift x - sys.inputMap x *ᵥ ((sys.inputMap x)ᵀ *ᵥ coordGrad E x) := rfl

/-- `pastClosedLoopField` equals `-sys.vectorField x (pastOptimalFeedback sys E x)`. -/
theorem pastClosedLoopField_eq_neg_vectorField {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut)
    (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    pastClosedLoopField sys E x = -sys.vectorField x (pastOptimalFeedback sys E x) := by
  rw [pastClosedLoopField_def, ControlAffineSystem.vectorField_apply, pastOptimalFeedback_def,
    neg_add, sub_eq_add_neg]

/-- Closed-loop forward-time future HJB vector field `f(x) - η • (g(x) g(x)ᵀ ∇E(x))`. -/
noncomputable def futureClosedLoopField {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut)
    (η : ℝ) (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  sys.drift x - η • (sys.inputMap x *ᵥ ((sys.inputMap x)ᵀ *ᵥ coordGrad E x))

/-- Definitional expansion of `futureClosedLoopField`. -/
theorem futureClosedLoopField_def {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut)
    (η : ℝ) (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    futureClosedLoopField sys η E x =
      sys.drift x - η • (sys.inputMap x *ᵥ ((sys.inputMap x)ᵀ *ᵥ coordGrad E x)) := rfl

/-- `futureClosedLoopField` equals `sys.vectorField x (futureOptimalFeedback sys η E x)`. -/
theorem futureClosedLoopField_eq_vectorField {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut)
    (η : ℝ) (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    futureClosedLoopField sys η E x = sys.vectorField x (futureOptimalFeedback sys η E x) := by
  rw [futureClosedLoopField_def, ControlAffineSystem.vectorField_apply, futureOptimalFeedback_def,
    neg_smul, Matrix.mulVec_neg, Matrix.mulVec_smul, sub_eq_add_neg]

/-- Pointwise algebraic completion of squares for the past stage cost and `pastHJBOp`. -/
theorem pastStageCost_completion_of_squares {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut)
    (η : ℝ) (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    (1 / 2 : ℝ) * (η * (sys.outputMap x ⬝ᵥ sys.outputMap x) + u ⬝ᵥ u) =
      coordGrad E x ⬝ᵥ sys.vectorField x u - pastHJBOp sys η E x +
        (1 / 2 : ℝ) * ((u - (sys.inputMap x)ᵀ *ᵥ coordGrad E x) ⬝ᵥ
          (u - (sys.inputMap x)ᵀ *ᵥ coordGrad E x)) := by
  set p := coordGrad E x
  set w := (sys.inputMap x)ᵀ *ᵥ p
  have hgw : p ⬝ᵥ (sys.inputMap x *ᵥ u) = w ⬝ᵥ u :=
    (transpose_mulVec_dotProduct_fin (sys.inputMap x) p u).symm
  have hsq : (u - w) ⬝ᵥ (u - w) = u ⬝ᵥ u - 2 * (w ⬝ᵥ u) + w ⬝ᵥ w := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm u w]
    ring
  rw [ControlAffineSystem.vectorField_apply, dotProduct_add, hgw, pastHJBOp_def, hsq]
  dsimp only [p, w]
  ring

/-- Pointwise algebraic completion of squares for the future stage cost and `futureHJBOp` when
`η ≠ 0`. -/
theorem futureStageCost_completion_of_squares {n m pOut : ℕ} (sys : ControlAffineSystem n m pOut)
    {η : ℝ} (hη : η ≠ 0) (E : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) :
    (1 / 2 : ℝ) * ((sys.outputMap x ⬝ᵥ sys.outputMap x) + (u ⬝ᵥ u) / η) =
      futureHJBOp sys η E x - coordGrad E x ⬝ᵥ sys.vectorField x u +
        (1 / (2 * η)) * ((u + η • ((sys.inputMap x)ᵀ *ᵥ coordGrad E x)) ⬝ᵥ
          (u + η • ((sys.inputMap x)ᵀ *ᵥ coordGrad E x))) := by
  set p := coordGrad E x
  set w := (sys.inputMap x)ᵀ *ᵥ p
  have hgw : p ⬝ᵥ (sys.inputMap x *ᵥ u) = w ⬝ᵥ u :=
    (transpose_mulVec_dotProduct_fin (sys.inputMap x) p u).symm
  have hsq : (u + η • w) ⬝ᵥ (u + η • w) = u ⬝ᵥ u + 2 * η * (w ⬝ᵥ u) + η ^ 2 * (w ⬝ᵥ w) := by
    simp [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, dotProduct_comm u w]
    ring
  rw [ControlAffineSystem.vectorField_apply, dotProduct_add, hgw, futureHJBOp_def, hsq]
  dsimp only [p, w]
  field_simp [hη]
  ring

/-- Automatic integrability of a derivative bounded above by an integrable function on `[a, b]`:
if `g` is continuous on `[a, b]`, has derivative `g'` on `(a, b)`, `L` is integrable on `[a, b]`,
and `g' t ≤ L t` on `(a, b)`, then both `L - g'` and `g'` are integrable on `[a, b]`, and
`∫ t in a..b, g' t = g b - g a`. -/
private lemma integrableOn_and_ftc_of_deriv_le {g g' L : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn g (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt g (g' t) t)
    (hLint : IntegrableOn L (Icc a b) volume)
    (hle : ∀ t ∈ Ioo a b, g' t ≤ L t) :
    IntegrableOn (fun t ↦ L t - g' t) (Icc a b) volume ∧
      IntegrableOn g' (Icc a b) volume ∧
      (∫ t in a..b, g' t) = g b - g a := by
  let R : ℝ → ℝ := fun t ↦ L t - g' t
  have hR_nonneg : ∀ t ∈ Ioo a b, 0 ≤ R t := fun t ht ↦ sub_nonneg.mpr (hle t ht)
  have hR_int_oo : IntegrableOn R (Ioo a b) volume := by
    by_cases hlt : a < b
    · have hmeas_g' : AEMeasurable g' (volume.restrict (Ioo a b)) := by
        refine (aemeasurable_derivWithin_Ioi g (volume.restrict (Ioo a b))).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        exact (hderiv t ht).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi t)
      have hL_oo : IntegrableOn L (Ioo a b) volume := hLint.mono_set Ioo_subset_Icc_self
      have hmeas_R : AEStronglyMeasurable R (volume.restrict (Ioo a b)) :=
        hL_oo.aestronglyMeasurable.sub hmeas_g'.aestronglyMeasurable
      suffices hfin : (∫⁻ t in Ioo a b, ‖R t‖₊) ≤
          ENNReal.ofReal ((∫ t in a..b, L t) - (g b - g a)) from
        ⟨hmeas_R, hfin.trans_lt ENNReal.ofReal_lt_top⟩
      by_contra! H
      obtain ⟨f, hfle, hfint, hfgt⟩ := exists_lt_lintegral_simpleFunc_of_lt_lintegral H
      let F : ℝ → ℝ := fun t ↦ (f t : ℝ)
      have hintF_oo : IntegrableOn F (Ioo a b) volume := by
        refine ⟨f.measurable.coe_nnreal_real.aestronglyMeasurable, ?_⟩
        simpa only [F, hasFiniteIntegral_iff_eNorm, NNReal.eNorm_eq] using hfint
      have hintF_cc : IntegrableOn F (Icc a b) volume :=
        (integrableOn_Icc_iff_integrableOn_Ioo).mpr hintF_oo
      have hl_eq : ∫⁻ t in Ioo a b, f t = ENNReal.ofReal (∫ t in Ioo a b, F t) :=
        lintegral_coe_eq_integral (μ := volume.restrict (Ioo a b)) f hintF_oo
      rw [hl_eq] at hfgt
      have hLF : ∀ t ∈ Ioo a b, L t - F t ≥ g' t := fun t ht ↦ by
        have h1 : F t ≤ ‖R t‖ := by exact_mod_cast hfle t
        rw [Real.norm_of_nonneg (hR_nonneg t ht)] at h1
        dsimp only [R] at h1
        linarith
      have hsub_le := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hcont
        (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) (hLint.sub hintF_cc)
        (fun t ht ↦ hLF t ht)
      have hint_sub : (∫ t in a..b, (L t - F t)) = (∫ t in a..b, L t) - ∫ t in a..b, F t :=
        intervalIntegral.integral_sub
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hLint)
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hintF_cc)
      have hF_eq : (∫ t in a..b, F t) = ∫ t in Ioo a b, F t := by
        rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
      change g b - g a ≤ ∫ t in a..b, (L t - F t) at hsub_le
      have hbound : (∫ t in Ioo a b, F t) ≤ (∫ t in a..b, L t) - (g b - g a) := by
        linarith
      exact lt_irrefl _ (hfgt.trans_le (ENNReal.ofReal_le_ofReal hbound))
    · have hab_eq : Ioo a b = ∅ := Ioo_eq_empty hlt
      simp [hab_eq]
  have hR_int : IntegrableOn R (Icc a b) volume :=
    (integrableOn_Icc_iff_integrableOn_Ioo).mpr hR_int_oo
  have hg'_int : IntegrableOn g' (Icc a b) volume := by
    have heq : g' = fun t ↦ L t - R t := funext fun t ↦ by dsimp [R]; ring
    rw [heq]
    exact hLint.sub hR_int
  have hftc : (∫ t in a..b, g' t) = g b - g a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hderiv
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg'_int)
  exact ⟨hR_int, hg'_int, hftc⟩

/-- **Finite-horizon `[a, b]` past HJB completion of squares**: along any curve `(x, u)` on `[a, b]`
satisfying `x' = f(x) + g(x) u` within `s ⊇ [a, b]` and any differentiable `E` solving
`pastHJBOp sys η E = 0`, the feedback residual is integrable on `[a, b]` and the stage-cost integral
equals `E(x(b)) - E(x(a))` plus half the squared feedback-residual integral. -/
theorem intervalIntegral_pastCost_eq_of_pastHJBOp_eq_zero {n m pOut : ℕ}
    {sys : ControlAffineSystem n m pOut} {η : ℝ} {E : (Fin n → ℝ) → ℝ}
    (hEdiff : Differentiable ℝ E) (hHJB : ∀ z, pastHJBOp sys η E z = 0)
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {s : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ s)
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (sys.vectorField (x t) (u t)) s t)
    (hu_int : IntegrableOn (fun t ↦ u t ⬝ᵥ u t) (Icc a b) volume)
    (hy_int : IntegrableOn (fun t ↦ sys.outputMap (x t) ⬝ᵥ sys.outputMap (x t)) (Icc a b) volume) :
    IntegrableOn (fun t ↦ (u t - (sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t)) ⬝ᵥ
      (u t - (sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t))) (Icc a b) volume ∧
      (1 / 2 : ℝ) * (∫ t in a..b,
        (η * (sys.outputMap (x t) ⬝ᵥ sys.outputMap (x t)) + u t ⬝ᵥ u t)) =
      E (x b) - E (x a) +
        (1 / 2 : ℝ) * ∫ t in a..b,
          (u t - (sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t)) ⬝ᵥ
            (u t - (sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t)) := by
  let S : ℝ → ℝ := fun t ↦ η * (sys.outputMap (x t) ⬝ᵥ sys.outputMap (x t)) + u t ⬝ᵥ u t
  let Q : ℝ → ℝ := fun t ↦
    (u t - (sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t)) ⬝ᵥ
      (u t - (sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t))
  let g' : ℝ → ℝ := fun t ↦ coordGrad E (x t) ⬝ᵥ sys.vectorField (x t) (u t)
  have hS_int : IntegrableOn S (Icc a b) volume := (hy_int.const_mul η).add hu_int
  have hL_int : IntegrableOn (fun t ↦ (1 / 2 : ℝ) * S t) (Icc a b) volume :=
    hS_int.const_mul (1 / 2 : ℝ)
  have hpt : ∀ t, (1 / 2 : ℝ) * S t - g' t = (1 / 2 : ℝ) * Q t := fun t ↦ by
    have hcs := pastStageCost_completion_of_squares sys η E (x t) (u t)
    rw [hHJB (x t), sub_zero] at hcs
    dsimp only [S, Q, g']
    linarith
  have hdEx : ∀ t ∈ Icc a b, HasDerivWithinAt (E ∘ x) (g' t) s t := fun t ht ↦
    hasDerivWithinAt_comp_eq_coordGrad_dotProduct (hx t ht) (hEdiff (x t))
  have hcontEx : ContinuousOn (E ∘ x) (Icc a b) := fun t ht ↦
    ((hdEx t ht).mono hsub).continuousWithinAt
  have hd_oo : ∀ t ∈ Ioo a b, HasDerivAt (E ∘ x) (g' t) t := fun t ht ↦
    ((hdEx t ⟨ht.1.le, ht.2.le⟩).mono hsub).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hle : ∀ t ∈ Ioo a b, g' t ≤ (1 / 2 : ℝ) * S t := fun t _ ↦ by
    have hnn : 0 ≤ (1 / 2 : ℝ) * Q t := mul_nonneg (by positivity) (dotProduct_self_nonneg_fin _)
    linarith [hpt t]
  obtain ⟨hR_int, hg'_int, hftc⟩ :=
    integrableOn_and_ftc_of_deriv_le hab hcontEx hd_oo hL_int hle
  have hQ_int : IntegrableOn Q (Icc a b) volume := by
    have heq : Q = fun t ↦ (2 : ℝ) * ((1 / 2 : ℝ) * S t - g' t) := funext fun t ↦ by
      rw [hpt t]; ring
    rw [heq]
    exact hR_int.const_mul 2
  refine ⟨hQ_int, ?_⟩
  have hS_iv : IntervalIntegrable S volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hS_int
  have hQ_iv : IntervalIntegrable Q volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hQ_int
  have hg'_iv : IntervalIntegrable g' volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg'_int
  have heq_fn : (fun t ↦ (1 / 2 : ℝ) * S t) = fun t ↦ g' t + (1 / 2 : ℝ) * Q t :=
    funext fun t ↦ by linarith [hpt t]
  have hint_eq : ∫ t in a..b, ((1 / 2 : ℝ) * S t) =
      (∫ t in a..b, g' t) + ∫ t in a..b, ((1 / 2 : ℝ) * Q t) := by
    rw [heq_fn]
    exact intervalIntegral.integral_add hg'_iv (hQ_iv.const_mul (1 / 2 : ℝ))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc] at hint_eq
  simpa only [Function.comp_apply] using hint_eq

/-- **Improper `(-∞, 0]` past HJB completion of squares (Scherpen Theorem 5.2, past case)**:
if `E` is differentiable with `E(0) = 0` and solves `pastHJBOp sys (etaOfGamma γ) E = 0`, then for
every admissible past trajectory `(x, u)` reaching `x₀`, the feedback residual is integrable on
`(-∞, 0]` and `pastCostFunctional sys (etaOfGamma γ) x u` equals `E(x₀)` plus half the squared
feedback-residual integral. -/
theorem pastCostFunctional_eq_add_residual {n m pOut : ℕ}
    {sys : ControlAffineSystem n m pOut} {γ : ℝ} {E : (Fin n → ℝ) → ℝ}
    (hEdiff : Differentiable ℝ E) (hE0 : E 0 = 0)
    (hHJB : ∀ z, pastHJBOp sys (etaOfGamma γ) E z = 0)
    {x₀ : Fin n → ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (htraj : IsPastTrajectory sys x₀ x u) :
    IntegrableOn (fun t ↦ (u t - (sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t)) ⬝ᵥ
      (u t - (sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t))) (Iic 0) volume ∧
      pastCostFunctional sys (etaOfGamma γ) x u =
        E x₀ + (1 / 2 : ℝ) * ∫ t in Iic (0 : ℝ),
          (u t - (sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t)) ⬝ᵥ
            (u t - (sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t)) := by
  obtain ⟨hx0, hx_bot, hx_deriv, hu_int, hy_int⟩ := htraj
  set η := etaOfGamma γ
  let S : ℝ → ℝ := fun t ↦ η * (sys.outputMap (x t) ⬝ᵥ sys.outputMap (x t)) + u t ⬝ᵥ u t
  let Q : ℝ → ℝ := fun t ↦
    (u t - (sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t)) ⬝ᵥ
      (u t - (sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t))
  have hS_int : IntegrableOn S (Iic 0) volume := (hy_int.const_mul η).add hu_int
  have hEx_bot : Tendsto (fun a : ℝ ↦ E (x a)) atBot (𝓝 0) := by
    have hcomp : Tendsto (fun a : ℝ ↦ E (x a)) atBot (𝓝 (E 0)) :=
      (hEdiff.continuous.tendsto 0).comp hx_bot
    simpa [hE0] using hcomp
  have hS_lim : Tendsto (fun a ↦ ∫ t in a..(0 : ℝ), S t) atBot (𝓝 (∫ t in Iic (0 : ℝ), S t)) :=
    intervalIntegral_tendsto_integral_Iic 0 hS_int tendsto_id
  have hfin : ∀ a ≤ (0 : ℝ), IntegrableOn Q (Icc a 0) volume ∧
      (1 / 2 : ℝ) * (∫ t in a..(0 : ℝ), S t) =
        E x₀ - E (x a) + (1 / 2 : ℝ) * ∫ t in a..(0 : ℝ), Q t := fun a ha ↦ by
    have h := intervalIntegral_pastCost_eq_of_pastHJBOp_eq_zero hEdiff hHJB ha
      Icc_subset_Iic_self (fun t ht ↦ hx_deriv t ht.2)
      (hu_int.mono_set Icc_subset_Iic_self) (hy_int.mono_set Icc_subset_Iic_self)
    rwa [hx0] at h
  have hQ_lim : Tendsto (fun a : ℝ ↦ ∫ t in a..(0 : ℝ), Q t) atBot
      (𝓝 ((2 : ℝ) * ((1 / 2 : ℝ) * (∫ t in Iic (0 : ℝ), S t) - E x₀))) := by
    have hbase : Tendsto (fun a : ℝ ↦
        (2 : ℝ) * ((1 / 2 : ℝ) * (∫ t in a..(0 : ℝ), S t) - (E x₀ - E (x a)))) atBot
        (𝓝 ((2 : ℝ) * ((1 / 2 : ℝ) * (∫ t in Iic (0 : ℝ), S t) - (E x₀ - 0)))) :=
      ((hS_lim.const_mul (1 / 2 : ℝ)).sub (tendsto_const_nhds.sub hEx_bot)).const_mul 2
    rw [sub_zero] at hbase
    refine hbase.congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with a ha
    have hid := (hfin a ha).2
    linarith
  have hQ_int : IntegrableOn Q (Iic 0) volume := by
    refine integrableOn_Iic_of_intervalIntegral_norm_tendsto
      ((2 : ℝ) * ((1 / 2 : ℝ) * (∫ t in Iic (0 : ℝ), S t) - E x₀)) 0
      (fun a ↦ ?_) tendsto_id ?_
    · change IntegrableOn Q (Ioc a 0) volume
      by_cases ha : a ≤ 0
      · exact (hfin a ha).1.mono_set Ioc_subset_Icc_self
      · rw [Ioc_eq_empty (not_le.mp ha).not_gt]
        exact integrableOn_empty
    · refine hQ_lim.congr' ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with a ha
      change ∫ t in a..0, Q t = ∫ t in a..0, ‖Q t‖
      rw [intervalIntegral.integral_of_le ha, intervalIntegral.integral_of_le ha]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      exact (Real.norm_of_nonneg (dotProduct_self_nonneg_fin _)).symm
  have hQ_lim2 : Tendsto (fun a : ℝ ↦ ∫ t in a..(0 : ℝ), Q t) atBot
      (𝓝 (∫ t in Iic (0 : ℝ), Q t)) :=
    intervalIntegral_tendsto_integral_Iic 0 hQ_int tendsto_id
  have hQ_val : (∫ t in Iic (0 : ℝ), Q t) =
      (2 : ℝ) * ((1 / 2 : ℝ) * (∫ t in Iic (0 : ℝ), S t) - E x₀) :=
    tendsto_nhds_unique hQ_lim2 hQ_lim
  refine ⟨hQ_int, ?_⟩
  rw [pastCostFunctional_def]
  change (1 / 2 : ℝ) * (∫ t in Iic (0 : ℝ), S t) = E x₀ + (1 / 2 : ℝ) * ∫ t in Iic (0 : ℝ), Q t
  linarith

/-- Any smooth past HJB solution with `E(0) = 0` lower-bounds `pastCostFunctional` along every
admissible past trajectory. -/
theorem le_pastCostFunctional_of_pastHJBOp_eq_zero {n m pOut : ℕ}
    {sys : ControlAffineSystem n m pOut} {γ : ℝ} {E : (Fin n → ℝ) → ℝ}
    (hEdiff : Differentiable ℝ E) (hE0 : E 0 = 0)
    (hHJB : ∀ z, pastHJBOp sys (etaOfGamma γ) E z = 0)
    {x₀ : Fin n → ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (htraj : IsPastTrajectory sys x₀ x u) :
    E x₀ ≤ pastCostFunctional sys (etaOfGamma γ) x u := by
  rw [(pastCostFunctional_eq_add_residual hEdiff hE0 hHJB htraj).2]
  have hnn : 0 ≤ ∫ t in Iic (0 : ℝ),
      (u t - (sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t)) ⬝ᵥ
        (u t - (sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t)) :=
    setIntegral_nonneg measurableSet_Iic fun _ _ ↦ dotProduct_self_nonneg_fin _
  linarith

/-- **Scherpen Theorem 5.2 (past energy verification)**: if `E` is differentiable with `E(0) = 0`,
solves `pastHJBOp sys (etaOfGamma γ) E = 0`, and there exists an admissible past trajectory `x*`
generated by the optimal feedback `u*(t) = g(x*(t))ᵀ ∇E(x*(t))`, then `pastEnergy sys γ x₀ = E x₀`.
-/
theorem pastEnergy_eq_of_pastHJBOp_eq_zero {n m pOut : ℕ}
    {sys : ControlAffineSystem n m pOut} {γ : ℝ} {E : (Fin n → ℝ) → ℝ}
    (hEdiff : Differentiable ℝ E) (hE0 : E 0 = 0)
    (hHJB : ∀ z, pastHJBOp sys (etaOfGamma γ) E z = 0)
    {x₀ : Fin n → ℝ} {xStar : ℝ → Fin n → ℝ}
    (hStar : IsPastTrajectory sys x₀ xStar (fun t ↦ pastOptimalFeedback sys E (xStar t))) :
    pastEnergy sys γ x₀ = E x₀ := by
  have hleast : IsLeast (pastEnergySet sys γ x₀) (E x₀) := by
    refine ⟨⟨xStar, fun t ↦ pastOptimalFeedback sys E (xStar t), hStar, ?_⟩, ?_⟩
    · have hid := (pastCostFunctional_eq_add_residual hEdiff hE0 hHJB hStar).2
      simp [pastOptimalFeedback_def] at hid
      exact hid.symm
    · rintro J ⟨x, u, htraj, rfl⟩
      exact le_pastCostFunctional_of_pastHJBOp_eq_zero hEdiff hE0 hHJB htraj
  exact hleast.csInf_eq

/-- **Finite-horizon `[a, b]` future HJB completion of squares**: along any curve `(x, u)` on
`[a, b]` satisfying `x' = f(x) + g(x) u` within `s ⊇ [a, b]` and any differentiable `E` solving
`futureHJBOp sys η E = 0` with `η ≠ 0`, the feedback residual is integrable on `[a, b]` and the
stage-cost integral equals `E(x(a)) - E(x(b))` plus `(1 / (2 * η))` times the squared
feedback-residual integral. -/
theorem intervalIntegral_futureCost_eq_of_futureHJBOp_eq_zero {n m pOut : ℕ}
    {sys : ControlAffineSystem n m pOut} {η : ℝ} (hη : η ≠ 0) {E : (Fin n → ℝ) → ℝ}
    (hEdiff : Differentiable ℝ E) (hHJB : ∀ z, futureHJBOp sys η E z = 0)
    {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ} {s : Set ℝ} {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ s)
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (sys.vectorField (x t) (u t)) s t)
    (hu_int : IntegrableOn (fun t ↦ u t ⬝ᵥ u t) (Icc a b) volume)
    (hy_int : IntegrableOn (fun t ↦ sys.outputMap (x t) ⬝ᵥ sys.outputMap (x t)) (Icc a b) volume) :
    IntegrableOn (fun t ↦ (u t + η • ((sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t))) ⬝ᵥ
      (u t + η • ((sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t)))) (Icc a b) volume ∧
      (1 / 2 : ℝ) * (∫ t in a..b,
        ((sys.outputMap (x t) ⬝ᵥ sys.outputMap (x t)) + (u t ⬝ᵥ u t) / η)) =
      E (x a) - E (x b) +
        (1 / (2 * η)) * ∫ t in a..b,
          (u t + η • ((sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t))) ⬝ᵥ
            (u t + η • ((sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t))) := by
  let S : ℝ → ℝ := fun t ↦ (sys.outputMap (x t) ⬝ᵥ sys.outputMap (x t)) + (u t ⬝ᵥ u t) / η
  let Q : ℝ → ℝ := fun t ↦
    (u t + η • ((sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t))) ⬝ᵥ
      (u t + η • ((sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t)))
  let g' : ℝ → ℝ := fun t ↦ coordGrad E (x t) ⬝ᵥ sys.vectorField (x t) (u t)
  have hS_int : IntegrableOn S (Icc a b) volume := hy_int.add (hu_int.div_const η)
  have hpt : ∀ t, (1 / 2 : ℝ) * S t + g' t = (1 / (2 * η)) * Q t := fun t ↦ by
    have hcs := futureStageCost_completion_of_squares sys hη E (x t) (u t)
    rw [hHJB (x t), zero_sub] at hcs
    dsimp only [S, Q, g']
    linarith
  have hdEx : ∀ t ∈ Icc a b, HasDerivWithinAt (E ∘ x) (g' t) s t := fun t ht ↦
    hasDerivWithinAt_comp_eq_coordGrad_dotProduct (hx t ht) (hEdiff (x t))
  have hcontEx : ContinuousOn (E ∘ x) (Icc a b) := fun t ht ↦
    ((hdEx t ht).mono hsub).continuousWithinAt
  have hd_oo : ∀ t ∈ Ioo a b, HasDerivAt (E ∘ x) (g' t) t := fun t ht ↦
    ((hdEx t ⟨ht.1.le, ht.2.le⟩).mono hsub).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hpt_η : ∀ t, η * ((1 / 2 : ℝ) * S t) - (-η * g' t) = (1 / 2 : ℝ) * Q t := fun t ↦ by
    have h1 := congr_arg (η * ·) (hpt t)
    have h2 : η * ((1 / (2 * η)) * Q t) = (1 / 2 : ℝ) * Q t := by field_simp [hη]
    linarith
  have hcont_sc : ContinuousOn (fun t ↦ -η * E (x t)) (Icc a b) :=
    continuousOn_const.mul hcontEx
  have hd_sc : ∀ t ∈ Ioo a b, HasDerivAt (fun τ ↦ -η * E (x τ)) (-η * g' t) t :=
    fun t ht ↦ (hd_oo t ht).const_mul (-η)
  have hL_sc : IntegrableOn (fun t ↦ η * ((1 / 2 : ℝ) * S t)) (Icc a b) volume :=
    (hS_int.const_mul (1 / 2 : ℝ)).const_mul η
  have hle_sc : ∀ t ∈ Ioo a b, -η * g' t ≤ η * ((1 / 2 : ℝ) * S t) := fun t _ ↦ by
    have hnn : 0 ≤ (1 / 2 : ℝ) * Q t := mul_nonneg (by positivity) (dotProduct_self_nonneg_fin _)
    linarith [hpt_η t]
  obtain ⟨hR_int, hg'_sc_int, _⟩ :=
    integrableOn_and_ftc_of_deriv_le hab hcont_sc hd_sc hL_sc hle_sc
  have hQ_int : IntegrableOn Q (Icc a b) volume := by
    have heq : Q = fun t ↦ (2 : ℝ) * (η * ((1 / 2 : ℝ) * S t) - (-η * g' t)) := funext fun t ↦ by
      rw [hpt_η t]; ring
    rw [heq]
    exact hR_int.const_mul 2
  have hg'_int : IntegrableOn g' (Icc a b) volume := by
    have heq : g' = fun t ↦ (-η)⁻¹ * (-η * g' t) := funext fun t ↦ by
      field_simp [hη]
    rw [heq]
    exact hg'_sc_int.const_mul (-η)⁻¹
  have hftc : (∫ t in a..b, g' t) = E (x b) - E (x a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcontEx hd_oo
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg'_int)
  refine ⟨hQ_int, ?_⟩
  have hS_iv : IntervalIntegrable S volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hS_int
  have hQ_iv : IntervalIntegrable Q volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hQ_int
  have hg'_iv : IntervalIntegrable g' volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg'_int
  have heq_fn : (fun t ↦ (1 / 2 : ℝ) * S t) = fun t ↦ -g' t + (1 / (2 * η)) * Q t :=
    funext fun t ↦ by linarith [hpt t]
  have hint_eq : ∫ t in a..b, ((1 / 2 : ℝ) * S t) =
      (∫ t in a..b, -g' t) + ∫ t in a..b, ((1 / (2 * η)) * Q t) := by
    rw [heq_fn]
    exact intervalIntegral.integral_add hg'_iv.neg (hQ_iv.const_mul (1 / (2 * η)))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, hftc] at hint_eq
  change (1 / 2 : ℝ) * ∫ t in a..b, S t = E (x a) - E (x b) + (1 / (2 * η)) * ∫ t in a..b, Q t
  linarith

/-- **Improper `[0, ∞)` future HJB completion of squares (Scherpen Theorem 5.2, future case)**:
for `γ > 0` with `γ ≠ 1`, if `E` is differentiable with `E(0) = 0` and solves
`futureHJBOp sys (etaOfGamma γ) E = 0`, then along every admissible future trajectory `(x, u)`
starting at `x₀`, the feedback residual is integrable on `[0, ∞)` and
`futureCostFunctional sys (etaOfGamma γ) x u` equals `E(x₀)` plus `(1 / (2 * etaOfGamma γ))` times
the squared feedback-residual integral. -/
theorem futureCostFunctional_eq_add_residual {n m pOut : ℕ}
    {sys : ControlAffineSystem n m pOut} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≠ 1)
    {E : (Fin n → ℝ) → ℝ} (hEdiff : Differentiable ℝ E) (hE0 : E 0 = 0)
    (hHJB : ∀ z, futureHJBOp sys (etaOfGamma γ) E z = 0)
    {x₀ : Fin n → ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (htraj : IsFutureTrajectory sys x₀ x u) :
    IntegrableOn (fun t ↦
      (u t + etaOfGamma γ • ((sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t))) ⬝ᵥ
        (u t + etaOfGamma γ • ((sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t)))) (Ici 0) volume ∧
      futureCostFunctional sys (etaOfGamma γ) x u =
        E x₀ + (1 / (2 * etaOfGamma γ)) * ∫ t in Ici (0 : ℝ),
          (u t + etaOfGamma γ • ((sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t))) ⬝ᵥ
            (u t + etaOfGamma γ • ((sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t))) := by
  obtain ⟨hx0, hx_top, hx_deriv, hu_int, hy_int⟩ := htraj
  set η := etaOfGamma γ
  have hη : η ≠ 0 := etaOfGamma_ne_zero hγ0 hγ1
  let S : ℝ → ℝ := fun t ↦ (sys.outputMap (x t) ⬝ᵥ sys.outputMap (x t)) + (u t ⬝ᵥ u t) / η
  let Q : ℝ → ℝ := fun t ↦
    (u t + η • ((sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t))) ⬝ᵥ
      (u t + η • ((sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t)))
  have hS_int : IntegrableOn S (Ici 0) volume := hy_int.add (hu_int.div_const η)
  have hS_ioi : IntegrableOn S (Ioi 0) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mp hS_int
  have hEx_top : Tendsto (fun b : ℝ ↦ E (x b)) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun b : ℝ ↦ E (x b)) atTop (𝓝 (E 0)) :=
      (hEdiff.continuous.tendsto 0).comp hx_top
    simpa [hE0] using hcomp
  have hS_lim : Tendsto (fun b ↦ ∫ t in (0 : ℝ)..b, S t) atTop (𝓝 (∫ t in Ioi (0 : ℝ), S t)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hS_ioi tendsto_id
  have hfin : ∀ b ≥ (0 : ℝ), IntegrableOn Q (Icc 0 b) volume ∧
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..b, S t) =
        E x₀ - E (x b) + (1 / (2 * η)) * ∫ t in (0 : ℝ)..b, Q t := fun b hb ↦ by
    have h := intervalIntegral_futureCost_eq_of_futureHJBOp_eq_zero hη hEdiff hHJB hb
      Icc_subset_Ici_self (fun t ht ↦ hx_deriv t ht.1)
      (hu_int.mono_set Icc_subset_Ici_self) (hy_int.mono_set Icc_subset_Ici_self)
    rwa [hx0] at h
  have hQ_lim : Tendsto (fun b : ℝ ↦ ∫ t in (0 : ℝ)..b, Q t) atTop
      (𝓝 ((2 * η) * ((1 / 2 : ℝ) * (∫ t in Ioi (0 : ℝ), S t) - E x₀))) := by
    have hbase : Tendsto (fun b : ℝ ↦
        (2 * η) * ((1 / 2 : ℝ) * (∫ t in (0 : ℝ)..b, S t) - (E x₀ - E (x b)))) atTop
        (𝓝 ((2 * η) * ((1 / 2 : ℝ) * (∫ t in Ioi (0 : ℝ), S t) - (E x₀ - 0)))) :=
      ((hS_lim.const_mul (1 / 2 : ℝ)).sub (tendsto_const_nhds.sub hEx_top)).const_mul (2 * η)
    rw [sub_zero] at hbase
    refine hbase.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
    have hid := congr_arg ((2 * η) * ·) (hfin b hb).2
    have hmul : (2 * η) * ((1 / (2 * η)) * ∫ t in (0 : ℝ)..b, Q t) = ∫ t in (0 : ℝ)..b, Q t := by
      field_simp [hη]
    linarith
  have hQ_ioi : IntegrableOn Q (Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto
      ((2 * η) * ((1 / 2 : ℝ) * (∫ t in Ioi (0 : ℝ), S t) - E x₀)) 0
      (fun b ↦ ?_) tendsto_id ?_
    · change IntegrableOn Q (Ioc 0 b) volume
      by_cases hb : 0 ≤ b
      · exact (hfin b hb).1.mono_set Ioc_subset_Icc_self
      · rw [Ioc_eq_empty (not_le.mp hb).not_gt]
        exact integrableOn_empty
    · refine hQ_lim.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
      change ∫ t in 0..b, Q t = ∫ t in 0..b, ‖Q t‖
      rw [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hb]
      refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
      exact (Real.norm_of_nonneg (dotProduct_self_nonneg_fin _)).symm
  have hQ_int : IntegrableOn Q (Ici 0) volume :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hQ_ioi
  have hQ_lim2 : Tendsto (fun b : ℝ ↦ ∫ t in (0 : ℝ)..b, Q t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), Q t)) :=
    intervalIntegral_tendsto_integral_Ioi 0 hQ_ioi tendsto_id
  have hQ_val : (∫ t in Ioi (0 : ℝ), Q t) =
      (2 * η) * ((1 / 2 : ℝ) * (∫ t in Ioi (0 : ℝ), S t) - E x₀) :=
    tendsto_nhds_unique hQ_lim2 hQ_lim
  refine ⟨hQ_int, ?_⟩
  rw [futureCostFunctional_def]
  change (1 / 2 : ℝ) * (∫ t in Ici (0 : ℝ), S t) =
    E x₀ + (1 / (2 * η)) * ∫ t in Ici (0 : ℝ), Q t
  rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi, hQ_val]
  field_simp [hη]
  ring

/-- For `1 < γ` (`η > 0`), any smooth future HJB solution with `E(0) = 0` lower-bounds
`futureCostFunctional` along every admissible future trajectory. -/
theorem le_futureCostFunctional_of_one_lt {n m pOut : ℕ}
    {sys : ControlAffineSystem n m pOut} {γ : ℝ} (hγ : 1 < γ)
    {E : (Fin n → ℝ) → ℝ} (hEdiff : Differentiable ℝ E) (hE0 : E 0 = 0)
    (hHJB : ∀ z, futureHJBOp sys (etaOfGamma γ) E z = 0)
    {x₀ : Fin n → ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (htraj : IsFutureTrajectory sys x₀ x u) :
    E x₀ ≤ futureCostFunctional sys (etaOfGamma γ) x u := by
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hη : 0 < etaOfGamma γ := (etaOfGamma_pos_iff hγ0).mpr hγ
  rw [(futureCostFunctional_eq_add_residual hγ0 hγ.ne' hEdiff hE0 hHJB htraj).2]
  have hnn : 0 ≤ ∫ t in Ici (0 : ℝ),
      (u t + etaOfGamma γ • ((sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t))) ⬝ᵥ
        (u t + etaOfGamma γ • ((sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t))) :=
    setIntegral_nonneg measurableSet_Ici fun _ _ ↦ dotProduct_self_nonneg_fin _
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) hnn)

/-- For `0 < γ < 1` (`η < 0`), any smooth future HJB solution with `E(0) = 0` upper-bounds
`futureCostFunctional` along every admissible future trajectory. -/
theorem futureCostFunctional_le_of_lt_one {n m pOut : ℕ}
    {sys : ControlAffineSystem n m pOut} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {E : (Fin n → ℝ) → ℝ} (hEdiff : Differentiable ℝ E) (hE0 : E 0 = 0)
    (hHJB : ∀ z, futureHJBOp sys (etaOfGamma γ) E z = 0)
    {x₀ : Fin n → ℝ} {x : ℝ → Fin n → ℝ} {u : ℝ → Fin m → ℝ}
    (htraj : IsFutureTrajectory sys x₀ x u) :
    futureCostFunctional sys (etaOfGamma γ) x u ≤ E x₀ := by
  have hη : etaOfGamma γ < 0 := (etaOfGamma_neg_iff hγ0).mpr hγ1
  rw [(futureCostFunctional_eq_add_residual hγ0 hγ1.ne hEdiff hE0 hHJB htraj).2]
  have hnn : 0 ≤ ∫ t in Ici (0 : ℝ),
      (u t + etaOfGamma γ • ((sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t))) ⬝ᵥ
        (u t + etaOfGamma γ • ((sys.inputMap (x t))ᵀ *ᵥ coordGrad E (x t))) :=
    setIntegral_nonneg measurableSet_Ici fun _ _ ↦ dotProduct_self_nonneg_fin _
  have hcoeff : 1 / (2 * etaOfGamma γ) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos zero_le_one (by linarith)
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hcoeff hnn)

/-- **Scherpen Theorem 5.2 (future energy verification for `1 < γ`)**: when `1 < γ`, if `E` is
differentiable with `E(0) = 0`, solves `futureHJBOp sys (etaOfGamma γ) E = 0`, and the optimal
feedback `u*(t) = -etaOfGamma γ • (g(x*(t))ᵀ ∇E(x*(t)))` generates an admissible future trajectory,
then `futureEnergy sys γ x₀ = E x₀`. -/
theorem futureEnergy_eq_of_one_lt {n m pOut : ℕ}
    {sys : ControlAffineSystem n m pOut} {γ : ℝ} (hγ : 1 < γ)
    {E : (Fin n → ℝ) → ℝ} (hEdiff : Differentiable ℝ E) (hE0 : E 0 = 0)
    (hHJB : ∀ z, futureHJBOp sys (etaOfGamma γ) E z = 0)
    {x₀ : Fin n → ℝ} {xStar : ℝ → Fin n → ℝ}
    (hStar : IsFutureTrajectory sys x₀ xStar
      (fun t ↦ futureOptimalFeedback sys (etaOfGamma γ) E (xStar t))) :
    futureEnergy sys γ x₀ = E x₀ := by
  rw [futureEnergy_of_one_lt sys hγ x₀]
  have hleast : IsLeast (futureEnergySet sys γ x₀) (E x₀) := by
    refine ⟨⟨xStar, fun t ↦ futureOptimalFeedback sys (etaOfGamma γ) E (xStar t), hStar, ?_⟩, ?_⟩
    · have hid :=
        (futureCostFunctional_eq_add_residual (zero_lt_one.trans hγ) hγ.ne' hEdiff hE0 hHJB hStar).2
      have hzero : (fun t ↦
          (futureOptimalFeedback sys (etaOfGamma γ) E (xStar t) +
            etaOfGamma γ • ((sys.inputMap (xStar t))ᵀ *ᵥ coordGrad E (xStar t))) ⬝ᵥ
          (futureOptimalFeedback sys (etaOfGamma γ) E (xStar t) +
            etaOfGamma γ • ((sys.inputMap (xStar t))ᵀ *ᵥ coordGrad E (xStar t)))) =
          fun _ ↦ 0 := funext fun t ↦ by
        simp [futureOptimalFeedback_def]
      rw [hzero, integral_zero, mul_zero, add_zero] at hid
      exact hid.symm
    · rintro J ⟨x, u, htraj, rfl⟩
      exact le_futureCostFunctional_of_one_lt hγ hEdiff hE0 hHJB htraj
  exact hleast.csInf_eq

/-- **Scherpen Theorem 5.2 (future energy verification for `0 < γ < 1`)**: when `0 < γ < 1`
(`η < 0`), if `E` is differentiable with `E(0) = 0`, solves `futureHJBOp sys (etaOfGamma γ) E = 0`,
and the optimal feedback `u*(t) = -etaOfGamma γ • (g(x*(t))ᵀ ∇E(x*(t)))` generates an admissible
future trajectory, then `futureEnergy sys γ x₀ = E x₀` (attaining the maximum over admissible
controls). -/
theorem futureEnergy_eq_of_lt_one {n m pOut : ℕ}
    {sys : ControlAffineSystem n m pOut} {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {E : (Fin n → ℝ) → ℝ} (hEdiff : Differentiable ℝ E) (hE0 : E 0 = 0)
    (hHJB : ∀ z, futureHJBOp sys (etaOfGamma γ) E z = 0)
    {x₀ : Fin n → ℝ} {xStar : ℝ → Fin n → ℝ}
    (hStar : IsFutureTrajectory sys x₀ xStar
      (fun t ↦ futureOptimalFeedback sys (etaOfGamma γ) E (xStar t))) :
    futureEnergy sys γ x₀ = E x₀ := by
  rw [futureEnergy_of_le_one sys hγ1.le x₀]
  have hgreatest : IsGreatest (futureEnergySet sys γ x₀) (E x₀) := by
    refine ⟨⟨xStar, fun t ↦ futureOptimalFeedback sys (etaOfGamma γ) E (xStar t), hStar, ?_⟩, ?_⟩
    · have hid := (futureCostFunctional_eq_add_residual hγ0 hγ1.ne hEdiff hE0 hHJB hStar).2
      have hzero : (fun t ↦
          (futureOptimalFeedback sys (etaOfGamma γ) E (xStar t) +
            etaOfGamma γ • ((sys.inputMap (xStar t))ᵀ *ᵥ coordGrad E (xStar t))) ⬝ᵥ
          (futureOptimalFeedback sys (etaOfGamma γ) E (xStar t) +
            etaOfGamma γ • ((sys.inputMap (xStar t))ᵀ *ᵥ coordGrad E (xStar t)))) =
          fun _ ↦ 0 := funext fun t ↦ by
        simp [futureOptimalFeedback_def]
      rw [hzero, integral_zero, mul_zero, add_zero] at hid
      exact hid.symm
    · rintro J ⟨x, u, htraj, rfl⟩
      exact futureCostFunctional_le_of_lt_one hγ0 hγ1 hEdiff hE0 hHJB htraj
  exact hgreatest.csSup_eq


end arxiv_2408_08970

end Papers
