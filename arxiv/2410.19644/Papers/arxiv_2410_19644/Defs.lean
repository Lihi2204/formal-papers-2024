module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: El Mahdi Chayti, Nikita Doikov, Martin
   Jaggi, "Improving Stochastic Cubic Newton with Momentum", arXiv:2410.19644,
   https://arxiv.org/abs/2410.19644. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import PaperLib.Probability.Concentration.MatrixChernoff
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Matrix.Hermitian

/-!
# Definitions and Core APIs for Stochastic Cubic Newton with Momentum

Canonical definitions and APIs for Chayti, Doikov, and Jaggi, *Improving Stochastic Cubic Newton
with Momentum* (`arXiv:2410.19644`), stated over `EuclideanSpace ℝ (Fin d)` and
`Matrix (Fin d) (Fin d) ℝ` (`L²` operator norm, Loewner order) under standard Lean axioms.

## Main declarations

* Hessian bridge: `hessianMatrix`, `toEuclideanLin_hessianMatrix`, `toEuclideanCLM_hessianMatrix`,
  `norm_hessianMatrix_sub_eq`, `norm_hessianMatrix_sub_le_of_hasLipschitzHessian`,
  `isSymm_hessianMatrix_of_hasLipschitzHessian`, `le_inner_toEuclideanLin_of_le_lambdaMin`,
  `le_lambdaMin_of_forall_le_inner`, `le_lambdaMin_iff_forall_le_inner`,
  `norm_toEuclideanLin_apply_le`, `abs_inner_toEuclideanLin_le`, `sub_norm_le_lambdaMin`.
* Cubic models & stationarity: `cubicModel`, `IsCubicStep`, `IsCompositeCubicStep`,
  `accuracyMeasure`, `accuracyMeasure_le_iff_isSecondOrderStationary`.
* Taylor remainders & momentum: `gradTaylorRem`, `hessDiff`, `transportPoint`,
  `IsITGradMomentum`, `IsHBHessMomentum`, `IsSOMGradMomentum`, `IsHBGradMomentum`,
  `IsMVRGradMomentum`.
* Parameter conditions & schedules: `scnmCondition`, `scnmCondition_of_bounds`,
  `scnmCondition_damped_le_zero`, `scnmAlpha`, `scnmBeta`, `scnmCondition_of_scnmParams`,
  `hessDimFactor`, `hessEffCubeVar`.

## Source correspondence

From `arXiv:2410.19644`:
* Section 2 & Appendix B (`\eqref{xx+}`): `cubicModel`, `IsCubicStep`, `accuracyMeasure`.
* Sections 2.2, 3.1 & Appendices C.2, D–F (`\eqref{Gradmom}`, `\eqref{Hmom}`, `\eqref{SOM}`,
  `\eqref{HB}`, `\eqref{MVR}`): `gradTaylorRem`, `hessDiff`, `transportPoint`, momentum rules.
* Section 3.1 & Appendix C.3 (`\eqref{Condition}`, `\eqref{condition1}`, `\eqref{ChoiceOfParams}`):
  `scnmCondition`, `scnmAlpha`, `scnmBeta`, `hessDimFactor`, `hessEffCubeVar`.
* Appendix C.4 (`\eqref{xx+cv}`): `IsCompositeCubicStep`.

## Formalization Notes

See `README.md#formalization-notes`. In particular, `accuracyMeasure f c x ≤ ε ^ (3 / 2)` is
equivalent to `TauCeti.IsSecondOrderStationary f c ε x`, i.e., `λ_min(∇²f(x)) ≥ -√(c ε)`.
-/

public section

noncomputable section

/-- Compatibility alias preserving `TauCeti.HasLipschitzHessian` after `PaperLib` relocation to
`PaperLib.Optimization.HasLipschitzHessian`. -/
abbrev _root_.TauCeti.HasLipschitzHessian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (ρ : ℝ) (f : E → ℝ) : Prop :=
  PaperLib.Optimization.HasLipschitzHessian ρ f

/-- Compatibility alias preserving `TauCeti.IsSecondOrderStationary` after `PaperLib` relocation to
`PaperLib.Optimization.IsSecondOrderStationary`. -/
abbrev _root_.TauCeti.IsSecondOrderStationary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (ρ ε : ℝ) (x : E) : Prop :=
  PaperLib.Optimization.IsSecondOrderStationary f ρ ε x

namespace Papers.arxiv_2410_19644

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Hessian Matrix Bridge on `EuclideanSpace ℝ (Fin d)` -/

section HessianBridge
variable {d : ℕ}

section HessianDef
variable (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))

/-- Matrix representation of `TauCeti.hessianOperator f x` in the standard basis of `ℝ^d`. -/
def hessianMatrix : Matrix (Fin d) (Fin d) ℝ :=
  (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin d) (n := Fin d)).symm
    (TauCeti.hessianOperator f x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
theorem hessianMatrix_def :
    hessianMatrix f x =
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin d) (n := Fin d)).symm
        (TauCeti.hessianOperator f x :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by rfl
@[simp] theorem toEuclideanLin_hessianMatrix :
    (hessianMatrix f x).toEuclideanLin =
      (TauCeti.hessianOperator f x :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := by
  rw [hessianMatrix_def]
  exact (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin d) (n := Fin d)).apply_symm_apply _
@[simp] theorem toEuclideanCLM_hessianMatrix :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (hessianMatrix f x) = TauCeti.hessianOperator f x := by
  ext1 v; exact DFunLike.congr_fun (toEuclideanLin_hessianMatrix f x) v

/-- `L²` operator norm of `hessianMatrix` differences equals that of `TauCeti.hessianOperator`. -/
theorem norm_hessianMatrix_sub_eq (y : EuclideanSpace ℝ (Fin d)) :
    ‖hessianMatrix f x - hessianMatrix f y‖ =
      ‖TauCeti.hessianOperator f x - TauCeti.hessianOperator f y‖ := by
  rw [Matrix.cstar_norm_def, map_sub, toEuclideanCLM_hessianMatrix, toEuclideanCLM_hessianMatrix]
end HessianDef

/-- An `L`-Lipschitz Hessian yields an `L`-Lipschitz `hessianMatrix` in the `L²` operator norm. -/
theorem norm_hessianMatrix_sub_le_of_hasLipschitzHessian {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : TauCeti.HasLipschitzHessian L f)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ‖hessianMatrix f x - hessianMatrix f y‖ ≤ L * ‖x - y‖ := by
  rw [norm_hessianMatrix_sub_eq]; exact hf.lipschitz_hessian x y

/-- Every function with a Lipschitz Hessian has a symmetric Hessian matrix at every point. -/
theorem isSymm_hessianMatrix_of_hasLipschitzHessian {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : TauCeti.HasLipschitzHessian L f)
    (x : EuclideanSpace ℝ (Fin d)) : (hessianMatrix f x).IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm, ← Matrix.isSymmetric_toEuclideanLin_iff,
    toEuclideanLin_hessianMatrix]
  exact hf.isSymmetric_hessian x

private lemma inner_toEuclideanLin_eq_dotProduct (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ⟪A.toEuclideanLin v, v⟫_ℝ = WithLp.ofLp v ⬝ᵥ A *ᵥ WithLp.ofLp v := by
  rw [real_inner_comm]; exact Matrix.inner_toEuclideanCLM A v v

private lemma dotProduct_self_eq_norm_sq (v : EuclideanSpace ℝ (Fin d)) :
    WithLp.ofLp v ⬝ᵥ WithLp.ofLp v = ‖v‖ ^ 2 := by
  have h := real_inner_self_eq_norm_sq v
  rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h

/-- Lower Rayleigh-quotient bound by `Matrix.lambdaMin` for any real symmetric matrix (including
`d = 0`). -/
theorem le_inner_toEuclideanLin_of_le_lambdaMin {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (v : EuclideanSpace ℝ (Fin d)) :
    A.lambdaMin * ‖v‖ ^ 2 ≤ ⟪A.toEuclideanLin v, v⟫_ℝ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hv : v = 0 := Subsingleton.elim v 0; simp [hv]
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hle : A.lambdaMin • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ A :=
      (hA.le_lambdaMin_iff_smul_one_le A.lambdaMin).mp le_rfl
    have hq := (Matrix.le_iff.mp hle).re_dotProduct_nonneg (WithLp.ofLp v)
    simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hq
    rwa [← inner_toEuclideanLin_eq_dotProduct, dotProduct_self_eq_norm_sq] at hq

/-- Characterization of `t ≤ A.lambdaMin` via uniform Rayleigh-quotient lower bounds on positive
dimension `0 < d`. -/
theorem le_lambdaMin_of_forall_le_inner (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) {t : ℝ}
    (ht : ∀ v : EuclideanSpace ℝ (Fin d), t * ‖v‖ ^ 2 ≤ ⟪A.toEuclideanLin v, v⟫_ℝ) :
    t ≤ A.lambdaMin := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [hA.le_lambdaMin_iff_smul_one_le, Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (hA.sub (Matrix.isSymm_one.smul t)), fun x ↦ ?_⟩
  have hv := ht (WithLp.toLp 2 x)
  rw [inner_toEuclideanLin_eq_dotProduct, ← dotProduct_self_eq_norm_sq] at hv
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
  exact hv

/-- Equivalence between `t ≤ A.lambdaMin` and the quadratic-form lower bound on `0 < d`. -/
theorem le_lambdaMin_iff_forall_le_inner (hd : 0 < d) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (t : ℝ) :
    t ≤ A.lambdaMin ↔
      ∀ v : EuclideanSpace ℝ (Fin d), t * ‖v‖ ^ 2 ≤ ⟪A.toEuclideanLin v, v⟫_ℝ :=
  ⟨fun ht v ↦ (mul_le_mul_of_nonneg_right ht (sq_nonneg ‖v‖)).trans
    (le_inner_toEuclideanLin_of_le_lambdaMin hA v), le_lambdaMin_of_forall_le_inner hd hA⟩

/-- Operator-norm bound on matrix-vector application in `EuclideanSpace ℝ (Fin d)`. -/
theorem norm_toEuclideanLin_apply_le (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : ‖A.toEuclideanLin v‖ ≤ ‖A‖ * ‖v‖ := by
  rw [Matrix.cstar_norm_def]; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm v

/-- Quadratic-form operator-norm bound `|⟪A v, v⟫| ≤ ‖A‖ * ‖v‖ ^ 2`. -/
theorem abs_inner_toEuclideanLin_le (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) : |⟪A.toEuclideanLin v, v⟫_ℝ| ≤ ‖A‖ * ‖v‖ ^ 2 := by
  calc |⟪A.toEuclideanLin v, v⟫_ℝ|
      ≤ ‖A.toEuclideanLin v‖ * ‖v‖ := abs_real_inner_le_norm _ _
    _ ≤ (‖A‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (norm_toEuclideanLin_apply_le A v) (norm_nonneg v)
    _ = ‖A‖ * ‖v‖ ^ 2 := by ring

/-- Weyl lower perturbation bound for the smallest eigenvalue of real symmetric matrices. -/
theorem sub_norm_le_lambdaMin {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    B.lambdaMin - ‖A - B‖ ≤ A.lambdaMin := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [norm_nonneg]
  · refine le_lambdaMin_of_forall_le_inner hd hA fun v ↦ ?_
    have hB_le := le_inner_toEuclideanLin_of_le_lambdaMin hB v
    have hdiff := (abs_le.mp (abs_inner_toEuclideanLin_le (A - B) v)).1
    have hsplit : ⟪A.toEuclideanLin v, v⟫_ℝ =
        ⟪B.toEuclideanLin v, v⟫_ℝ + ⟪(A - B).toEuclideanLin v, v⟫_ℝ := by
      rw [map_sub, LinearMap.sub_apply, inner_sub_left]; ring
    linarith

end HessianBridge

/-! ### 2. Cubic Model, Cubic Newton Steps, and Accuracy Measure -/

section CubicModelDefs
variable {d : ℕ} (M : ℝ) (g : EuclideanSpace ℝ (Fin d)) (H : Matrix (Fin d) (Fin d) ℝ)

/-- Cubic regularized quadratic model `Ω_{M, g, H}(y, x)`:
`⟪g, y - x⟫ + (1 / 2) * ⟪H (y - x), y - x⟫ + (M / 6) * ‖y - x‖ ^ 3`. -/
def cubicModel (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪g, y - x⟫_ℝ + (1 / 2) * ⟪H.toEuclideanLin (y - x), y - x⟫_ℝ + (M / 6) * ‖y - x‖ ^ 3
theorem cubicModel_def (x y : EuclideanSpace ℝ (Fin d)) :
    cubicModel M g H x y =
      ⟪g, y - x⟫_ℝ + (1 / 2) * ⟪H.toEuclideanLin (y - x), y - x⟫_ℝ +
        (M / 6) * ‖y - x‖ ^ 3 := by rfl
@[simp] theorem cubicModel_self (x : EuclideanSpace ℝ (Fin d)) :
    cubicModel M g H x x = 0 := by simp [cubicModel_def]

/-- `xNext` is an unconstrained global minimizer of `cubicModel M g H x`. -/
def IsCubicStep (x xNext : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsMinOn (cubicModel M g H x) Set.univ xNext
theorem isCubicStep_def (x xNext : EuclideanSpace ℝ (Fin d)) :
    IsCubicStep M g H x xNext = IsMinOn (cubicModel M g H x) Set.univ xNext := by rfl
@[simp] theorem isCubicStep_iff (x xNext : EuclideanSpace ℝ (Fin d)) :
    IsCubicStep M g H x xNext ↔ IsMinOn (cubicModel M g H x) Set.univ xNext := by rfl

/-- `xNext` is an unconstrained global minimizer of `y ↦ cubicModel M g H x y + ψ y`. -/
def IsCompositeCubicStep (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin d)) : Prop :=
  IsMinOn (fun y ↦ cubicModel M g H x y + ψ y) Set.univ xNext
theorem isCompositeCubicStep_def (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin d)) :
    IsCompositeCubicStep M g H ψ x xNext =
      IsMinOn (fun y ↦ cubicModel M g H x y + ψ y) Set.univ xNext := by rfl
@[simp] theorem isCompositeCubicStep_iff (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x xNext : EuclideanSpace ℝ (Fin d)) :
    IsCompositeCubicStep M g H ψ x xNext ↔
      IsMinOn (fun y ↦ cubicModel M g H x y + ψ y) Set.univ xNext := by rfl
end CubicModelDefs

section CubicStepAPI
variable {d : ℕ} {M : ℝ} {g : EuclideanSpace ℝ (Fin d)}
  {H : Matrix (Fin d) (Fin d) ℝ} {x xNext : EuclideanSpace ℝ (Fin d)}

theorem IsCubicStep.le (h : IsCubicStep M g H x xNext) (y : EuclideanSpace ℝ (Fin d)) :
    cubicModel M g H x xNext ≤ cubicModel M g H x y := h (Set.mem_univ y)
theorem IsCubicStep.nonpos (h : IsCubicStep M g H x xNext) : cubicModel M g H x xNext ≤ 0 := by
  simpa only [cubicModel_self] using h.le x
theorem IsCompositeCubicStep.le {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsCompositeCubicStep M g H ψ x xNext) (y : EuclideanSpace ℝ (Fin d)) :
    cubicModel M g H x xNext + ψ xNext ≤ cubicModel M g H x y + ψ y := h (Set.mem_univ y)
theorem IsCompositeCubicStep.le_self {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : IsCompositeCubicStep M g H ψ x xNext) :
    cubicModel M g H x xNext + ψ xNext ≤ ψ x := by
  simpa only [cubicModel_self, zero_add] using h.le x
end CubicStepAPI

section AccuracyMeasure
variable {d : ℕ}

section AccuracyDef
variable (f : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin d))

/-- Nesterov–Polyak second-order stationarity accuracy measure
`μ_c(x) = max (‖∇f(x)‖ ^ (3 / 2)) ((-λ_min(∇²f(x))) ^ 3 / c ^ (3 / 2))`. -/
def accuracyMeasure : ℝ :=
  max (‖gradient f x‖ ^ ((3 : ℝ) / 2))
    ((-(hessianMatrix f x).lambdaMin) ^ (3 : ℕ) / c ^ ((3 : ℝ) / 2))
theorem accuracyMeasure_def :
    accuracyMeasure f c x =
      max (‖gradient f x‖ ^ ((3 : ℝ) / 2))
        ((-(hessianMatrix f x).lambdaMin) ^ (3 : ℕ) / c ^ ((3 : ℝ) / 2)) := by rfl
theorem accuracyMeasure_nonneg : 0 ≤ accuracyMeasure f c x := by
  rw [accuracyMeasure_def]
  exact le_trans (Real.rpow_nonneg (norm_nonneg _) _) (le_max_left _ _)
theorem norm_grad_rpow_le_accuracyMeasure :
    ‖gradient f x‖ ^ ((3 : ℝ) / 2) ≤ accuracyMeasure f c x := le_max_left _ _
theorem neg_lambdaMin_cube_div_le_accuracyMeasure :
    (-(hessianMatrix f x).lambdaMin) ^ (3 : ℕ) / c ^ ((3 : ℝ) / 2) ≤ accuracyMeasure f c x :=
  le_max_right _ _
end AccuracyDef

private lemma sqrt_mul_pow_three {c ε : ℝ} (hc : 0 ≤ c) (hε : 0 ≤ ε) :
    Real.sqrt (c * ε) ^ (3 : ℕ) = ε ^ ((3 : ℝ) / 2) * c ^ ((3 : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (mul_nonneg hc hε)]
  norm_num; rw [Real.mul_rpow hc hε, mul_comm]

/-- On positive dimension `0 < d`, `accuracyMeasure f c x ≤ ε ^ (3 / 2)` is equivalent to the
canonical second-order stationarity predicate `TauCeti.IsSecondOrderStationary f c ε x`. -/
theorem accuracyMeasure_le_iff_isSecondOrderStationary (hd : 0 < d) {L c ε : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : TauCeti.HasLipschitzHessian L f)
    (hc : 0 < c) (hε : 0 ≤ ε) (x : EuclideanSpace ℝ (Fin d)) :
    accuracyMeasure f c x ≤ ε ^ ((3 : ℝ) / 2) ↔ TauCeti.IsSecondOrderStationary f c ε x := by
  rw [accuracyMeasure_def, max_le_iff, TauCeti.IsSecondOrderStationary,
    PaperLib.Optimization.isSecondOrderStationary_iff]
  have hgrad : ‖gradient f x‖ ^ ((3 : ℝ) / 2) ≤ ε ^ ((3 : ℝ) / 2) ↔ ‖gradient f x‖ ≤ ε :=
    Real.rpow_le_rpow_iff (norm_nonneg _) hε (by norm_num)
  have hsymm : (hessianMatrix f x).IsSymm := isSymm_hessianMatrix_of_hasLipschitzHessian hf x
  have hcurv :
      (-(hessianMatrix f x).lambdaMin) ^ (3 : ℕ) / c ^ ((3 : ℝ) / 2) ≤ ε ^ ((3 : ℝ) / 2) ↔
        ∀ v : EuclideanSpace ℝ (Fin d),
          -Real.sqrt (c * ε) * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator f x v, v⟫_ℝ := by
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hc _), ← sqrt_mul_pow_three hc.le hε,
      (by decide : Odd (3 : ℕ)).strictMono_pow.le_iff_le, neg_le,
      le_lambdaMin_iff_forall_le_inner hd hsymm]
    simp only [toEuclideanLin_hessianMatrix, ContinuousLinearMap.coe_coe]
  exact and_congr hgrad hcurv

end AccuracyMeasure

/-! ### 3. Second-Order Taylor Remainder Helpers and Momentum Update Predicates -/

section TaylorHelpers
variable {d : ℕ}

section TaylorDefs
variable (f : EuclideanSpace ℝ (Fin d) → ℝ) (a b : EuclideanSpace ℝ (Fin d))

/-- Second-order gradient Taylor remainder `z(a, b) = ∇f(a) - ∇f(b) - ∇²f(b) (a - b)`. -/
def gradTaylorRem : EuclideanSpace ℝ (Fin d) :=
  gradient f a - gradient f b - (hessianMatrix f b).toEuclideanLin (a - b)
theorem gradTaylorRem_def :
    gradTaylorRem f a b =
      gradient f a - gradient f b - (hessianMatrix f b).toEuclideanLin (a - b) := by rfl
@[simp] theorem gradTaylorRem_self : gradTaylorRem f a a = 0 := by simp [gradTaylorRem_def]

/-- Hessian difference matrix `Z(a, b) = ∇²f(a) - ∇²f(b)`. -/
def hessDiff : Matrix (Fin d) (Fin d) ℝ := hessianMatrix f a - hessianMatrix f b
theorem hessDiff_def : hessDiff f a b = hessianMatrix f a - hessianMatrix f b := by rfl
@[simp] theorem hessDiff_self : hessDiff f a a = 0 := by simp [hessDiff_def]
end TaylorDefs

/-- Quadratic norm bound `‖z(a, b)‖ ≤ (L / 2) * ‖a - b‖ ^ 2` for an `L`-Lipschitz Hessian. -/
theorem norm_gradTaylorRem_le {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (a b : EuclideanSpace ℝ (Fin d)) :
    ‖gradTaylorRem f a b‖ ≤ L / 2 * ‖a - b‖ ^ 2 := by
  rw [gradTaylorRem_def, toEuclideanLin_hessianMatrix]
  exact hf.norm_gradient_sub_sub_hessian_le b a

/-- Linear norm bound `‖Z(a, b)‖ ≤ L * ‖a - b‖` for an `L`-Lipschitz Hessian. -/
theorem norm_hessDiff_le {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : TauCeti.HasLipschitzHessian L f) (a b : EuclideanSpace ℝ (Fin d)) :
    ‖hessDiff f a b‖ ≤ L * ‖a - b‖ := by
  rw [hessDiff_def]; exact norm_hessianMatrix_sub_le_of_hasLipschitzHessian hf a b

section Transport
variable (α : ℝ) (xPrev xCurr : EuclideanSpace ℝ (Fin d))

/-- Implicit-transport extrapolated query point `xCurr + ((1 - α) / α) • (xCurr - xPrev)`. -/
def transportPoint : EuclideanSpace ℝ (Fin d) := xCurr + ((1 - α) / α) • (xCurr - xPrev)
theorem transportPoint_def :
    transportPoint α xPrev xCurr = xCurr + ((1 - α) / α) • (xCurr - xPrev) := by rfl
@[simp] theorem transportPoint_sub_self :
    transportPoint α xPrev xCurr - xCurr = ((1 - α) / α) • (xCurr - xPrev) := by
  rw [transportPoint_def, add_sub_cancel_left]
@[simp] theorem transportPoint_one : transportPoint 1 xPrev xCurr = xCurr := by
  simp [transportPoint_def]

/-- Norm of the displacement from `xCurr` to `transportPoint α xPrev xCurr`. -/
theorem norm_transportPoint_sub_self :
    ‖transportPoint α xPrev xCurr - xCurr‖ = |(1 - α) / α| * ‖xCurr - xPrev‖ := by
  rw [transportPoint_sub_self, norm_smul, Real.norm_eq_abs]
end Transport
end TaylorHelpers

section GradMomentumPredicates
variable {d : ℕ} {Ω : Type*} (α : ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
  (gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))

/-- Implicit Gradient Transport (IT) momentum recursion for stochastic gradient estimators. -/
def IsITGradMomentum : Prop :=
  (∀ ω, g 0 ω = gradOracle 0 (x 0 ω) ω) ∧
    ∀ t ω, g (t + 1) ω =
      (1 - α) • g t ω + α • gradOracle (t + 1) (transportPoint α (x t ω) (x (t + 1) ω)) ω
theorem isITGradMomentum_def :
    IsITGradMomentum α x g gradOracle =
      ((∀ ω, g 0 ω = gradOracle 0 (x 0 ω) ω) ∧
        ∀ t ω, g (t + 1) ω = (1 - α) • g t ω +
          α • gradOracle (t + 1) (transportPoint α (x t ω) (x (t + 1) ω)) ω) := by rfl
@[simp] theorem isITGradMomentum_iff :
    IsITGradMomentum α x g gradOracle ↔
      (∀ ω, g 0 ω = gradOracle 0 (x 0 ω) ω) ∧
        ∀ t ω, g (t + 1) ω = (1 - α) • g t ω +
          α • gradOracle (t + 1) (transportPoint α (x t ω) (x (t + 1) ω)) ω := by rfl

/-- Heavy-Ball (HB) exponential-moving-average recursion for stochastic gradient estimators. -/
def IsHBGradMomentum : Prop :=
  (∀ ω, g 0 ω = gradOracle 0 (x 0 ω) ω) ∧
    ∀ t ω, g (t + 1) ω = (1 - α) • g t ω + α • gradOracle (t + 1) (x (t + 1) ω) ω
theorem isHBGradMomentum_def :
    IsHBGradMomentum α x g gradOracle =
      ((∀ ω, g 0 ω = gradOracle 0 (x 0 ω) ω) ∧
        ∀ t ω, g (t + 1) ω = (1 - α) • g t ω + α • gradOracle (t + 1) (x (t + 1) ω) ω) := by rfl
@[simp] theorem isHBGradMomentum_iff :
    IsHBGradMomentum α x g gradOracle ↔
      (∀ ω, g 0 ω = gradOracle 0 (x 0 ω) ω) ∧
        ∀ t ω, g (t + 1) ω = (1 - α) • g t ω + α • gradOracle (t + 1) (x (t + 1) ω) ω := by rfl

/-- Momentum-based Variance Reduction (MVR) recursion for stochastic gradient estimators. -/
def IsMVRGradMomentum : Prop :=
  (∀ ω, g 0 ω = gradOracle 0 (x 0 ω) ω) ∧
    ∀ t ω, g (t + 1) ω =
      (1 - α) • (g t ω + gradOracle (t + 1) (x (t + 1) ω) ω - gradOracle (t + 1) (x t ω) ω) +
        α • gradOracle (t + 1) (x (t + 1) ω) ω
theorem isMVRGradMomentum_def :
    IsMVRGradMomentum α x g gradOracle =
      ((∀ ω, g 0 ω = gradOracle 0 (x 0 ω) ω) ∧
        ∀ t ω, g (t + 1) ω =
          (1 - α) • (g t ω + gradOracle (t + 1) (x (t + 1) ω) ω - gradOracle (t + 1) (x t ω) ω) +
            α • gradOracle (t + 1) (x (t + 1) ω) ω) := by rfl
@[simp] theorem isMVRGradMomentum_iff :
    IsMVRGradMomentum α x g gradOracle ↔
      (∀ ω, g 0 ω = gradOracle 0 (x 0 ω) ω) ∧
        ∀ t ω, g (t + 1) ω =
          (1 - α) • (g t ω + gradOracle (t + 1) (x (t + 1) ω) ω - gradOracle (t + 1) (x t ω) ω) +
            α • gradOracle (t + 1) (x (t + 1) ω) ω := by rfl
end GradMomentumPredicates

section HBHessMomentum
variable {d : ℕ} {Ω : Type*} (β : ℝ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
  (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
  (hessOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → Matrix (Fin d) (Fin d) ℝ)

/-- Heavy-Ball (HB) exponential-moving-average recursion for stochastic Hessian estimators. -/
def IsHBHessMomentum : Prop :=
  (∀ ω, H 0 ω = hessOracle 0 (x 0 ω) ω) ∧
    ∀ t ω, H (t + 1) ω = (1 - β) • H t ω + β • hessOracle (t + 1) (x (t + 1) ω) ω
theorem isHBHessMomentum_def :
    IsHBHessMomentum β x H hessOracle =
      ((∀ ω, H 0 ω = hessOracle 0 (x 0 ω) ω) ∧
        ∀ t ω, H (t + 1) ω = (1 - β) • H t ω + β • hessOracle (t + 1) (x (t + 1) ω) ω) := by rfl
@[simp] theorem isHBHessMomentum_iff :
    IsHBHessMomentum β x H hessOracle ↔
      (∀ ω, H 0 ω = hessOracle 0 (x 0 ω) ω) ∧
        ∀ t ω, H (t + 1) ω = (1 - β) • H t ω + β • hessOracle (t + 1) (x (t + 1) ω) ω := by rfl
end HBHessMomentum

section SOMGradMomentum
variable {d : ℕ} {Ω : Type*} (α : ℝ) (x g : ℕ → Ω → EuclideanSpace ℝ (Fin d))
  (H : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ)
  (gradOracle : ℕ → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))

/-- Second-Order Momentum (SOM) recursion for stochastic gradient estimators using `H`. -/
def IsSOMGradMomentum : Prop :=
  (∀ ω, g 0 ω = gradOracle 0 (x 0 ω) ω) ∧
    ∀ t ω, g (t + 1) ω =
      (1 - α) • (g t ω + (H (t + 1) ω).toEuclideanLin (x (t + 1) ω - x t ω)) +
        α • gradOracle (t + 1) (x (t + 1) ω) ω
theorem isSOMGradMomentum_def :
    IsSOMGradMomentum α x g H gradOracle =
      ((∀ ω, g 0 ω = gradOracle 0 (x 0 ω) ω) ∧
        ∀ t ω, g (t + 1) ω =
          (1 - α) • (g t ω + (H (t + 1) ω).toEuclideanLin (x (t + 1) ω - x t ω)) +
            α • gradOracle (t + 1) (x (t + 1) ω) ω) := by rfl
@[simp] theorem isSOMGradMomentum_iff :
    IsSOMGradMomentum α x g H gradOracle ↔
      (∀ ω, g 0 ω = gradOracle 0 (x 0 ω) ω) ∧
        ∀ t ω, g (t + 1) ω =
          (1 - α) • (g t ω + (H (t + 1) ω).toEuclideanLin (x (t + 1) ω - x t ω)) +
            α • gradOracle (t + 1) (x (t + 1) ω) ω := by rfl
end SOMGradMomentum

/-! ### 4. Parameter Conditions and Hyperparameter Choices -/

section Parameters

section ConditionDef
variable (L M α β : ℝ)

/-- Step-norm cancellation condition ensuring `M ^ (3 / 2) / 72` absorbs the gradient and Hessian
momentum iterate-bias coefficients. -/
def scnmCondition : Prop :=
  4 * Real.sqrt 3 * L ^ ((3 : ℝ) / 2) / α ^ (3 : ℕ) +
      (73 / M ^ ((3 : ℝ) / 2)) * (9 * L ^ (3 : ℕ) / β ^ (3 : ℕ)) - M ^ ((3 : ℝ) / 2) / 72 ≤ 0
theorem scnmCondition_def :
    scnmCondition L M α β =
      (4 * Real.sqrt 3 * L ^ ((3 : ℝ) / 2) / α ^ (3 : ℕ) +
          (73 / M ^ ((3 : ℝ) / 2)) * (9 * L ^ (3 : ℕ) / β ^ (3 : ℕ)) -
          M ^ ((3 : ℝ) / 2) / 72 ≤ 0) := by rfl
@[simp] theorem scnmCondition_iff :
    scnmCondition L M α β ↔
      4 * Real.sqrt 3 * L ^ ((3 : ℝ) / 2) / α ^ (3 : ℕ) +
          (73 / M ^ ((3 : ℝ) / 2)) * (9 * L ^ (3 : ℕ) / β ^ (3 : ℕ)) -
          M ^ ((3 : ℝ) / 2) / 72 ≤ 0 := by rfl
end ConditionDef

/-- Sufficient lower bounds `α ≥ 10 √(L / M)` and `β ≥ 46 (L / M)` guarantee
`scnmCondition L M α β`. -/
theorem scnmCondition_of_bounds {L M α β : ℝ} (hL : 0 ≤ L) (hM : 0 < M) (hα : 0 < α)
    (hβ : 0 < β) (hα_lb : 10 * Real.sqrt (L / M) ≤ α) (hβ_lb : 46 * (L / M) ≤ β) :
    scnmCondition L M α β := by
  rw [scnmCondition_iff]
  have hMpow : 0 < M ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hM _
  have hα_cube : 1000 * L ^ ((3 : ℝ) / 2) ≤ M ^ ((3 : ℝ) / 2) * α ^ (3 : ℕ) := by
    have h1 := pow_le_pow_left₀ (by positivity) hα_lb 3
    have h2 : Real.sqrt (L / M) ^ (3 : ℕ) = L ^ ((3 : ℝ) / 2) / M ^ ((3 : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hL hM.le)]
      norm_num; exact Real.div_rpow hL hM.le _
    rw [mul_pow, h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 hMpow.le
    rw [← mul_assoc, mul_comm (M ^ ((3 : ℝ) / 2)), mul_assoc,
      mul_div_cancel₀ _ hMpow.ne'] at h3; linarith
  have hβ_cube : 46 ^ (3 : ℕ) * L ^ (3 : ℕ) ≤ M ^ (3 : ℕ) * β ^ (3 : ℕ) := by
    have h1 := pow_le_pow_left₀ (by positivity) hβ_lb 3
    rw [mul_pow, div_pow] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 (pow_pos hM 3).le
    rw [← mul_assoc, mul_comm (M ^ (3 : ℕ)), mul_assoc,
      mul_div_cancel₀ _ (pow_pos hM 3).ne'] at h3; exact h3
  have hterm1 : 4 * Real.sqrt 3 * L ^ ((3 : ℝ) / 2) / α ^ (3 : ℕ) ≤
      (4 * Real.sqrt 3 / 1000) * M ^ ((3 : ℝ) / 2) := by
    rw [div_le_iff₀ (pow_pos hα 3)]
    have := mul_le_mul_of_nonneg_left hα_cube (show 0 ≤ 4 * Real.sqrt 3 / 1000 by positivity)
    linarith
  have hM3 : M ^ ((3 : ℝ) / 2) * M ^ ((3 : ℝ) / 2) = M ^ (3 : ℕ) := by
    rw [← Real.rpow_add hM]; norm_num
  have hinner : 9 * L ^ (3 : ℕ) / β ^ (3 : ℕ) ≤ (9 / 46 ^ (3 : ℕ)) * M ^ (3 : ℕ) := by
    rw [div_le_iff₀ (pow_pos hβ 3)]
    have := mul_le_mul_of_nonneg_left hβ_cube (show 0 ≤ 9 / (46 : ℝ) ^ (3 : ℕ) by positivity)
    linarith
  have hterm2 : (73 / M ^ ((3 : ℝ) / 2)) * (9 * L ^ (3 : ℕ) / β ^ (3 : ℕ)) ≤
      (73 * 9 / 46 ^ (3 : ℕ)) * M ^ ((3 : ℝ) / 2) := by
    have := mul_le_mul_of_nonneg_left hinner (show 0 ≤ 73 / M ^ ((3 : ℝ) / 2) by positivity)
    have heq : (73 / M ^ ((3 : ℝ) / 2)) * ((9 / 46 ^ (3 : ℕ)) * M ^ (3 : ℕ)) =
        (73 * 9 / 46 ^ (3 : ℕ)) * M ^ ((3 : ℝ) / 2) := by rw [← hM3]; field_simp [hMpow.ne']
    linarith
  have hsqrt3 : Real.sqrt 3 ≤ 7 / 4 := Real.sqrt_le_iff.mpr (by norm_num)
  have hsum := mul_le_mul_of_nonneg_right
    (show 4 * Real.sqrt 3 / 1000 + 73 * 9 / 46 ^ (3 : ℕ) ≤ 1 / 72 by linarith) hMpow.le
  linarith

/-- The damped iterate-bias cancellation inequality (retaining `(1 - α) ^ (3 / 2)` and `1 - β`)
follows from `scnmCondition L M α β` whenever `0 < α ≤ 1` and `0 < β`. -/
theorem scnmCondition_damped_le_zero {L M α β : ℝ} (hL : 0 ≤ L) (hM : 0 < M)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hβ0 : 0 < β) (hcond : scnmCondition L M α β) :
    4 * Real.sqrt 3 * (1 - α) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / α ^ (3 : ℕ) +
        (73 / M ^ ((3 : ℝ) / 2)) * (9 * (1 - β) * L ^ (3 : ℕ) / β ^ (3 : ℕ)) -
        M ^ ((3 : ℝ) / 2) / 72 ≤ 0 := by
  have h1α : (1 - α) ^ ((3 : ℝ) / 2) ≤ 1 :=
    Real.rpow_le_one (sub_nonneg.mpr hα1) (by linarith) (by norm_num)
  have hterm1 : 4 * Real.sqrt 3 * (1 - α) ^ ((3 : ℝ) / 2) * L ^ ((3 : ℝ) / 2) / α ^ (3 : ℕ) ≤
      4 * Real.sqrt 3 * L ^ ((3 : ℝ) / 2) / α ^ (3 : ℕ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) h1α) (Real.rpow_nonneg hL _))
      (pow_nonneg hα0.le 3)
  have hterm2 : (73 / M ^ ((3 : ℝ) / 2)) * (9 * (1 - β) * L ^ (3 : ℕ) / β ^ (3 : ℕ)) ≤
      (73 / M ^ ((3 : ℝ) / 2)) * (9 * L ^ (3 : ℕ) / β ^ (3 : ℕ)) := by
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (pow_nonneg hβ0.le 3))
      (div_nonneg (by norm_num) (Real.rpow_nonneg hM.le _))
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hL 3)
  rw [scnmCondition_iff] at hcond; linarith

private lemma rpow_div_nat_rpow_le_one {a p q : ℝ} {T : ℕ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hT : 1 ≤ T) : a ^ p / (T : ℝ) ^ q ≤ 1 := by
  have hden : (1 : ℝ) ≤ (T : ℝ) ^ q := Real.one_le_rpow (Nat.one_le_cast.mpr hT) hq
  exact (div_le_one (lt_of_lt_of_le zero_lt_one hden)).mpr
    ((Real.rpow_le_one ha0 ha1 hp).trans hden)

section AlphaBetaDefs
variable (a_g a_h L M : ℝ) (T : ℕ)

/-- Default gradient momentum parameter `α = max (a_g ^ (6 / 7) / T ^ (4 / 7)) (10 √(L / M))`. -/
def scnmAlpha : ℝ :=
  max (a_g ^ ((6 : ℝ) / 7) / (T : ℝ) ^ ((4 : ℝ) / 7)) (10 * Real.sqrt (L / M))
theorem scnmAlpha_def :
    scnmAlpha a_g L M T =
      max (a_g ^ ((6 : ℝ) / 7) / (T : ℝ) ^ ((4 : ℝ) / 7)) (10 * Real.sqrt (L / M)) := by rfl
theorem ten_mul_sqrt_le_scnmAlpha : 10 * Real.sqrt (L / M) ≤ scnmAlpha a_g L M T :=
  le_max_right _ _
theorem rpow_div_le_scnmAlpha :
    a_g ^ ((6 : ℝ) / 7) / (T : ℝ) ^ ((4 : ℝ) / 7) ≤ scnmAlpha a_g L M T := le_max_left _ _
theorem scnmAlpha_nonneg : 0 ≤ scnmAlpha a_g L M T :=
  le_trans (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (ten_mul_sqrt_le_scnmAlpha a_g L M T)

/-- Default Hessian momentum parameter `β = max (a_h ^ (6 / 5) / T ^ (2 / 5)) (46 (L / M))`. -/
def scnmBeta : ℝ :=
  max (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5)) (46 * (L / M))
theorem scnmBeta_def :
    scnmBeta a_h L M T =
      max (a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5)) (46 * (L / M)) := by rfl
theorem fortysix_mul_div_le_scnmBeta : 46 * (L / M) ≤ scnmBeta a_h L M T := le_max_right _ _
theorem rpow_div_le_scnmBeta :
    a_h ^ ((6 : ℝ) / 5) / (T : ℝ) ^ ((2 : ℝ) / 5) ≤ scnmBeta a_h L M T := le_max_left _ _
end AlphaBetaDefs

/-- `scnmAlpha` is strictly positive whenever `0 < L` and `0 < M`. -/
theorem scnmAlpha_pos {a_g L M : ℝ} {T : ℕ} (hL : 0 < L) (hM : 0 < M) :
    0 < scnmAlpha a_g L M T :=
  lt_of_lt_of_le (mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos hL hM)))
    (ten_mul_sqrt_le_scnmAlpha a_g L M T)

/-- Upper bound `scnmAlpha ≤ 1` when `M ≥ 100 L`, `a_g ∈ [0, 1]`, and `1 ≤ T`. -/
theorem scnmAlpha_le_one {a_g L M : ℝ} {T : ℕ} (hM : 0 < M) (hML : 100 * L ≤ M)
    (ha0 : 0 ≤ a_g) (ha1 : a_g ≤ 1) (hT : 1 ≤ T) : scnmAlpha a_g L M T ≤ 1 := by
  rw [scnmAlpha_def, max_le_iff]
  refine ⟨rpow_div_nat_rpow_le_one ha0 ha1 (by norm_num) (by norm_num) hT, ?_⟩
  have := Real.sqrt_le_iff.mpr ⟨by norm_num, (div_le_iff₀ hM).mpr (show L ≤ (1 / 10) ^ 2 * M by
    linarith)⟩
  linarith

/-- `scnmBeta` is strictly positive whenever `0 < L` and `0 < M`. -/
theorem scnmBeta_pos {a_h L M : ℝ} {T : ℕ} (hL : 0 < L) (hM : 0 < M) :
    0 < scnmBeta a_h L M T :=
  lt_of_lt_of_le (mul_pos (by norm_num) (div_pos hL hM)) (fortysix_mul_div_le_scnmBeta a_h L M T)

/-- `scnmBeta` is nonnegative whenever `0 ≤ L` and `0 ≤ M`. -/
theorem scnmBeta_nonneg {a_h L M : ℝ} {T : ℕ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    0 ≤ scnmBeta a_h L M T :=
  le_trans (mul_nonneg (by norm_num) (div_nonneg hL hM)) (fortysix_mul_div_le_scnmBeta a_h L M T)

/-- Upper bound `scnmBeta ≤ 1` when `M ≥ 100 L`, `a_h ∈ [0, 1]`, and `1 ≤ T`. -/
theorem scnmBeta_le_one {a_h L M : ℝ} {T : ℕ} (hM : 0 < M) (hML : 100 * L ≤ M)
    (ha0 : 0 ≤ a_h) (ha1 : a_h ≤ 1) (hT : 1 ≤ T) : scnmBeta a_h L M T ≤ 1 := by
  rw [scnmBeta_def, max_le_iff]
  refine ⟨rpow_div_nat_rpow_le_one ha0 ha1 (by norm_num) (by norm_num) hT, ?_⟩
  have := (div_le_iff₀ hM).mpr (show L ≤ (1 / 100 : ℝ) * M by linarith); linarith

/-- The default parameter pair `(scnmAlpha, scnmBeta)` satisfies `scnmCondition L M α β` for all
`0 < L` and `0 < M`. -/
theorem scnmCondition_of_scnmParams {a_g a_h L M : ℝ} {T : ℕ} (hL : 0 < L) (hM : 0 < M) :
    scnmCondition L M (scnmAlpha a_g L M T) (scnmBeta a_h L M T) :=
  scnmCondition_of_bounds hL.le hM (scnmAlpha_pos hL hM) (scnmBeta_pos hL hM)
    (ten_mul_sqrt_le_scnmAlpha a_g L M T) (fortysix_mul_div_le_scnmBeta a_h L M T)

/-- Dimension factor `r_d = max 3 (2 * log d)` used in third-moment matrix martingale bounds. -/
def hessDimFactor (d : ℕ) : ℝ := max 3 (2 * Real.log (d : ℝ))
theorem hessDimFactor_def (d : ℕ) : hessDimFactor d = max 3 (2 * Real.log (d : ℝ)) := by rfl
theorem three_le_hessDimFactor (d : ℕ) : 3 ≤ hessDimFactor d := le_max_left _ _
theorem two_mul_log_le_hessDimFactor (d : ℕ) : 2 * Real.log (d : ℝ) ≤ hessDimFactor d :=
  le_max_right _ _
theorem hessDimFactor_pos (d : ℕ) : 0 < hessDimFactor d :=
  lt_of_lt_of_le (by norm_num) (three_le_hessDimFactor d)

/-- Effective cubic Hessian variance coefficient
`144 * r_d ^ (3 / 2) * σ_h ^ 3 + 512 * r_d ^ 3 * β ^ (3 / 2) * δ_h ^ 3`. -/
def hessEffCubeVar (d : ℕ) (σ_h δ_h β : ℝ) : ℝ :=
  144 * (hessDimFactor d) ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) +
    512 * (hessDimFactor d) ^ (3 : ℕ) * β ^ ((3 : ℝ) / 2) * δ_h ^ (3 : ℕ)
theorem hessEffCubeVar_def (d : ℕ) (σ_h δ_h β : ℝ) :
    hessEffCubeVar d σ_h δ_h β =
      144 * (hessDimFactor d) ^ ((3 : ℝ) / 2) * σ_h ^ (3 : ℕ) +
        512 * (hessDimFactor d) ^ (3 : ℕ) * β ^ ((3 : ℝ) / 2) * δ_h ^ (3 : ℕ) := by rfl

/-- Nonnegativity of `hessEffCubeVar` for nonnegative noise bounds and momentum parameter. -/
theorem hessEffCubeVar_nonneg {d : ℕ} {σ_h δ_h β : ℝ} (hσ : 0 ≤ σ_h) (hδ : 0 ≤ δ_h)
    (hβ : 0 ≤ β) : 0 ≤ hessEffCubeVar d σ_h δ_h β := by
  rw [hessEffCubeVar_def]; have hr : 0 ≤ hessDimFactor d := (hessDimFactor_pos d).le; positivity

/-- Monotonicity of `hessEffCubeVar` in the Hessian momentum parameter `β`. -/
theorem hessEffCubeVar_mono_beta {d : ℕ} {σ_h δ_h β₁ β₂ : ℝ} (hδ : 0 ≤ δ_h)
    (hβ₁ : 0 ≤ β₁) (hβ : β₁ ≤ β₂) :
    hessEffCubeVar d σ_h δ_h β₁ ≤ hessEffCubeVar d σ_h δ_h β₂ := by
  rw [hessEffCubeVar_def, hessEffCubeVar_def]
  have hr : 0 ≤ hessDimFactor d := (hessDimFactor_pos d).le
  gcongr

end Parameters

end Papers.arxiv_2410_19644
