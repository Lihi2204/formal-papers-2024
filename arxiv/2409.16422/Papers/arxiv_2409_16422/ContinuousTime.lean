module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Shoji, Kenta Suzuki, Leo Kozachkov,
   "Is All Learning (Natural) Gradient Descent?", arXiv:2409.16422 (v1),
   https://arxiv.org/abs/2409.16422. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Continuous-Time Natural Gradient Descent and Canonical Metrics

This module formalizes the continuous-time and windowed-loss foundations of Shoji, Suzuki, and
Kozachkov (*Is All Learning (Natural) Gradient Descent?*, `arXiv:2409.16422v1`), covering
rank-one outer products on Euclidean space, continuous and discrete windowed average losses,
loss decrease and steepest-descent characterization of natural gradient flow, the rank-one plus
orthogonal-subspace metric construction, the Canonical Form Theorem for positive-definite metrics,
the one-parameter metric family, and the extended-state formulation for time-varying losses.

## Main declarations

- **Rank-one outer products**: `rankOneMatrix`, `toEuclideanLin_rankOneMatrix`,
  `inner_toEuclideanLin_rankOneMatrix`, `rankOneMatrix_transpose`, `isSymm_rankOneMatrix_self`,
  `isHermitian_rankOneMatrix_self`, `posSemidef_rankOneMatrix_self`,
  `rankOneMatrix_mul_rankOneMatrix`, `sum_rankOneMatrix_orthonormalBasis`.
- **Windowed average loss**: `continuousAvgLoss`, `hasDerivAt_continuousAvgLoss`,
  `deriv_continuousAvgLoss_neg`, `discreteAvgLoss`, `discreteAvgLoss_succ_sub`,
  `discreteAvgLoss_succ_lt`.
- **Natural gradient flow and steepest descent**: `hasDerivAt_comp_naturalGradient`,
  `deriv_comp_naturalGradient_le`, `deriv_comp_naturalGradient_neg`,
  `steepestDescentDirection`, `inner_self_steepestDescentDirection`,
  `isMinOn_inner_sphere_naturalGradient`, `eq_steepestDescentDirection_of_isMinOn_inner_sphere`,
  `isMinOn_inner_ball_naturalGradient`, `eq_smul_steepestDescentDirection_of_isMinOn_inner_ball`.
- **Canonical metric construction and Canonical Form Theorem**: `metricFromBasis`,
  `isSymm_metricFromBasis`, `isHermitian_metricFromBasis`, `toEuclideanLin_metricFromBasis_self`,
  `posDef_metricFromBasis`, `inv_toEuclideanLin_metricFromBasis_self`,
  `inner_pos_of_posDef_toEuclideanLin_eq`, `not_posDef_of_toEuclideanLin_eq_of_inner_zero`,
  `posDef_on_orthogonal_sub`, `exists_basis_orthogonal_eq_metricFromBasis`.
- **One-parameter metric family**: `oneParamMetric`, `gammaMetric`,
  `exists_orthonormalBasis_orthogonal`, `oneParamMetric_eq_sum_orthonormal`,
  `posDef_oneParamMetric`, `toEuclideanLin_oneParamMetric_self`,
  `inv_toEuclideanLin_oneParamMetric_self`, `toEuclideanLin_oneParamMetric_of_mem_orthogonal`,
  `posDef_gammaMetric`, `toEuclideanLin_gammaMetric_self`, `inv_toEuclideanLin_gammaMetric_self`.
- **Time-varying loss extension**: `extendState`, `extendVelocity`, `hasDerivAt_extendState`,
  `hasDerivAt_timeVaryingLoss`, `exists_posDef_timeVaryingLoss`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.16422v1`), Sections 1 and 2.1:
- Section 1 (`\eqref{eq:learning}` and displays on lines 137–139): `continuousAvgLoss`,
  `hasDerivAt_continuousAvgLoss`, `deriv_continuousAvgLoss_neg`, `discreteAvgLoss`,
  `discreteAvgLoss_succ_sub`, `discreteAvgLoss_succ_lt`.
- Section 1 (`\eqref{eq:natural_gradient_descent}`–`\eqref{eq:gradient_descent}` and Figure 1):
  `hasDerivAt_comp_naturalGradient`, `deriv_comp_naturalGradient_le`,
  `deriv_comp_naturalGradient_neg`, `steepestDescentDirection`,
  `inner_self_steepestDescentDirection`, `isMinOn_inner_sphere_naturalGradient`,
  `eq_steepestDescentDirection_of_isMinOn_inner_sphere`.
- Section 2.1 (`\eqref{eq:metric}` and Canonical Form proof, lines 169–198): `metricFromBasis`,
  `toEuclideanLin_metricFromBasis_self`, `posDef_metricFromBasis`,
  `inv_toEuclideanLin_metricFromBasis_self`, `posDef_on_orthogonal_sub`,
  `exists_basis_orthogonal_eq_metricFromBasis`.
- Section 2.1 (`\eqref{eq:one-parameter-family}` and Appendix `\eqref{eq:M-defn}`):
  `oneParamMetric`, `gammaMetric`, `exists_orthonormalBasis_orthogonal`,
  `oneParamMetric_eq_sum_orthonormal`, `posDef_oneParamMetric`, `posDef_gammaMetric`.
- Section 2.1 (Metric Asymptotics and Time-Varying Loss, lines 248–262):
  `inner_pos_of_posDef_toEuclideanLin_eq`, `not_posDef_of_toEuclideanLin_eq_of_inner_zero`,
  `extendState`, `extendVelocity`, `hasDerivAt_extendState`, `hasDerivAt_timeVaryingLoss`,
  `exists_posDef_timeVaryingLoss`.

## Formalization Notes

None for the results formalized in this module.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2409_16422

/-! ### 1. Rank-One Outer Products on Euclidean Space -/

section RankOne

/-- The rank-one outer product `u vᵀ` of two vectors in `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def rankOneMatrix {D : ℕ} (u v : EuclideanSpace ℝ (Fin D)) :
    Matrix (Fin D) (Fin D) ℝ :=
  Matrix.vecMulVec u.ofLp v.ofLp

/-- Definitional unfolding of `rankOneMatrix`. -/
theorem rankOneMatrix_def {D : ℕ} (u v : EuclideanSpace ℝ (Fin D)) :
    rankOneMatrix u v = Matrix.vecMulVec u.ofLp v.ofLp := rfl

/-- Entrywise formula for `rankOneMatrix`. -/
@[simp, grind =]
theorem rankOneMatrix_apply {D : ℕ} (u v : EuclideanSpace ℝ (Fin D)) (i j : Fin D) :
    rankOneMatrix u v i j = u i * v j := rfl

/-- Action of a rank-one outer product on a Euclidean vector: `(u vᵀ) w = ⟪v, w⟫ u`. -/
@[simp, grind =]
theorem toEuclideanLin_rankOneMatrix {D : ℕ} (u v w : EuclideanSpace ℝ (Fin D)) :
    (rankOneMatrix u v).toEuclideanLin w = ⟪v, w⟫_ℝ • u := by
  apply WithLp.ofLp_injective 2
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, rankOneMatrix_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Bilinear evaluation of a rank-one outer product: `⟪x, (u vᵀ) w⟫ = ⟪x, u⟫ * ⟪v, w⟫`. -/
theorem inner_toEuclideanLin_rankOneMatrix {D : ℕ} (x u v w : EuclideanSpace ℝ (Fin D)) :
    ⟪x, (rankOneMatrix u v).toEuclideanLin w⟫_ℝ = ⟪x, u⟫_ℝ * ⟪v, w⟫_ℝ := by
  rw [toEuclideanLin_rankOneMatrix, inner_smul_right, mul_comm]

/-- Transpose of a rank-one outer product swaps its factors. -/
@[simp, grind =]
theorem rankOneMatrix_transpose {D : ℕ} (u v : EuclideanSpace ℝ (Fin D)) :
    (rankOneMatrix u v)ᵀ = rankOneMatrix v u := by
  ext i j
  simp [mul_comm]

/-- Left scalar multiplication on `rankOneMatrix`. -/
@[simp, grind =]
theorem rankOneMatrix_smul_left {D : ℕ} (c : ℝ) (u v : EuclideanSpace ℝ (Fin D)) :
    rankOneMatrix (c • u) v = c • rankOneMatrix u v := by
  ext i j
  simp [mul_assoc]

/-- Right scalar multiplication on `rankOneMatrix`. -/
@[simp, grind =]
theorem rankOneMatrix_smul_right {D : ℕ} (u : EuclideanSpace ℝ (Fin D)) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    rankOneMatrix u (c • v) = c • rankOneMatrix u v := by
  ext i j
  simp only [rankOneMatrix_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Matrix.smul_apply]
  ring

/-- A symmetric rank-one outer product `u uᵀ` is symmetric. -/
theorem isSymm_rankOneMatrix_self {D : ℕ} (u : EuclideanSpace ℝ (Fin D)) :
    (rankOneMatrix u u).IsSymm :=
  rankOneMatrix_transpose u u

/-- A symmetric rank-one outer product `u uᵀ` is Hermitian. -/
theorem isHermitian_rankOneMatrix_self {D : ℕ} (u : EuclideanSpace ℝ (Fin D)) :
    (rankOneMatrix u u).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_rankOneMatrix_self u)

/-- A symmetric rank-one outer product `u uᵀ` is positive semidefinite. -/
theorem posSemidef_rankOneMatrix_self {D : ℕ} (u : EuclideanSpace ℝ (Fin D)) :
    (rankOneMatrix u u).PosSemidef := by
  simpa [rankOneMatrix] using Matrix.posSemidef_vecMulVec_self_star u.ofLp

/-- Product of two rank-one outer products: `(u₁ v₁ᵀ) (u₂ v₂ᵀ) = ⟪v₁, u₂⟫ (u₁ v₂ᵀ)`. -/
@[simp, grind =]
theorem rankOneMatrix_mul_rankOneMatrix {D : ℕ}
    (u₁ v₁ u₂ v₂ : EuclideanSpace ℝ (Fin D)) :
    rankOneMatrix u₁ v₁ * rankOneMatrix u₂ v₂ = ⟪v₁, u₂⟫_ℝ • rankOneMatrix u₁ v₂ := by
  ext i k
  simp only [Matrix.mul_apply, rankOneMatrix_apply, Matrix.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma toEuclideanLin_one_apply {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    (1 : Matrix (Fin D) (Fin D) ℝ).toEuclideanLin x = x := by
  apply WithLp.ofLp_injective 2
  simp

/-- Resolution of the identity for an orthonormal basis of `EuclideanSpace ℝ (Fin D)`. -/
theorem sum_rankOneMatrix_orthonormalBasis {D : ℕ}
    (b : OrthonormalBasis (Fin D) ℝ (EuclideanSpace ℝ (Fin D))) :
    ∑ i : Fin D, rankOneMatrix (b i) (b i) = 1 := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro w
  simp only [map_sum, LinearMap.sum_apply, toEuclideanLin_rankOneMatrix, toEuclideanLin_one_apply]
  simpa only [OrthonormalBasis.repr_apply_apply] using b.sum_repr w

private lemma isHermitian_of_isSymm {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsSymm) :
    A.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr hA

private lemma isSymm_of_isHermitian {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ} (hA : A.IsHermitian) :
    A.IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp hA

private lemma posDef_iff_inner_toEuclideanLin {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ} :
    M.PosDef ↔
      M.IsHermitian ∧ ∀ x : EuclideanSpace ℝ (Fin D), x ≠ 0 → 0 < ⟪x, M.toEuclideanLin x⟫_ℝ := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine and_congr_right fun _ ↦ ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hx' : x.ofLp ≠ 0 := fun h0 ↦ hx (WithLp.ofLp_injective 2 h0)
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    exact h hx'
  · have hx' : (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin D)) ≠ 0 :=
      fun h0 ↦ hx (congrArg WithLp.ofLp h0)
    have hpos := h _ hx'
    rwa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at hpos

private lemma inner_toEuclideanLin_symm {D : ℕ} {A : Matrix (Fin D) (Fin D) ℝ}
    (hA : A.IsSymm) (x y : EuclideanSpace ℝ (Fin D)) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ⟪A.toEuclideanLin x, y⟫_ℝ := by
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_of_isSymm hA)
  exact (hsym x y).symm

private lemma toEuclideanLin_inv_self {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.PosDef)
    (x : EuclideanSpace ℝ (Fin D)) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin x) = x := by
  have hunit : IsUnit M := hM.isUnit
  have hmul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hunit)
  calc
    M⁻¹.toEuclideanLin (M.toEuclideanLin x) = (M⁻¹ * M).toEuclideanLin x := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
    _ = x := by rw [hmul, toEuclideanLin_one_apply]

private lemma toEuclideanLin_self_inv {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.PosDef)
    (y : EuclideanSpace ℝ (Fin D)) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin y) = y := by
  simpa using Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hM.det_pos.ne' y

private lemma inv_toEuclideanLin_of_posDef_of_eq {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    (hM : M.PosDef) {g y : EuclideanSpace ℝ (Fin D)} (h : M.toEuclideanLin g = y) :
    M⁻¹.toEuclideanLin y = g := by
  rw [← h, toEuclideanLin_inv_self hM]

private lemma inner_toEuclideanLin_matrix {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (x y : EuclideanSpace ℝ (Fin D)) :
    ⟪x, A.toEuclideanLin y⟫_ℝ = ∑ i : Fin D, ∑ j : Fin D, x i * A i j * y j := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end RankOne

/-! ### 2. Windowed and Average Loss Improvement -/

section AverageLoss

/-- Continuous-time windowed average loss over `[t, t + m]`. -/
noncomputable def continuousAvgLoss (L : ℝ → ℝ) (m t : ℝ) : ℝ :=
  m⁻¹ * ∫ s in t..(t + m), L s

/-- Definitional unfolding of `continuousAvgLoss`. -/
theorem continuousAvgLoss_def (L : ℝ → ℝ) (m t : ℝ) :
    continuousAvgLoss L m t = m⁻¹ * ∫ s in t..(t + m), L s := rfl

/-- Fundamental theorem of calculus for the continuous-time windowed average loss. -/
theorem hasDerivAt_continuousAvgLoss {L : ℝ → ℝ} (hL : Continuous L) {m : ℝ} (hm : m ≠ 0)
    (t : ℝ) :
    HasDerivAt (continuousAvgLoss L m) ((L (t + m) - L t) / m) t := by
  have hint : IntervalIntegrable L MeasureTheory.volume t (t + m) :=
    hL.intervalIntegrable t (t + m)
  have hF : HasFDerivAt (fun p : ℝ × ℝ ↦ ∫ s in p.1..p.2, L s)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (L (t + m)) -
        (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (L t)) (t, t + m) :=
    intervalIntegral.integral_hasFDerivAt hint
      (hL.stronglyMeasurableAtFilter _ _) (hL.stronglyMeasurableAtFilter _ _)
      hL.continuousAt hL.continuousAt
  have hg : HasDerivAt (fun s : ℝ ↦ (s, s + m)) (1, 1) t :=
    (hasDerivAt_id t).prodMk ((hasDerivAt_id t).add_const m)
  have hcomp : HasDerivAt (fun s : ℝ ↦ ∫ u in s..(s + m), L u) (L (t + m) - L t) t := by
    have h := hF.comp_hasDerivAt t hg
    have hval :
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (L (t + m)) -
          (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (L t)) (1, 1) = L (t + m) - L t := by
      simp
    rwa [hval] at h
  have hmul : HasDerivAt (continuousAvgLoss L m) (m⁻¹ * (L (t + m) - L t)) t :=
    hcomp.const_mul m⁻¹
  convert hmul using 1
  field_simp

/-- Strict decrease of the continuous-time average loss under windowed improvement `L(t + m) < L(t)`
for `m > 0`. -/
theorem deriv_continuousAvgLoss_neg {L : ℝ → ℝ} (hL : Continuous L) {m t : ℝ} (hm : 0 < m)
    (hdec : L (t + m) < L t) :
    deriv (continuousAvgLoss L m) t < 0 := by
  rw [(hasDerivAt_continuousAvgLoss hL hm.ne' t).deriv]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hdec) hm

/-- Discrete-time windowed average loss over `{t, t + 1, …, t + m - 1}`. -/
noncomputable def discreteAvgLoss (L : ℕ → ℝ) (m t : ℕ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ τ ∈ Finset.range m, L (t + τ)

/-- Definitional unfolding of `discreteAvgLoss`. -/
theorem discreteAvgLoss_def (L : ℕ → ℝ) (m t : ℕ) :
    discreteAvgLoss L m t = (m : ℝ)⁻¹ * ∑ τ ∈ Finset.range m, L (t + τ) := rfl

/-- One-step telescoping difference of the discrete-time windowed average loss. -/
theorem discreteAvgLoss_succ_sub (L : ℕ → ℝ) {m : ℕ} (hm : m ≠ 0) (t : ℕ) :
    discreteAvgLoss L m (t + 1) - discreteAvgLoss L m t = (L (t + m) - L t) / (m : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  simp only [discreteAvgLoss_def, ← mul_sub]
  have hsum :
      (∑ τ ∈ Finset.range (k + 1), L (t + 1 + τ)) - ∑ τ ∈ Finset.range (k + 1), L (t + τ) =
        L (t + (k + 1)) - L t := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hshift :
        ∑ x ∈ Finset.range k, L (t + (x + 1)) = ∑ x ∈ Finset.range k, L (t + 1 + x) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring_nf
    rw [hshift, add_zero]
    have hlast : t + 1 + k = t + (k + 1) := by omega
    rw [hlast]
    ring
  rw [hsum, div_eq_inv_mul]

/-- Strict decrease of the discrete-time average loss under windowed improvement
`L(t + m) < L(t)` for `m > 0`. -/
theorem discreteAvgLoss_succ_lt {L : ℕ → ℝ} {m t : ℕ} (hm : 0 < m)
    (hdec : L (t + m) < L t) :
    discreteAvgLoss L m (t + 1) < discreteAvgLoss L m t := by
  rw [← sub_neg, discreteAvgLoss_succ_sub L hm.ne' t]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hdec) (Nat.cast_pos.mpr hm)

end AverageLoss

/-! ### 3. Natural Gradient Descent Decrease and Steepest Descent -/

section NaturalGradient

/-- Time-derivative of a differentiable loss along a natural gradient trajectory. -/
theorem hasDerivAt_comp_naturalGradient {D : ℕ} {L : EuclideanSpace ℝ (Fin D) → ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin D)} {M : Matrix (Fin D) (Fin D) ℝ} {t : ℝ}
    (hL : HasGradientAt L (gradient L (θ t)) (θ t))
    (hθ : HasDerivAt θ (-(M⁻¹.toEuclideanLin (gradient L (θ t)))) t) :
    HasDerivAt (fun s ↦ L (θ s))
      (-⟪gradient L (θ t), M⁻¹.toEuclideanLin (gradient L (θ t))⟫_ℝ) t := by
  have h := hL.hasFDerivAt.comp_hasDerivAt_of_eq t hθ rfl
  rw [InnerProductSpace.toDual_apply_apply, inner_neg_right] at h
  exact h

/-- Rayleigh-quotient upper bound on the loss rate along natural gradient descent:
`dL/dt ≤ -‖∇L‖² / λ_max(M)`. -/
theorem deriv_comp_naturalGradient_le {D : ℕ} (hD : 1 ≤ D)
    {L : EuclideanSpace ℝ (Fin D) → ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin D)}
    {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.PosDef) {t : ℝ}
    (hL : HasGradientAt L (gradient L (θ t)) (θ t))
    (hθ : HasDerivAt θ (-(M⁻¹.toEuclideanLin (gradient L (θ t)))) t) :
    deriv (fun s ↦ L (θ s)) t ≤
      -(‖gradient L (θ t)‖ ^ 2 /
        (@Matrix.IsHermitian.maxEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M hM.isHermitian)) := by
  rw [(hasDerivAt_comp_naturalGradient hL hθ).deriv]
  have hbound :=
    @Matrix.IsHermitian.minEigenvalue_mul_norm_sq_le_re_inner ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩
      M⁻¹ hM.inv.isHermitian (gradient L (θ t))
  have hminv :
      @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M⁻¹ hM.inv.isHermitian =
        (@Matrix.IsHermitian.maxEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M hM.isHermitian)⁻¹ :=
    @Matrix.PosDef.minEigenvalue_inv ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M hM
  rw [RCLike.re_to_real, hminv, inv_mul_eq_div] at hbound
  exact neg_le_neg hbound

/-- Strict loss decrease along natural gradient descent at any non-stationary point `∇L ≠ 0`. -/
theorem deriv_comp_naturalGradient_neg {D : ℕ} (hD : 1 ≤ D)
    {L : EuclideanSpace ℝ (Fin D) → ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin D)}
    {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.PosDef) {t : ℝ}
    (hL : HasGradientAt L (gradient L (θ t)) (θ t))
    (hθ : HasDerivAt θ (-(M⁻¹.toEuclideanLin (gradient L (θ t)))) t)
    (hg : gradient L (θ t) ≠ 0) :
    deriv (fun s ↦ L (θ s)) t < 0 := by
  have hle := deriv_comp_naturalGradient_le hD hM hL hθ
  have hmin_pos : 0 <
      @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M hM.isHermitian :=
    @Matrix.PosDef.minEigenvalue_pos ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M hM
  have hle_eig :
      @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M hM.isHermitian ≤
        @Matrix.IsHermitian.maxEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M hM.isHermitian :=
    @Matrix.IsHermitian.minEigenvalue_le_maxEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M
      hM.isHermitian
  have hmax_pos : 0 <
      @Matrix.IsHermitian.maxEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M hM.isHermitian :=
    lt_of_lt_of_le hmin_pos hle_eig
  have hgrad_pos : 0 < ‖gradient L (θ t)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  exact lt_of_le_of_lt hle (neg_lt_zero.mpr (div_pos hgrad_pos hmax_pos))

/-- The unit-metric steepest-descent direction `a_* = -M⁻¹ gL / √(gLᵀ M⁻¹ gL)`. -/
noncomputable def steepestDescentDirection {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ)
    (gL : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  -(Real.sqrt ⟪gL, M⁻¹.toEuclideanLin gL⟫_ℝ)⁻¹ • M⁻¹.toEuclideanLin gL

/-- Definitional unfolding of `steepestDescentDirection`. -/
theorem steepestDescentDirection_def {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ)
    (gL : EuclideanSpace ℝ (Fin D)) :
    steepestDescentDirection M gL =
      -(Real.sqrt ⟪gL, M⁻¹.toEuclideanLin gL⟫_ℝ)⁻¹ • M⁻¹.toEuclideanLin gL := rfl

private lemma inner_inv_pos_of_posDef {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.PosDef)
    {gL : EuclideanSpace ℝ (Fin D)} (hg : gL ≠ 0) :
    0 < ⟪gL, M⁻¹.toEuclideanLin gL⟫_ℝ :=
  (posDef_iff_inner_toEuclideanLin.mp hM.inv).2 gL hg

private lemma inner_steepestDescentDirection {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    (hM : M.PosDef) (gL : EuclideanSpace ℝ (Fin D)) :
    ⟪gL, steepestDescentDirection M gL⟫_ℝ = -Real.sqrt ⟪gL, M⁻¹.toEuclideanLin gL⟫_ℝ := by
  by_cases hg : gL = 0
  · subst hg
    simp [steepestDescentDirection]
  · set s := ⟪gL, M⁻¹.toEuclideanLin gL⟫_ℝ
    have hs : 0 < s := inner_inv_pos_of_posDef hM hg
    rw [steepestDescentDirection_def, inner_smul_right, neg_mul]
    congr 1
    change (Real.sqrt s)⁻¹ * s = Real.sqrt s
    calc
      (Real.sqrt s)⁻¹ * s = (Real.sqrt s)⁻¹ * (Real.sqrt s * Real.sqrt s) := by
        rw [Real.mul_self_sqrt hs.le]
      _ = Real.sqrt s := by
        rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hs), one_mul]

/-- The steepest-descent direction has unit length in the Riemannian metric `M`:
`a_*ᵀ M a_* = 1`. -/
theorem inner_self_steepestDescentDirection {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    (hM : M.PosDef) {gL : EuclideanSpace ℝ (Fin D)} (hg : gL ≠ 0) :
    ⟪steepestDescentDirection M gL, M.toEuclideanLin (steepestDescentDirection M gL)⟫_ℝ = 1 := by
  set s := ⟪gL, M⁻¹.toEuclideanLin gL⟫_ℝ
  have hs : 0 < s := inner_inv_pos_of_posDef hM hg
  have hMv : M.toEuclideanLin (M⁻¹.toEuclideanLin gL) = gL := toEuclideanLin_self_inv hM gL
  have hMa : M.toEuclideanLin (steepestDescentDirection M gL) = -(Real.sqrt s)⁻¹ • gL := by
    rw [steepestDescentDirection_def, map_smul, hMv]
  rw [hMa, steepestDescentDirection_def, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  have hcomm : ⟪M⁻¹.toEuclideanLin gL, gL⟫_ℝ = s := real_inner_comm _ _
  rw [hcomm]
  calc
    -(Real.sqrt s)⁻¹ * (-(Real.sqrt s)⁻¹ * s) = ((Real.sqrt s) ^ 2)⁻¹ * s := by ring
    _ = s⁻¹ * s := by rw [Real.sq_sqrt hs.le]
    _ = 1 := inv_mul_cancel₀ hs.ne'

private lemma quadratic_sub_steepestDescentDirection {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    (hM : M.PosDef) {gL : EuclideanSpace ℝ (Fin D)} (hg : gL ≠ 0) (ε : ℝ)
    (a : EuclideanSpace ℝ (Fin D)) :
    ⟪a - ε • steepestDescentDirection M gL,
        M.toEuclideanLin (a - ε • steepestDescentDirection M gL)⟫_ℝ =
      ⟪a, M.toEuclideanLin a⟫_ℝ +
        2 * ε * (Real.sqrt ⟪gL, M⁻¹.toEuclideanLin gL⟫_ℝ)⁻¹ * ⟪gL, a⟫_ℝ + ε ^ 2 := by
  set s := ⟪gL, M⁻¹.toEuclideanLin gL⟫_ℝ
  set a₀ := steepestDescentDirection M gL
  have hMa₀ : M.toEuclideanLin a₀ = -(Real.sqrt s)⁻¹ • gL := by
    rw [show a₀ = steepestDescentDirection M gL from rfl, steepestDescentDirection_def,
      map_smul, toEuclideanLin_self_inv hM gL]
  have ha₀_norm : ⟪a₀, M.toEuclideanLin a₀⟫_ℝ = 1 := inner_self_steepestDescentDirection hM hg
  have hsymm := isSymm_of_isHermitian hM.isHermitian
  have hsym : ⟪a, M.toEuclideanLin (ε • a₀)⟫_ℝ = ⟪ε • a₀, M.toEuclideanLin a⟫_ℝ := by
    rw [inner_toEuclideanLin_symm hsymm a (ε • a₀), real_inner_comm]
  have hcross : ⟪ε • a₀, M.toEuclideanLin a⟫_ℝ = -ε * (Real.sqrt s)⁻¹ * ⟪gL, a⟫_ℝ := by
    rw [inner_toEuclideanLin_symm hsymm (ε • a₀) a, map_smul, hMa₀, smul_smul,
      inner_smul_left, RCLike.conj_to_real]
    ring
  have hquad : ⟪ε • a₀, M.toEuclideanLin (ε • a₀)⟫_ℝ = ε ^ 2 := by
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real, ha₀_norm]
    ring
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym, hcross, hquad]
  ring

/-- The steepest-descent direction minimizes the directional derivative `a ↦ ⟪gL, a⟫` on the
unit ellipsoid `{a | ⟪a, M a⟫ = 1}`. -/
theorem isMinOn_inner_sphere_naturalGradient {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    (hM : M.PosDef) {gL : EuclideanSpace ℝ (Fin D)} (hg : gL ≠ 0) :
    IsMinOn (fun a ↦ ⟪gL, a⟫_ℝ) {a | ⟪a, M.toEuclideanLin a⟫_ℝ = 1}
      (steepestDescentDirection M gL) := by
  intro a ha
  rw [Set.mem_ofPred_eq] at ha
  set s := ⟪gL, M⁻¹.toEuclideanLin gL⟫_ℝ
  have hs : 0 < s := inner_inv_pos_of_posDef hM hg
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hnonneg : 0 ≤ ⟪a - (1 : ℝ) • steepestDescentDirection M gL,
      M.toEuclideanLin (a - (1 : ℝ) • steepestDescentDirection M gL)⟫_ℝ := by
    rcases eq_or_ne (a - (1 : ℝ) • steepestDescentDirection M gL) 0 with h0 | hne
    · rw [h0, map_zero, inner_zero_right]
    · exact le_of_lt ((posDef_iff_inner_toEuclideanLin.mp hM).2 _ hne)
  rw [quadratic_sub_steepestDescentDirection hM hg 1 a, ha] at hnonneg
  have h1 : 0 ≤ 1 + (Real.sqrt s)⁻¹ * ⟪gL, a⟫_ℝ := by linarith
  have h2 : -Real.sqrt s ≤ ⟪gL, a⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left h1 hsqrt.le
    rw [mul_zero, mul_add, mul_one, ← mul_assoc, mul_inv_cancel₀ hsqrt.ne', one_mul] at hmul
    linarith
  simpa [inner_steepestDescentDirection hM gL] using h2

/-- Uniqueness of the unit-ellipsoid steepest-descent direction when `M` is positive definite and
`gL ≠ 0`. -/
theorem eq_steepestDescentDirection_of_isMinOn_inner_sphere {D : ℕ}
    {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.PosDef) {gL : EuclideanSpace ℝ (Fin D)} (hg : gL ≠ 0)
    {a : EuclideanSpace ℝ (Fin D)} (ha : ⟪a, M.toEuclideanLin a⟫_ℝ = 1)
    (hmin : IsMinOn (fun b ↦ ⟪gL, b⟫_ℝ) {b | ⟪b, M.toEuclideanLin b⟫_ℝ = 1} a) :
    a = steepestDescentDirection M gL := by
  set s := ⟪gL, M⁻¹.toEuclideanLin gL⟫_ℝ
  have hs : 0 < s := inner_inv_pos_of_posDef hM hg
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hmem : steepestDescentDirection M gL ∈ {b | ⟪b, M.toEuclideanLin b⟫_ℝ = 1} :=
    inner_self_steepestDescentDirection hM hg
  have hle : ⟪gL, a⟫_ℝ ≤ -Real.sqrt s := by
    simpa [inner_steepestDescentDirection hM gL] using hmin hmem
  have hge : -Real.sqrt s ≤ ⟪gL, a⟫_ℝ := by
    simpa [inner_steepestDescentDirection hM gL] using isMinOn_inner_sphere_naturalGradient hM hg ha
  have heq : ⟪gL, a⟫_ℝ = -Real.sqrt s := le_antisymm hle hge
  have hq : ⟪a - (1 : ℝ) • steepestDescentDirection M gL,
      M.toEuclideanLin (a - (1 : ℝ) • steepestDescentDirection M gL)⟫_ℝ = 0 := by
    rw [quadratic_sub_steepestDescentDirection hM hg 1 a, ha, heq]
    have hinv : (Real.sqrt s)⁻¹ * (-Real.sqrt s) = -1 := by
      rw [mul_neg, inv_mul_cancel₀ hsqrt.ne']
    linarith
  by_contra hne
  have hsub_ne : a - (1 : ℝ) • steepestDescentDirection M gL ≠ 0 := by
    simpa [one_smul, sub_ne_zero] using hne
  exact absurd hq ((posDef_iff_inner_toEuclideanLin.mp hM).2 _ hsub_ne).ne'

/-- The scaled steepest-descent direction `ε • a_*` minimizes `a ↦ ⟪gL, a⟫` on the metric ball
`{a | ⟪a, M a⟫ ≤ ε ^ 2}` for `ε > 0`. -/
theorem isMinOn_inner_ball_naturalGradient {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    (hM : M.PosDef) {gL : EuclideanSpace ℝ (Fin D)} (hg : gL ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    IsMinOn (fun a ↦ ⟪gL, a⟫_ℝ) {a | ⟪a, M.toEuclideanLin a⟫_ℝ ≤ ε ^ 2}
      (ε • steepestDescentDirection M gL) := by
  intro a ha
  rw [Set.mem_ofPred_eq] at ha
  set s := ⟪gL, M⁻¹.toEuclideanLin gL⟫_ℝ
  have hs : 0 < s := inner_inv_pos_of_posDef hM hg
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hnonneg : 0 ≤ ⟪a - ε • steepestDescentDirection M gL,
      M.toEuclideanLin (a - ε • steepestDescentDirection M gL)⟫_ℝ := by
    rcases eq_or_ne (a - ε • steepestDescentDirection M gL) 0 with h0 | hne
    · rw [h0, map_zero, inner_zero_right]
    · exact le_of_lt ((posDef_iff_inner_toEuclideanLin.mp hM).2 _ hne)
  rw [quadratic_sub_steepestDescentDirection hM hg ε a] at hnonneg
  have h1 : 0 ≤ 2 * ε * (ε + (Real.sqrt s)⁻¹ * ⟪gL, a⟫_ℝ) := by linarith
  have h2 : 0 ≤ ε + (Real.sqrt s)⁻¹ * ⟪gL, a⟫_ℝ :=
    nonneg_of_mul_nonneg_right h1 (by positivity)
  have h3 : -(ε * Real.sqrt s) ≤ ⟪gL, a⟫_ℝ := by
    have hmul := mul_le_mul_of_nonneg_left h2 hsqrt.le
    rw [mul_zero, mul_add, ← mul_assoc, mul_inv_cancel₀ hsqrt.ne', one_mul] at hmul
    linarith
  simpa [inner_smul_right, inner_steepestDescentDirection hM gL] using h3

/-- Uniqueness of the metric-ball steepest-descent minimizer `ε • a_*` for `ε > 0`. -/
theorem eq_smul_steepestDescentDirection_of_isMinOn_inner_ball {D : ℕ}
    {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.PosDef) {gL : EuclideanSpace ℝ (Fin D)} (hg : gL ≠ 0)
    {ε : ℝ} (hε : 0 < ε) {a : EuclideanSpace ℝ (Fin D)}
    (ha : ⟪a, M.toEuclideanLin a⟫_ℝ ≤ ε ^ 2)
    (hmin : IsMinOn (fun b ↦ ⟪gL, b⟫_ℝ) {b | ⟪b, M.toEuclideanLin b⟫_ℝ ≤ ε ^ 2} a) :
    a = ε • steepestDescentDirection M gL := by
  set s := ⟪gL, M⁻¹.toEuclideanLin gL⟫_ℝ
  have hs : 0 < s := inner_inv_pos_of_posDef hM hg
  have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hmem : ε • steepestDescentDirection M gL ∈ {b | ⟪b, M.toEuclideanLin b⟫_ℝ ≤ ε ^ 2} := by
    rw [Set.mem_ofPred_eq, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      inner_self_steepestDescentDirection hM hg]
    nlinarith
  have hle : ⟪gL, a⟫_ℝ ≤ -(ε * Real.sqrt s) := by
    simpa [inner_smul_right, inner_steepestDescentDirection hM gL] using hmin hmem
  have hge : -(ε * Real.sqrt s) ≤ ⟪gL, a⟫_ℝ := by
    simpa [inner_smul_right, inner_steepestDescentDirection hM gL] using
      isMinOn_inner_ball_naturalGradient hM hg hε ha
  have heq : ⟪gL, a⟫_ℝ = -(ε * Real.sqrt s) := le_antisymm hle hge
  have hnonneg : 0 ≤ ⟪a - ε • steepestDescentDirection M gL,
      M.toEuclideanLin (a - ε • steepestDescentDirection M gL)⟫_ℝ := by
    rcases eq_or_ne (a - ε • steepestDescentDirection M gL) 0 with h0 | hne
    · rw [h0, map_zero, inner_zero_right]
    · exact le_of_lt ((posDef_iff_inner_toEuclideanLin.mp hM).2 _ hne)
  have hle0 : ⟪a - ε • steepestDescentDirection M gL,
      M.toEuclideanLin (a - ε • steepestDescentDirection M gL)⟫_ℝ ≤ 0 := by
    rw [quadratic_sub_steepestDescentDirection hM hg ε a, heq]
    have hinv : 2 * ε * (Real.sqrt s)⁻¹ * -(ε * Real.sqrt s) = -2 * ε ^ 2 := by
      calc
        2 * ε * (Real.sqrt s)⁻¹ * -(ε * Real.sqrt s) =
            -2 * ε ^ 2 * ((Real.sqrt s)⁻¹ * Real.sqrt s) := by ring
        _ = -2 * ε ^ 2 := by rw [inv_mul_cancel₀ hsqrt.ne', mul_one]
    linarith
  have hq : ⟪a - ε • steepestDescentDirection M gL,
      M.toEuclideanLin (a - ε • steepestDescentDirection M gL)⟫_ℝ = 0 :=
    le_antisymm hle0 hnonneg
  by_contra hne
  exact absurd hq ((posDef_iff_inner_toEuclideanLin.mp hM).2 _ (sub_ne_zero.mpr hne)).ne'

end NaturalGradient

/-! ### 4. Canonical Metric Construction and Canonical Form Theorem -/

section CanonicalForm

/-- Metric constructed from `y`, `g`, and `(D - 1)` vectors `u_i` spanning `g^⊥`:
`M = (yᵀ g)⁻¹ y yᵀ + ∑ᵢ uᵢ uᵢᵀ`. -/
noncomputable def metricFromBasis {D : ℕ} (y g : EuclideanSpace ℝ (Fin D))
    (u : Fin (D - 1) → EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  (⟪y, g⟫_ℝ)⁻¹ • rankOneMatrix y y + ∑ i : Fin (D - 1), rankOneMatrix (u i) (u i)

/-- Definitional unfolding of `metricFromBasis`. -/
theorem metricFromBasis_def {D : ℕ} (y g : EuclideanSpace ℝ (Fin D))
    (u : Fin (D - 1) → EuclideanSpace ℝ (Fin D)) :
    metricFromBasis y g u =
      (⟪y, g⟫_ℝ)⁻¹ • rankOneMatrix y y + ∑ i : Fin (D - 1), rankOneMatrix (u i) (u i) := rfl

/-- The matrix `metricFromBasis y g u` is symmetric for any vectors `y, g, u`. -/
theorem isSymm_metricFromBasis {D : ℕ} (y g : EuclideanSpace ℝ (Fin D))
    (u : Fin (D - 1) → EuclideanSpace ℝ (Fin D)) :
    (metricFromBasis y g u).IsSymm := by
  rw [metricFromBasis_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_sum, rankOneMatrix_transpose]
  simp only [rankOneMatrix_transpose]

/-- The matrix `metricFromBasis y g u` is Hermitian for any vectors `y, g, u`. -/
theorem isHermitian_metricFromBasis {D : ℕ} (y g : EuclideanSpace ℝ (Fin D))
    (u : Fin (D - 1) → EuclideanSpace ℝ (Fin D)) :
    (metricFromBasis y g u).IsHermitian :=
  isHermitian_of_isSymm (isSymm_metricFromBasis y g u)

/-- When `⟪y, g⟫ > 0` and every `uᵢ` is orthogonal to `g`, `metricFromBasis y g u` maps `g`
to `y`. -/
theorem toEuclideanLin_metricFromBasis_self {D : ℕ} {y g : EuclideanSpace ℝ (Fin D)}
    (hyg : 0 < ⟪y, g⟫_ℝ) {u : Fin (D - 1) → EuclideanSpace ℝ (Fin D)}
    (hu : ∀ i, ⟪u i, g⟫_ℝ = 0) :
    (metricFromBasis y g u).toEuclideanLin g = y := by
  simp only [metricFromBasis_def, map_add, map_smul, map_sum, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sum_apply, toEuclideanLin_rankOneMatrix, hu, zero_smul,
    Finset.sum_const_zero, add_zero, smul_smul, inv_mul_cancel₀ hyg.ne', one_smul]

/-- When `⟪y, g⟫ > 0` and `u` spans `g^⊥`, `metricFromBasis y g u` is positive definite. -/
theorem posDef_metricFromBasis {D : ℕ} {y g : EuclideanSpace ℝ (Fin D)}
    (hyg : 0 < ⟪y, g⟫_ℝ) {u : Fin (D - 1) → EuclideanSpace ℝ (Fin D)}
    (hspan : ∀ v, ⟪v, g⟫_ℝ = 0 → v ∈ Submodule.span ℝ (Set.range u)) :
    (metricFromBasis y g u).PosDef := by
  rw [posDef_iff_inner_toEuclideanLin]
  refine ⟨isHermitian_metricFromBasis y g u, fun x hx ↦ ?_⟩
  have hquad : ⟪x, (metricFromBasis y g u).toEuclideanLin x⟫_ℝ =
      (⟪y, g⟫_ℝ)⁻¹ * ⟪x, y⟫_ℝ ^ 2 + ∑ i : Fin (D - 1), ⟪x, u i⟫_ℝ ^ 2 := by
    simp only [metricFromBasis_def, map_add, map_smul, map_sum, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.sum_apply, inner_add_right, inner_smul_right,
      inner_sum, inner_toEuclideanLin_rankOneMatrix]
    congr 1
    · rw [real_inner_comm y x, ← sq]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_comm (u i) x, ← sq]
  rw [hquad]
  have ht1 : 0 ≤ (⟪y, g⟫_ℝ)⁻¹ * ⟪x, y⟫_ℝ ^ 2 :=
    mul_nonneg (inv_nonneg.mpr hyg.le) (sq_nonneg _)
  have ht2 : 0 ≤ ∑ i : Fin (D - 1), ⟪x, u i⟫_ℝ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  refine lt_of_le_of_ne (add_nonneg ht1 ht2) (Ne.symm fun h0 ↦ ?_)
  obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg ht1 ht2).mp h0
  have hxy : ⟪x, y⟫_ℝ = 0 := by
    have hsq : ⟪x, y⟫_ℝ ^ 2 = 0 :=
      (mul_eq_zero.mp h1).resolve_left (inv_ne_zero hyg.ne')
    exact sq_eq_zero_iff.mp hsq
  have hxu : ∀ i, ⟪x, u i⟫_ℝ = 0 := by
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp h2
    exact fun i ↦ sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
  have hx_span : ∀ w ∈ Submodule.span ℝ (Set.range u), ⟪x, w⟫_ℝ = 0 := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨i, rfl⟩
      exact hxu i
    | zero => exact inner_zero_right x
    | add z₁ z₂ _ _ hz₁ hz₂ => rw [inner_add_right, hz₁, hz₂, add_zero]
    | smul c z _ hz => rw [inner_smul_right, hz, mul_zero]
  have hg_ne : g ≠ 0 := by
    rintro rfl
    simp at hyg
  have hg_norm : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg_ne)
  set c := ⟪x, g⟫_ℝ / ‖g‖ ^ 2
  set v := x - c • g
  have hvg : ⟪v, g⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    dsimp [c]
    rw [div_mul_cancel₀ _ hg_norm, sub_self]
  have hxv : ⟪x, v⟫_ℝ = 0 := hx_span v (hspan v hvg)
  have hvv : ⟪v, v⟫_ℝ = 0 := by
    have hgv : ⟪g, v⟫_ℝ = 0 := by rwa [real_inner_comm]
    dsimp [v]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hxv, hgv, mul_zero, sub_zero]
  have hv0 : v = 0 := inner_self_eq_zero.mp hvv
  have hxg_eq : x = c • g := sub_eq_zero.mp hv0
  have hcy : c * ⟪y, g⟫_ℝ = 0 := by
    have h0' : ⟪c • g, y⟫_ℝ = 0 := hxg_eq ▸ hxy
    rwa [inner_smul_left, RCLike.conj_to_real, real_inner_comm] at h0'
  have hc0 : c = 0 := (mul_eq_zero.mp hcy).resolve_right hyg.ne'
  exact hx (by rw [hxg_eq, hc0, zero_smul])

/-- The inverse of `metricFromBasis y g u` maps `y` back to `g`. -/
theorem inv_toEuclideanLin_metricFromBasis_self {D : ℕ} {y g : EuclideanSpace ℝ (Fin D)}
    (hyg : 0 < ⟪y, g⟫_ℝ) {u : Fin (D - 1) → EuclideanSpace ℝ (Fin D)}
    (hu : ∀ i, ⟪u i, g⟫_ℝ = 0)
    (hspan : ∀ v, ⟪v, g⟫_ℝ = 0 → v ∈ Submodule.span ℝ (Set.range u)) :
    (metricFromBasis y g u)⁻¹.toEuclideanLin y = g :=
  inv_toEuclideanLin_of_posDef_of_eq (posDef_metricFromBasis hyg hspan)
    (toEuclideanLin_metricFromBasis_self hyg hu)

/-- Any positive-definite matrix mapping `g` to `y ≠ 0` satisfies `⟪y, g⟫ > 0`. -/
theorem inner_pos_of_posDef_toEuclideanLin_eq {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    (hM : M.PosDef) {g y : EuclideanSpace ℝ (Fin D)} (hMg : M.toEuclideanLin g = y)
    (hy : y ≠ 0) :
    0 < ⟪y, g⟫_ℝ := by
  have hg : g ≠ 0 := by
    rintro rfl
    apply hy
    simpa using hMg.symm
  rw [← hMg, real_inner_comm]
  exact (posDef_iff_inner_toEuclideanLin.mp hM).2 g hg

/-- Orthogonality obstruction: if `⟪y, g⟫ = 0` and `g ≠ 0`, no positive-definite matrix can map
`g` to `y`. -/
theorem not_posDef_of_toEuclideanLin_eq_of_inner_zero {D : ℕ}
    {M : Matrix (Fin D) (Fin D) ℝ} {y g : EuclideanSpace ℝ (Fin D)}
    (hyg : ⟪y, g⟫_ℝ = 0) (hg : g ≠ 0) (hMg : M.toEuclideanLin g = y) :
    ¬ M.PosDef := by
  intro hM
  have hpos := (posDef_iff_inner_toEuclideanLin.mp hM).2 g hg
  rw [hMg, real_inner_comm, hyg] at hpos
  exact lt_irrefl 0 hpos

/-- Subtracting `(yᵀ g)⁻¹ y yᵀ` from a positive-definite solution `M g = y` leaves a symmetric
matrix annihilating `g` and positive definite on `g^⊥`. -/
theorem posDef_on_orthogonal_sub {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    {y g : EuclideanSpace ℝ (Fin D)} (hyg : 0 < ⟪y, g⟫_ℝ) (hM : M.PosDef)
    (hMg : M.toEuclideanLin g = y) :
    let M' := M - (⟪y, g⟫_ℝ)⁻¹ • rankOneMatrix y y
    M'.IsSymm ∧ M'.toEuclideanLin g = 0 ∧
      ∀ u, u ≠ 0 → ⟪u, g⟫_ℝ = 0 → 0 < ⟪u, M'.toEuclideanLin u⟫_ℝ := by
  dsimp only
  set M' := M - (⟪y, g⟫_ℝ)⁻¹ • rankOneMatrix y y
  have hsymm : M'.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_smul,
      (isSymm_of_isHermitian hM.isHermitian).eq, (isSymm_rankOneMatrix_self y).eq]
  have hM'g : M'.toEuclideanLin g = 0 := by
    simp only [M', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hMg,
      toEuclideanLin_rankOneMatrix, smul_smul, inv_mul_cancel₀ hyg.ne', one_smul, sub_self]
  refine ⟨hsymm, hM'g, fun u hu hug ↦ ?_⟩
  have hg_ne : g ≠ 0 := by
    rintro rfl
    simp at hyg
  set c := ⟪y, u⟫_ℝ / ⟪y, g⟫_ℝ
  set u' := u - c • g
  have hu'_ne : u' ≠ 0 := by
    intro h0
    have hu_eq : u = c • g := sub_eq_zero.mp h0
    have hcg : c * ⟪g, g⟫_ℝ = 0 := by
      have : ⟪c • g, g⟫_ℝ = 0 := hu_eq ▸ hug
      rwa [inner_smul_left, RCLike.conj_to_real] at this
    have hc0 : c = 0 := (mul_eq_zero.mp hcg).resolve_right (inner_self_ne_zero.mpr hg_ne)
    exact hu (by rw [hu_eq, hc0, zero_smul])
  have hyu' : ⟪y, u'⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_smul_right]
    dsimp [c]
    rw [div_mul_cancel₀ _ hyg.ne', sub_self]
  have hu_decomp : u = u' + c • g := by simp [u']
  have hM'u : M'.toEuclideanLin u = M'.toEuclideanLin u' := by
    rw [hu_decomp, map_add, map_smul, hM'g, smul_zero, add_zero]
  have hinner_eq : ⟪u, M'.toEuclideanLin u⟫_ℝ = ⟪u', M'.toEuclideanLin u'⟫_ℝ := by
    rw [hM'u]
    conv_lhs => rw [hu_decomp]
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
      inner_toEuclideanLin_symm hsymm g u', hM'g, inner_zero_left, mul_zero, add_zero]
  have hM'u' : ⟪u', M'.toEuclideanLin u'⟫_ℝ = ⟪u', M.toEuclideanLin u'⟫_ℝ := by
    simp only [M', map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      inner_sub_right, inner_smul_right, inner_toEuclideanLin_rankOneMatrix, hyu', mul_zero,
      sub_zero]
  rw [hinner_eq, hM'u']
  exact (posDef_iff_inner_toEuclideanLin.mp hM).2 u' hu'_ne

private lemma exists_orthonormalBasis_with_first {d : ℕ}
    {e₀ : EuclideanSpace ℝ (Fin (d + 1))} (he₀ : ‖e₀‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))), b 0 = e₀ := by
  have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = Fintype.card (Fin (d + 1)) := by
    simp
  have horth : Orthonormal ℝ (({(0 : Fin (d + 1))} : Set (Fin (d + 1))).domRestrict
      (fun _ : Fin (d + 1) ↦ e₀)) := by
    rw [orthonormal_subsingleton_iff]
    intro i
    exact he₀
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard horth
  exact ⟨b, hb 0 (Set.mem_singleton 0)⟩

/-- **Canonical Form Theorem**: every positive-definite matrix `M` satisfying `M g = y` with
`⟪y, g⟫ > 0` decomposes as `M = (yᵀ g)⁻¹ y yᵀ + ∑ᵢ uᵢ uᵢᵀ` for a linearly independent family
`u : Fin (D - 1) → EuclideanSpace ℝ (Fin D)` spanning `g^⊥`. -/
theorem exists_basis_orthogonal_eq_metricFromBasis {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    {y g : EuclideanSpace ℝ (Fin D)} (hyg : 0 < ⟪y, g⟫_ℝ) (hM : M.PosDef)
    (hMg : M.toEuclideanLin g = y) :
    ∃ u : Fin (D - 1) → EuclideanSpace ℝ (Fin D),
      LinearIndependent ℝ u ∧ (∀ i, ⟪u i, g⟫_ℝ = 0) ∧
        (∀ v, ⟪v, g⟫_ℝ = 0 → v ∈ Submodule.span ℝ (Set.range u)) ∧
        M = metricFromBasis y g u := by
  have hg_ne : g ≠ 0 := by
    rintro rfl
    simp at hyg
  have hD : 1 ≤ D := by
    by_contra! hlt
    have hD0 : D = 0 := by omega
    subst hD0
    exact hg_ne (Subsingleton.elim g 0)
  obtain ⟨d, hd⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
  subst hd
  set e₀ : EuclideanSpace ℝ (Fin (d + 1)) := ‖g‖⁻¹ • g
  have he₀ : ‖e₀‖ = 1 := norm_smul_inv_norm hg_ne
  obtain ⟨b, hb0⟩ := exists_orthonormalBasis_with_first he₀
  set w : Fin d → EuclideanSpace ℝ (Fin (d + 1)) := fun i ↦ b i.succ
  have hw_orth : Orthonormal ℝ w := b.orthonormal.comp Fin.succ (Fin.succ_injective d)
  have hg_eq : g = ‖g‖ • b 0 := by
    rw [hb0]
    dsimp [e₀]
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg_ne), one_smul]
  have hw_g : ∀ i : Fin d, ⟪w i, g⟫_ℝ = 0 := by
    intro i
    rw [hg_eq, inner_smul_right, b.orthonormal.inner_eq_zero (Fin.succ_ne_zero i), mul_zero]
  obtain ⟨hM'_symm, hM'g, hM'_pos⟩ := posDef_on_orthogonal_sub hyg hM hMg
  set M' := M - (⟪y, g⟫_ℝ)⁻¹ • rankOneMatrix y y
  have hM'b0 : M'.toEuclideanLin (b 0) = 0 := by
    have : b 0 = ‖g‖⁻¹ • g := hb0
    rw [this, map_smul, hM'g, smul_zero]
  set G : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ ⟪w i, M'.toEuclideanLin (w j)⟫_ℝ
  have hG_symm : G.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, G, Matrix.of_apply]
    rw [inner_toEuclideanLin_symm hM'_symm (w j) (w i), real_inner_comm]
  have hG_pos : G.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_of_isSymm hG_symm, fun c hc ↦ ?_⟩
    set v : EuclideanSpace ℝ (Fin (d + 1)) := ∑ i : Fin d, c i • w i
    have hv_ne : v ≠ 0 := by
      intro hv0
      have hlin := Fintype.linearIndependent_iff.mp hw_orth.linearIndependent c hv0
      exact hc (funext hlin)
    have hvg : ⟪v, g⟫_ℝ = 0 := by
      simp only [v, sum_inner, inner_smul_left, RCLike.conj_to_real, hw_g, mul_zero,
        Finset.sum_const_zero]
    have hquad : star c ⬝ᵥ G *ᵥ c = ⟪v, M'.toEuclideanLin v⟫_ℝ := by
      have hv_lin : M'.toEuclideanLin v = ∑ k : Fin d, c k • M'.toEuclideanLin (w k) := by
        dsimp [v]
        rw [map_sum]
        simp only [map_smul]
      rw [hv_lin]
      dsimp [v]
      rw [sum_inner]
      simp only [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        star_trivial, dotProduct, Matrix.mulVec, G, Matrix.of_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hquad]
    exact hM'_pos v hv_ne hvg
  have hGh : G.IsHermitian := hG_pos.isHermitian
  set e : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)) := hGh.eigenvectorBasis
  set μ : Fin d → ℝ := hGh.eigenvalues
  have hμ_pos : ∀ k : Fin d, 0 < μ k := fun k ↦ hG_pos.eigenvalues_pos k
  set v_vec : Fin d → EuclideanSpace ℝ (Fin (d + 1)) := fun k ↦ ∑ i : Fin d, e k i • w i
  set u : Fin d → EuclideanSpace ℝ (Fin (d + 1)) := fun k ↦ Real.sqrt (μ k) • v_vec k
  have hv_inner : ∀ k l : Fin d, ⟪v_vec k, v_vec l⟫_ℝ = ⟪e k, e l⟫_ℝ := by
    intro k l
    dsimp [v_vec]
    rw [sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    have hsum_eq :
        (∑ i : Fin d, ∑ j : Fin d, (e l).ofLp j * ((e k).ofLp i * ⟪w i, w j⟫_ℝ)) =
          ∑ i : Fin d, (e l).ofLp i * (e k).ofLp i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [real_inner_self_eq_norm_sq, hw_orth.norm_eq_one i, one_pow, mul_one]
      · intro j _ hji
        rw [hw_orth.inner_eq_zero hji.symm, mul_zero, mul_zero]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hsum_eq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hu_lin : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hk0 : ⟪u k, ∑ l : Fin d, c l • u l⟫_ℝ = 0 := by rw [hc, inner_zero_right]
    rw [inner_sum] at hk0
    rw [Finset.sum_eq_single k] at hk0
    · rw [inner_smul_right] at hk0
      have hu_norm : ⟪u k, u k⟫_ℝ = μ k := by
        dsimp [u]
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hv_inner k k,
          real_inner_self_eq_norm_sq, e.orthonormal.norm_eq_one k, one_pow, mul_one,
          Real.mul_self_sqrt (hμ_pos k).le]
      rw [hu_norm] at hk0
      exact (mul_eq_zero.mp hk0).resolve_right (hμ_pos k).ne'
    · intro l _ hlk
      rw [inner_smul_right]
      dsimp [u]
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hv_inner k l,
        e.orthonormal.inner_eq_zero hlk.symm, mul_zero, mul_zero, mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have hu_g : ∀ k : Fin d, ⟪u k, g⟫_ℝ = 0 := by
    intro k
    simp only [u, v_vec, inner_smul_left, sum_inner, RCLike.conj_to_real, hw_g, mul_zero,
      Finset.sum_const_zero]
  have hu_span : ∀ z : EuclideanSpace ℝ (Fin (d + 1)),
      ⟪z, g⟫_ℝ = 0 → z ∈ Submodule.span ℝ (Set.range u) := by
    intro z hzg
    have hgz : ⟪g, z⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact hzg
    have hzb0 : ⟪b 0, z⟫_ℝ = 0 := by
      have : b 0 = ‖g‖⁻¹ • g := hb0
      rw [this, inner_smul_left, RCLike.conj_to_real, hgz, mul_zero]
    have hz_decomp : z = ∑ i : Fin d, ⟪w i, z⟫_ℝ • w i := by
      have htot := b.sum_repr z
      rw [Fin.sum_univ_succ] at htot
      simpa only [OrthonormalBasis.repr_apply_apply, hzb0, zero_smul, zero_add] using htot.symm
    set ζ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ ⟪w i, z⟫_ℝ)
    have hζ_decomp : ζ = ∑ k : Fin d, ⟪e k, ζ⟫_ℝ • e k := by
      simpa only [OrthonormalBasis.repr_apply_apply] using (e.sum_repr ζ).symm
    have hz_eq : z = ∑ k : Fin d, (⟪e k, ζ⟫_ℝ * (Real.sqrt (μ k))⁻¹) • u k := by
      rw [hz_decomp]
      have hcoord : ∀ i : Fin d, ⟪w i, z⟫_ℝ = ∑ k : Fin d, ⟪e k, ζ⟫_ℝ * e k i := by
        intro i
        have := congrArg (fun q : EuclideanSpace ℝ (Fin d) ↦ q i) hζ_decomp
        simpa [ζ] using this
      simp_rw [hcoord, Finset.sum_smul, u, v_vec, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      have hsqrt_ne : Real.sqrt (μ k) ≠ 0 := Real.sqrt_ne_zero'.mpr (hμ_pos k)
      calc
        ⟪e k, ζ⟫_ℝ * e k i = ⟪e k, ζ⟫_ℝ * ((Real.sqrt (μ k))⁻¹ * Real.sqrt (μ k)) * e k i := by
          rw [inv_mul_cancel₀ hsqrt_ne, mul_one]
        _ = ⟪e k, ζ⟫_ℝ * (Real.sqrt (μ k))⁻¹ * (Real.sqrt (μ k) * e k i) := by ring
    rw [hz_eq]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  have hsum_eq : ∑ k : Fin d, rankOneMatrix (u k) (u k) = M' := by
    apply Matrix.toEuclideanLin.injective
    apply LinearMap.ext
    intro z
    apply ext_inner_left ℝ
    intro x
    set ξ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ ⟪w i, x⟫_ℝ)
    set ζ : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun j ↦ ⟪w j, z⟫_ℝ)
    have hx_v : ∀ k : Fin d, ⟪x, v_vec k⟫_ℝ = ⟪ξ, e k⟫_ℝ := by
      intro k
      simp only [v_vec, inner_sum, inner_smul_right]
      have h1 : (∑ i : Fin d, (e k).ofLp i * ⟪x, w i⟫_ℝ) =
          ∑ i : Fin d, (e k).ofLp i * ⟪w i, x⟫_ℝ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_comm]
      rw [h1]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ξ]
    have hv_z : ∀ k : Fin d, ⟪v_vec k, z⟫_ℝ = ⟪e k, ζ⟫_ℝ := by
      intro k
      simp only [v_vec, sum_inner, inner_smul_left, RCLike.conj_to_real]
      have h1 : (∑ i : Fin d, (e k).ofLp i * ⟪w i, z⟫_ℝ) =
          ∑ i : Fin d, ⟪w i, z⟫_ℝ * (e k).ofLp i :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [h1]
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, ζ]
    have hGe : ∀ k : Fin d, G.toEuclideanLin (e k) = μ k • e k := by
      intro k
      apply WithLp.ofLp_injective 2
      simpa [Matrix.toLpLin_apply, μ, e] using hGh.mulVec_eigenvectorBasis k
    have hG_expand : ⟪ξ, G.toEuclideanLin ζ⟫_ℝ = ∑ k : Fin d, μ k * ⟪ξ, e k⟫_ℝ * ⟪e k, ζ⟫_ℝ := by
      have hζ : ζ = ∑ k : Fin d, ⟪e k, ζ⟫_ℝ • e k := by
        simpa only [OrthonormalBasis.repr_apply_apply] using (e.sum_repr ζ).symm
      conv_lhs => rw [hζ]
      simp only [map_sum, map_smul, inner_sum, inner_smul_right, hGe]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hx_decomp : x = ⟪b 0, x⟫_ℝ • b 0 + ∑ i : Fin d, ⟪w i, x⟫_ℝ • w i := by
      have htot := b.sum_repr x
      rw [Fin.sum_univ_succ] at htot
      simpa only [OrthonormalBasis.repr_apply_apply] using htot.symm
    have hz_decomp : z = ⟪b 0, z⟫_ℝ • b 0 + ∑ j : Fin d, ⟪w j, z⟫_ℝ • w j := by
      have htot := b.sum_repr z
      rw [Fin.sum_univ_succ] at htot
      simpa only [OrthonormalBasis.repr_apply_apply] using htot.symm
    have hM'_expand : ⟪x, M'.toEuclideanLin z⟫_ℝ = ⟪ξ, G.toEuclideanLin ζ⟫_ℝ := by
      have hM'z : M'.toEuclideanLin z = ∑ j : Fin d, ⟪w j, z⟫_ℝ • M'.toEuclideanLin (w j) := by
        conv_lhs => rw [hz_decomp]
        rw [map_add, map_smul, hM'b0, smul_zero, zero_add, map_sum]
        simp only [map_smul]
      have hb0_orth : ∀ y' : EuclideanSpace ℝ (Fin (d + 1)),
          ⟪b 0, M'.toEuclideanLin y'⟫_ℝ = 0 := by
        intro y'
        rw [inner_toEuclideanLin_symm hM'_symm (b 0) y', hM'b0, inner_zero_left]
      conv_lhs =>
        rw [hx_decomp, inner_add_left, inner_smul_left, RCLike.conj_to_real, hb0_orth z,
          mul_zero, zero_add, hM'z, sum_inner]
      rw [inner_toEuclideanLin_matrix]
      simp only [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        G, Matrix.of_apply, ξ, ζ]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hsum_lhs :
        ⟪x, (∑ k : Fin d, rankOneMatrix (u k) (u k)).toEuclideanLin z⟫_ℝ =
          ∑ k : Fin d, μ k * ⟪ξ, e k⟫_ℝ * ⟪e k, ζ⟫_ℝ := by
      simp only [map_sum, LinearMap.sum_apply, inner_sum, inner_toEuclideanLin_rankOneMatrix,
        u, inner_smul_left, inner_smul_right, RCLike.conj_to_real, hx_v, hv_z]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsq : Real.sqrt (μ k) * Real.sqrt (μ k) = μ k := Real.mul_self_sqrt (hμ_pos k).le
      calc
        Real.sqrt (μ k) * ⟪ξ, e k⟫_ℝ * (Real.sqrt (μ k) * ⟪e k, ζ⟫_ℝ) =
            (Real.sqrt (μ k) * Real.sqrt (μ k)) * ⟪ξ, e k⟫_ℝ * ⟪e k, ζ⟫_ℝ := by ring
        _ = μ k * ⟪ξ, e k⟫_ℝ * ⟪e k, ζ⟫_ℝ := by rw [hsq]
    rw [hsum_lhs, hM'_expand, hG_expand]
  refine ⟨u, hu_lin, hu_g, hu_span, ?_⟩
  rw [metricFromBasis_def]
  change M = (⟪y, g⟫_ℝ)⁻¹ • rankOneMatrix y y + ∑ k : Fin d, rankOneMatrix (u k) (u k)
  rw [hsum_eq]
  simp [M']

end CanonicalForm

/-! ### 5. One-Parameter Family of Metrics -/

section OneParameterFamily

/-- One-parameter family of metrics acting as scalar `α` on `{y, g}^⊥`:
`M_α = (yᵀ g)⁻¹ y yᵀ + α (I - ‖g‖⁻² g gᵀ)`. -/
noncomputable def oneParamMetric {D : ℕ} (y g : EuclideanSpace ℝ (Fin D)) (α : ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  (⟪y, g⟫_ℝ)⁻¹ • rankOneMatrix y y +
    α • ((1 : Matrix (Fin D) (Fin D) ℝ) - (‖g‖ ^ 2)⁻¹ • rankOneMatrix g g)

/-- Reparameterized one-parameter family with `α = γ (‖y‖² / (yᵀ g))`. -/
noncomputable def gammaMetric {D : ℕ} (y g : EuclideanSpace ℝ (Fin D)) (γ : ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  oneParamMetric y g (γ * (‖y‖ ^ 2 / ⟪y, g⟫_ℝ))

/-- Definitional unfolding of `oneParamMetric`. -/
theorem oneParamMetric_def {D : ℕ} (y g : EuclideanSpace ℝ (Fin D)) (α : ℝ) :
    oneParamMetric y g α =
      (⟪y, g⟫_ℝ)⁻¹ • rankOneMatrix y y +
        α • ((1 : Matrix (Fin D) (Fin D) ℝ) - (‖g‖ ^ 2)⁻¹ • rankOneMatrix g g) := rfl

/-- Definitional unfolding of `gammaMetric`. -/
theorem gammaMetric_def {D : ℕ} (y g : EuclideanSpace ℝ (Fin D)) (γ : ℝ) :
    gammaMetric y g γ = oneParamMetric y g (γ * (‖y‖ ^ 2 / ⟪y, g⟫_ℝ)) := rfl

/-- Expanded rank-one formula for `gammaMetric`. -/
theorem gammaMetric_eq {D : ℕ} (y g : EuclideanSpace ℝ (Fin D)) (γ : ℝ) :
    gammaMetric y g γ =
      (⟪y, g⟫_ℝ)⁻¹ • rankOneMatrix y y +
        (γ * (‖y‖ ^ 2 / ⟪y, g⟫_ℝ)) •
          ((1 : Matrix (Fin D) (Fin D) ℝ) - (‖g‖ ^ 2)⁻¹ • rankOneMatrix g g) := rfl

/-- Existence of an orthonormal basis of `g^⊥` whose rank-one sum equals `I - ‖g‖⁻² g gᵀ`. -/
theorem exists_orthonormalBasis_orthogonal {D : ℕ} (hD : 1 ≤ D)
    {g : EuclideanSpace ℝ (Fin D)} (hg : g ≠ 0) :
    ∃ u : Fin (D - 1) → EuclideanSpace ℝ (Fin D),
      Orthonormal ℝ u ∧ (∀ i, ⟪u i, g⟫_ℝ = 0) ∧
        ∑ i, rankOneMatrix (u i) (u i) = 1 - (‖g‖ ^ 2)⁻¹ • rankOneMatrix g g := by
  obtain ⟨d, hd⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
  subst hd
  set e₀ : EuclideanSpace ℝ (Fin (d + 1)) := ‖g‖⁻¹ • g
  have he₀ : ‖e₀‖ = 1 := norm_smul_inv_norm hg
  obtain ⟨b, hb0⟩ := exists_orthonormalBasis_with_first he₀
  refine ⟨fun i ↦ b i.succ, b.orthonormal.comp Fin.succ (Fin.succ_injective d), ?_, ?_⟩
  · intro i
    have hg_eq : g = ‖g‖ • b 0 := by
      rw [hb0]
      dsimp [e₀]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg), one_smul]
    rw [hg_eq, inner_smul_right, b.orthonormal.inner_eq_zero (Fin.succ_ne_zero i), mul_zero]
  · have htot := sum_rankOneMatrix_orthonormalBasis b
    rw [Fin.sum_univ_succ] at htot
    have hb0_outer : rankOneMatrix (b 0) (b 0) = (‖g‖ ^ 2)⁻¹ • rankOneMatrix g g := by
      rw [hb0]
      dsimp [e₀]
      rw [rankOneMatrix_smul_left, rankOneMatrix_smul_right, smul_smul, ← sq, inv_pow]
    rw [hb0_outer] at htot
    exact eq_sub_of_add_eq' htot

private lemma exists_orthonormalBasis_cons_of_orthogonal {d : ℕ}
    {g : EuclideanSpace ℝ (Fin (d + 1))} (hg : g ≠ 0)
    {u : Fin d → EuclideanSpace ℝ (Fin (d + 1))} (hu_orth : Orthonormal ℝ u)
    (hu_g : ∀ i, ⟪u i, g⟫_ℝ = 0) :
    ∃ b : OrthonormalBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))),
      b 0 = ‖g‖⁻¹ • g ∧ ∀ i : Fin d, b i.succ = u i := by
  set e₀ : EuclideanSpace ℝ (Fin (d + 1)) := ‖g‖⁻¹ • g
  have he₀ : ‖e₀‖ = 1 := norm_smul_inv_norm hg
  set b_vec : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) := Fin.cases e₀ u
  have hb_orth : Orthonormal ℝ b_vec := by
    rw [orthonormal_iff_ite]
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp [b_vec, he₀]
      · simp only [b_vec, Fin.cases_zero, Fin.cases_succ,
          ite_eq_right (Fin.succ_ne_zero j').symm, e₀, inner_smul_left, RCLike.conj_to_real]
        rw [real_inner_comm, hu_g j', mul_zero]
    · refine Fin.cases ?_ (fun j' ↦ ?_) j
      · simp only [b_vec, Fin.cases_succ, Fin.cases_zero,
          ite_eq_right (Fin.succ_ne_zero i'), e₀, inner_smul_right, hu_g i', mul_zero]
      · simp only [b_vec, Fin.cases_succ, Fin.succ_inj]
        exact orthonormal_iff_ite.mp hu_orth i' j'
  have hcard : Fintype.card (Fin (d + 1)) = Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) := by
    simp
  let b : OrthonormalBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
    (basisOfOrthonormalOfCardEqFinrank hb_orth hcard).toOrthonormalBasis
      (by simpa [coe_basisOfOrthonormalOfCardEqFinrank] using hb_orth)
  refine ⟨b, ?_, fun i ↦ ?_⟩
  · simp [b, coe_basisOfOrthonormalOfCardEqFinrank, b_vec, e₀]
  · simp [b, coe_basisOfOrthonormalOfCardEqFinrank, b_vec]

private lemma sum_rankOneMatrix_of_orthonormal_orthogonal {d : ℕ}
    {g : EuclideanSpace ℝ (Fin (d + 1))} (hg : g ≠ 0)
    {u : Fin d → EuclideanSpace ℝ (Fin (d + 1))} (hu_orth : Orthonormal ℝ u)
    (hu_g : ∀ i, ⟪u i, g⟫_ℝ = 0) :
    ∑ i : Fin d, rankOneMatrix (u i) (u i) = 1 - (‖g‖ ^ 2)⁻¹ • rankOneMatrix g g := by
  obtain ⟨b, hb0, hb_succ⟩ := exists_orthonormalBasis_cons_of_orthogonal hg hu_orth hu_g
  have htot := sum_rankOneMatrix_orthonormalBasis b
  rw [Fin.sum_univ_succ] at htot
  simp_rw [hb0, hb_succ] at htot
  have hb0_outer : rankOneMatrix (‖g‖⁻¹ • g) (‖g‖⁻¹ • g) = (‖g‖ ^ 2)⁻¹ • rankOneMatrix g g := by
    rw [rankOneMatrix_smul_left, rankOneMatrix_smul_right, smul_smul, ← sq, inv_pow]
  rw [hb0_outer] at htot
  exact eq_sub_of_add_eq' htot

/-- Any orthonormal family `u : Fin (D - 1) → EuclideanSpace ℝ (Fin D)` orthogonal to `g ≠ 0`
satisfies `∑ᵢ uᵢ uᵢᵀ = I - ‖g‖⁻² g gᵀ` and represents `oneParamMetric y g α`. -/
theorem oneParamMetric_eq_sum_orthonormal {D : ℕ} (y : EuclideanSpace ℝ (Fin D))
    {g : EuclideanSpace ℝ (Fin D)} (hg : g ≠ 0) (α : ℝ)
    {u : Fin (D - 1) → EuclideanSpace ℝ (Fin D)} (hu_orth : Orthonormal ℝ u)
    (hu_g : ∀ i, ⟪u i, g⟫_ℝ = 0) :
    oneParamMetric y g α =
      (⟪y, g⟫_ℝ)⁻¹ • rankOneMatrix y y + α • ∑ i : Fin (D - 1), rankOneMatrix (u i) (u i) := by
  have hD : 1 ≤ D := by
    by_contra! hlt
    have hD0 : D = 0 := by omega
    subst hD0
    exact hg (Subsingleton.elim g 0)
  obtain ⟨d, hd⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
  subst hd
  rw [oneParamMetric_def]
  congr 1
  congr 1
  exact (sum_rankOneMatrix_of_orthonormal_orthogonal hg hu_orth hu_g).symm

/-- The matrix `oneParamMetric y g α` is symmetric. -/
theorem isSymm_oneParamMetric {D : ℕ} (y g : EuclideanSpace ℝ (Fin D)) (α : ℝ) :
    (oneParamMetric y g α).IsSymm := by
  rw [oneParamMetric_def, Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
    rankOneMatrix_transpose, rankOneMatrix_transpose]

/-- The matrix `oneParamMetric y g α` is Hermitian. -/
theorem isHermitian_oneParamMetric {D : ℕ} (y g : EuclideanSpace ℝ (Fin D)) (α : ℝ) :
    (oneParamMetric y g α).IsHermitian :=
  isHermitian_of_isSymm (isSymm_oneParamMetric y g α)

/-- `oneParamMetric y g α` is positive definite whenever `⟪y, g⟫ > 0` and `α > 0`. -/
theorem posDef_oneParamMetric {D : ℕ} {y g : EuclideanSpace ℝ (Fin D)} (hyg : 0 < ⟪y, g⟫_ℝ)
    {α : ℝ} (hα : 0 < α) :
    (oneParamMetric y g α).PosDef := by
  have hg_ne : g ≠ 0 := by
    rintro rfl
    simp at hyg
  have hD : 1 ≤ D := by
    by_contra! hlt
    have hD0 : D = 0 := by omega
    subst hD0
    exact hg_ne (Subsingleton.elim g 0)
  obtain ⟨u, hu_orth, hu_g, hsum⟩ := exists_orthonormalBasis_orthogonal hD hg_ne
  obtain ⟨d, hd⟩ : ∃ d, D = d + 1 := ⟨D - 1, by omega⟩
  subst hd
  set u' : Fin d → EuclideanSpace ℝ (Fin (d + 1)) := fun i ↦ Real.sqrt α • u i
  have heq : oneParamMetric y g α = metricFromBasis y g u' := by
    rw [oneParamMetric_def, metricFromBasis_def]
    congr 1
    change α • (1 - (‖g‖ ^ 2)⁻¹ • rankOneMatrix g g) = ∑ i : Fin d, rankOneMatrix (u' i) (u' i)
    rw [← hsum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [u']
    rw [rankOneMatrix_smul_left, rankOneMatrix_smul_right, smul_smul, Real.mul_self_sqrt hα.le]
  rw [heq]
  refine posDef_metricFromBasis hyg fun v hvg ↦ ?_
  obtain ⟨b, hb0, hb_succ⟩ := exists_orthonormalBasis_cons_of_orthogonal hg_ne hu_orth hu_g
  have hvb0 : ⟪b 0, v⟫_ℝ = 0 := by
    rw [hb0, inner_smul_left, RCLike.conj_to_real, real_inner_comm, hvg, mul_zero]
  have hv_decomp : v = ∑ i : Fin d, (⟪u i, v⟫_ℝ * (Real.sqrt α)⁻¹) • u' i := by
    have htot := b.sum_repr v
    rw [Fin.sum_univ_succ] at htot
    simp only [OrthonormalBasis.repr_apply_apply, hvb0, zero_smul, zero_add, hb_succ] at htot
    conv_lhs => rw [← htot]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [u']
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hα), mul_one]
  rw [hv_decomp]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- `oneParamMetric y g α` maps `g` to `y` whenever `⟪y, g⟫ > 0`. -/
theorem toEuclideanLin_oneParamMetric_self {D : ℕ} {y g : EuclideanSpace ℝ (Fin D)}
    (hyg : 0 < ⟪y, g⟫_ℝ) (α : ℝ) :
    (oneParamMetric y g α).toEuclideanLin g = y := by
  have hg_ne : g ≠ 0 := by
    rintro rfl
    simp at hyg
  have hg_norm : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg_ne)
  simp only [oneParamMetric_def, map_add, map_smul, map_sub, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, toEuclideanLin_one_apply,
    toEuclideanLin_rankOneMatrix, smul_smul, inv_mul_cancel₀ hyg.ne', one_smul,
    real_inner_self_eq_norm_sq, inv_mul_cancel₀ hg_norm, sub_self, smul_zero, add_zero]

/-- The inverse of `oneParamMetric y g α` maps `y` back to `g` when `⟪y, g⟫ > 0` and `α > 0`. -/
theorem inv_toEuclideanLin_oneParamMetric_self {D : ℕ} {y g : EuclideanSpace ℝ (Fin D)}
    (hyg : 0 < ⟪y, g⟫_ℝ) {α : ℝ} (hα : 0 < α) :
    (oneParamMetric y g α)⁻¹.toEuclideanLin y = g :=
  inv_toEuclideanLin_of_posDef_of_eq (posDef_oneParamMetric hyg hα)
    (toEuclideanLin_oneParamMetric_self hyg α)

/-- `oneParamMetric y g α` acts as scalar multiplication by `α` on `{y, g}^⊥`. -/
theorem toEuclideanLin_oneParamMetric_of_mem_orthogonal {D : ℕ}
    (y g : EuclideanSpace ℝ (Fin D)) (α : ℝ) {v : EuclideanSpace ℝ (Fin D)}
    (hvy : ⟪y, v⟫_ℝ = 0) (hvg : ⟪g, v⟫_ℝ = 0) :
    (oneParamMetric y g α).toEuclideanLin v = α • v := by
  simp only [oneParamMetric_def, map_add, map_smul, map_sub, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, toEuclideanLin_one_apply,
    toEuclideanLin_rankOneMatrix, hvy, hvg, zero_smul, smul_zero, sub_zero, zero_add]

/-- The matrix `gammaMetric y g γ` is symmetric. -/
theorem isSymm_gammaMetric {D : ℕ} (y g : EuclideanSpace ℝ (Fin D)) (γ : ℝ) :
    (gammaMetric y g γ).IsSymm :=
  isSymm_oneParamMetric y g _

/-- The matrix `gammaMetric y g γ` is Hermitian. -/
theorem isHermitian_gammaMetric {D : ℕ} (y g : EuclideanSpace ℝ (Fin D)) (γ : ℝ) :
    (gammaMetric y g γ).IsHermitian :=
  isHermitian_oneParamMetric y g _

/-- `gammaMetric y g γ` is positive definite whenever `⟪y, g⟫ > 0` and `γ > 0`. -/
theorem posDef_gammaMetric {D : ℕ} {y g : EuclideanSpace ℝ (Fin D)} (hyg : 0 < ⟪y, g⟫_ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    (gammaMetric y g γ).PosDef := by
  have hy_ne : y ≠ 0 := by
    rintro rfl
    simp at hyg
  have hα : 0 < γ * (‖y‖ ^ 2 / ⟪y, g⟫_ℝ) :=
    mul_pos hγ (div_pos (sq_pos_of_pos (norm_pos_iff.mpr hy_ne)) hyg)
  exact posDef_oneParamMetric hyg hα

/-- `gammaMetric y g γ` maps `g` to `y` whenever `⟪y, g⟫ > 0`. -/
theorem toEuclideanLin_gammaMetric_self {D : ℕ} {y g : EuclideanSpace ℝ (Fin D)}
    (hyg : 0 < ⟪y, g⟫_ℝ) (γ : ℝ) :
    (gammaMetric y g γ).toEuclideanLin g = y :=
  toEuclideanLin_oneParamMetric_self hyg _

/-- The inverse of `gammaMetric y g γ` maps `y` back to `g` when `⟪y, g⟫ > 0` and `γ > 0`. -/
theorem inv_toEuclideanLin_gammaMetric_self {D : ℕ} {y g : EuclideanSpace ℝ (Fin D)}
    (hyg : 0 < ⟪y, g⟫_ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (gammaMetric y g γ)⁻¹.toEuclideanLin y = g :=
  inv_toEuclideanLin_of_posDef_of_eq (posDef_gammaMetric hyg hγ)
    (toEuclideanLin_gammaMetric_self hyg γ)

end OneParameterFamily

/-! ### 6. Time-Varying Loss Extension -/

section TimeVaryingLoss

/-- Extended parameter-time state vector `v = [θ, t]ᵀ` in `EuclideanSpace ℝ (Fin (D + 1))`. -/
noncomputable def extendState {D : ℕ} (θ : EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    EuclideanSpace ℝ (Fin (D + 1)) :=
  WithLp.toLp 2 (Fin.snoc θ.ofLp t)

/-- Extended parameter-time velocity vector `v̇ = [θ̇, 1]ᵀ` in `EuclideanSpace ℝ (Fin (D + 1))`. -/
noncomputable def extendVelocity {D : ℕ} (θDot : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin (D + 1)) :=
  WithLp.toLp 2 (Fin.snoc θDot.ofLp 1)

/-- Definitional unfolding of `extendState`. -/
theorem extendState_def {D : ℕ} (θ : EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    extendState θ t = WithLp.toLp 2 (Fin.snoc θ.ofLp t) := rfl

/-- Definitional unfolding of `extendVelocity`. -/
theorem extendVelocity_def {D : ℕ} (θDot : EuclideanSpace ℝ (Fin D)) :
    extendVelocity θDot = WithLp.toLp 2 (Fin.snoc θDot.ofLp 1) := rfl

/-- Parameter coordinates of `extendState`. -/
@[simp, grind =]
theorem extendState_castSucc {D : ℕ} (θ : EuclideanSpace ℝ (Fin D)) (t : ℝ) (i : Fin D) :
    extendState θ t i.castSucc = θ i := by
  simp [extendState]

/-- Time coordinate of `extendState`. -/
@[simp, grind =]
theorem extendState_last {D : ℕ} (θ : EuclideanSpace ℝ (Fin D)) (t : ℝ) :
    extendState θ t (Fin.last D) = t := by
  simp [extendState]

/-- Parameter coordinates of `extendVelocity`. -/
@[simp, grind =]
theorem extendVelocity_castSucc {D : ℕ} (θDot : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    extendVelocity θDot i.castSucc = θDot i := by
  simp [extendVelocity]

/-- Time coordinate of `extendVelocity`. -/
@[simp, grind =]
theorem extendVelocity_last {D : ℕ} (θDot : EuclideanSpace ℝ (Fin D)) :
    extendVelocity θDot (Fin.last D) = 1 := by
  simp [extendVelocity]

/-- Differentiability of the extended trajectory `s ↦ [θ(s), s]ᵀ` with velocity `[θ̇(t), 1]ᵀ`. -/
theorem hasDerivAt_extendState {D : ℕ} {θ : ℝ → EuclideanSpace ℝ (Fin D)}
    {θDot : EuclideanSpace ℝ (Fin D)} {t : ℝ} (hθ : HasDerivAt θ θDot t) :
    HasDerivAt (fun s ↦ extendState (θ s) s) (extendVelocity θDot) t := by
  let φ : Fin (D + 1) → ℝ → ℝ :=
    Fin.lastCases (fun s : ℝ ↦ s) (fun i s ↦ θ s i)
  let φ' : Fin (D + 1) → ℝ →L[ℝ] ℝ :=
    Fin.lastCases (ContinuousLinearMap.id ℝ ℝ)
      (fun i ↦ (PiLp.proj 2 (fun _ : Fin D ↦ ℝ) i).comp
        (ContinuousLinearMap.toSpanSingleton ℝ θDot))
  have hsnoc_eq : (fun s : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) (θ s).ofLp s) = fun s k ↦ φ k s := by
    ext s k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [φ]
  have hpi : HasFDerivAt (fun s k ↦ φ k s) (ContinuousLinearMap.pi φ') t := by
    rw [hasFDerivAt_pi]
    intro k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · dsimp only [φ, φ']
      rw [Fin.lastCases_last, Fin.lastCases_last]
      exact hasFDerivAt_id t
    · dsimp only [φ, φ']
      rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
      exact (PiLp.hasFDerivAt_apply 2 (θ t) i).comp t hθ.hasFDerivAt
  rw [← hsnoc_eq] at hpi
  let e_lp : (Fin (D + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (D + 1)) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin (D + 1) ↦ ℝ).symm.toContinuousLinearMap
  have hcomp :
      HasFDerivAt (WithLp.toLp 2 ∘ fun s : ℝ ↦ Fin.snoc (α := fun _ ↦ ℝ) (θ s).ofLp s)
        (e_lp.comp (ContinuousLinearMap.pi φ')) t :=
    (PiLp.hasFDerivAt_toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (θ t).ofLp t)).comp t hpi
  have hval : (e_lp.comp (ContinuousLinearMap.pi φ')) 1 = extendVelocity θDot := by
    ext k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [e_lp, extendVelocity, φ']
  exact hcomp.hasDerivAt.congr_deriv hval

/-- Total time-derivative of a time-varying loss `L(θ(t), t)` along `θ(t)`. -/
theorem hasDerivAt_timeVaryingLoss {D : ℕ} {L : EuclideanSpace ℝ (Fin (D + 1)) → ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin D)} {θDot : EuclideanSpace ℝ (Fin D)} {t : ℝ}
    (hL : HasGradientAt L (gradient L (extendState (θ t) t)) (extendState (θ t) t))
    (hθ : HasDerivAt θ θDot t) :
    HasDerivAt (fun s ↦ L (extendState (θ s) s))
      ⟪gradient L (extendState (θ t) t), extendVelocity θDot⟫_ℝ t := by
  have h := hL.hasFDerivAt.comp_hasDerivAt_of_eq t (hasDerivAt_extendState hθ) rfl
  rw [InnerProductSpace.toDual_apply_apply] at h
  exact h

/-- Any effective continuous-time trajectory for a time-varying loss `L(θ, t)` can be written as
natural gradient descent in the extended parameter-time space `ℝ^(D + 1)`. -/
theorem exists_posDef_timeVaryingLoss {D : ℕ} {L : EuclideanSpace ℝ (Fin (D + 1)) → ℝ}
    {θ : ℝ → EuclideanSpace ℝ (Fin D)} {θDot : EuclideanSpace ℝ (Fin D)} {t : ℝ}
    (hL : HasGradientAt L (gradient L (extendState (θ t) t)) (extendState (θ t) t))
    (hθ : HasDerivAt θ θDot t)
    (hdec : deriv (fun s ↦ L (extendState (θ s) s)) t < 0) :
    ∃ M : Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ,
      M.PosDef ∧
        extendVelocity θDot = -(M⁻¹.toEuclideanLin (gradient L (extendState (θ t) t))) := by
  have hd : deriv (fun s ↦ L (extendState (θ s) s)) t =
      ⟪gradient L (extendState (θ t) t), extendVelocity θDot⟫_ℝ :=
    (hasDerivAt_timeVaryingLoss hL hθ).deriv
  rw [hd] at hdec
  set y := -gradient L (extendState (θ t) t)
  set g := extendVelocity θDot
  have hyg : 0 < ⟪y, g⟫_ℝ := by
    dsimp [y, g]
    rw [inner_neg_left]
    linarith
  refine ⟨oneParamMetric y g 1, posDef_oneParamMetric hyg zero_lt_one, ?_⟩
  have hinv := inv_toEuclideanLin_oneParamMetric_self hyg zero_lt_one
  dsimp [y, g] at hinv
  rw [map_neg] at hinv
  exact hinv.symm

end TimeVaryingLoss

end Papers.arxiv_2409_16422
