module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Luner, Benjamin Grimmer, "Performance
   Estimation for Smooth and Strongly Convex Sets", arXiv:2410.14811,
   https://arxiv.org/abs/2410.14811, DOI: https://doi.org/10.1007/s10107-026-02373-x. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_14811.EpiSmooth

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Lp.PiLp
import Papers.arxiv_2410_14811.Preliminaries

/-!
# Quartic Composite Example: Uniform Epismoothness of `‖A x - b‖_4^4`

Formalization of the second example in `EpiSmooth.tex`, line 49 (`arXiv:2410.14811`):
for any matrix `A : Matrix (Fin m) (Fin d) ℝ` and vector `b : Fin m → ℝ`, the quartic composite
function `f(x) = ‖A x - b‖_4^4 = ∑ i : Fin m, ((A *ᵥ x) i - b i)^4` on `EuclideanSpace ℝ (Fin d)`
is:

1. **Convex, continuous, and `C^2`** (`quarticComposite_convexOn`, `quarticComposite_hasFDerivAt`,
   `quarticCompositeGrad_hasFDerivAt`), with symmetric positive-semidefinite Hessian
   `quarticCompositeHess`.
2. **Uniformly epismooth (`EpiSmooth.tex:49`)**: there exists `L > 0` (depending on `A` and `b`)
   such that:
   - `λ_max(M(x)) < L` everywhere (`quarticComposite_maxEigenvalue_lt`, when `[NeZero d]`),
   - `f` is locally `L`-epismooth at every `x` (`quarticComposite_isLocallyBallEpiSmoothAt`), and
   - `f` is globally `L`-epismooth (`quarticComposite_isEpiSmooth`, i.e.,
     `IsEpiSmooth (ENNReal.ofReal L) (fun x ↦ (quarticComposite A b x : EReal))`).
3. **Not Lipschitz-gradient (`EpiSmooth.tex:41, 49`)**: whenever `A ≠ 0`, `quarticComposite A b`
   has no uniformly Lipschitz gradient (`quarticComposite_not_hasLipschitzGrad`).

## Formalization Notes

None in this module.
-/

public section

open Filter Metric Set
open scoped ENNReal NNReal InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2410_14811

section QuarticDefs

variable {m d : ℕ}

/-- Quartic `ℓ_4^4` composite objective `f(x) = ∑ i : Fin m, (A.mulVec x i - b i)^4` on
`EuclideanSpace ℝ (Fin d)` (`EpiSmooth.tex`, line 49). -/
@[expose] noncomputable def quarticComposite (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin m, (A.mulVec x.ofLp i - b i) ^ 4

/-- Definitional unfolding of `quarticComposite`. -/
theorem quarticComposite_def (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    quarticComposite A b x = ∑ i : Fin m, (A.mulVec x.ofLp i - b i) ^ 4 := by rfl

/-- Identification of `quarticComposite` with `‖WithLp.toLp 4 (A *ᵥ x - b)‖_4 ^ 4`. -/
theorem quarticComposite_eq_norm_l4 (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    quarticComposite A b x =
      ‖(WithLp.toLp 4 (A.mulVec x.ofLp - b) : PiLp 4 (fun _ : Fin m ↦ ℝ))‖ ^ 4 := by
  have hp : 0 < (4 : ENNReal).toReal := by norm_num
  rw [PiLp.norm_eq_sum hp]
  have h4 : (4 : ENNReal).toReal = 4 := by norm_num
  have hnn : 0 ≤ ∑ i : Fin m, ‖(A.mulVec x.ofLp - b) i‖ ^ (4 : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [h4, one_div, ← Real.rpow_natCast _ 4, ← Real.rpow_mul hnn,
    show ((4 : ℝ)⁻¹ * (4 : ℕ)) = 1 by norm_num, Real.rpow_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    Pi.sub_apply]
  rw [show (A.mulVec x.ofLp i - b i) ^ 4 = ((A.mulVec x.ofLp i - b i) ^ 2) ^ 2 by ring,
    show |(A.mulVec x.ofLp) i - b i| ^ 4 = (|(A.mulVec x.ofLp) i - b i| ^ 2) ^ 2 by ring,
    sq_abs]

/-- The `i`-th row of `A` viewed as a vector in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def quarticRow (A : Matrix (Fin m) (Fin d) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d ↦ A i j)

/-- The `i`-th affine residual `(A *ᵥ x) i - b i`. -/
@[expose] noncomputable def quarticResidual (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin m) : ℝ :=
  A.mulVec x.ofLp i - b i

/-- Explicit gradient `∇f(x) = ∑ i, 4 * ((A *ᵥ x) i - b i)^3 • row_i` of `quarticComposite`. -/
@[expose] noncomputable def quarticCompositeGrad (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin m, (4 * (quarticResidual A b x i) ^ 3) • quarticRow A i

/-- Explicit Hessian matrix `∇²f(x) = ∑ i, 12 * ((A *ᵥ x) i - b i)^2 • (row_i ⊗ row_i)` of
`quarticComposite`. -/
@[expose] noncomputable def quarticCompositeHess (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ i : Fin m, (12 * (quarticResidual A b x i) ^ 2) •
    Matrix.vecMulVec (quarticRow A i).ofLp (quarticRow A i).ofLp

private lemma inner_quarticRow_eq (A : Matrix (Fin m) (Fin d) ℝ) (i : Fin m)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪quarticRow A i, x⟫_ℝ = A.mulVec x.ofLp i := by
  rw [PiLp.inner_apply]
  simp only [quarticRow, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial, Matrix.mulVec,
    dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

private lemma quarticCompositeGrad_inner (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪quarticCompositeGrad A b x, y⟫_ℝ =
      ∑ i : Fin m, 4 * (quarticResidual A b x i) ^ 3 * ⟪quarticRow A i, y⟫_ℝ := by
  rw [quarticCompositeGrad, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left]

private lemma quarticCompositeHess_toEuclideanLin_apply (A : Matrix (Fin m) (Fin d) ℝ)
    (b : Fin m → ℝ) (x h : EuclideanSpace ℝ (Fin d)) :
    (quarticCompositeHess A b x).toEuclideanLin h =
      ∑ i : Fin m, (12 * (quarticResidual A b x i) ^ 2 * ⟪quarticRow A i, h⟫_ℝ) •
        quarticRow A i := by
  ext j
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  simp only [quarticCompositeHess, Matrix.sum_mulVec, Matrix.smul_mulVec, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, WithLp.ofLp_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hvv : (Matrix.vecMulVec (quarticRow A i).ofLp (quarticRow A i).ofLp *ᵥ h.ofLp) j =
      ⟪quarticRow A i, h⟫_ℝ * (quarticRow A i).ofLp j := by
    simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial]
    calc ∑ k : Fin d, (quarticRow A i).ofLp j * (quarticRow A i).ofLp k * h.ofLp k
        = (∑ k : Fin d, h.ofLp k * (quarticRow A i).ofLp k) * (quarticRow A i).ofLp j := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
      _ = ⟪quarticRow A i, h⟫_ℝ * (quarticRow A i).ofLp j := rfl
  rw [hvv]; ring

private lemma quarticCompositeHess_quad (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x h : EuclideanSpace ℝ (Fin d)) :
    ⟪h, (quarticCompositeHess A b x).toEuclideanLin h⟫_ℝ =
      ∑ i : Fin m, 12 * (quarticResidual A b x i) ^ 2 * ⟪quarticRow A i, h⟫_ℝ ^ 2 := by
  rw [quarticCompositeHess_toEuclideanLin_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_right, real_inner_comm h (quarticRow A i)]; ring

/-- `quarticComposite A b` is convex on `EuclideanSpace ℝ (Fin d)`. -/
theorem quarticComposite_convexOn (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    ConvexOn ℝ univ (quarticComposite A b) := by
  refine ⟨convex_univ, fun u _ v _ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
  simp only [quarticComposite, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set p : ℝ := A.mulVec u.ofLp i - b i
  set q : ℝ := A.mulVec v.ofLp i - b i
  have hlin : A.mulVec (c₁ • u + c₂ • v).ofLp i - b i = c₁ * p + c₂ * q := by
    rw [← inner_quarticRow_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      inner_quarticRow_eq, inner_quarticRow_eq]
    dsimp only [p, q]
    calc c₁ * A.mulVec u.ofLp i + c₂ * A.mulVec v.ofLp i - b i
        = c₁ * A.mulVec u.ofLp i + c₂ * A.mulVec v.ofLp i - (c₁ + c₂) * b i := by
          rw [hsum, one_mul]
      _ = c₁ * (A.mulVec u.ofLp i - b i) + c₂ * (A.mulVec v.ofLp i - b i) := by ring
  rw [hlin]
  have hsq : (c₁ * p + c₂ * q) ^ 2 ≤ c₁ * p ^ 2 + c₂ * q ^ 2 := by
    have hdiff : c₁ * p ^ 2 + c₂ * q ^ 2 - (c₁ * p + c₂ * q) ^ 2 = c₁ * c₂ * (p - q) ^ 2 := by
      calc c₁ * p ^ 2 + c₂ * q ^ 2 - (c₁ * p + c₂ * q) ^ 2
          = c₁ * (c₁ + c₂) * p ^ 2 + c₂ * (c₁ + c₂) * q ^ 2 - (c₁ * p + c₂ * q) ^ 2 := by
            rw [hsum, mul_one, mul_one]
        _ = c₁ * c₂ * (p - q) ^ 2 := by ring
    have hnn : 0 ≤ c₁ * c₂ * (p - q) ^ 2 := by positivity
    linarith
  have h4_1 : (c₁ * p + c₂ * q) ^ 4 ≤ (c₁ * p ^ 2 + c₂ * q ^ 2) ^ 2 := by
    have h1 := pow_le_pow_left₀ (sq_nonneg _) hsq 2
    simpa only [← pow_mul] using h1
  have h4_2 : (c₁ * p ^ 2 + c₂ * q ^ 2) ^ 2 ≤ c₁ * p ^ 4 + c₂ * q ^ 4 := by
    have hdiff : c₁ * p ^ 4 + c₂ * q ^ 4 - (c₁ * p ^ 2 + c₂ * q ^ 2) ^ 2 =
        c₁ * c₂ * (p ^ 2 - q ^ 2) ^ 2 := by
      calc c₁ * p ^ 4 + c₂ * q ^ 4 - (c₁ * p ^ 2 + c₂ * q ^ 2) ^ 2
          = c₁ * (c₁ + c₂) * p ^ 4 + c₂ * (c₁ + c₂) * q ^ 4 - (c₁ * p ^ 2 + c₂ * q ^ 2) ^ 2 := by
            rw [hsum, mul_one, mul_one]
        _ = c₁ * c₂ * (p ^ 2 - q ^ 2) ^ 2 := by ring
    have hnn : 0 ≤ c₁ * c₂ * (p ^ 2 - q ^ 2) ^ 2 := by positivity
    linarith
  exact h4_1.trans h4_2

/-- First-order Fréchet differentiability of `quarticComposite` everywhere on
`EuclideanSpace ℝ (Fin d)`. -/
theorem quarticComposite_hasFDerivAt (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (quarticComposite A b) (innerSL ℝ (quarticCompositeGrad A b x)) x := by
  have hterm : ∀ i : Fin m, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦
      (quarticResidual A b y i) ^ 4)
      (innerSL ℝ ((4 * (quarticResidual A b x i) ^ 3) • quarticRow A i)) x := fun i ↦ by
    have hres : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ quarticResidual A b y i)
        (innerSL ℝ (quarticRow A i)) x := by
      have hlin : (fun y : EuclideanSpace ℝ (Fin d) ↦ quarticResidual A b y i) =
          fun y ↦ ⟪quarticRow A i, y⟫_ℝ - b i := funext fun y ↦ by
        simp [quarticResidual, inner_quarticRow_eq]
      rw [hlin]
      exact (innerSL ℝ (quarticRow A i)).hasFDerivAt.sub_const (b i)
    have hpow := (hasDerivAt_pow 4 (quarticResidual A b x i)).comp_hasFDerivAt x hres
    refine hpow.congr_fderiv ?_
    ext w
    simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left,
      Nat.cast_ofNat]
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i
  refine (hsum.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  · ext w
    simp only [FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply,
      quarticCompositeGrad, sum_inner, real_inner_smul_left]
  · simp only [quarticComposite, quarticResidual, Finset.sum_apply]

/-- Symmetry of the quartic Hessian matrix `quarticCompositeHess A b x`. -/
theorem quarticCompositeHess_isHermitian (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (quarticCompositeHess A b x).IsHermitian := by
  ext j k
  simp only [quarticCompositeHess, Matrix.conjTranspose_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Second-order Fréchet differentiability of `quarticComposite`: `HasFDerivAt` for
`quarticCompositeGrad` with Hessian `quarticCompositeHess`. -/
theorem quarticCompositeGrad_hasFDerivAt (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (quarticCompositeGrad A b)
      (quarticCompositeHess A b x).toEuclideanLin.toContinuousLinearMap x := by
  have hterm : ∀ i : Fin m, HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (4 * (quarticResidual A b y i) ^ 3) • quarticRow A i)
      (((12 * (quarticResidual A b x i) ^ 2) • innerSL ℝ (quarticRow A i)).smulRight
        (quarticRow A i)) x := fun i ↦ by
    have hres : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ quarticResidual A b y i)
        (innerSL ℝ (quarticRow A i)) x := by
      have hlin : (fun y : EuclideanSpace ℝ (Fin d) ↦ quarticResidual A b y i) =
          fun y ↦ ⟪quarticRow A i, y⟫_ℝ - b i := funext fun y ↦ by
        simp [quarticResidual, inner_quarticRow_eq]
      rw [hlin]
      exact (innerSL ℝ (quarticRow A i)).hasFDerivAt.sub_const (b i)
    have hpow := ((hasDerivAt_pow 3 (quarticResidual A b x i)).comp_hasFDerivAt x hres).const_mul 4
    refine (hpow.smul_const (quarticRow A i)).congr_fderiv ?_
    ext w j
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      innerSL_apply_apply, Nat.cast_ofNat, WithLp.ofLp_smul, Pi.smul_apply]
    ring
  have hsum := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hterm i
  refine (hsum.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
  · ext h j
    simp only [FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul,
      innerSL_apply_apply, LinearMap.coe_toContinuousLinearMap',
      quarticCompositeHess_toEuclideanLin_apply]
  · simp only [quarticCompositeGrad, Finset.sum_apply]

/-- Closedness of `epiSet` for `quarticComposite A b` in
`WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)`. -/
theorem isClosed_epiSet_quarticComposite (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    IsClosed (epiSet (fun x ↦ (quarticComposite A b x : EReal))) := by
  have hcont : Continuous (quarticComposite A b) :=
    continuous_iff_continuousAt.2 fun x ↦ (quarticComposite_hasFDerivAt A b x).continuousAt
  rw [show epiSet (fun x ↦ (quarticComposite A b x : EReal)) =
      {p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) | quarticComposite A b p.fst ≤ p.snd} by
    ext p; simp [mem_epiSet_iff]]
  exact isClosed_le (hcont.comp (WithLp.fstL 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).continuous)
    (WithLp.sndL 2 ℝ (EuclideanSpace ℝ (Fin d)) ℝ).continuous

end QuarticDefs

section UniformBounds

variable {m d : ℕ}

private lemma four_pow4_le_eight_sum (u v : ℝ) : (u + v) ^ 4 ≤ 8 * (u ^ 4 + v ^ 4) := by
  have h1 : 0 ≤ 2 * (u ^ 2 - v ^ 2) ^ 2 +
      (u - v) ^ 2 * (3 * (u + v) ^ 2 + 2 * (u ^ 2 + v ^ 2)) := by
    positivity
  linarith [show 8 * (u ^ 4 + v ^ 4) - (u + v) ^ 4 =
    2 * (u ^ 2 - v ^ 2) ^ 2 + (u - v) ^ 2 * (3 * (u + v) ^ 2 + 2 * (u ^ 2 + v ^ 2)) by ring]

private lemma quartic_inner_poly_nonneg (t s : ℝ) :
    0 ≤ 3 * t ^ 4 + 4 * t ^ 3 * s + s ^ 4 := by
  have hid : 3 * t ^ 4 + 4 * t ^ 3 * s + s ^ 4 =
      (t + s) ^ 2 * (2 * t ^ 2 + (t - s) ^ 2) := by ring
  rw [hid]
  positivity

private lemma exists_quartic_residual_sq_bound (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      ∑ i : Fin m, (quarticResidual A b x i) ^ 4 ≤
        M * (1 + ‖quarticCompositeGrad A b x‖ ^ 2) := by
  by_cases hA : A = 0
  · subst hA
    refine ⟨1 + ∑ i : Fin m, (b i) ^ 4, by positivity, fun x ↦ ?_⟩
    have hsum : ∑ i : Fin m, (quarticResidual (0 : Matrix (Fin m) (Fin d) ℝ) b x i) ^ 4 =
        ∑ i : Fin m, (b i) ^ 4 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [quarticResidual, Matrix.zero_mulVec, Pi.zero_apply, zero_sub]; ring
    rw [hsum]
    have h1 : 1 ≤ 1 + ‖quarticCompositeGrad (0 : Matrix (Fin m) (Fin d) ℝ) b x‖ ^ 2 := by
      linarith [sq_nonneg ‖quarticCompositeGrad (0 : Matrix (Fin m) (Fin d) ℝ) b x‖]
    have hB4_nn : 0 ≤ ∑ i : Fin m, (b i) ^ 4 :=
      Finset.sum_nonneg fun i _ ↦ by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _
    calc ∑ i : Fin m, (b i) ^ 4
        ≤ (1 + ∑ i : Fin m, (b i) ^ 4) * 1 := by linarith
      _ ≤ (1 + ∑ i : Fin m, (b i) ^ 4) *
            (1 + ‖quarticCompositeGrad (0 : Matrix (Fin m) (Fin d) ℝ) b x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
  · set E := EuclideanSpace ℝ (Fin d)
    let K : Submodule ℝ E := LinearMap.ker A.toEuclideanLin
    let V : Submodule ℝ E := Kᗮ
    have hV_ne : ∃ w : E, w ∈ V ∧ A.toEuclideanLin w ≠ 0 := by
      have hne0 : ∃ u : E, A.toEuclideanLin u ≠ 0 := by
        by_contra hall; push Not at hall
        apply hA; ext i j
        have h := congrFun (congrArg WithLp.ofLp (hall (EuclideanSpace.single j (1 : ℝ)))) i
        rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply] at h
        simpa [Matrix.mulVec, dotProduct, EuclideanSpace.single] using h
      obtain ⟨u, hu⟩ := hne0
      obtain ⟨y, hyK, z, hzV, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) u
      refine ⟨z, hzV, fun hz0 ↦ hu ?_⟩
      have hy0 : A.toEuclideanLin y = 0 := LinearMap.mem_ker.1 hyK
      rw [map_add, hy0, hz0, add_zero]
    obtain ⟨w₀, hw₀V, hw₀_lin⟩ := hV_ne
    have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ hw₀_lin (by simp [h0])
    let SV : Set E := {u : E | u ∈ V ∧ ‖u‖ = 1}
    have hSV_ne : SV.Nonempty := by
      refine ⟨(‖w₀‖⁻¹) • w₀, V.smul_mem _ hw₀V, ?_⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.2 hw₀_ne)]
    have hSV_cl : IsClosed SV := by
      have hV_cl : IsClosed (V : Set E) := Submodule.isClosed_of_finiteDimensional V
      have hS_cl : IsClosed {u : E | ‖u‖ = 1} := isClosed_eq continuous_norm continuous_const
      exact hV_cl.inter hS_cl
    have hSV_comp : IsCompact SV :=
      (isCompact_sphere (0 : E) 1).of_isClosed_subset hSV_cl fun u hu ↦ by
        simpa [Metric.mem_sphere, dist_zero_right] using hu.2
    have hcont : Continuous (fun u : E ↦ ‖A.toEuclideanLin u‖) :=
      A.toEuclideanLin.continuous_of_finiteDimensional.norm
    obtain ⟨u_min, hu_mem, hu_min⟩ := hSV_comp.exists_isMinOn hSV_ne hcont.continuousOn
    set c : ℝ := ‖A.toEuclideanLin u_min‖
    have hc_pos : 0 < c := by
      refine norm_pos_iff.2 fun h0 ↦ ?_
      have huK : u_min ∈ K := LinearMap.mem_ker.2 h0
      have hzero : ⟪u_min, u_min⟫_ℝ = 0 :=
        (Submodule.mem_orthogonal K u_min).1 hu_mem.1 u_min huK
      rw [real_inner_self_eq_norm_sq, hu_mem.2, one_pow] at hzero
      norm_num at hzero
    have hcoerc : ∀ v ∈ V, c * ‖v‖ ≤ ‖A.toEuclideanLin v‖ := fun v hv ↦ by
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
        have hunit : (‖v‖⁻¹ • v) ∈ SV := ⟨V.smul_mem _ hv, by
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvn.le), inv_mul_cancel₀ hvn.ne']⟩
        have hle := hu_min hunit
        change c ≤ ‖A.toEuclideanLin (‖v‖⁻¹ • v)‖ at hle
        rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvn.le)] at hle
        have hmul := mul_le_mul_of_nonneg_right hle hvn.le
        rwa [mul_right_comm, inv_mul_cancel₀ hvn.ne', one_mul] at hmul
    set B4 : ℝ := ∑ i : Fin m, (b i) ^ 4
    have hB4_nn : 0 ≤ B4 := Finset.sum_nonneg fun i _ ↦ by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _
    set K0 : ℝ := 8 * (m : ℝ) / c ^ 4
    have hK0_nn : 0 ≤ K0 := by positivity
    set M : ℝ := max 1 (max (2 * B4) (24 * K0))
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    refine ⟨M, hM_pos, fun x ↦ ?_⟩
    set S4 : ℝ := ∑ i : Fin m, (quarticResidual A b x i) ^ 4
    set U : ℝ := 1 + ‖quarticCompositeGrad A b x‖ ^ 2
    have hU_ge1 : 1 ≤ U := by linarith [sq_nonneg ‖quarticCompositeGrad A b x‖]
    by_contra hlt; push Not at hlt
    have hS4_2B : 2 * B4 < S4 := by
      have h1 : 2 * B4 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
      have h2 : M ≤ M * U := le_mul_of_one_le_right hM_pos.le hU_ge1
      linarith
    have hS4_pos : 0 < S4 := by linarith
    obtain ⟨xK, hxK, xV, hxV, hx_eq⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) x
    have hAx_eq : A.toEuclideanLin x = A.toEuclideanLin xV := by
      have hxK0 : A.toEuclideanLin xK = 0 := LinearMap.mem_ker.1 hxK
      rw [hx_eq, map_add, hxK0, zero_add]
    have hAmv_eq : ∀ i : Fin m, A.mulVec x.ofLp i = A.mulVec xV.ofLp i := fun i ↦ by
      have h := congrFun (congrArg WithLp.ofLp hAx_eq) i
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using h
    have hAxV_norm4 : c ^ 4 * ‖xV‖ ^ 4 ≤ 8 * (m : ℝ) * (S4 + B4) := by
      have h1 : (c * ‖xV‖) ^ 4 ≤ ‖A.toEuclideanLin xV‖ ^ 4 :=
        pow_le_pow_left₀ (mul_nonneg hc_pos.le (norm_nonneg _)) (hcoerc xV hxV) 4
      have h2 : ‖A.toEuclideanLin xV‖ ^ 2 = ∑ i : Fin m, (A.mulVec xV.ofLp i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      have hcs : (∑ i : Fin m, (1 : ℝ) * (A.mulVec xV.ofLp i) ^ 2) ^ 2 ≤
          (∑ _ : Fin m, (1 : ℝ) ^ 2) * ∑ i : Fin m, ((A.mulVec xV.ofLp i) ^ 2) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← pow_mul] at hcs
      have hpow4 : ‖A.toEuclideanLin xV‖ ^ 4 ≤ (m : ℝ) * ∑ i : Fin m, (A.mulVec xV.ofLp i) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]
        simpa only [show (2 * 2 : ℕ) = 4 by rfl] using hcs
      have hterm4 : ∀ i : Fin m, (A.mulVec xV.ofLp i) ^ 4 ≤
          8 * ((quarticResidual A b x i) ^ 4 + (b i) ^ 4) := fun i ↦ by
        have hid : A.mulVec xV.ofLp i = quarticResidual A b x i + b i := by
          rw [← hAmv_eq i, quarticResidual]; ring
        rw [hid]
        exact four_pow4_le_eight_sum _ _
      have hsum4 : ∑ i : Fin m, (A.mulVec xV.ofLp i) ^ 4 ≤ 8 * (S4 + B4) := by
        calc ∑ i : Fin m, (A.mulVec xV.ofLp i) ^ 4
            ≤ ∑ i : Fin m, 8 * ((quarticResidual A b x i) ^ 4 + (b i) ^ 4) :=
              Finset.sum_le_sum fun i _ ↦ hterm4 i
          _ = 8 * (S4 + B4) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]
      calc c ^ 4 * ‖xV‖ ^ 4 = (c * ‖xV‖) ^ 4 := by ring
        _ ≤ ‖A.toEuclideanLin xV‖ ^ 4 := h1
        _ ≤ (m : ℝ) * ∑ i : Fin m, (A.mulVec xV.ofLp i) ^ 4 := hpow4
        _ ≤ (m : ℝ) * (8 * (S4 + B4)) := mul_le_mul_of_nonneg_left hsum4 (Nat.cast_nonneg m)
        _ = 8 * (m : ℝ) * (S4 + B4) := by ring
    have hxV_pow4 : ‖xV‖ ^ 4 ≤ K0 * (S4 + B4) := by
      have hc4_pos : 0 < c ^ 4 := pow_pos hc_pos 4
      calc ‖xV‖ ^ 4 = (c ^ 4 * ‖xV‖ ^ 4) / c ^ 4 := by field_simp [hc4_pos.ne']
        _ ≤ (8 * (m : ℝ) * (S4 + B4)) / c ^ 4 :=
            div_le_div_of_nonneg_right hAxV_norm4 hc4_pos.le
        _ = K0 * (S4 + B4) := by dsimp only [K0]; ring
    have hinner_ge : S4 - B4 ≤ ⟪quarticCompositeGrad A b x, xV⟫_ℝ := by
      rw [quarticCompositeGrad_inner]
      have hterm_ge : ∀ i : Fin m,
          (quarticResidual A b x i) ^ 4 - (b i) ^ 4 ≤
            4 * (quarticResidual A b x i) ^ 3 * ⟪quarticRow A i, xV⟫_ℝ := fun i ↦ by
        rw [inner_quarticRow_eq, ← hAmv_eq i,
          show A.mulVec x.ofLp i = quarticResidual A b x i + b i by rw [quarticResidual]; ring]
        linarith [quartic_inner_poly_nonneg (quarticResidual A b x i) (b i)]
      calc S4 - B4 = ∑ i : Fin m, ((quarticResidual A b x i) ^ 4 - (b i) ^ 4) := by
            simp only [S4, B4, Finset.sum_sub_distrib]
        _ ≤ ∑ i : Fin m, 4 * (quarticResidual A b x i) ^ 3 * ⟪quarticRow A i, xV⟫_ℝ :=
            Finset.sum_le_sum fun i _ ↦ hterm_ge i
    have hcs_g : S4 - B4 ≤ ‖quarticCompositeGrad A b x‖ * ‖xV‖ :=
      hinner_ge.trans (real_inner_le_norm _ _)
    have hpow4_lhs : (S4 / 2) ^ 4 ≤ (S4 - B4) ^ 4 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 4
    have hpow4_rhs : (S4 - B4) ^ 4 ≤ ‖quarticCompositeGrad A b x‖ ^ 4 * ‖xV‖ ^ 4 := by
      have h1 := pow_le_pow_left₀ (by linarith) hcs_g 4
      simpa only [mul_pow] using h1
    have hS4_half : (S4 / 2) ^ 4 ≤ ‖quarticCompositeGrad A b x‖ ^ 4 * (K0 * (3 / 2 * S4)) := by
      calc (S4 / 2) ^ 4 ≤ ‖quarticCompositeGrad A b x‖ ^ 4 * ‖xV‖ ^ 4 := hpow4_lhs.trans hpow4_rhs
        _ ≤ ‖quarticCompositeGrad A b x‖ ^ 4 * (K0 * (S4 + B4)) :=
            mul_le_mul_of_nonneg_left hxV_pow4 (pow_nonneg (norm_nonneg _) 4)
        _ ≤ ‖quarticCompositeGrad A b x‖ ^ 4 * (K0 * (3 / 2 * S4)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hK0_nn)
              (pow_nonneg (norm_nonneg _) 4)
    have hS4_cube : S4 ^ 3 ≤ 24 * K0 * ‖quarticCompositeGrad A b x‖ ^ 4 := by
      have h1 : S4 ^ 3 * S4 ≤ (24 * K0 * ‖quarticCompositeGrad A b x‖ ^ 4) * S4 := by
        linarith
      exact le_of_mul_le_mul_right h1 hS4_pos
    have hU_sq : ‖quarticCompositeGrad A b x‖ ^ 4 ≤ U ^ 2 := by
      have hle : ‖quarticCompositeGrad A b x‖ ^ 2 ≤ U := by dsimp only [U]; linarith
      have h1 := pow_le_pow_left₀ (sq_nonneg _) hle 2
      simpa only [← pow_mul] using h1
    have h24_le_M : 24 * K0 ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    have h1_le_M : 1 ≤ M := le_max_left _ _
    have hMU_big : 24 * K0 * ‖quarticCompositeGrad A b x‖ ^ 4 ≤ (M * U) ^ 3 := by
      calc 24 * K0 * ‖quarticCompositeGrad A b x‖ ^ 4
          ≤ M * U ^ 2 := mul_le_mul h24_le_M hU_sq (pow_nonneg (norm_nonneg _) 4) hM_pos.le
        _ = (M * 1 ^ 2) * (1 * U ^ 2) := by ring
        _ ≤ (M * M ^ 2) * (U * U ^ 2) := by
            refine mul_le_mul
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one h1_le_M 2) hM_pos.le)
              (mul_le_mul_of_nonneg_right hU_ge1 (sq_nonneg _)) (by positivity) (by positivity)
        _ = (M * U) ^ 3 := by ring
    have hS4_lt : (M * U) ^ 3 < S4 ^ 3 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    linarith

private lemma unit_normal_epiSet_quartic_eq {A : Matrix (Fin m) (Fin d) ℝ} {b : Fin m → ℝ}
    {z n : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hn_cone : n ∈ Optimization.normalCone
      (epiSet (fun u ↦ (quarticComposite A b u : EReal))) z)
    (hn1 : ‖n‖ = 1) :
    let g := quarticCompositeGrad A b z.fst
    let s := Real.sqrt (‖g‖ ^ 2 + 1)
    z = WithLp.toLp 2 (z.fst, quarticComposite A b z.fst) ∧
      n = WithLp.toLp 2 ((1 / s) • g, -1 / s) := by
  intro g s
  set f := quarticComposite A b
  have hcv := quarticComposite_convexOn A b
  have hderiv := quarticComposite_hasFDerivAt A b
  have hfz_le : f z.fst ≤ z.snd := EReal.coe_le_coe_iff.1 (mem_epiSet_iff.1 hn_cone.1)
  have hnorm_n : ‖n.fst‖ ^ 2 + n.snd ^ 2 = 1 := by
    have h1 : ‖n‖ ^ 2 = 1 := by rw [hn1, one_pow]
    rwa [WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] at h1
  have hineq : ∀ (y : EuclideanSpace ℝ (Fin d)) (r : ℝ), f y ≤ r →
      ⟪n.fst, y - z.fst⟫_ℝ + n.snd * (r - z.snd) ≤ 0 := fun y r hyr ↦ by
    have hp : WithLp.toLp 2 (y, r) ∈ epiSet (fun u ↦ (f u : EReal)) :=
      mem_epiSet_iff.2 (EReal.coe_le_coe_iff.2 hyr)
    have h := hn_cone.2 (WithLp.toLp 2 (y, r)) hp
    rw [WithLp.prod_inner_apply] at h
    change ⟪n.fst, y - z.fst⟫_ℝ + ⟪n.snd, r - z.snd⟫_ℝ ≤ 0 at h
    rw [RCLike.inner_apply, conj_trivial] at h; linarith
  have hτ_le : n.snd ≤ 0 := by
    have h := hineq z.fst (z.snd + 1) (by linarith)
    simpa only [sub_self, inner_zero_right, zero_add, add_sub_cancel_left, mul_one] using h
  have hτ_neg : n.snd < 0 := by
    rcases hτ_le.eq_or_lt with hτ0 | hlt
    · exfalso
      have hwf : ‖n.fst‖ ^ 2 = 1 := by rw [hτ0] at hnorm_n; linarith
      have h := hineq (z.fst + n.fst) (f (z.fst + n.fst)) le_rfl
      rw [hτ0, zero_mul, add_zero, add_sub_cancel_left, real_inner_self_eq_norm_sq, hwf] at h
      linarith
    · exact hlt
  have hzsnd : z.snd = f z.fst := by
    have h := hineq z.fst (f z.fst) le_rfl
    simp only [sub_self, inner_zero_right, zero_add] at h
    linarith [nonneg_of_mul_nonpos_right h hτ_neg]
  have hpos_neg : 0 < -n.snd := neg_pos.2 hτ_neg
  have hw_eq_grad : (-n.snd)⁻¹ • n.fst = g := by
    refine (TauCeti.mem_subdifferential_innerₗ_coe_iff_eq_of_hasFDerivAt
      (g := quarticCompositeGrad A b) hcv (hderiv z.fst)).1 ?_
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y ↦ ?_⟩
    rw [innerₗ_apply_apply, real_inner_comm, ← EReal.coe_add, EReal.coe_le_coe_iff,
      real_inner_smul_left]
    have h := hineq y (f y) le_rfl; rw [hzsnd] at h
    linarith [(inv_mul_le_iff₀ hpos_neg).2 (by linarith : ⟪n.fst, y - z.fst⟫_ℝ ≤
      (-n.snd) * (f y - f z.fst))]
  have hnfst : n.fst = (-n.snd) • g := by rw [← hw_eq_grad, smul_inv_smul₀ hpos_neg.ne']
  have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
  have hs_sq : s ^ 2 = ‖g‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hnsnd_val : n.snd = -1 / s := by
    rw [hnfst, norm_smul, mul_pow, Real.norm_of_nonneg hpos_neg.le] at hnorm_n
    have h1 : (-n.snd) ^ 2 * s ^ 2 = 1 := by rw [hs_sq]; linarith
    have h2 : -n.snd * s = 1 := by nlinarith [mul_pos hpos_neg hs_pos]
    field_simp [hs_pos.ne']; linarith
  exact ⟨congrArg (WithLp.toLp 2) (Prod.ext rfl hzsnd),
    congrArg (WithLp.toLp 2) (Prod.ext
      (by change n.fst = _; rw [hnfst, hnsnd_val]; congr 1; ring)
      (by change n.snd = _; exact hnsnd_val))⟩

private theorem exists_quartic_uniform_data (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    ∃ L : ℝ, 0 < L ∧
      (∀ x h : EuclideanSpace ℝ (Fin d),
        ⟪h, (quarticCompositeHess A b x).toEuclideanLin h⟫_ℝ ≤
          (L - 1) * Real.sqrt (‖quarticCompositeGrad A b x‖ ^ 2 + 1) *
            (‖h‖ ^ 2 + ⟪quarticCompositeGrad A b x, h⟫_ℝ ^ 2)) ∧
      IsEpiSmooth (ENNReal.ofReal L) (fun x ↦ (quarticComposite A b x : EReal)) := by
  obtain ⟨M, hM_pos, hM⟩ := exists_quartic_residual_sq_bound A b
  set R2 : ℝ := ∑ i : Fin m, ‖quarticRow A i‖ ^ 2
  set R4 : ℝ := ∑ i : Fin m, ‖quarticRow A i‖ ^ 4
  have hR2_nn : 0 ≤ R2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hR4_nn : 0 ≤ R4 := Finset.sum_nonneg fun i _ ↦ by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _
  set Lloc : ℝ := 12 * Real.sqrt (R4 * M) + 1
  set Lglob : ℝ := 144 * Real.sqrt M * R2 + 1
  set L : ℝ := max Lloc Lglob
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity : 0 < Lloc) (le_max_left _ _)
  refine ⟨L, hL_pos, fun x h ↦ ?_, ?_⟩
  · set g := quarticCompositeGrad A b x
    set s : ℝ := Real.sqrt (‖g‖ ^ 2 + 1)
    have hs_pos : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hcs_r : (∑ i : Fin m, (quarticResidual A b x i) ^ 2 * ‖quarticRow A i‖ ^ 2) ^ 2 ≤
        (∑ i : Fin m, (quarticResidual A b x i) ^ 4) * R4 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i ↦ (quarticResidual A b x i) ^ 2) (fun i ↦ ‖quarticRow A i‖ ^ 2)
      refine h1.trans_eq ?_
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hcs_s : (∑ i : Fin m, (quarticResidual A b x i) ^ 2 * ‖quarticRow A i‖ ^ 2) ^ 2 ≤
        R4 * M * s ^ 2 := by
      have hs_sq : s ^ 2 = ‖g‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
      calc (∑ i : Fin m, (quarticResidual A b x i) ^ 2 * ‖quarticRow A i‖ ^ 2) ^ 2
          ≤ (∑ i : Fin m, (quarticResidual A b x i) ^ 4) * R4 := hcs_r
        _ ≤ (M * (1 + ‖g‖ ^ 2)) * R4 := mul_le_mul_of_nonneg_right (hM x) hR4_nn
        _ = R4 * M * s ^ 2 := by rw [hs_sq]; ring
    have hsum_bd : ∑ i : Fin m, (quarticResidual A b x i) ^ 2 * ‖quarticRow A i‖ ^ 2 ≤
        Real.sqrt (R4 * M) * s := by
      have h1 := Real.sqrt_le_sqrt hcs_s
      rw [Real.sqrt_sq (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)),
        Real.sqrt_mul (mul_nonneg hR4_nn hM_pos.le), Real.sqrt_sq hs_pos.le] at h1
      exact h1
    have hquad_le : ⟪h, (quarticCompositeHess A b x).toEuclideanLin h⟫_ℝ ≤
        (12 * Real.sqrt (R4 * M)) * s * ‖h‖ ^ 2 := by
      rw [quarticCompositeHess_quad]
      calc ∑ i : Fin m, 12 * (quarticResidual A b x i) ^ 2 * ⟪quarticRow A i, h⟫_ℝ ^ 2
          ≤ ∑ i : Fin m, 12 * (quarticResidual A b x i) ^ 2 * (‖quarticRow A i‖ ^ 2 * ‖h‖ ^ 2) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by norm_num) (sq_nonneg _))
            have hcs := pow_le_pow_left₀ (abs_nonneg _)
              (abs_real_inner_le_norm (quarticRow A i) h) 2
            rwa [sq_abs, mul_pow] at hcs
        _ = 12 * (∑ i : Fin m, (quarticResidual A b x i) ^ 2 * ‖quarticRow A i‖ ^ 2) * ‖h‖ ^ 2 := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ 12 * (Real.sqrt (R4 * M) * s) * ‖h‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsum_bd (by norm_num)) (sq_nonneg _)
        _ = (12 * Real.sqrt (R4 * M)) * s * ‖h‖ ^ 2 := by ring
    have hcoef : 12 * Real.sqrt (R4 * M) ≤ L - 1 := by
      have h1 : Lloc ≤ L := le_max_left _ _
      dsimp only [Lloc] at h1; linarith
    have hnorm_le : ‖h‖ ^ 2 ≤ ‖h‖ ^ 2 + ⟪g, h⟫_ℝ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    calc ⟪h, (quarticCompositeHess A b x).toEuclideanLin h⟫_ℝ
        ≤ (12 * Real.sqrt (R4 * M)) * s * ‖h‖ ^ 2 := hquad_le
      _ ≤ (L - 1) * s * ‖h‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hs_pos.le) (sq_nonneg _)
      _ ≤ (L - 1) * s * (‖h‖ ^ 2 + ⟪g, h⟫_ℝ ^ 2) :=
          mul_le_mul_of_nonneg_left hnorm_le
            (mul_nonneg (by linarith [show 0 ≤ 12 * Real.sqrt (R4 * M) by positivity]) hs_pos.le)
  · set f := quarticComposite A b
    set g := quarticCompositeGrad A b
    set C : Set (WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) := epiSet (fun x ↦ (f x : EReal))
    have hL_ne0 : ENNReal.ofReal L ≠ 0 := (ENNReal.ofReal_pos.2 hL_pos).ne'
    have hC_ne : C.Nonempty := ⟨WithLp.toLp 2 (0, f 0), mem_epiSet_iff.2 le_rfl⟩
    have hC_cl : IsClosed C := isClosed_epiSet_quarticComposite A b
    have hC_cv : Convex ℝ C := fun p hp q hq a' b' ha hb hab ↦ by
      rw [mem_epiSet_iff, EReal.coe_le_coe_iff] at hp hq ⊢
      exact ((quarticComposite_convexOn A b).2 trivial trivial ha hb hab).trans
        (add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb))
    have hiff := (isSmoothSet_tfae hL_ne0 hC_ne hC_cl hC_cv).out 1 2
    rw [isEpiSmooth_iff, hiff]
    intro z₁ _ z₂ _ n₁ hn₁ n₂ hn₂ hn1 hn2
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal hL_pos.le]
    obtain ⟨hz1_eq, hn1_eq⟩ := unit_normal_epiSet_quartic_eq hn₁ hn1
    obtain ⟨hz2_eq, hn2_eq⟩ := unit_normal_epiSet_quartic_eq hn₂ hn2
    set x₁ := z₁.fst; set x₂ := z₂.fst
    set s₁ : ℝ := Real.sqrt (‖g x₁‖ ^ 2 + 1)
    set s₂ : ℝ := Real.sqrt (‖g x₂‖ ^ 2 + 1)
    have hs1_pos : 0 < s₁ := Real.sqrt_pos.2 (by positivity)
    have hs2_pos : 0 < s₂ := Real.sqrt_pos.2 (by positivity)
    have hs1_sq : s₁ ^ 2 = ‖g x₁‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
    have hs2_sq : s₂ ^ 2 = ‖g x₂‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
    set smax : ℝ := max s₁ s₂
    have hsmax_pos : 0 < smax := lt_of_lt_of_le hs1_pos (le_max_left _ _)
    have hri_sq_le : ∀ (u : EuclideanSpace ℝ (Fin d)) (i : Fin m),
        (quarticResidual A b u i) ^ 2 ≤ Real.sqrt M * Real.sqrt (‖g u‖ ^ 2 + 1) := fun u i ↦ by
      have hterm_le : (quarticResidual A b u i) ^ 4 ≤
          ∑ j : Fin m, (quarticResidual A b u j) ^ 4 :=
        Finset.single_le_sum (f := fun j ↦ (quarticResidual A b u j) ^ 4)
          (fun j _ ↦ by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _)
          (Finset.mem_univ i)
      have h4 : ((quarticResidual A b u i) ^ 2) ^ 2 ≤ M * (Real.sqrt (‖g u‖ ^ 2 + 1)) ^ 2 := by
        rw [Real.sq_sqrt (by positivity), ← pow_mul]
        exact hterm_le.trans (by simpa only [add_comm] using hM u)
      have hrt := Real.sqrt_le_sqrt h4
      rwa [Real.sqrt_sq (sq_nonneg _), Real.sqrt_mul hM_pos.le,
        Real.sqrt_sq (Real.sqrt_nonneg _)] at hrt
    have hdiff_res_sq : ∀ i : Fin m,
        (quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2 ≤
          2 * Real.sqrt M * smax := fun i ↦ by
      have h1 : (quarticResidual A b x₁ i) ^ 2 ≤ Real.sqrt M * s₁ := hri_sq_le x₁ i
      have h2 : (quarticResidual A b x₂ i) ^ 2 ≤ Real.sqrt M * s₂ := hri_sq_le x₂ i
      have h1' : Real.sqrt M * s₁ ≤ Real.sqrt M * smax :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.sqrt_nonneg _)
      have h2' : Real.sqrt M * s₂ ≤ Real.sqrt M * smax :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg _)
      linarith
    have hgnorm_diff : ‖g x₁ - g x₂‖ ^ 2 ≤ (72 * Real.sqrt M * smax * R2) *
        ∑ i : Fin m, (quarticResidual A b x₁ i - quarticResidual A b x₂ i) ^ 2 *
          ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2) := by
      have hg_sub : g x₁ - g x₂ = ∑ i : Fin m,
          (4 * ((quarticResidual A b x₁ i) ^ 3 - (quarticResidual A b x₂ i) ^ 3)) •
            quarticRow A i := by
        simp only [g, quarticCompositeGrad, ← Finset.sum_sub_distrib, ← sub_smul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1; ring
      have htri : ‖g x₁ - g x₂‖ ≤ ∑ i : Fin m,
          6 * |quarticResidual A b x₁ i - quarticResidual A b x₂ i| *
            ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2) *
            ‖quarticRow A i‖ := by
        rw [hg_sub]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
        set a := quarticResidual A b x₁ i
        set c := quarticResidual A b x₂ i
        rw [norm_smul, Real.norm_eq_abs,
          show a ^ 3 - c ^ 3 = (a - c) * (a ^ 2 + a * c + c ^ 2) by ring, abs_mul, abs_mul]
        have hpos_mid : 0 ≤ a ^ 2 + a * c + c ^ 2 := by
          nlinarith [sq_nonneg (a + c), sq_nonneg a, sq_nonneg c]
        have hle_mid : a ^ 2 + a * c + c ^ 2 ≤ (3 / 2 : ℝ) * (a ^ 2 + c ^ 2) := by
          nlinarith [sq_nonneg (a - c)]
        rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), abs_of_nonneg hpos_mid]
        calc 4 * (|a - c| * (a ^ 2 + a * c + c ^ 2)) * ‖quarticRow A i‖
            ≤ 4 * (|a - c| * ((3 / 2 : ℝ) * (a ^ 2 + c ^ 2))) * ‖quarticRow A i‖ := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hle_mid (abs_nonneg _)) (by norm_num))
                (norm_nonneg _)
          _ = 6 * |a - c| * (a ^ 2 + c ^ 2) * ‖quarticRow A i‖ := by ring
      have hsq_le := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun i : Fin m ↦ 6 * ‖quarticRow A i‖ *
          Real.sqrt ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2))
        (fun i : Fin m ↦ |quarticResidual A b x₁ i - quarticResidual A b x₂ i| *
          Real.sqrt ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2))
      have hprod_eq : (∑ i : Fin m, (6 * ‖quarticRow A i‖ *
            Real.sqrt ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2)) *
            (|quarticResidual A b x₁ i - quarticResidual A b x₂ i| *
            Real.sqrt ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2))) =
          ∑ i : Fin m, 6 * |quarticResidual A b x₁ i - quarticResidual A b x₂ i| *
            ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2) *
            ‖quarticRow A i‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hnn : 0 ≤ (quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2 := by
          positivity
        calc 6 * ‖quarticRow A i‖ *
              Real.sqrt ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2) *
              (|quarticResidual A b x₁ i - quarticResidual A b x₂ i| *
              Real.sqrt ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2))
            = 6 * ‖quarticRow A i‖ * |quarticResidual A b x₁ i - quarticResidual A b x₂ i| *
                (Real.sqrt ((quarticResidual A b x₁ i) ^ 2 +
                  (quarticResidual A b x₂ i) ^ 2)) ^ 2 := by ring
          _ = 6 * |quarticResidual A b x₁ i - quarticResidual A b x₂ i| *
                ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2) *
                ‖quarticRow A i‖ := by rw [Real.sq_sqrt hnn]; ring
      rw [hprod_eq] at hcs
      have hsum1 : ∑ i : Fin m, (6 * ‖quarticRow A i‖ *
            Real.sqrt ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2)) ^ 2 ≤
          72 * Real.sqrt M * smax * R2 := by
        calc ∑ i : Fin m, (6 * ‖quarticRow A i‖ *
              Real.sqrt ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2)) ^ 2
            = ∑ i : Fin m, 36 * ‖quarticRow A i‖ ^ 2 *
                ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
          _ ≤ ∑ i : Fin m, 36 * ‖quarticRow A i‖ ^ 2 * (2 * Real.sqrt M * smax) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              exact mul_le_mul_of_nonneg_left (hdiff_res_sq i) (by positivity)
          _ = 72 * Real.sqrt M * smax * R2 := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]; dsimp only [R2]; ring
      have hsum2 : ∑ i : Fin m, (|quarticResidual A b x₁ i - quarticResidual A b x₂ i| *
            Real.sqrt ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2)) ^ 2 =
          ∑ i : Fin m, (quarticResidual A b x₁ i - quarticResidual A b x₂ i) ^ 2 *
            ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
      rw [hsum2] at hcs
      have hsum2_nn : 0 ≤ ∑ i : Fin m, (quarticResidual A b x₁ i - quarticResidual A b x₂ i) ^ 2 *
          ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2) :=
        Finset.sum_nonneg fun i _ ↦ by positivity
      exact hsq_le.trans (hcs.trans (mul_le_mul_of_nonneg_right hsum1 hsum2_nn))
    have hn_bound : ‖n₁ - n₂‖ ^ 2 ≤ (4 / smax ^ 2) * ‖g x₁ - g x₂‖ ^ 2 := by
      have haux : ∀ (u v : EuclideanSpace ℝ (Fin d)),
          Real.sqrt (‖u‖ ^ 2 + 1) ≤ Real.sqrt (‖v‖ ^ 2 + 1) →
          ‖WithLp.toLp 2 ((1 / Real.sqrt (‖u‖ ^ 2 + 1)) • u, -1 / Real.sqrt (‖u‖ ^ 2 + 1)) -
            WithLp.toLp 2 ((1 / Real.sqrt (‖v‖ ^ 2 + 1)) • v,
              -1 / Real.sqrt (‖v‖ ^ 2 + 1))‖ ^ 2 ≤
            (4 / (Real.sqrt (‖v‖ ^ 2 + 1)) ^ 2) * ‖u - v‖ ^ 2 := by
        intro u v hle
        set su : ℝ := Real.sqrt (‖u‖ ^ 2 + 1)
        set sv : ℝ := Real.sqrt (‖v‖ ^ 2 + 1)
        have hsu_pos : 0 < su := Real.sqrt_pos.2 (by positivity)
        have hsv_pos : 0 < sv := Real.sqrt_pos.2 (by positivity)
        have hsu_sq : su ^ 2 = ‖u‖ ^ 2 + 1 := Real.sq_sqrt (by positivity)
        let p_u : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) := WithLp.toLp 2 (u, -1)
        let d_uv : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) := WithLp.toLp 2 (u - v, 0)
        have hpu_norm : ‖p_u‖ = su := by
          rw [← Real.sqrt_sq (norm_nonneg p_u), WithLp.prod_norm_sq_eq_of_L2]
          simp [p_u, su]
        have hduv_norm : ‖d_uv‖ = ‖u - v‖ := by
          rw [← Real.sqrt_sq (norm_nonneg d_uv), WithLp.prod_norm_sq_eq_of_L2]
          simp [d_uv, Real.sqrt_sq (norm_nonneg _)]
        have hdiff_s : |sv - su| ≤ ‖u - v‖ := by
          have h1 : ‖WithLp.toLp 2 (v, (-1 : ℝ))‖ = sv := by
            rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
            simp [sv]
          have h2 : ‖WithLp.toLp 2 (v, (-1 : ℝ)) - p_u‖ = ‖u - v‖ := by
            rw [← Real.sqrt_sq (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
            simp [p_u, norm_sub_rev, Real.sqrt_sq (norm_nonneg _)]
          rw [← h1, ← hpu_norm, ← h2]
          exact abs_norm_sub_norm_le _ _
        have hsplit : WithLp.toLp 2 ((1 / su) • u, -1 / su) -
            WithLp.toLp 2 ((1 / sv) • v, -1 / sv) =
            (1 / sv) • d_uv + (1 / su - 1 / sv) • p_u := by
          apply WithLp.ofLp_injective 2
          refine Prod.ext ?_ ?_
          · simp [d_uv, p_u]; module
          · simp [d_uv, p_u]; ring
        rw [hsplit]
        have htri := norm_add_le ((1 / sv) • d_uv) ((1 / su - 1 / sv) • p_u)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hnorm1 : ‖(1 / sv) • d_uv‖ = ‖u - v‖ / sv := by
          rw [norm_smul, Real.norm_of_nonneg (by positivity), hduv_norm, one_div, div_eq_inv_mul]
        have hnorm2 : ‖(1 / su - 1 / sv) • p_u‖ = (sv - su) / sv := by
          rw [norm_smul, hpu_norm, Real.norm_of_nonneg (sub_nonneg.2
            (one_div_le_one_div_of_le hsu_pos hle))]
          field_simp [hsu_pos.ne', hsv_pos.ne']
        rw [hnorm1, hnorm2] at hsq
        have hle_sv : (sv - su) / sv ≤ ‖u - v‖ / sv := by
          refine div_le_div_of_nonneg_right ?_ hsv_pos.le
          exact (le_abs_self _).trans hdiff_s
        have h12 : ‖u - v‖ / sv + (sv - su) / sv ≤ 2 * (‖u - v‖ / sv) := by linarith
        calc ‖(1 / sv) • d_uv + (1 / su - 1 / sv) • p_u‖ ^ 2
            ≤ (‖u - v‖ / sv + (sv - su) / sv) ^ 2 := hsq
          _ ≤ (2 * (‖u - v‖ / sv)) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h12 2
          _ = (4 / sv ^ 2) * ‖u - v‖ ^ 2 := by ring
      rw [hn1_eq, hn2_eq]
      rcases le_total s₁ s₂ with hs | hs
      · have hsmax : smax = s₂ := max_eq_right hs
        rw [hsmax]
        exact haux (g x₁) (g x₂) hs
      · have hsmax : smax = s₁ := max_eq_left hs
        rw [hsmax, norm_sub_rev, norm_sub_rev (g x₁) (g x₂)]
        exact haux (g x₂) (g x₁) hs
    have hD_yx : 0 ≤ f x₂ - f x₁ - ⟪g x₁, x₂ - x₁⟫_ℝ := by
      have hsupp := (quarticComposite_convexOn A b).add_inner_le_of_hasFDerivAt
        (quarticComposite_hasFDerivAt A b x₁) x₂
      change f x₁ + ⟪g x₁, x₂ - x₁⟫_ℝ ≤ f x₂ at hsupp
      linarith
    have hD_xy : 0 ≤ f x₁ - f x₂ - ⟪g x₂, x₁ - x₂⟫_ℝ := by
      have hsupp := (quarticComposite_convexOn A b).add_inner_le_of_hasFDerivAt
        (quarticComposite_hasFDerivAt A b x₂) x₁
      change f x₂ + ⟪g x₂, x₁ - x₂⟫_ℝ ≤ f x₁ at hsupp
      linarith
    have hinner_z : (2 / smax) * ∑ i : Fin m,
        (quarticResidual A b x₁ i - quarticResidual A b x₂ i) ^ 2 *
          ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2) ≤
        ⟪z₁ - z₂, n₁ - n₂⟫_ℝ := by
      have hid_z : ⟪z₁ - z₂, n₁ - n₂⟫_ℝ =
          (1 / s₁) * (f x₂ - f x₁ - ⟪g x₁, x₂ - x₁⟫_ℝ) +
          (1 / s₂) * (f x₁ - f x₂ - ⟪g x₂, x₁ - x₂⟫_ℝ) := by
        rw [hz1_eq, hz2_eq, hn1_eq, hn2_eq, WithLp.prod_inner_apply]
        change ⟪x₁ - x₂, (1 / s₁) • g x₁ - (1 / s₂) • g x₂⟫_ℝ +
            ⟪f x₁ - f x₂, -1 / s₁ - (-1 / s₂)⟫_ℝ = _
        rw [RCLike.inner_apply, conj_trivial, inner_sub_right, real_inner_smul_right,
          real_inner_smul_right,
          show ⟪x₁ - x₂, g x₁⟫_ℝ = -⟪g x₁, x₂ - x₁⟫_ℝ by
            rw [real_inner_comm, show x₁ - x₂ = -(x₂ - x₁) by abel, inner_neg_right],
          show ⟪x₁ - x₂, g x₂⟫_ℝ = ⟪g x₂, x₁ - x₂⟫_ℝ by exact real_inner_comm _ _]
        ring
      have hs1_inv : 1 / smax ≤ 1 / s₁ := one_div_le_one_div_of_le hs1_pos (le_max_left _ _)
      have hs2_inv : 1 / smax ≤ 1 / s₂ := one_div_le_one_div_of_le hs2_pos (le_max_right _ _)
      have hsum_D : (f x₂ - f x₁ - ⟪g x₁, x₂ - x₁⟫_ℝ) + (f x₁ - f x₂ - ⟪g x₂, x₁ - x₂⟫_ℝ) =
          ⟪g x₁ - g x₂, x₁ - x₂⟫_ℝ := by
        rw [inner_sub_left, show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right]; ring
      have hmon_res : 2 * ∑ i : Fin m,
          (quarticResidual A b x₁ i - quarticResidual A b x₂ i) ^ 2 *
            ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2) ≤
          ⟪g x₁ - g x₂, x₁ - x₂⟫_ℝ := by
        have hres_eq : ⟪g x₁ - g x₂, x₁ - x₂⟫_ℝ =
            ∑ i : Fin m, 4 * ((quarticResidual A b x₁ i) ^ 3 - (quarticResidual A b x₂ i) ^ 3) *
              (quarticResidual A b x₁ i - quarticResidual A b x₂ i) := by
          rw [inner_sub_left, quarticCompositeGrad_inner, quarticCompositeGrad_inner,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [inner_quarticRow_eq]
          have hsub : A.mulVec (x₁ - x₂).ofLp i =
              quarticResidual A b x₁ i - quarticResidual A b x₂ i := by
            rw [← inner_quarticRow_eq, inner_sub_right, inner_quarticRow_eq, inner_quarticRow_eq]
            simp [quarticResidual]
          rw [hsub]; ring
        rw [hres_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        set a := quarticResidual A b x₁ i
        set c := quarticResidual A b x₂ i
        have hdiff : 4 * (a ^ 3 - c ^ 3) * (a - c) - 2 * ((a - c) ^ 2 * (a ^ 2 + c ^ 2)) =
            2 * (a - c) ^ 2 * (a + c) ^ 2 := by ring
        nlinarith [show 0 ≤ 2 * (a - c) ^ 2 * (a + c) ^ 2 by positivity]
      calc (2 / smax) * ∑ i : Fin m, (quarticResidual A b x₁ i - quarticResidual A b x₂ i) ^ 2 *
              ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2)
          = (1 / smax) * (2 * ∑ i : Fin m,
              (quarticResidual A b x₁ i - quarticResidual A b x₂ i) ^ 2 *
                ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2)) := by ring
        _ ≤ (1 / smax) * ⟪g x₁ - g x₂, x₁ - x₂⟫_ℝ :=
            mul_le_mul_of_nonneg_left hmon_res (by positivity)
        _ = (1 / smax) * (f x₂ - f x₁ - ⟪g x₁, x₂ - x₁⟫_ℝ) +
              (1 / smax) * (f x₁ - f x₂ - ⟪g x₂, x₁ - x₂⟫_ℝ) := by
            rw [← hsum_D]; ring
        _ ≤ (1 / s₁) * (f x₂ - f x₁ - ⟪g x₁, x₂ - x₁⟫_ℝ) +
              (1 / s₂) * (f x₁ - f x₂ - ⟪g x₂, x₁ - x₂⟫_ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_right hs1_inv hD_yx)
              (mul_le_mul_of_nonneg_right hs2_inv hD_xy)
        _ = ⟪z₁ - z₂, n₁ - n₂⟫_ℝ := hid_z.symm
    have hLglob_le : 144 * Real.sqrt M * R2 ≤ L := by
      have h1 : Lglob ≤ L := le_max_right _ _
      dsimp only [Lglob] at h1; linarith
    have hcomb : L⁻¹ * ‖n₁ - n₂‖ ^ 2 ≤
        (2 / smax) * ∑ i : Fin m, (quarticResidual A b x₁ i - quarticResidual A b x₂ i) ^ 2 *
          ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2) := by
      have h1 : ‖n₁ - n₂‖ ^ 2 ≤ (288 * Real.sqrt M * R2 / smax) *
          ∑ i : Fin m, (quarticResidual A b x₁ i - quarticResidual A b x₂ i) ^ 2 *
            ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2) := by
        calc ‖n₁ - n₂‖ ^ 2 ≤ (4 / smax ^ 2) * ‖g x₁ - g x₂‖ ^ 2 := hn_bound
          _ ≤ (4 / smax ^ 2) * ((72 * Real.sqrt M * smax * R2) *
                ∑ i : Fin m, (quarticResidual A b x₁ i - quarticResidual A b x₂ i) ^ 2 *
                  ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2)) :=
              mul_le_mul_of_nonneg_left hgnorm_diff (by positivity)
          _ = (288 * Real.sqrt M * R2 / smax) *
                ∑ i : Fin m, (quarticResidual A b x₁ i - quarticResidual A b x₂ i) ^ 2 *
                  ((quarticResidual A b x₁ i) ^ 2 + (quarticResidual A b x₂ i) ^ 2) := by
              field_simp [hsmax_pos.ne']; ring
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hL_pos.le)
      refine h2.trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_
        (Finset.sum_nonneg fun i _ ↦ by positivity)
      rw [inv_mul_eq_div, div_le_div_iff₀ hL_pos hsmax_pos]
      have h3 : (288 * Real.sqrt M * R2 / smax) * smax = 288 * Real.sqrt M * R2 :=
        div_mul_cancel₀ _ hsmax_pos.ne'
      rw [h3]
      calc 288 * Real.sqrt M * R2 = 2 * (144 * Real.sqrt M * R2) := by ring
        _ ≤ 2 * L := mul_le_mul_of_nonneg_left hLglob_le zero_le_two
    exact hcomb.trans hinner_z

end UniformBounds

section QuarticMainTheorems

variable {m d : ℕ}

/-- **Spectral epismoothness of `‖A x - b‖_4^4` (`EpiSmooth.tex:49`, `Prop:EpiSmooth-Properties`)**:
for `[NeZero d]`, `A : Matrix (Fin m) (Fin d) ℝ`, and `b : Fin m → ℝ`, there exists a uniform
`L > 0` (depending on `A` and `b`) such that `λ_max(M(x)) < L` for every
`x : EuclideanSpace ℝ (Fin d)`. -/
theorem quarticComposite_maxEigenvalue_lt [NeZero d] (A : Matrix (Fin m) (Fin d) ℝ)
    (b : Fin m → ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      (epiSmoothMatrix_isHermitian (quarticCompositeGrad A b x).ofLp
        (quarticCompositeHess_isHermitian A b x)).maxEigenvalue < L := by
  obtain ⟨L, hL_pos, hquad, _⟩ := exists_quartic_uniform_data A b
  refine ⟨L, hL_pos, fun x ↦ ?_⟩
  exact (epiSmoothMatrix_maxEigenvalue_lt_iff (quarticCompositeHess_isHermitian A b x) L).2
    ⟨1, one_pos, hquad x⟩

/-- **Everywhere local epismoothness of `‖A x - b‖_4^4` (`EpiSmooth.tex`, line 49)**:
there exists a uniform `L > 0` (depending on `A` and `b`) such that `quarticComposite A b` is
locally `L`-epismooth (`IsLocallyBallEpiSmoothAt`) at every `x : EuclideanSpace ℝ (Fin d)`. -/
theorem quarticComposite_isLocallyBallEpiSmoothAt (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ x : EuclideanSpace ℝ (Fin d),
      IsLocallyBallEpiSmoothAt L (quarticComposite A b) (quarticCompositeGrad A b) x := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, one_pos, fun x ↦ ?_⟩
    rw [isLocallyBallEpiSmoothAt_def]
    refine ⟨one_pos, 1, one_pos, fun y _ ↦ ?_⟩
    have hyx : y = x := Subsingleton.elim y x
    subst hyx
    rw [epiBallUB_def]; dsimp only
    have hgrad0 : quarticCompositeGrad A b y = 0 := Subsingleton.elim _ _
    simp only [hgrad0, norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_one, mul_one,
      smul_zero, sub_self, add_zero, sub_zero]
    have hnn : 0 ≤ (1 / (1 : ℝ)) ^ 2 := sq_nonneg _
    simp only [hnn, ↓reduceIte, EReal.coe_le_coe_iff]
    norm_num
  · have : NeZero d := ⟨hd⟩
    obtain ⟨L, hL_pos, hquad, _⟩ := exists_quartic_uniform_data A b
    refine ⟨L, hL_pos, fun x ↦ ?_⟩
    have hmax : (epiSmoothMatrix_isHermitian (quarticCompositeGrad A b x).ofLp
        (quarticCompositeHess_isHermitian A b x)).maxEigenvalue < L :=
      (epiSmoothMatrix_maxEigenvalue_lt_iff (quarticCompositeHess_isHermitian A b x) L).2
        ⟨1, one_pos, hquad x⟩
    exact isLocallyBallEpiSmoothAt_of_maxEigenvalue_lt hL_pos
      (quarticCompositeHess_isHermitian A b x)
      (Eventually.of_forall (quarticComposite_hasFDerivAt A b))
      (quarticCompositeGrad_hasFDerivAt A b x) hmax

/-- **Global `L`-epismoothness of `‖A x - b‖_4^4` (`EpiSmooth.tex`, line 49)**:
there exists a uniform `L > 0` (depending on `A` and `b`) such that `quarticComposite A b` is
globally `L`-epismooth (`IsEpiSmooth (ENNReal.ofReal L)`) on `EuclideanSpace ℝ (Fin d)`. -/
theorem quarticComposite_isEpiSmooth (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    ∃ L : ℝ, 0 < L ∧
      IsEpiSmooth (ENNReal.ofReal L) (fun x ↦ (quarticComposite A b x : EReal)) := by
  obtain ⟨L, hL_pos, _, hEpi⟩ := exists_quartic_uniform_data A b
  exact ⟨L, hL_pos, hEpi⟩

/-- **Failure of uniform Lipschitz gradients (`EpiSmooth.tex`, lines 41 and 49)**:
whenever `A ≠ 0`, `quarticComposite A b` is **not** `L'`-smooth in the standard function sense
(`TauCeti.HasLipschitzGrad`) for any `L' : ℝ`. -/
theorem quarticComposite_not_hasLipschitzGrad {A : Matrix (Fin m) (Fin d) ℝ} (hA : A ≠ 0)
    (b : Fin m → ℝ) :
    ¬ ∃ (L' : ℝ) (g' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      TauCeti.HasLipschitzGrad L' (quarticComposite A b) g' := by
  rintro ⟨L', g', hLip⟩
  have hneq_ex : ∃ (i₀ : Fin m) (j₀ : Fin d), A i₀ j₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hA; ext i j; exact hall i j
  obtain ⟨i₀, j₀, hAij⟩ := hneq_ex
  let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j₀ (1 : ℝ)
  set v : Fin m → ℝ := A.mulVec u.ofLp
  have hvi0 : v i₀ ≠ 0 := by
    simpa [v, u, Matrix.mulVec, dotProduct, EuclideanSpace.single] using hAij
  have hv4_pos : 0 < ∑ i : Fin m, (v i) ^ 4 := by
    have hi0_pos : 0 < (v i₀) ^ 4 := by
      have : 0 < (v i₀) ^ 2 := sq_pos_of_ne_zero hvi0
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]
      exact sq_pos_of_pos this
    exact lt_of_lt_of_le hi0_pos (Finset.single_le_sum (f := fun i : Fin m ↦ (v i) ^ 4)
      (fun i _ ↦ by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul]; exact sq_nonneg _)
      (Finset.mem_univ i₀))
  have hg_eq : ∀ x : EuclideanSpace ℝ (Fin d), g' x = quarticCompositeGrad A b x := fun x ↦ by
    have h1 := hLip.hasFDerivAt x
    have h2 := quarticComposite_hasFDerivAt A b x
    have hfd := h1.unique h2
    have hin : ∀ w : EuclideanSpace ℝ (Fin d), ⟪g' x - quarticCompositeGrad A b x, w⟫_ℝ = 0 :=
      fun w ↦ by
        have hw := congrArg (fun φ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ φ w) hfd
        simp only [innerSL_apply_apply] at hw
        rw [inner_sub_left, hw, sub_self]
    have h0 := hin (g' x - quarticCompositeGrad A b x)
    rw [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
    exact sub_eq_zero.1 h0
  have hlip_bd : ∀ t : ℝ, 0 < t →
      ⟪quarticCompositeGrad A b (t • u), u⟫_ℝ ≤
        ⟪quarticCompositeGrad A b 0, u⟫_ℝ + L' * t * ‖u‖ ^ 2 := fun t ht ↦ by
    have h1 : ⟪quarticCompositeGrad A b (t • u) - quarticCompositeGrad A b 0, u⟫_ℝ ≤
        ‖quarticCompositeGrad A b (t • u) - quarticCompositeGrad A b 0‖ * ‖u‖ :=
      real_inner_le_norm _ _
    have h2 : ‖g' (t • u) - g' 0‖ ≤ L' * ‖t • u - 0‖ := hLip.2.2 _ _
    rw [hg_eq, hg_eq, sub_zero, norm_smul, Real.norm_of_nonneg ht.le] at h2
    have h3 : ‖quarticCompositeGrad A b (t • u) - quarticCompositeGrad A b 0‖ * ‖u‖ ≤
        (L' * (t * ‖u‖)) * ‖u‖ :=
      mul_le_mul_of_nonneg_right h2 (norm_nonneg u)
    rw [inner_sub_left] at h1
    linarith
  have hpoly_gt : ∀ t : ℝ,
      ⟪quarticCompositeGrad A b (t • u), u⟫_ℝ = ∑ i : Fin m, 4 * (t * v i - b i) ^ 3 * v i :=
    fun t ↦ by
      rw [quarticCompositeGrad_inner]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_quarticRow_eq]
      congr 2
      rw [quarticResidual, show A.mulVec (t • u).ofLp i = t * v i by
        rw [← inner_quarticRow_eq, real_inner_smul_right, inner_quarticRow_eq]]
  set C1 : ℝ := ∑ i : Fin m, (4 * (v i) ^ 4)
  set C2 : ℝ := ∑ i : Fin m, (12 * |v i| ^ 3 * |b i| + 12 * (v i) ^ 2 * (b i) ^ 2 +
    4 * |v i| * |b i| ^ 3)
  have hC1_pos : 0 < C1 := by
    rw [show C1 = 4 * ∑ i : Fin m, (v i) ^ 4 by dsimp only [C1]; rw [Finset.mul_sum]]
    positivity
  set t : ℝ := max 1 ((|⟪quarticCompositeGrad A b 0, u⟫_ℝ| + |L'| * ‖u‖ ^ 2 + C2 + 1) / C1)
  have ht1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hcubic_lo : C1 * t ^ 3 - C2 * t ^ 2 ≤ ⟪quarticCompositeGrad A b (t • u), u⟫_ℝ := by
    rw [hpoly_gt t]
    have hterm : ∀ i : Fin m, 4 * (v i) ^ 4 * t ^ 3 -
        (12 * |v i| ^ 3 * |b i| + 12 * (v i) ^ 2 * (b i) ^ 2 + 4 * |v i| * |b i| ^ 3) * t ^ 2 ≤
        4 * (t * v i - b i) ^ 3 * v i := fun i ↦ by
      have hid : 4 * (t * v i - b i) ^ 3 * v i = 4 * (v i) ^ 4 * t ^ 3 -
          (12 * (v i) ^ 3 * b i * t ^ 2 - 12 * (v i) ^ 2 * (b i) ^ 2 * t +
            4 * v i * (b i) ^ 3) := by ring
      have hb1 : 12 * (v i) ^ 3 * b i * t ^ 2 ≤ 12 * |v i| ^ 3 * |b i| * t ^ 2 := by
        have h := mul_le_mul_of_nonneg_right
          (show 12 * (v i) ^ 3 * b i ≤ 12 * |v i| ^ 3 * |b i| by
            calc 12 * (v i) ^ 3 * b i ≤ |12 * (v i) ^ 3 * b i| := le_abs_self _
              _ = 12 * |v i| ^ 3 * |b i| := by
                rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 12)])
          (sq_nonneg t)
        linarith
      have hb2 : -12 * (v i) ^ 2 * (b i) ^ 2 * t ≤ 12 * (v i) ^ 2 * (b i) ^ 2 * t ^ 2 := by
        have ht_le_t2 : t ≤ t ^ 2 := le_self_pow₀ ht1 (by norm_num)
        have hnn : 0 ≤ 12 * (v i) ^ 2 * (b i) ^ 2 := by positivity
        nlinarith
      have hb3 : 4 * v i * (b i) ^ 3 ≤ 4 * |v i| * |b i| ^ 3 * t ^ 2 := by
        have h1 : 4 * v i * (b i) ^ 3 ≤ 4 * |v i| * |b i| ^ 3 := by
          calc 4 * v i * (b i) ^ 3 ≤ |4 * v i * (b i) ^ 3| := le_abs_self _
            _ = 4 * |v i| * |b i| ^ 3 := by
              rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        have ht2_ge1 : 1 ≤ t ^ 2 := one_le_pow₀ ht1
        calc 4 * v i * (b i) ^ 3 ≤ 4 * |v i| * |b i| ^ 3 := h1
          _ ≤ (4 * |v i| * |b i| ^ 3) * t ^ 2 := le_mul_of_one_le_right (by positivity) ht2_ge1
      linarith
    calc C1 * t ^ 3 - C2 * t ^ 2
        = ∑ i : Fin m, (4 * (v i) ^ 4 * t ^ 3 -
            (12 * |v i| ^ 3 * |b i| + 12 * (v i) ^ 2 * (b i) ^ 2 +
              4 * |v i| * |b i| ^ 3) * t ^ 2) := by
          simp only [C1, C2, Finset.sum_mul, Finset.sum_sub_distrib]
      _ ≤ ∑ i : Fin m, 4 * (t * v i - b i) ^ 3 * v i := Finset.sum_le_sum fun i _ ↦ hterm i
  have hup := hlip_bd t ht_pos
  have ht2_ge1 : 1 ≤ t ^ 2 := one_le_pow₀ ht1
  have hlt_rhs : ⟪quarticCompositeGrad A b 0, u⟫_ℝ + L' * t * ‖u‖ ^ 2 ≤
      (|⟪quarticCompositeGrad A b 0, u⟫_ℝ| + |L'| * ‖u‖ ^ 2) * t ^ 2 := by
    have h1 : ⟪quarticCompositeGrad A b 0, u⟫_ℝ ≤ |⟪quarticCompositeGrad A b 0, u⟫_ℝ| * t ^ 2 :=
      (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) ht2_ge1)
    have h2 : L' * t * ‖u‖ ^ 2 ≤ (|L'| * ‖u‖ ^ 2) * t ^ 2 := by
      have ht_le : t ≤ t ^ 2 := le_self_pow₀ ht1 (by norm_num)
      calc L' * t * ‖u‖ ^ 2 ≤ |L'| * t * ‖u‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_abs_self _) ht_pos.le) (sq_nonneg _)
        _ ≤ (|L'| * ‖u‖ ^ 2) * t ^ 2 := by
            rw [mul_assoc, mul_comm t (‖u‖ ^ 2), ← mul_assoc]
            exact mul_le_mul_of_nonneg_left ht_le (by positivity)
    linarith
  have ht_ge : (|⟪quarticCompositeGrad A b 0, u⟫_ℝ| + |L'| * ‖u‖ ^ 2 + C2 + 1) / C1 ≤ t :=
    le_max_right _ _
  have hC1t : |⟪quarticCompositeGrad A b 0, u⟫_ℝ| + |L'| * ‖u‖ ^ 2 + C2 + 1 ≤ C1 * t := by
    have h1 := mul_le_mul_of_nonneg_left ht_ge hC1_pos.le
    rwa [mul_div_cancel₀ _ hC1_pos.ne'] at h1
  have hsq_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have hcontra : (|⟪quarticCompositeGrad A b 0, u⟫_ℝ| + |L'| * ‖u‖ ^ 2 + C2 + 1) * t ^ 2 ≤
      (|⟪quarticCompositeGrad A b 0, u⟫_ℝ| + |L'| * ‖u‖ ^ 2 + C2) * t ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hC1t hsq_pos.le]
  linarith

/-- **Summary theorem (`EpiSmooth.tex`, lines 41 and 49)**:
there exists a uniform `L > 0` (depending on `A` and `b`) such that `quarticComposite A b` is
convex, `C^2`, globally `L`-epismooth (`IsEpiSmooth (ENNReal.ofReal L)`), and locally
`L`-epismooth (`IsLocallyBallEpiSmoothAt`) everywhere on `EuclideanSpace ℝ (Fin d)`, while failing
to have any uniformly Lipschitz gradient whenever `A ≠ 0`. -/
theorem quarticComposite_epismooth_and_nonSmooth (A : Matrix (Fin m) (Fin d) ℝ) (b : Fin m → ℝ) :
    ConvexOn ℝ univ (quarticComposite A b) ∧
    (∀ x : EuclideanSpace ℝ (Fin d),
      HasFDerivAt (quarticComposite A b) (innerSL ℝ (quarticCompositeGrad A b x)) x) ∧
    (∃ L : ℝ, 0 < L ∧
      IsEpiSmooth (ENNReal.ofReal L) (fun x ↦ (quarticComposite A b x : EReal)) ∧
      (∀ x : EuclideanSpace ℝ (Fin d),
        IsLocallyBallEpiSmoothAt L (quarticComposite A b) (quarticCompositeGrad A b) x)) ∧
    (A ≠ 0 → ¬ ∃ (L' : ℝ) (g' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      TauCeti.HasLipschitzGrad L' (quarticComposite A b) g') := by
  refine ⟨quarticComposite_convexOn A b, quarticComposite_hasFDerivAt A b, ?_,
    fun hA ↦ quarticComposite_not_hasLipschitzGrad hA b⟩
  obtain ⟨L, hL_pos, hquad, hEpi⟩ := exists_quartic_uniform_data A b
  refine ⟨L, hL_pos, hEpi, fun x ↦ ?_⟩
  by_cases hd : d = 0
  · subst hd
    rw [isLocallyBallEpiSmoothAt_def]
    refine ⟨hL_pos, 1, one_pos, fun y _ ↦ ?_⟩
    have hyx : y = x := Subsingleton.elim y x
    subst hyx
    rw [epiBallUB_def]; dsimp only
    have hgrad0 : quarticCompositeGrad A b y = 0 := Subsingleton.elim _ _
    have hnn : 0 ≤ (1 / L) ^ 2 := sq_nonneg _
    simp only [hgrad0, norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_one, mul_one,
      smul_zero, sub_self, add_zero, sub_zero, hnn, ↓reduceIte,
      Real.sqrt_sq (one_div_nonneg.2 hL_pos.le), EReal.coe_le_coe_iff]
    linarith
  · have : NeZero d := ⟨hd⟩
    have hmax : (epiSmoothMatrix_isHermitian (quarticCompositeGrad A b x).ofLp
        (quarticCompositeHess_isHermitian A b x)).maxEigenvalue < L :=
      (epiSmoothMatrix_maxEigenvalue_lt_iff (quarticCompositeHess_isHermitian A b x) L).2
        ⟨1, one_pos, hquad x⟩
    exact isLocallyBallEpiSmoothAt_of_maxEigenvalue_lt hL_pos
      (quarticCompositeHess_isHermitian A b x)
      (Eventually.of_forall (quarticComposite_hasFDerivAt A b))
      (quarticCompositeGrad_hasFDerivAt A b x) hmax

end QuarticMainTheorems

end Papers.arxiv_2410_14811
