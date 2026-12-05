module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Griebel, Tim Jahn, "Efficient
   solution of ill-posed integral equations through averaging", arXiv:2401.16250,
   https://arxiv.org/abs/2401.16250, DOI: https://doi.org/10.1093/imanum/draf038. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_16250.Deriv2Operator

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Explicit Discrete SVD and Hat-Spline Basis for the Green Kernel

Uniform interior grid, discrete sine eigenbasis, piecewise-linear hat functions, explicit
semi-discrete singular value decomposition, and continuous-to-discrete Fourier inner products
from Griebel and Jahn (2025) (`arXiv:2401.16250`).

## Main declarations

- `uniformGrid`, `discreteSinVec`, `orthonormal_discreteSinVec`, `discreteSinBasis`
- `deriv2DiscreteSigma`, `deriv2SemiDiscreteOp`, `deriv2DesignMatrix`, `deriv2DiscreteV`
- `hatFun`, `hatFunL2`, `discreteLaplacian`, `deriv2DesignMatrix_mulVec_discreteSinVec`
- `orthonormal_deriv2DiscreteV`, `deriv2SemiDiscreteOp_apply_v`, `deriv2SemiDiscreteOp_adjoint_u`,
  `span_deriv2DiscreteV_eq_orthogonal_ker`, `starProjection_orthogonal_ker_deriv2SemiDiscreteOp`,
  `span_deriv2DiscreteV_eq_span_kernelSliceL2`, `span_deriv2DiscreteV_eq_span_hatFunL2`
- `inner_sinBasisL2_deriv2DiscreteV_eq`, `inner_sinBasisL2_deriv2DiscreteV_eq_of_lt`,
  `inner_sinBasisL2_deriv2DiscreteV_self`

## Source correspondence

- `\label{s2}` (`\eqref{s1:e2:a}`, `\eqref{ansatz}`, `\eqref{s1:e2b}`): `uniformGrid`,
  `deriv2SemiDiscreteOp`, `deriv2DesignMatrix`, `span_deriv2DiscreteV_eq_span_kernelSliceL2`
- `\label{lem0}` (discrete part): `deriv2DiscreteSigma`, `discreteSinVec`, `deriv2DiscreteV`,
  `deriv2DesignMatrix_mulVec_discreteSinVec`, `orthonormal_deriv2DiscreteV`,
  `deriv2SemiDiscreteOp_apply_v`, `deriv2SemiDiscreteOp_adjoint_u`,
  `deriv2DiscreteV_eq_sum_kernelSliceL2`
- `\label{t2}` (hat-spline ansatz and discrete-continuous inner products): `hatFunL2`,
  `span_deriv2DiscreteV_eq_span_hatFunL2`, `inner_sinBasisL2_deriv2DiscreteV_eq`

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2401_16250

open MeasureTheory
open scoped InnerProductSpace Real Matrix Topology

section DiscreteDeriv2Decomposition

/-- Uniform interior grid points `ξ_{lm} = (l + 1) / (m + 1) ∈ (0, 1)` (`0`-indexed). -/
def uniformGrid (m : ℕ) (l : Fin m) : ℝ := ((l.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)
theorem uniformGrid_def (m : ℕ) (l : Fin m) :
    uniformGrid m l = ((l.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ) := by rfl
/-- Every grid point `uniformGrid m l` lies strictly inside `(0, 1)`. -/
theorem uniformGrid_mem_Ioo (m : ℕ) (l : Fin m) : uniformGrid m l ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [uniformGrid_def, Set.mem_Ioo, div_lt_one (by positivity)]
  exact ⟨by positivity, by exact_mod_cast Nat.succ_lt_succ l.isLt⟩
/-- Every grid point `uniformGrid m l` belongs to `[0, 1]`. -/
theorem uniformGrid_mem_Icc (m : ℕ) (l : Fin m) : uniformGrid m l ∈ Set.Icc (0 : ℝ) 1 := by
  exact Set.Ioo_subset_Icc_self (uniformGrid_mem_Ioo m l)

/-- Orthonormal discrete sine vectors `w_{jm} ∈ ℝ^m`. -/
def discreteSinVec (m : ℕ) (j : Fin m) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun l ↦
    Real.sqrt (2 / (m + 1 : ℝ)) * Real.sin ((j.1 + 1 : ℕ) * Real.pi * uniformGrid m l)
theorem discreteSinVec_def (m : ℕ) (j : Fin m) :
    discreteSinVec m j = WithLp.toLp 2 fun l ↦
      Real.sqrt (2 / (m + 1 : ℝ)) * Real.sin ((j.1 + 1 : ℕ) * Real.pi * uniformGrid m l) := by rfl
@[simp] theorem discreteSinVec_apply (m : ℕ) (j l : Fin m) :
    discreteSinVec m j l =
      Real.sqrt (2 / (m + 1 : ℝ)) * Real.sin ((j.1 + 1 : ℕ) * Real.pi * uniformGrid m l) := by rfl

private theorem sum_cos_uniformGrid (m : ℕ) {k : ℤ}
    (hsin : Real.sin ((k : ℝ) * Real.pi / (2 * (m + 1 : ℝ))) ≠ 0) :
    ∑ l : Fin m, Real.cos ((k : ℝ) * Real.pi * ((l.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) =
      if Even k then -1 else 0 := by
  set α : ℝ := (k : ℝ) * Real.pi / (m + 1 : ℝ)
  have hα2 : α / 2 = (k : ℝ) * Real.pi / (2 * (m + 1 : ℝ)) := by simp only [α]; field_simp
  have hstep : ∀ t : ℕ,
      Real.sin (((t + 1 : ℕ) + 1 / 2 : ℝ) * α) - Real.sin (((t : ℝ) + 1 / 2) * α) =
        2 * Real.cos (((t + 1 : ℕ) : ℝ) * α) * Real.sin (α / 2) := fun t ↦ by
    have h1 : (((t + 1 : ℕ) : ℝ) + 1 / 2) * α = ((t + 1 : ℕ) : ℝ) * α + α / 2 := by ring
    have h2 : ((t : ℝ) + 1 / 2) * α = ((t + 1 : ℕ) : ℝ) * α - α / 2 := by push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  have heq : ∑ l : Fin m, Real.cos ((k : ℝ) * Real.pi * ((l.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) =
      ∑ l ∈ Finset.range m, Real.cos (((l + 1 : ℕ) : ℝ) * α) := by
    rw [Fin.sum_univ_eq_sum_range (fun l : ℕ ↦
      Real.cos ((k : ℝ) * Real.pi * ((l + 1 : ℕ) : ℝ) / (m + 1 : ℝ)))]
    exact Finset.sum_congr rfl fun l _ ↦ by congr 1; simp only [α]; ring
  have hsum : 2 * Real.sin (α / 2) *
      ∑ l : Fin m, Real.cos ((k : ℝ) * Real.pi * ((l.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) =
      Real.sin (((m : ℝ) + 1 / 2) * α) - Real.sin (α / 2) := by
    rw [heq, Finset.mul_sum]
    have htel := Finset.sum_range_sub (fun t : ℕ ↦ Real.sin (((t : ℝ) + 1 / 2) * α)) m
    have hcongr : ∑ x ∈ Finset.range m, 2 * Real.sin (α / 2) * Real.cos (((x + 1 : ℕ) : ℝ) * α) =
        ∑ x ∈ Finset.range m,
          (Real.sin (((x + 1 : ℕ) + 1 / 2 : ℝ) * α) - Real.sin (((x : ℝ) + 1 / 2) * α)) :=
      Finset.sum_congr rfl fun x _ ↦ by
        rw [show 2 * Real.sin (α / 2) * Real.cos (((x + 1 : ℕ) : ℝ) * α) =
          2 * Real.cos (((x + 1 : ℕ) : ℝ) * α) * Real.sin (α / 2) by ring, ← hstep x]
    rw [hcongr, htel, Nat.cast_zero, zero_add, show (1 / 2 : ℝ) * α = α / 2 by ring]
  have hmα : ((m : ℝ) + 1 / 2) * α = (k : ℝ) * Real.pi - α / 2 := by
    simp only [α]; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring
  rw [hmα, Real.sin_int_mul_pi_sub] at hsum
  have h2sin : 2 * Real.sin (α / 2) ≠ 0 := mul_ne_zero two_ne_zero (hα2 ▸ hsin)
  by_cases hk : Even k
  · rw [ite_eq_left_iff.2 (fun h ↦ absurd hk h)]; rw [hk.neg_one_zpow] at hsum
    exact mul_left_cancel₀ h2sin (by linarith)
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hk)]
    rw [(Int.not_even_iff_odd.1 hk).neg_one_zpow] at hsum
    exact mul_left_cancel₀ h2sin (by linarith)

private theorem sin_int_mul_pi_div_two_mul_ne_zero {m : ℕ} {k : ℤ}
    (hk0 : k ≠ 0) (hk_lt : |k| < 2 * (m + 1 : ℤ)) :
    Real.sin ((k : ℝ) * Real.pi / (2 * (m + 1 : ℝ))) ≠ 0 := by
  rw [Real.sin_ne_zero_iff]; intro n hn
  have hm : (2 * (m + 1 : ℝ)) ≠ 0 := by positivity
  have h1 : (n : ℝ) * (2 * (m + 1 : ℝ)) = (k : ℝ) := by
    have h' := congrArg (· * (2 * (m + 1 : ℝ))) hn; field_simp [hm] at h'; linarith
  have h2 : n * (2 * ((m : ℤ) + 1)) = k := by exact_mod_cast h1
  have habs : |n| * (2 * ((m : ℤ) + 1)) = |k| := by
    rw [← h2, abs_mul, abs_of_pos (by omega : (0 : ℤ) < 2 * ((m : ℤ) + 1))]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp at h2; exact hk0 h2.symm
  · have hn1 : 1 ≤ |n| := Int.one_le_abs hn0; nlinarith

/-- Orthonormality of `discreteSinVec m` in `EuclideanSpace ℝ (Fin m)`. -/
theorem orthonormal_discreteSinVec (m : ℕ) : Orthonormal ℝ (discreteSinVec m) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  simp only [star_trivial, discreteSinVec_apply, uniformGrid_def]
  have hterm : ∀ l : Fin m,
      Real.sqrt (2 / (m + 1 : ℝ)) *
          Real.sin (((i.1 + 1 : ℕ) : ℝ) * Real.pi * (((l.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ))) *
        (Real.sqrt (2 / (m + 1 : ℝ)) *
          Real.sin (((j.1 + 1 : ℕ) : ℝ) * Real.pi * (((l.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)))) =
      (1 / (m + 1 : ℝ)) *
        (Real.cos ((((i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) * Real.pi * ((l.1 + 1 : ℕ) : ℝ) /
            (m + 1 : ℝ)) -
          Real.cos ((((i.1 : ℤ) + (j.1 : ℤ) + 2 : ℤ) : ℝ) * Real.pi * ((l.1 + 1 : ℕ) : ℝ) /
            (m + 1 : ℝ))) := fun l ↦ by
    set a := ((i.1 + 1 : ℕ) : ℝ) * Real.pi * (((l.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ))
    set b := ((j.1 + 1 : ℕ) : ℝ) * Real.pi * (((l.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ))
    have ha : a - b = (((i.1 : ℤ) - (j.1 : ℤ) : ℤ) : ℝ) * Real.pi *
        ((l.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ) := by simp only [a, b]; push_cast; ring
    have hb : a + b = (((i.1 : ℤ) + (j.1 : ℤ) + 2 : ℤ) : ℝ) * Real.pi *
        ((l.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ) := by simp only [a, b]; push_cast; ring
    have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ 2 / (m + 1 : ℝ))
    calc Real.sqrt (2 / (m + 1 : ℝ)) * Real.sin a * (Real.sqrt (2 / (m + 1 : ℝ)) * Real.sin b)
        = (Real.sqrt (2 / (m + 1 : ℝ)) * Real.sqrt (2 / (m + 1 : ℝ))) *
            (Real.sin a * Real.sin b) := by ring
      _ = (2 / (m + 1 : ℝ)) * (Real.sin a * Real.sin b) := by rw [hsq]
      _ = (1 / (m + 1 : ℝ)) * (Real.cos (a - b) - Real.cos (a + b)) := by
            rw [Real.cos_sub, Real.cos_add]; ring
      _ = _ := by rw [ha, hb]
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l, ← Finset.mul_sum, Finset.sum_sub_distrib,
    sum_cos_uniformGrid m (k := (i.1 : ℤ) + (j.1 : ℤ) + 2)
      (sin_int_mul_pi_div_two_mul_ne_zero (by omega) (by rw [abs_of_nonneg (by omega)]; omega))]
  by_cases hij : i = j
  · subst hij
    have hev : Even ((i.1 : ℤ) + (i.1 : ℤ) + 2) := ⟨i.1 + 1, by ring⟩
    simp only [ite_true, sub_self, Int.cast_zero, zero_mul, zero_div, Real.cos_zero,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      ite_eq_left_iff.2 (fun h ↦ absurd hev h)]
    field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring
  · have hlt : |(i.1 : ℤ) - (j.1 : ℤ)| < 2 * (m + 1 : ℤ) := by rw [abs_lt]; constructor <;> omega
    have hev_iff : Even ((i.1 : ℤ) - (j.1 : ℤ)) ↔ Even ((i.1 : ℤ) + (j.1 : ℤ) + 2) :=
      ⟨fun ⟨t, ht⟩ ↦ ⟨t + j.1 + 1, by linarith⟩, fun ⟨t, ht⟩ ↦ ⟨t - j.1 - 1, by linarith⟩⟩
    rw [sum_cos_uniformGrid m (sin_int_mul_pi_div_two_mul_ne_zero (by omega) hlt),
      ite_eq_right_iff.2 (fun h ↦ absurd h hij)]
    by_cases he : Even ((i.1 : ℤ) - (j.1 : ℤ))
    · rw [ite_eq_left_iff.2 (fun h ↦ absurd he h),
        ite_eq_left_iff.2 (fun h ↦ absurd (hev_iff.1 he) h)]; ring
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h he),
        ite_eq_right_iff.2 (fun h ↦ absurd (hev_iff.2 h) he)]; ring

/-- Complete orthonormal discrete sine basis of `EuclideanSpace ℝ (Fin m)`. -/
def discreteSinBasis (m : ℕ) : OrthonormalBasis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
  OrthonormalBasis.mk (orthonormal_discreteSinVec m) <| by
    refine le_of_eq (Submodule.eq_top_of_finrank_eq ?_).symm
    rw [finrank_span_eq_card (orthonormal_discreteSinVec m).linearIndependent,
      Fintype.card_fin, finrank_euclideanSpace_fin]
@[simp] theorem coe_discreteSinBasis (m : ℕ) : ⇑(discreteSinBasis m) = discreteSinVec m := by
  exact OrthonormalBasis.coe_mk _ _

/-- Explicit discrete singular values `σ_{jm}` of `deriv2SemiDiscreteOp m`. -/
def deriv2DiscreteSigma (m : ℕ) (j : Fin m) : ℝ :=
  Real.sqrt (1 - (2 / 3 : ℝ) *
      Real.sin (((j.1 + 1 : ℕ) * Real.pi) / (2 * (m + 1 : ℝ))) ^ 2) /
    (4 * ((m + 1 : ℝ) ^ ((3 : ℝ) / 2)) *
      Real.sin (((j.1 + 1 : ℕ) * Real.pi) / (2 * (m + 1 : ℝ))) ^ 2)
theorem deriv2DiscreteSigma_def (m : ℕ) (j : Fin m) :
    deriv2DiscreteSigma m j = Real.sqrt (1 - (2 / 3 : ℝ) *
        Real.sin (((j.1 + 1 : ℕ) * Real.pi) / (2 * (m + 1 : ℝ))) ^ 2) /
      (4 * ((m + 1 : ℝ) ^ ((3 : ℝ) / 2)) *
        Real.sin (((j.1 + 1 : ℕ) * Real.pi) / (2 * (m + 1 : ℝ))) ^ 2) := by rfl

/-- Strict positivity of `sin (((j + 1) π) / (2 (m + 1)))` for `j : Fin m`. -/
theorem sin_half_angle_pos (m : ℕ) (j : Fin m) :
    0 < Real.sin (((j.1 + 1 : ℕ) * Real.pi) / (2 * (m + 1 : ℝ))) := by
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ (by positivity)]
  have hj : ((j.1 + 1 : ℕ) : ℝ) < 2 * (m + 1 : ℝ) := by
    exact_mod_cast (by omega : j.1 + 1 < 2 * (m + 1))
  nlinarith [Real.pi_pos]

/-- Strict positivity of `deriv2DiscreteSigma m j`. -/
theorem deriv2DiscreteSigma_pos (m : ℕ) (j : Fin m) : 0 < deriv2DiscreteSigma m j := by
  rw [deriv2DiscreteSigma_def]
  set θ := ((j.1 + 1 : ℕ) * Real.pi) / (2 * (m + 1 : ℝ))
  have hs := sin_half_angle_pos m j
  have hrad : 0 < 1 - (2 / 3 : ℝ) * Real.sin θ ^ 2 := by
    nlinarith [Real.sin_le_one θ, sq_nonneg (Real.sin θ)]
  positivity

/-- Exact squared singular value formula for `deriv2DiscreteSigma m j`. -/
theorem deriv2DiscreteSigma_sq (m : ℕ) (j : Fin m) :
    deriv2DiscreteSigma m j ^ 2 =
      (1 - (2 / 3 : ℝ) * Real.sin (((j.1 + 1 : ℕ) * Real.pi) / (2 * (m + 1 : ℝ))) ^ 2) /
        (16 * (m + 1 : ℝ) ^ 3 *
          Real.sin (((j.1 + 1 : ℕ) * Real.pi) / (2 * (m + 1 : ℝ))) ^ 4) := by
  rw [deriv2DiscreteSigma_def, div_pow]
  set θ := ((j.1 + 1 : ℕ) * Real.pi) / (2 * (m + 1 : ℝ))
  have hrad : 0 ≤ 1 - (2 / 3 : ℝ) * Real.sin θ ^ 2 := by
    nlinarith [sin_half_angle_pos m j, Real.sin_le_one θ]
  have hrpow : ((m + 1 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = (m + 1 : ℝ) ^ 3 := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity),
      show ((3 : ℝ) / 2) * 2 = (3 : ℝ) by norm_num, ← Real.rpow_natCast]; norm_num
  rw [Real.sq_sqrt hrad, mul_pow, mul_pow, hrpow]; ring

/-- Semi-discrete forward operator `K_m : L²([0, 1]) →L[ℝ] ℝ^m` for `deriv2Kernel`. -/
def deriv2SemiDiscreteOp (m : ℕ) : Lp ℝ 2 unitIccMeasure →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  semiDiscreteOp deriv2Kernel (uniformGrid m) 1
    fun l ↦ (continuous_deriv2Kernel_left (uniformGrid m l)).continuousOn
theorem deriv2SemiDiscreteOp_def (m : ℕ) :
    deriv2SemiDiscreteOp m = semiDiscreteOp deriv2Kernel (uniformGrid m) 1
      fun l ↦ (continuous_deriv2Kernel_left (uniformGrid m l)).continuousOn := by rfl
@[simp] theorem deriv2SemiDiscreteOp_apply (m : ℕ) (f : Lp ℝ 2 unitIccMeasure) (l : Fin m) :
    deriv2SemiDiscreteOp m f l = deriv2Integral f (uniformGrid m l) := by
  rw [deriv2SemiDiscreteOp_def, semiDiscreteOp_apply, one_mul, deriv2Integral_def]

/-- Unnormalized design matrix `T_m ∈ ℝ^{m × m}` for `deriv2Kernel` on `uniformGrid m`. -/
def deriv2DesignMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  designMatrix deriv2Kernel (uniformGrid m) 1
theorem deriv2DesignMatrix_def (m : ℕ) :
    deriv2DesignMatrix m = designMatrix deriv2Kernel (uniformGrid m) 1 := by rfl
@[simp] theorem deriv2DesignMatrix_apply (m : ℕ) (i j : Fin m) :
    deriv2DesignMatrix m i j =
      ∫ y in (0 : ℝ)..1, deriv2Kernel (uniformGrid m i) y * deriv2Kernel (uniformGrid m j) y := by
  rw [deriv2DesignMatrix_def, designMatrix_apply, one_pow, one_mul]

/-- Explicit discrete right singular functions `v_{jm} = σ_{jm}⁻¹ K_m^* w_{jm}` in `L²([0, 1])`. -/
def deriv2DiscreteV (m : ℕ) (j : Fin m) : Lp ℝ 2 unitIccMeasure :=
  (deriv2DiscreteSigma m j)⁻¹ • (deriv2SemiDiscreteOp m).adjoint (discreteSinVec m j)
theorem deriv2DiscreteV_def (m : ℕ) (j : Fin m) :
    deriv2DiscreteV m j =
      (deriv2DiscreteSigma m j)⁻¹ • (deriv2SemiDiscreteOp m).adjoint (discreteSinVec m j) := by rfl

/-- Piecewise-linear hat function centered at `uniformGrid m l` with support width `2 / (m + 1)`. -/
def hatFun (m : ℕ) (l : Fin m) (y : ℝ) : ℝ :=
  max 0 (1 - |y - uniformGrid m l| * (m + 1 : ℝ))
theorem hatFun_def (m : ℕ) (l : Fin m) (y : ℝ) :
    hatFun m l y = max 0 (1 - |y - uniformGrid m l| * (m + 1 : ℝ)) := by rfl
/-- Continuity of `hatFun m l` on `ℝ`. -/
@[fun_prop]
theorem continuous_hatFun (m : ℕ) (l : Fin m) : Continuous (hatFun m l) := by
  change Continuous fun y ↦ max 0 (1 - |y - uniformGrid m l| * (m + 1 : ℝ)); fun_prop
/-- Membership of `hatFun m l` in `L²([0, 1])`. -/
theorem memLp_hatFun (m : ℕ) (l : Fin m) : MemLp (hatFun m l) 2 unitIccMeasure := by
  exact memLp_unitIccMeasure_of_continuousOn (continuous_hatFun m l).continuousOn
/-- Hat basis function `hatFun m l` embedded in `Lp ℝ 2 unitIccMeasure`. -/
def hatFunL2 (m : ℕ) (l : Fin m) : Lp ℝ 2 unitIccMeasure := (memLp_hatFun m l).toLp (hatFun m l)
theorem hatFunL2_def (m : ℕ) (l : Fin m) :
    hatFunL2 m l = (memLp_hatFun m l).toLp (hatFun m l) := by rfl
/-- Almost-everywhere representative of `hatFunL2 m l`. -/
theorem coeFn_hatFunL2 (m : ℕ) (l : Fin m) :
    (hatFunL2 m l : ℝ → ℝ) =ᵐ[unitIccMeasure] hatFun m l := by
  exact MemLp.coeFn_toLp (memLp_hatFun m l)

/-- Tridiagonal discrete Dirichlet Laplacian matrix `D_m ∈ ℝ^{m × m}`. -/
def discreteLaplacian (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if i = j then (2 : ℝ) else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then (-1 : ℝ) else 0
/-- Symmetry of `discreteLaplacian m`. -/
theorem discreteLaplacian_transpose (m : ℕ) :
    (discreteLaplacian m)ᵀ = discreteLaplacian m := by
  ext i j; simp only [Matrix.transpose_apply, discreteLaplacian, Matrix.of_apply]
  split_ifs <;> simp_all [eq_comm, or_comm]

private theorem discreteLaplacian_mulVec_eq (m : ℕ) (w : ℕ → ℝ) (hw0 : w 0 = 0)
    (hwm : w (m + 1) = 0) (i : Fin m) :
    (discreteLaplacian m *ᵥ fun l : Fin m ↦ w (l.1 + 1)) i =
      2 * w (i.1 + 1) - w i.1 - w (i.1 + 2) := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∀ j : Fin m, discreteLaplacian m i j =
      (if i = j then (2 : ℝ) else 0) - (if j.1 + 1 = i.1 then 1 else 0) -
        (if i.1 + 1 = j.1 then 1 else 0) := fun j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · simp [discreteLaplacian]
    · have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
      by_cases h1 : i.1 + 1 = j.1 <;> by_cases h2 : j.1 + 1 = i.1 <;>
        simp [discreteLaplacian, hij, h1, h2]; omega
  simp_rw [hsplit, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul]
  have hs1 : ∑ j : Fin m, (if i = j then 2 * w (j.1 + 1) else 0) = 2 * w (i.1 + 1) := by
    rw [Finset.sum_ite_eq]; simp
  have hs2 : ∑ j : Fin m, (if j.1 + 1 = i.1 then w (j.1 + 1) else 0) = w i.1 := by
    by_cases hi : i.1 = 0
    · rw [hi, hw0, Finset.sum_eq_zero]; intro j _; exact ite_eq_right_iff.2 (by omega)
    · have hi' : 0 < i.1 := Nat.pos_of_ne_zero hi
      let j₀ : Fin m := ⟨i.1 - 1, by omega⟩
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ ite_eq_right_iff.2 fun heq ↦
          absurd (Fin.ext (by dsimp [j₀]; omega)) hj) (fun h ↦ absurd (Finset.mem_univ j₀) h),
        ite_eq_left_iff.2 (fun h ↦ absurd (by dsimp [j₀]; omega) h)]
      simp [j₀, Nat.sub_add_cancel hi']
  have hs3 : ∑ j : Fin m, (if i.1 + 1 = j.1 then w (j.1 + 1) else 0) = w (i.1 + 2) := by
    by_cases him : i.1 + 1 = m
    · rw [show i.1 + 2 = m + 1 by omega, hwm, Finset.sum_eq_zero]
      intro j _; exact ite_eq_right_iff.2 (by omega)
    · let j₀ : Fin m := ⟨i.1 + 1, lt_of_le_of_ne i.isLt him⟩
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ ite_eq_right_iff.2 fun heq ↦
          absurd (Fin.ext (by dsimp [j₀]; omega)) hj) (fun h ↦ absurd (Finset.mem_univ j₀) h),
        ite_eq_left_iff.2 (fun h ↦ absurd (by dsimp [j₀]) h)]
  rw [hs1, hs2, hs3]

/-- Eigenvalue equation `D_m w_{jm} = 4 sin²(((j + 1) π) / (2 (m + 1))) w_{jm}`. -/
theorem discreteLaplacian_mulVec_discreteSinVec (m : ℕ) (j : Fin m) :
    discreteLaplacian m *ᵥ (discreteSinVec m j).ofLp =
      (4 * Real.sin (((j.1 + 1 : ℕ) * Real.pi) / (2 * (m + 1 : ℝ))) ^ 2) •
        (discreteSinVec m j).ofLp := by
  ext i; set α : ℝ := ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (m + 1 : ℝ)
  set c : ℝ := Real.sqrt (2 / (m + 1 : ℝ)); let w : ℕ → ℝ := fun k ↦ c * Real.sin ((k : ℝ) * α)
  have hwm : w (m + 1) = 0 := by
    simp only [w, α, Nat.cast_add, Nat.cast_one]
    rw [mul_div_cancel₀ _ (by positivity : (m : ℝ) + 1 ≠ 0), ← Nat.cast_one, ← Nat.cast_add,
      Real.sin_nat_mul_pi, mul_zero]
  have hvec : (discreteSinVec m j).ofLp = fun l : Fin m ↦ w (l.1 + 1) := by
    ext l; simp only [discreteSinVec_apply, uniformGrid_def, w, c, α]; congr 2; push_cast; ring
  rw [hvec, discreteLaplacian_mulVec_eq m w (by simp [w]) hwm i]
  simp only [Pi.smul_apply, smul_eq_mul, w]
  have htrig : 2 * Real.sin (((i.1 + 1 : ℕ) : ℝ) * α) - Real.sin ((i.1 : ℝ) * α) -
      Real.sin (((i.1 + 2 : ℕ) : ℝ) * α) =
      2 * (1 - Real.cos α) * Real.sin (((i.1 + 1 : ℕ) : ℝ) * α) := by
    have h1 : (i.1 : ℝ) * α = ((i.1 + 1 : ℕ) : ℝ) * α - α := by push_cast; ring
    have h2 : ((i.1 + 2 : ℕ) : ℝ) * α = ((i.1 + 1 : ℕ) : ℝ) * α + α := by push_cast; ring
    rw [h1, h2, Real.sin_sub, Real.sin_add]; ring
  have hhalf : 1 - Real.cos α = 2 * Real.sin (α / 2) ^ 2 := by
    have hcos := Real.cos_two_mul (α / 2); have hsq := Real.sin_sq_add_cos_sq (α / 2)
    rw [show 2 * (α / 2) = α by ring] at hcos; linarith
  have hα2 : α / 2 = ((j.1 + 1 : ℕ) * Real.pi) / (2 * (m + 1 : ℝ)) := by simp only [α]; field_simp
  calc 2 * (c * Real.sin (((i.1 + 1 : ℕ) : ℝ) * α)) - c * Real.sin ((i.1 : ℝ) * α) -
        c * Real.sin (((i.1 + 2 : ℕ) : ℝ) * α)
      = c * (2 * Real.sin (((i.1 + 1 : ℕ) : ℝ) * α) - Real.sin ((i.1 : ℝ) * α) -
          Real.sin (((i.1 + 2 : ℕ) : ℝ) * α)) := by ring
    _ = 4 * Real.sin (α / 2) ^ 2 * (c * Real.sin (((i.1 + 1 : ℕ) : ℝ) * α)) := by
        rw [htrig, hhalf]; ring
    _ = 4 * Real.sin (((j.1 + 1 : ℕ) * Real.pi) / (2 * (m + 1 : ℝ))) ^ 2 *
          (c * Real.sin (((i.1 + 1 : ℕ) : ℝ) * α)) := by rw [hα2]

/-- Second-difference relation `D_m (κ(ξ_{lm}, y))_l = (m + 1)⁻¹ hatFun m i y` on `[0, 1]`. -/
theorem discreteLaplacian_mulVec_deriv2Kernel (m : ℕ) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin m) :
    (discreteLaplacian m *ᵥ fun l : Fin m ↦ deriv2Kernel (uniformGrid m l) y) i =
      (m + 1 : ℝ)⁻¹ * hatFun m i y := by
  let h : ℝ := (m + 1 : ℝ)⁻¹; let w : ℕ → ℝ := fun k ↦ deriv2Kernel ((k : ℝ) * h) y
  have hw0 : w 0 = 0 := by dsimp only [w]; rw [Nat.cast_zero, zero_mul, deriv2Kernel_zero_left hy.1]
  have hwm : w (m + 1) = 0 := by
    dsimp only [w]
    rw [show ((m + 1 : ℕ) : ℝ) * h = 1 by push_cast; exact mul_inv_cancel₀ (by positivity),
      deriv2Kernel_one_left hy.2]
  have hfun : (fun l : Fin m ↦ deriv2Kernel (uniformGrid m l) y) = fun l : Fin m ↦ w (l.1 + 1) := by
    ext l; simp [w, uniformGrid_def, h, div_eq_mul_inv]
  rw [hfun, discreteLaplacian_mulVec_eq m w hw0 hwm i, hatFun_def, uniformGrid_def]; dsimp only [w]
  set a : ℝ := (i.1 : ℝ) * h; set b : ℝ := ((i.1 + 1 : ℕ) : ℝ) * h
  set c : ℝ := ((i.1 + 2 : ℕ) : ℝ) * h
  have hab : a ≤ b := by simp only [a, b]; gcongr; exact_mod_cast Nat.le_succ _
  have hbc : b ≤ c := by simp only [b, c]; gcongr; exact_mod_cast Nat.le_succ _
  have hba : b - a = h := by simp only [a, b]; push_cast; ring
  have hcb : c - b = h := by simp only [b, c]; push_cast; ring
  have hm0 : 0 ≤ (m : ℝ) + 1 := by positivity
  have hm1 : h * (m + 1 : ℝ) = 1 := inv_mul_cancel₀ (by positivity)
  rw [show y - ((i.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ) = y - b by simp only [b, h, div_eq_mul_inv]]
  rcases le_or_gt y a with hya | hay
  · rw [deriv2Kernel_eq_of_ge (hya.trans hab), deriv2Kernel_eq_of_ge hya,
      deriv2Kernel_eq_of_ge (hya.trans (hab.trans hbc)),
      abs_of_nonpos (sub_nonpos.2 (hya.trans hab)), max_eq_left]
    · simp only [a, b, c]; push_cast; ring
    · have h' := mul_le_mul_of_nonneg_right (by linarith : b - a ≤ b - y) hm0
      rw [hba, hm1] at h'; linarith
  · rcases le_or_gt y b with hyb | hby
    · rw [deriv2Kernel_eq_of_ge hyb, deriv2Kernel_eq_of_le hay.le,
        deriv2Kernel_eq_of_ge (hyb.trans hbc), abs_of_nonpos (sub_nonpos.2 hyb), max_eq_right]
      · simp only [a, b, c, h]; push_cast; field_simp; ring
      · have h' := mul_le_mul_of_nonneg_right (by linarith : b - y ≤ b - a) hm0
        rw [hba, hm1] at h'; linarith
    · rcases le_or_gt y c with hyc | hcy
      · rw [deriv2Kernel_eq_of_le hby.le, deriv2Kernel_eq_of_le (hab.trans hby.le),
          deriv2Kernel_eq_of_ge hyc, abs_of_nonneg (sub_nonneg.2 hby.le), max_eq_right]
        · simp only [a, b, c, h]; push_cast; field_simp; ring
        · have h' := mul_le_mul_of_nonneg_right (by linarith : y - b ≤ c - b) hm0
          rw [hcb, hm1] at h'; linarith
      · rw [deriv2Kernel_eq_of_le hby.le, deriv2Kernel_eq_of_le (hab.trans hby.le),
          deriv2Kernel_eq_of_le hcy.le, abs_of_nonneg (sub_nonneg.2 hby.le), max_eq_left]
        · simp only [a, b, c]; push_cast; ring
        · have h' := mul_le_mul_of_nonneg_right (by linarith : c - b ≤ y - b) hm0
          rw [hcb, hm1] at h'; linarith

/-- Affine formula for `hatFun m i` on `[k / (m + 1), (k + 1) / (m + 1)]`. -/
theorem hatFun_on_Icc (m : ℕ) (i : Fin m) (k : ℕ) {y : ℝ}
    (hy1 : (k : ℝ) / (m + 1 : ℝ) ≤ y) (hy2 : y ≤ ((k + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) :
    hatFun m i y = if k = i.1 then y * (m + 1 : ℝ) - i.1
      else if k = i.1 + 1 then i.1 + 2 - y * (m + 1 : ℝ) else 0 := by
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hmul : (k : ℝ) ≤ y * (m + 1 : ℝ) ∧ y * (m + 1 : ℝ) ≤ (k + 1 : ℕ) :=
    ⟨(div_le_iff₀ (by positivity)).1 hy1, (le_div_iff₀ (by positivity)).1 hy2⟩
  have habs : |y - uniformGrid m i| * (m + 1 : ℝ) = |y * (m + 1 : ℝ) - (i.1 + 1 : ℕ)| := by
    rw [uniformGrid_def, ← abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1), ← abs_mul,
      sub_mul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1), div_mul_cancel₀ _ hm1]
  rw [hatFun_def, habs]
  rcases lt_trichotomy k i.1 with hlt | rfl | hgt
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hlt.ne), ite_eq_right_iff.2 (by omega)]
    have hle : y * (m + 1 : ℝ) ≤ (i.1 : ℝ) := hmul.2.trans (by exact_mod_cast hlt)
    rw [abs_of_nonpos (by push_cast; linarith), max_eq_left (by push_cast; linarith)]
  · rw [ite_eq_left_iff.2 (fun h ↦ absurd rfl h),
      abs_of_nonpos (by push_cast at hmul ⊢; linarith [hmul.2]),
      max_eq_right (by push_cast at hmul ⊢; linarith [hmul.1])]
    push_cast; ring
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hgt.ne')]
    by_cases hki1 : k = i.1 + 1
    · subst hki1; rw [ite_eq_left_iff.2 (fun h ↦ absurd rfl h),
        abs_of_nonneg (by push_cast at hmul ⊢; linarith [hmul.1]),
        max_eq_right (by push_cast at hmul ⊢; linarith [hmul.2])]
      push_cast; ring
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hki1)]
      have hge : ((i.1 + 2 : ℕ) : ℝ) ≤ y * (m + 1 : ℝ) :=
        (by exact_mod_cast (by omega : i.1 + 2 ≤ k) : ((i.1 + 2 : ℕ) : ℝ) ≤ k).trans hmul.1
      rw [abs_of_nonneg (by push_cast at hge ⊢; linarith),
        max_eq_left (by push_cast at hge ⊢; linarith)]

private theorem integral_hatFun_subinterval (m : ℕ) (i j : Fin m) (k : ℕ) :
    ∫ y in ((k : ℝ) / (m + 1 : ℝ))..(((k + 1 : ℕ) : ℝ) / (m + 1 : ℝ)),
        hatFun m i y * hatFun m j y =
      (m + 1 : ℝ)⁻¹ *
        ((if k = i.1 ∧ k = j.1 then (1 / 3 : ℝ) else 0) +
          (if k = i.1 + 1 ∧ k = j.1 + 1 then (1 / 3 : ℝ) else 0) +
          (if k = i.1 ∧ k = j.1 + 1 then (1 / 6 : ℝ) else 0) +
          (if k = i.1 + 1 ∧ k = j.1 then (1 / 6 : ℝ) else 0)) := by
  let p : ℕ → ℝ := fun t ↦ (t : ℝ) / (m + 1 : ℝ)
  change ∫ y in p k..p (k + 1), hatFun m i y * hatFun m j y = _
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hpk : p k ≤ p (k + 1) := by simp only [p]; gcongr; exact_mod_cast Nat.le_succ _
  have hsub_var : ∀ f : ℝ → ℝ, ∫ y in p k..p (k + 1), f (y * (m + 1 : ℝ) - k) =
      (m + 1 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..1, f s := fun f ↦ by
    rw [intervalIntegral.integral_comp_mul_right (fun z ↦ f (z - k)) hm1, smul_eq_mul,
      intervalIntegral.integral_comp_sub_right]
    congr 2 <;> [simp [p, div_mul_cancel₀ _ hm1]; simp [p, div_mul_cancel₀ _ hm1, Nat.cast_add]]
  have h_sq0 : ∫ s in (0 : ℝ)..1, s ^ 2 = 1 / 3 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 3 / 3) (x ^ 2) x :=
      fun x _ ↦ ((hasDerivAt_pow 3 x).div_const 3).congr_deriv (by ring)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    norm_num at h; exact h
  have h_sq1 : ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 = 1 / 3 := by
    rw [intervalIntegral.integral_comp_sub_left (fun s : ℝ ↦ s ^ 2) 1, sub_zero, sub_self, h_sq0]
  have h_mix : ∫ s in (0 : ℝ)..1, s * (1 - s) = 1 / 6 := by
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2 - t ^ 3 / 3) (x * (1 - x)) x := fun x _ ↦
      (((hasDerivAt_pow 2 x).div_const 2).fun_sub ((hasDerivAt_pow 3 x).div_const 3)).congr_deriv
        (by ring)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    norm_num at h; exact h
  let P : ℕ → ℝ → ℝ := fun a y ↦
    if k = a then y * (m + 1 : ℝ) - a else if k = a + 1 then a + 2 - y * (m + 1 : ℝ) else 0
  have heq : ∫ y in p k..p (k + 1), hatFun m i y * hatFun m j y =
      ∫ y in p k..p (k + 1), P i.1 y * P j.1 y :=
    intervalIntegral.integral_congr fun y hy ↦ by
      rw [Set.uIcc_of_le hpk] at hy
      rw [hatFun_on_Icc m i k hy.1 hy.2, hatFun_on_Icc m j k hy.1 hy.2]
  rw [heq]
  have hP0 : ∀ a, k = a → ∀ y, P a y = y * (m + 1 : ℝ) - k := fun a ha y ↦ by simp [P, ha]
  have hP1 : ∀ a, k = a + 1 → ∀ y, P a y = 1 - (y * (m + 1 : ℝ) - k) := fun a ha y ↦ by
    dsimp only [P]; rw [ite_eq_right_iff.2 (by omega), ite_eq_left_iff.2 (fun h ↦ absurd ha h)]
    have : (a : ℝ) + 2 = k + 1 := by exact_mod_cast (by omega : a + 2 = k + 1)
    linarith
  have hPnone : ∀ a, k ≠ a → k ≠ a + 1 → ∀ y, P a y = 0 := fun a h0 h1 y ↦ by
    dsimp only [P]
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h h0), ite_eq_right_iff.2 (fun h ↦ absurd h h1)]
  by_cases hi0 : k = i.1
  · by_cases hj0 : k = j.1
    · have hij : i = j := Fin.ext (by omega); subst hij
      simp_rw [hP0 i.1 hi0, ← sq, hsub_var (fun s ↦ s ^ 2), h_sq0]
      rw [ite_eq_left_iff.2 (by omega), ite_eq_right_iff.2 (by omega),
        ite_eq_right_iff.2 (by omega), ite_eq_right_iff.2 (by omega)]; ring
    · by_cases hj1 : k = j.1 + 1
      · simp_rw [hP0 i.1 hi0, hP1 j.1 hj1, hsub_var (fun s ↦ s * (1 - s)), h_mix]
        rw [ite_eq_right_iff.2 (by omega), ite_eq_right_iff.2 (by omega),
          ite_eq_left_iff.2 (by omega), ite_eq_right_iff.2 (by omega)]; ring
      · simp_rw [hPnone j.1 hj0 hj1, mul_zero, intervalIntegral.integral_zero]
        (repeat' rw [ite_eq_right_iff.2 (by omega)]); ring
  · by_cases hi1 : k = i.1 + 1
    · by_cases hj0 : k = j.1
      · have hmul_eq : ∀ y, P i.1 y * P j.1 y =
            (y * (m + 1 : ℝ) - k) * (1 - (y * (m + 1 : ℝ) - k)) :=
          fun y ↦ by rw [hP1 i.1 hi1 y, hP0 j.1 hj0 y, mul_comm]
        simp_rw [hmul_eq, hsub_var (fun s ↦ s * (1 - s)), h_mix]
        rw [ite_eq_right_iff.2 (by omega), ite_eq_right_iff.2 (by omega),
          ite_eq_right_iff.2 (by omega), ite_eq_left_iff.2 (by omega)]; ring
      · by_cases hj1 : k = j.1 + 1
        · have hij : i = j := Fin.ext (by omega); subst hij
          simp_rw [hP1 i.1 hi1, ← sq, hsub_var (fun s ↦ (1 - s) ^ 2), h_sq1]
          rw [ite_eq_right_iff.2 (by omega), ite_eq_left_iff.2 (by omega),
            ite_eq_right_iff.2 (by omega), ite_eq_right_iff.2 (by omega)]; ring
        · simp_rw [hPnone j.1 hj0 hj1, mul_zero, intervalIntegral.integral_zero]
          (repeat' rw [ite_eq_right_iff.2 (by omega)]); ring
    · simp_rw [hPnone i.1 hi0 hi1, zero_mul, intervalIntegral.integral_zero]
      (repeat' rw [ite_eq_right_iff.2 (by omega)]); ring

/-- Mass-matrix identity for hat functions on `[0, 1]`. -/
theorem integral_hatFun_mul_hatFun (m : ℕ) (i j : Fin m) :
    ∫ y in (0 : ℝ)..1, hatFun m i y * hatFun m j y =
      (m + 1 : ℝ)⁻¹ * ((1 : Matrix (Fin m) (Fin m) ℝ) - (1 / 6 : ℝ) • discreteLaplacian m) i j := by
  let p : ℕ → ℝ := fun k ↦ (k : ℝ) / (m + 1 : ℝ)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have him : i.1 < m := i.isLt; have hjm : j.1 < m := j.isLt
  have hsplit := (intervalIntegral.sum_integral_adjacent_intervals (a := p) (n := m + 1)
    (f := fun y ↦ hatFun m i y * hatFun m j y) (μ := volume) fun k _ ↦
      ((continuous_hatFun m i).mul (continuous_hatFun m j)).intervalIntegrable _ _).symm
  rw [show p 0 = 0 by simp [p], show p (m + 1) = 1 by simp [p, div_self hm1]] at hsplit
  have hcongr_sum : ∑ k ∈ Finset.range (m + 1), ∫ y in p k..p (k + 1), hatFun m i y * hatFun m j y =
      (m + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (m + 1),
        ((if k = i.1 ∧ k = j.1 then (1 / 3 : ℝ) else 0) +
          (if k = i.1 + 1 ∧ k = j.1 + 1 then (1 / 3 : ℝ) else 0) +
          (if k = i.1 ∧ k = j.1 + 1 then (1 / 6 : ℝ) else 0) +
          (if k = i.1 + 1 ∧ k = j.1 then (1 / 6 : ℝ) else 0)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ integral_hatFun_subinterval m i j k
  rw [hsplit, hcongr_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  have hsum_single : ∀ (a : ℕ) (ha : a < m + 1) (c : ℝ),
      ∑ k ∈ Finset.range (m + 1), (if k = a then c else 0) = c := fun a ha c ↦ by
    rw [Finset.sum_eq_single a (fun k _ hk ↦ ite_eq_right_iff.2 fun h ↦ absurd h hk)
      (fun h ↦ absurd (Finset.mem_range.2 ha) h), ite_eq_left_iff.2 (fun h ↦ absurd rfl h)]
  have hsum_zero : ∀ (P : ℕ → Prop) [DecidablePred P], (∀ k, ¬ P k) → ∀ c : ℝ,
      ∑ k ∈ Finset.range (m + 1), (if P k then c else 0) = 0 := fun P _ hP c ↦
    Finset.sum_eq_zero fun k _ ↦ ite_eq_right_iff.2 fun h ↦ absurd h (hP k)
  by_cases hij : i = j
  · subst hij
    simp_rw [show ∀ k, (k = i.1 ∧ k = i.1) ↔ k = i.1 by intro k; omega,
      show ∀ k, (k = i.1 + 1 ∧ k = i.1 + 1) ↔ k = i.1 + 1 by intro k; omega]
    rw [hsum_single i.1 (by omega), hsum_single (i.1 + 1) (by omega),
      hsum_zero (fun k ↦ k = i.1 ∧ k = i.1 + 1) (fun k ↦ by omega),
      hsum_zero (fun k ↦ k = i.1 + 1 ∧ k = i.1) (fun k ↦ by omega)]
    simp [discreteLaplacian]; ring
  · rw [hsum_zero (fun k ↦ k = i.1 ∧ k = j.1) (fun k _ ↦ hij (Fin.ext (by omega))),
      hsum_zero (fun k ↦ k = i.1 + 1 ∧ k = j.1 + 1) (fun k _ ↦ hij (Fin.ext (by omega))),
      zero_add, zero_add]
    by_cases hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
    · rcases hadj with h | h
      · simp_rw [show ∀ k, (k = i.1 + 1 ∧ k = j.1) ↔ k = j.1 by intro k; omega]
        rw [hsum_zero (fun k ↦ k = i.1 ∧ k = j.1 + 1) (fun k ↦ by omega),
          hsum_single j.1 (by omega), zero_add]
        simp [Matrix.sub_apply, Matrix.one_apply_ne hij, hij, discreteLaplacian, h]
      · simp_rw [show ∀ k, (k = i.1 ∧ k = j.1 + 1) ↔ k = i.1 by intro k; omega]
        rw [hsum_single i.1 (by omega),
          hsum_zero (fun k ↦ k = i.1 + 1 ∧ k = j.1) (fun k ↦ by omega), add_zero]
        simp [Matrix.sub_apply, Matrix.one_apply_ne hij, hij, discreteLaplacian, h]
    · rw [hsum_zero (fun k ↦ k = i.1 ∧ k = j.1 + 1) (fun k ↦ by omega),
        hsum_zero (fun k ↦ k = i.1 + 1 ∧ k = j.1) (fun k ↦ by omega)]
      simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, Matrix.smul_apply, smul_eq_mul,
        discreteLaplacian, Matrix.of_apply, ite_eq_right_iff.2 (fun h ↦ absurd h hij),
        ite_eq_right_iff.2 (fun h ↦ absurd h hadj)]
      norm_num

/-- Matrix factorization `D_m T_m D_m = (m + 1)⁻³ (I - (1 / 6) D_m)`. -/
theorem discreteLaplacian_mul_deriv2DesignMatrix_mul_discreteLaplacian (m : ℕ) :
    discreteLaplacian m * deriv2DesignMatrix m * discreteLaplacian m =
      ((m + 1 : ℝ)⁻¹ ^ 3) •
        ((1 : Matrix (Fin m) (Fin m) ℝ) - (1 / 6 : ℝ) • discreteLaplacian m) := by
  ext i j
  simp only [Matrix.mul_apply, deriv2DesignMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_congr rfl fun b _ ↦ Finset.sum_mul _ _ _, Finset.sum_comm]
  have hrow : ∀ x : Fin m,
      ∑ b : Fin m, discreteLaplacian m i x * (∫ y in (0 : ℝ)..1,
          deriv2Kernel (uniformGrid m x) y * deriv2Kernel (uniformGrid m b) y) *
        discreteLaplacian m b j =
      ∫ y in (0 : ℝ)..1, (discreteLaplacian m i x * deriv2Kernel (uniformGrid m x) y) *
        ∑ b : Fin m, discreteLaplacian m j b * deriv2Kernel (uniformGrid m b) y := fun x ↦ by
    have h1 : ∑ b : Fin m, discreteLaplacian m i x * (∫ y in (0 : ℝ)..1,
          deriv2Kernel (uniformGrid m x) y * deriv2Kernel (uniformGrid m b) y) *
        discreteLaplacian m b j =
      ∑ b : Fin m, ∫ y in (0 : ℝ)..1, (discreteLaplacian m i x * deriv2Kernel (uniformGrid m x) y) *
        (discreteLaplacian m j b * deriv2Kernel (uniformGrid m b) y) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← Matrix.transpose_apply (discreteLaplacian m) j b, discreteLaplacian_transpose,
        mul_comm _ (discreteLaplacian m j b), ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    rw [h1, ← intervalIntegral.integral_finsetSum (fun b _ ↦
      (by fun_prop : Continuous _).intervalIntegrable 0 1)]
    exact intervalIntegral.integral_congr fun y _ ↦ by rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ ↦ hrow x,
    ← intervalIntegral.integral_finsetSum (fun x _ ↦
      (by fun_prop : Continuous _).intervalIntegrable 0 1)]
  have hprod : ∫ y in (0 : ℝ)..1,
      (∑ x : Fin m, (discreteLaplacian m i x * deriv2Kernel (uniformGrid m x) y) *
        ∑ b : Fin m, discreteLaplacian m j b * deriv2Kernel (uniformGrid m b) y) =
      ((m + 1 : ℝ)⁻¹ ^ 2) * ∫ y in (0 : ℝ)..1, hatFun m i y * hatFun m j y := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hy
    have hLi := discreteLaplacian_mulVec_deriv2Kernel m hy i
    have hLj := discreteLaplacian_mulVec_deriv2Kernel m hy j
    rw [Matrix.mulVec, dotProduct] at hLi hLj; rw [← Finset.sum_mul, hLi, hLj]; ring
  rw [hprod, integral_hatFun_mul_hatFun]; ring

private theorem discreteLaplacian_injective (m : ℕ) :
    Function.Injective (fun z : Fin m → ℝ ↦ discreteLaplacian m *ᵥ z) := by
  change Function.Injective (Matrix.toLin' (discreteLaplacian m))
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz; change discreteLaplacian m *ᵥ z = 0 at hz
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 z
  have hx0 : ∀ k : Fin m, ⟪discreteSinBasis m k, x⟫_ℝ = 0 := fun k ↦ by
    set μk : ℝ := 4 * Real.sin (((k.1 + 1 : ℕ) * Real.pi) / (2 * (m + 1 : ℝ))) ^ 2
    have hμk : 0 < μk := by have hs := sin_half_angle_pos m k; positivity
    have hmul : μk * ⟪discreteSinBasis m k, x⟫_ℝ = 0 := by
      rw [coe_discreteSinBasis, ← real_inner_smul_left]
      have hvec : μk • discreteSinVec m k =
          WithLp.toLp 2 (discreteLaplacian m *ᵥ (discreteSinVec m k).ofLp) := by
        ext l; exact congrFun (discreteLaplacian_mulVec_discreteSinVec m k).symm l
      rw [hvec, EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, x]
      rw [Matrix.dotProduct_mulVec,
        show z ᵥ* discreteLaplacian m = (discreteLaplacian m)ᵀ *ᵥ z from
          (Matrix.mulVec_transpose (discreteLaplacian m) z).symm,
        discreteLaplacian_transpose, hz, zero_dotProduct]
    exact (mul_eq_zero.1 hmul).resolve_left hμk.ne'
  have hx : x = 0 := by
    rw [← (discreteSinBasis m).sum_repr' x]; simp only [hx0, zero_smul, Finset.sum_const_zero]
  exact congrArg WithLp.ofLp hx

/-- Eigenvalue equation `T_m w_{jm} = σ_{jm}^2 w_{jm}` for `deriv2DesignMatrix m`. -/
theorem deriv2DesignMatrix_mulVec_discreteSinVec (m : ℕ) (j : Fin m) :
    deriv2DesignMatrix m *ᵥ (discreteSinVec m j).ofLp =
      (deriv2DiscreteSigma m j ^ 2) • (discreteSinVec m j).ofLp := by
  set w := (discreteSinVec m j).ofLp
  set s := Real.sin (((j.1 + 1 : ℕ) * Real.pi) / (2 * (m + 1 : ℝ)))
  set μ : ℝ := 4 * s ^ 2
  have hs : s ≠ 0 := (sin_half_angle_pos m j).ne'
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hμ : 0 < μ := by positivity
  have hDw : discreteLaplacian m *ᵥ w = μ • w := discreteLaplacian_mulVec_discreteSinVec m j
  have hLHS : (discreteLaplacian m * deriv2DesignMatrix m * discreteLaplacian m) *ᵥ w =
      μ • (discreteLaplacian m *ᵥ (deriv2DesignMatrix m *ᵥ w)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDw,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
  have hRHS : (discreteLaplacian m * deriv2DesignMatrix m * discreteLaplacian m) *ᵥ w =
      ((m + 1 : ℝ)⁻¹ ^ 3 * (1 - μ / 6)) • w := by
    rw [discreteLaplacian_mul_deriv2DesignMatrix_mul_discreteLaplacian,
      Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hDw]
    ext l; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  refine discreteLaplacian_injective m (smul_right_injective _ hμ.ne' ?_)
  change μ • (discreteLaplacian m *ᵥ (deriv2DesignMatrix m *ᵥ w)) =
    μ • (discreteLaplacian m *ᵥ ((deriv2DiscreteSigma m j ^ 2) • w))
  rw [← hLHS, hRHS, Matrix.mulVec_smul, hDw, smul_smul, smul_smul]
  congr 1; rw [deriv2DiscreteSigma_sq]
  change (m + 1 : ℝ)⁻¹ ^ 3 * (1 - (4 * s ^ 2) / 6) =
    (4 * s ^ 2) * ((1 - (2 / 3 : ℝ) * s ^ 2) / (16 * (m + 1 : ℝ) ^ 3 * s ^ 4)) * (4 * s ^ 2)
  field_simp [hs, hm1]; ring

private theorem deriv2_svd_bundle (m : ℕ) :
    Orthonormal ℝ (deriv2DiscreteV m) ∧
      (∀ j, deriv2SemiDiscreteOp m (deriv2DiscreteV m j) =
        deriv2DiscreteSigma m j • discreteSinVec m j) ∧
      (∀ j, (deriv2SemiDiscreteOp m).adjoint (discreteSinVec m j) =
        deriv2DiscreteSigma m j • deriv2DiscreteV m j) ∧
      Submodule.span ℝ (Set.range (deriv2DiscreteV m)) =
        (LinearMap.ker (deriv2SemiDiscreteOp m :
          Lp ℝ 2 unitIccMeasure →ₗ[ℝ] EuclideanSpace ℝ (Fin m)))ᗮ ∧
      (∀ f : Lp ℝ 2 unitIccMeasure,
        (LinearMap.ker (deriv2SemiDiscreteOp m :
          Lp ℝ 2 unitIccMeasure →ₗ[ℝ] EuclideanSpace ℝ (Fin m)))ᗮ.starProjection f =
          ∑ j : Fin m, ⟪f, deriv2DiscreteV m j⟫_ℝ • deriv2DiscreteV m j) := by
  have h := semiDiscrete_svd_of_designMatrix_eig deriv2Kernel (uniformGrid m) 1
    (fun l ↦ (continuous_deriv2Kernel_left (uniformGrid m l)).continuousOn)
    (discreteSinVec m) (orthonormal_discreteSinVec m)
    (fun j ↦ deriv2DiscreteSigma m j ^ 2)
    (fun j ↦ sq_pos_of_pos (deriv2DiscreteSigma_pos m j))
    (deriv2DesignMatrix_mulVec_discreteSinVec m)
  dsimp only at h; simp only [Real.sqrt_sq (deriv2DiscreteSigma_pos m _).le] at h; exact h

/-- Orthonormality of the discrete singular functions `deriv2DiscreteV m` in `L²([0, 1])`. -/
theorem orthonormal_deriv2DiscreteV (m : ℕ) : Orthonormal ℝ (deriv2DiscreteV m) := by
  exact (deriv2_svd_bundle m).1
/-- Forward SVD relation `K_m v_{jm} = σ_{jm} w_{jm}`. -/
theorem deriv2SemiDiscreteOp_apply_v (m : ℕ) (j : Fin m) :
    deriv2SemiDiscreteOp m (deriv2DiscreteV m j) =
      deriv2DiscreteSigma m j • discreteSinVec m j := by exact (deriv2_svd_bundle m).2.1 j
/-- Adjoint SVD relation `K_m^* w_{jm} = σ_{jm} v_{jm}`. -/
theorem deriv2SemiDiscreteOp_adjoint_u (m : ℕ) (j : Fin m) :
    (deriv2SemiDiscreteOp m).adjoint (discreteSinVec m j) =
      deriv2DiscreteSigma m j • deriv2DiscreteV m j := by exact (deriv2_svd_bundle m).2.2.1 j
/-- The span of `deriv2DiscreteV m` equals `(ker K_m)ᗮ`. -/
theorem span_deriv2DiscreteV_eq_orthogonal_ker (m : ℕ) :
    Submodule.span ℝ (Set.range (deriv2DiscreteV m)) =
      (LinearMap.ker (deriv2SemiDiscreteOp m :
        Lp ℝ 2 unitIccMeasure →ₗ[ℝ] EuclideanSpace ℝ (Fin m)))ᗮ := by
  exact (deriv2_svd_bundle m).2.2.2.1
/-- Orthogonal projection onto `(ker K_m)ᗮ` expanded in `deriv2DiscreteV m`. -/
theorem starProjection_orthogonal_ker_deriv2SemiDiscreteOp (m : ℕ) (f : Lp ℝ 2 unitIccMeasure) :
    (LinearMap.ker (deriv2SemiDiscreteOp m :
        Lp ℝ 2 unitIccMeasure →ₗ[ℝ] EuclideanSpace ℝ (Fin m)))ᗮ.starProjection f =
      ∑ j : Fin m, ⟪f, deriv2DiscreteV m j⟫_ℝ • deriv2DiscreteV m j := by
  exact (deriv2_svd_bundle m).2.2.2.2 f
/-- Expansion of `deriv2DiscreteV m j` in kernel slices `κ(ξ_{lm}, ·)`. -/
theorem deriv2DiscreteV_eq_sum_kernelSliceL2 (m : ℕ) (j : Fin m) :
    deriv2DiscreteV m j = (deriv2DiscreteSigma m j)⁻¹ • ∑ l : Fin m,
      discreteSinVec m j l • kernelSliceL2 deriv2Kernel (uniformGrid m l)
        (continuous_deriv2Kernel_left _).continuousOn := by
  rw [deriv2DiscreteV_def, deriv2SemiDiscreteOp_def, semiDiscreteOp_adjoint, one_smul]

/-- The span of `deriv2DiscreteV m` equals the span of the kernel slices `κ(ξ_{lm}, ·)`. -/
theorem span_deriv2DiscreteV_eq_span_kernelSliceL2 (m : ℕ) :
    Submodule.span ℝ (Set.range (deriv2DiscreteV m)) =
      Submodule.span ℝ (Set.range fun l : Fin m ↦
        kernelSliceL2 deriv2Kernel (uniformGrid m l)
          (continuous_deriv2Kernel_left _).continuousOn) := by
  refine le_antisymm (Submodule.span_le.2 ?_) ?_
  · rintro _ ⟨j, rfl⟩; rw [deriv2DiscreteV_eq_sum_kernelSliceL2]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
  · rw [span_deriv2DiscreteV_eq_orthogonal_ker]; refine Submodule.span_le.2 ?_
    rintro _ ⟨l, rfl⟩ f hf; rw [LinearMap.mem_ker] at hf
    have hf0 : deriv2SemiDiscreteOp m f l = 0 := by simpa using congrArg (fun u ↦ u l) hf
    change ⟪f, kernelSliceL2 deriv2Kernel (uniformGrid m l) _⟫_ℝ = 0
    rwa [deriv2SemiDiscreteOp_def, semiDiscreteOp_apply, one_mul,
      ← inner_kernelSliceL2_left, real_inner_comm] at hf0

/-- Ansatz subspace `span(deriv2DiscreteV m)` equals hat-spline subspace `span(hatFunL2 m)`. -/
theorem span_deriv2DiscreteV_eq_span_hatFunL2 (m : ℕ) :
    Submodule.span ℝ (Set.range (deriv2DiscreteV m)) =
      Submodule.span ℝ (Set.range (hatFunL2 m)) := by
  let κSlice : Fin m → Lp ℝ 2 unitIccMeasure := fun l ↦
    kernelSliceL2 deriv2Kernel (uniformGrid m l) (continuous_deriv2Kernel_left _).continuousOn
  have hsum_ae : ∀ (c : Fin m → ℝ) (s : Finset (Fin m)),
      (∑ l ∈ s, c l • κSlice l : Lp ℝ 2 unitIccMeasure) =ᵐ[unitIccMeasure]
        fun z ↦ ∑ l ∈ s, c l * deriv2Kernel (uniformGrid m l) z := by
    intro c s; classical
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 unitIccMeasure
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (c a • κSlice a) (∑ l ∈ s, c l • κSlice l),
          Lp.coeFn_smul (c a) (κSlice a),
          coeFn_kernelSliceL2 deriv2Kernel (uniformGrid m a) _, ih] with z hadd hsmul hka hs
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hka, hs, Finset.sum_insert ha]
  have hhat_eq : ∀ i : Fin m, hatFunL2 m i =
      (m + 1 : ℝ) • ∑ l : Fin m, discreteLaplacian m i l • κSlice l := by
    intro i; refine Lp.ext ?_
    filter_upwards [coeFn_hatFunL2 m i,
      Lp.coeFn_smul (m + 1 : ℝ) (∑ l : Fin m, discreteLaplacian m i l • κSlice l),
      hsum_ae (discreteLaplacian m i) Finset.univ,
      ae_restrict_mem measurableSet_Icc] with y hy_hat hy_smul hy_sum hy_icc
    rw [hy_hat, hy_smul, Pi.smul_apply, smul_eq_mul, hy_sum]
    have hD := discreteLaplacian_mulVec_deriv2Kernel m hy_icc i
    rw [Matrix.mulVec, dotProduct] at hD
    rw [hD, ← mul_assoc, mul_inv_cancel₀ (by positivity : (m + 1 : ℝ) ≠ 0), one_mul]
  have hhat_le : Submodule.span ℝ (Set.range (hatFunL2 m)) ≤
      Submodule.span ℝ (Set.range κSlice) := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩; rw [hhat_eq i]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)))
  have hκ_le : Submodule.span ℝ (Set.range κSlice) ≤
      Submodule.span ℝ (Set.range (hatFunL2 m)) := by
    have hsurj := (LinearMap.injective_iff_surjective
      (f := Matrix.toLin' (discreteLaplacian m))).1 (discreteLaplacian_injective m)
    refine Submodule.span_le.2 ?_; rintro _ ⟨i, rfl⟩; classical
    obtain ⟨α, hα⟩ := hsurj (Pi.single i (1 : ℝ))
    have hα' : discreteLaplacian m *ᵥ α = Pi.single i (1 : ℝ) := by
      simpa [Matrix.toLin'_apply] using hα
    have hκ_eq : κSlice i = ∑ l : Fin m, α l • ((m + 1 : ℝ)⁻¹ • hatFunL2 m l) := by
      have hterm1 : ∀ l : Fin m, α l • ((m + 1 : ℝ)⁻¹ • hatFunL2 m l) =
          ∑ j : Fin m, (α l * discreteLaplacian m l j) • κSlice j := fun l ↦ by
        have hstep : (m + 1 : ℝ)⁻¹ • hatFunL2 m l =
            ∑ j : Fin m, discreteLaplacian m l j • κSlice j := by
          rw [hhat_eq l, smul_smul, inv_mul_cancel₀ (by positivity : (m + 1 : ℝ) ≠ 0), one_smul]
        rw [hstep, Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]
      simp_rw [hterm1]; rw [Finset.sum_comm]
      have hterm2 : ∀ j : Fin m,
          ∑ l : Fin m, (α l * discreteLaplacian m l j) • κSlice j =
            (Pi.single (M := fun _ : Fin m ↦ ℝ) i (1 : ℝ) j) • κSlice j := fun j ↦ by
        rw [← Finset.sum_smul]
        have hsum_tr : ∑ l : Fin m, α l * discreteLaplacian m l j =
            Pi.single (M := fun _ : Fin m ↦ ℝ) i (1 : ℝ) j := by
          refine (Finset.sum_congr rfl fun l _ ↦ ?_).trans (congrFun hα' j)
          rw [← Matrix.transpose_apply (discreteLaplacian m) j l, discreteLaplacian_transpose,
            mul_comm]
        rw [hsum_tr]
      simp_rw [hterm2]
      rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
        (fun h ↦ absurd (Finset.mem_univ i) h)]; simp
    rw [hκ_eq]
    exact Submodule.sum_mem _ fun l _ ↦
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩))
  exact (span_deriv2DiscreteV_eq_span_kernelSliceL2 m).trans (le_antisymm hhat_le hκ_le).symm

/-- Grid-sum formula for `⟪sinBasisL2 n, deriv2DiscreteV m j⟫_ℝ`. -/
theorem inner_sinBasisL2_deriv2DiscreteV (m : ℕ) (j : Fin m) (n : ℕ) :
    ⟪sinBasisL2 n, deriv2DiscreteV m j⟫_ℝ =
      (deriv2DiscreteSigma m j)⁻¹ * deriv2SingularValue n *
        ∑ l : Fin m, sinBasisFun n (uniformGrid m l) * discreteSinVec m j l := by
  rw [deriv2DiscreteV_def, inner_smul_right, ContinuousLinearMap.adjoint_inner_right,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hcoord : ∀ l : Fin m, (deriv2SemiDiscreteOp m (sinBasisL2 n)).ofLp l =
      deriv2SingularValue n * sinBasisFun n (uniformGrid m l) := fun l ↦ by
    rw [deriv2SemiDiscreteOp_apply, deriv2Integral_sinBasisL2 n (uniformGrid_mem_Icc m l)]
  have hsum_eq : ∑ l : Fin m,
      (discreteSinVec m j).ofLp l * (star ((deriv2SemiDiscreteOp m (sinBasisL2 n)).ofLp)) l =
      deriv2SingularValue n *
        ∑ l : Fin m, sinBasisFun n (uniformGrid m l) * discreteSinVec m j l := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Pi.star_apply, star_trivial, hcoord l]; change discreteSinVec m j l * _ = _; ring
  rw [hsum_eq]; ring

/-- Closed-form aliasing identity for `⟪sinBasisL2 n, deriv2DiscreteV m j⟫_ℝ` modulo `2 (m + 1)`. -/
theorem inner_sinBasisL2_deriv2DiscreteV_eq (m : ℕ) (j : Fin m) (n : ℕ) :
    ⟪sinBasisL2 n, deriv2DiscreteV m j⟫_ℝ =
      if (n + 1) % (2 * (m + 1)) = j.1 + 1 then
        Real.sqrt (m + 1 : ℝ) * deriv2SingularValue n / deriv2DiscreteSigma m j
      else if (n + 1) % (2 * (m + 1)) = 2 * (m + 1) - (j.1 + 1) then
        -(Real.sqrt (m + 1 : ℝ) * deriv2SingularValue n / deriv2DiscreteSigma m j)
      else 0 := by
  rw [inner_sinBasisL2_deriv2DiscreteV]
  have hjm : j.1 < m := j.isLt
  set N : ℕ := 2 * (m + 1); set r : ℕ := (n + 1) % N; set q : ℕ := (n + 1) / N
  have hdiv : N * q + r = n + 1 := Nat.div_add_mod (n + 1) N
  have hr_lt : r < N := Nat.mod_lt (n + 1) (by positivity)
  have hsin_mod : ∀ l : Fin m,
      Real.sin (((n + 1 : ℕ) : ℝ) * Real.pi * uniformGrid m l) =
        Real.sin ((r : ℝ) * Real.pi * uniformGrid m l) := fun l ↦ by
    have heq : ((n + 1 : ℕ) : ℝ) * Real.pi * uniformGrid m l =
        (r : ℝ) * Real.pi * uniformGrid m l + ((q * (l.1 + 1) : ℕ) : ℝ) * (2 * Real.pi) := by
      rw [← hdiv, uniformGrid_def]; simp only [N]; push_cast
      field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring
    rw [heq, Real.sin_add_nat_mul_two_pi]
  have hsqrt_id : Real.sqrt 2 = Real.sqrt (m + 1 : ℝ) * Real.sqrt (2 / (m + 1 : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
  have h_dot : ∀ k : Fin m, ∑ l : Fin m, discreteSinVec m k l * discreteSinVec m j l =
      if k = j then 1 else 0 := fun k ↦ by
    have horth := orthonormal_iff_ite.1 (orthonormal_discreteSinVec m) j k
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at horth; simpa [eq_comm] using horth
  by_cases hr0 : r = 0
  · rw [ite_eq_right_iff.2 (by omega), ite_eq_right_iff.2 (by omega)]
    have hz : ∀ l : Fin m, sinBasisFun n (uniformGrid m l) = 0 := fun l ↦ by
      rw [sinBasisFun_def, hsin_mod l, hr0]; simp
    simp [hz]
  · by_cases hrm : r = m + 1
    · rw [ite_eq_right_iff.2 (by omega), ite_eq_right_iff.2 (by omega)]
      have hz : ∀ l : Fin m, sinBasisFun n (uniformGrid m l) = 0 := fun l ↦ by
        rw [sinBasisFun_def, hsin_mod l, hrm, uniformGrid_def]
        have heq : ((m + 1 : ℕ) : ℝ) * Real.pi * (((l.1 + 1 : ℕ) : ℝ) / (m + 1 : ℝ)) =
            ((l.1 + 1 : ℕ) : ℝ) * Real.pi := by
          push_cast; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
        rw [heq, Real.sin_nat_mul_pi, mul_zero]
      simp [hz]
    · by_cases hr_lt_m : r < m + 1
      · let k : Fin m := ⟨r - 1, by omega⟩
        have hk1 : k.1 + 1 = r := by simp [k]; omega
        have hpos : ∀ l : Fin m, sinBasisFun n (uniformGrid m l) =
            Real.sqrt (m + 1 : ℝ) * discreteSinVec m k l := fun l ↦ by
          rw [sinBasisFun_def, hsin_mod l, discreteSinVec_apply, hsqrt_id, hk1]; ring
        simp_rw [hpos, mul_assoc, ← Finset.mul_sum, h_dot k]
        by_cases hkj : k = j
        · have hrj : r = j.1 + 1 := by rw [← hk1, hkj]
          rw [ite_eq_left_iff.2 (fun h ↦ absurd hkj h),
            ite_eq_left_iff.2 (fun h ↦ absurd hrj h)]; ring
        · have hrj : r ≠ j.1 + 1 := fun h ↦ hkj (Fin.ext (by omega))
          rw [ite_eq_right_iff.2 (fun h ↦ absurd h hkj),
            ite_eq_right_iff.2 (fun h ↦ absurd h hrj), ite_eq_right_iff.2 (by omega)]; simp
      · let k : Fin m := ⟨2 * (m + 1) - r - 1, by omega⟩
        have hk2 : N - (k.1 + 1) = r := by simp [N, k]; omega
        have hneg : ∀ l : Fin m, sinBasisFun n (uniformGrid m l) =
            -(Real.sqrt (m + 1 : ℝ) * discreteSinVec m k l) := fun l ↦ by
          rw [sinBasisFun_def, hsin_mod l, discreteSinVec_apply, hsqrt_id]
          have heq : (r : ℝ) * Real.pi * uniformGrid m l =
              ((l.1 + 1 : ℕ) : ℝ) * (2 * Real.pi) -
                ((k.1 + 1 : ℕ) : ℝ) * Real.pi * uniformGrid m l := by
            rw [← hk2, uniformGrid_def, Nat.cast_sub (by simp [N, k]; omega : k.1 + 1 ≤ N)]
            simp only [N]; push_cast; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]
          rw [heq, Real.sin_nat_mul_two_pi_sub]; ring
        simp_rw [hneg, neg_mul, Finset.sum_neg_distrib, mul_assoc, ← Finset.mul_sum, h_dot k]
        have hne1 : r ≠ j.1 + 1 := by omega
        rw [ite_eq_right_iff.2 (fun h ↦ absurd h hne1)]
        by_cases hkj : k = j
        · have hrj : r = N - (j.1 + 1) := by rw [← hk2, hkj]
          rw [ite_eq_left_iff.2 (fun h ↦ absurd hkj h),
            ite_eq_left_iff.2 (fun h ↦ absurd hrj h)]; ring
        · have hrj : r ≠ N - (j.1 + 1) := fun h ↦ hkj (Fin.ext (by omega))
          rw [ite_eq_right_iff.2 (fun h ↦ absurd h hkj),
            ite_eq_right_iff.2 (fun h ↦ absurd h hrj)]; simp

/-- For `n < m`, `sinBasisL2 n` is orthogonal to `deriv2DiscreteV m j` unless `n = j.1`. -/
theorem inner_sinBasisL2_deriv2DiscreteV_eq_of_lt (m : ℕ) (j : Fin m) {n : ℕ} (hn : n < m) :
    ⟪sinBasisL2 n, deriv2DiscreteV m j⟫_ℝ =
      if n = j.1 then Real.sqrt (m + 1 : ℝ) * deriv2SingularValue n / deriv2DiscreteSigma m j
      else 0 := by
  have hjm : j.1 < m := j.isLt
  rw [inner_sinBasisL2_deriv2DiscreteV_eq, Nat.mod_eq_of_lt (by omega)]
  by_cases hnj : n = j.1
  · simp [hnj]
  · rw [ite_eq_right_iff.2 (by omega), ite_eq_right_iff.2 (by omega),
      ite_eq_right_iff.2 (fun h ↦ absurd h hnj)]

/-- Diagonal inner product `⟪sinBasisL2 j.1, deriv2DiscreteV m j⟫_ℝ`. -/
theorem inner_sinBasisL2_deriv2DiscreteV_self (m : ℕ) (j : Fin m) :
    ⟪sinBasisL2 j.1, deriv2DiscreteV m j⟫_ℝ =
      Real.sqrt (m + 1 : ℝ) * deriv2SingularValue j.1 / deriv2DiscreteSigma m j := by
  rw [inner_sinBasisL2_deriv2DiscreteV_eq_of_lt m j j.isLt]; simp

end DiscreteDeriv2Decomposition

end Papers.arxiv_2401_16250
