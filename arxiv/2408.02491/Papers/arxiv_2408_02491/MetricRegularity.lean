module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil,
   "Non-Hermitian-Hamiltonian-induced unitarity and optional physical inner products in Hilbert
   space", arXiv:2408.02491 (v1), https://arxiv.org/abs/2408.02491v1, DOI:
   https://doi.org/10.1016/j.physleta.2024.129782. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02491.FourLevelModel
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Papers.arxiv_2408_02491.SpectralExtensions
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Metric Regularity, Minimal Anisotropy, and Near-EP Behaviour

Formalization of four-level minimal anisotropy, non-analyticity of minimal metrics at
$t = \pm 1$, and near-exceptional-point rescaling/flatness across Sections 3.1, 5.1, and 5.2 of
Miloslav Znojil, *Non-Hermitian-Hamiltonian-induced unitarity and optional physical inner products
in Hilbert space*, `arXiv:2408.02491v1`, complementing `TwoLevelModel`, `FourLevelModel`, and
`SpectralExtensions`.

## Main declarations

* Section 5.1 (`Eq. miiafa`, minimal anisotropy): `fourLevelMetric0_minimal_anisotropy`.
* Sections 3.1 and 5.1 (non-analyticity at $t = \pm 1$): `twoLevelSqrt_neg`,
  `not_differentiableAt_twoLevelSqrt`, `not_differentiableAt_twoLevelMetric0_entry`,
  `not_differentiableAt_twoLevelMinimalMetric_entry`,
  `not_differentiableAt_fourLevelMetric0_entry`,
  `not_differentiableAt_fourLevelMinimalMetric_entry`, `not_differentiableAt_twoLevelMetric0`,
  `not_differentiableAt_twoLevelMinimalMetric`, `not_differentiableAt_fourLevelMetric0`,
  `not_differentiableAt_fourLevelMinimalMetric`.
* Section 5.2 & `Figure sizacali` (parity, rescaled EP limit, and near-EP $O(t^2)$ flatness):
  `fourLevelH_neg`, `fourLevelMetric0_neg`, `fourLevelMetric_neg`,
  `fourLevelMetric_rescaled_zero`, `hasDerivAt_twoLevelSqrt_zero`,
  `fourLevelMetric_rescaled_entry_hasDerivAt_zero`,
  `fourLevelMetric_rescaled_trace_hasDerivAt_zero`, `fourLevelMetric_rescaled_det`,
  `fourLevelMetric_rescaled_det_hasDerivAt_zero`, `fourLevelMetric_rescaled_hasDerivAt_zero`,
  `fourLevelMetric_rescaled_even_in_t`.

## Source correspondence (`13arev.tex`, `arXiv:2408.02491v1`)

* Section 5.1 (`13arev.tex:1168`, `Eq. miiafa`): `fourLevelMetric0_minimal_anisotropy`.
* Sections 3.1 and 5.1 (`13arev.tex:1232-1236`): `twoLevelSqrt_neg` ..
  `not_differentiableAt_fourLevelMinimalMetric`.
* Section 5.2 & `Figure sizacali` (`13arev.tex:1321-1335`): `fourLevelH_neg` ..
  `fourLevelMetric_rescaled_even_in_t`.
-/

public section

namespace Papers.arxiv_2408_02491

open Matrix Polynomial PaperLib PaperLib.Matrix
open scoped ComplexOrder

/-! ### Part 1: Four-Level Minimal Anisotropy (`Section 5.1`, `Eq. miiafa`) -/

section FourLevelMinimalAnisotropy

private noncomputable def fourLevelOrthP : Matrix (Fin 4) (Fin 4) ℂ :=
  mat4 1 (-sqrt3C) (-sqrt3C) 1
       sqrt3C (-1) 1 (-sqrt3C)
       sqrt3C 1 1 sqrt3C
       1 sqrt3C (-sqrt3C) (-1)

private lemma fourLevelOrthP_transpose_mul_self :
    fourLevelOrthPᵀ * fourLevelOrthP = (8 : ℂ) • 1 := by
  rw [fourLevelOrthP, mat4_transpose, mat4_one]; ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four,
    mat4_def, Matrix.of_apply]
  all_goals ring_nf
  all_goals simp only [sqrt3C_sq]
  all_goals ring

private lemma fourLevelOrthP_mul_transpose :
    fourLevelOrthP * fourLevelOrthPᵀ = (8 : ℂ) • 1 := by
  rw [fourLevelOrthP, mat4_transpose, mat4_one]; ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four,
    mat4_def, Matrix.of_apply]
  all_goals ring_nf
  all_goals simp only [sqrt3C_sq]
  all_goals ring

private lemma fourLevelOrthP_conjTranspose : fourLevelOrthPᴴ = fourLevelOrthPᵀ := by
  rw [fourLevelOrthP, mat4_conjTranspose, mat4_transpose]
  simp only [star_one, star_neg, star_sqrt3C]

private lemma fourLevelOrthP_conj_H {t : ℝ} (ht : t ^ 2 ≤ 1) :
    fourLevelOrthPᵀ * fourLevelH t * fourLevelOrthP =
      let s : ℂ := (Real.sqrt (1 - t ^ 2) : ℂ)
      mat4 32 (8 * sqrt3C * (s + 1)) 0 0
           (8 * sqrt3C * (1 - s)) 32 (-16 * (s + 1)) 0
           0 (16 * (s - 1)) 32 (8 * sqrt3C * (s + 1))
           0 0 (8 * sqrt3C * (1 - s)) 32 := by
  have hs : twoLevelSqrt t = (Real.sqrt (1 - t ^ 2) : ℂ) := twoLevelSqrt_of_sq_le_one ht
  have hsq3 : sqrt3C ^ 3 = 3 * sqrt3C := by rw [pow_succ, sqrt3C_sq]
  dsimp only
  rw [fourLevelOrthP, fourLevelH_def, hs, mat4_transpose]; ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Fin.sum_univ_four, mat4_def, Matrix.of_apply]
  all_goals ring_nf
  all_goals simp only [sqrt3C_sq, hsq3]
  all_goals ring

private lemma fourLevelOrthP_conj_metric0 {t : ℝ} (ht : t ^ 2 ≤ 1) :
    fourLevelOrthPᵀ * fourLevelMetric0 t * fourLevelOrthP =
      let s : ℂ := (Real.sqrt (1 - t ^ 2) : ℂ)
      (8 : ℂ) • Matrix.diagonal
        (vec4 ((1 - s) ^ 3) ((1 - s) ^ 2 * (1 + s)) ((1 - s) * (1 + s) ^ 2) ((1 + s) ^ 3)) := by
  have hs : twoLevelSqrt t = (Real.sqrt (1 - t ^ 2) : ℂ) := twoLevelSqrt_of_sq_le_one ht
  have hsq3 : sqrt3C ^ 3 = 3 * sqrt3C := by rw [pow_succ, sqrt3C_sq]
  have ht2 : (t : ℂ) ^ 2 = 1 - (Real.sqrt (1 - t ^ 2) : ℂ) ^ 2 := by
    have hsq : (Real.sqrt (1 - t ^ 2) : ℂ) ^ 2 = 1 - (t : ℂ) ^ 2 := by
      norm_cast; exact Real.sq_sqrt (sub_nonneg.mpr ht)
    linear_combination hsq
  dsimp only
  rw [fourLevelOrthP, fourLevelMetric0_def, hs, mat4_transpose]
  ext i j; fin_cases i <;> fin_cases j
  all_goals simp [Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_four,
    mat4_def, Matrix.of_apply, vec4_def]
  all_goals ring_nf
  all_goals simp only [sqrt3C_sq, hsq3, ht2]
  all_goals ring

private lemma rayleigh_bounds_and_eigenvector_of_hermitian {Θ : Matrix (Fin 4) (Fin 4) ℂ}
    (hHerm : Θ.IsHermitian) {μ₁ μ₄ : ℝ} (hlo : ∀ i : Fin 4, μ₁ ≤ hHerm.eigenvalues i)
    (hhi : ∀ i : Fin 4, hHerm.eigenvalues i ≤ μ₄) (v : Fin 4 → ℂ)
    (hv_norm : (star v ⬝ᵥ v).re = 8) :
    (8 * μ₁ ≤ (star v ⬝ᵥ (Θ *ᵥ v)).re ∧ (star v ⬝ᵥ (Θ *ᵥ v)).re ≤ 8 * μ₄) ∧
      ((star v ⬝ᵥ (Θ *ᵥ v)).re = 8 * μ₁ → Θ *ᵥ v = (μ₁ : ℂ) • v) := by
  let U : Matrix (Fin 4) (Fin 4) ℂ := (hHerm.eigenvectorUnitary : Matrix (Fin 4) (Fin 4) ℂ)
  let w : Fin 4 → ℂ := star U *ᵥ v
  have hUw : U *ᵥ w = v := by
    dsimp [w, U]
    rw [Matrix.mulVec_mulVec, ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.one_mulVec]
  have hUstarU : Uᴴ * U = 1 := by
    simp only [U, ← star_eq_conjTranspose, Unitary.coe_star_mul_self]
  have hnorm_eq : (star v ⬝ᵥ v) = ∑ i : Fin 4, (Complex.normSq (w i) : ℂ) := by
    calc star v ⬝ᵥ v
        = star (U *ᵥ w) ⬝ᵥ (U *ᵥ w) := by rw [hUw]
      _ = star w ⬝ᵥ ((Uᴴ * U) *ᵥ w) := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = star w ⬝ᵥ w := by rw [hUstarU, Matrix.one_mulVec]
      _ = ∑ i : Fin 4, (Complex.normSq (w i) : ℂ) := by
          simp only [dotProduct, Pi.star_apply, Complex.star_def]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_comm, Complex.mul_conj]
  have hw_sum : ∑ i : Fin 4, Complex.normSq (w i) = 8 := by
    have hre := congrArg Complex.re hnorm_eq
    rw [hv_norm, Complex.re_sum] at hre
    simpa only [Complex.ofReal_re] using hre.symm
  have hspec := hHerm.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hUΘ : Uᴴ * Θ * U = Matrix.diagonal (fun i ↦ (hHerm.eigenvalues i : ℂ)) := by
    calc Uᴴ * Θ * U
        = Uᴴ * (U * Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) * star U) * U := by
          conv_lhs => rw [hspec]
      _ = (Uᴴ * U) * Matrix.diagonal (RCLike.ofReal ∘ hHerm.eigenvalues) * (star U * U) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun i ↦ (hHerm.eigenvalues i : ℂ)) := by
          have hstarU : star U = Uᴴ := rfl
          rw [hUstarU, hstarU, hUstarU, Matrix.one_mul, Matrix.mul_one]
          rfl
  have hquad_eq : star v ⬝ᵥ (Θ *ᵥ v) =
      ∑ i : Fin 4, ((hHerm.eigenvalues i * Complex.normSq (w i) : ℝ) : ℂ) := by
    calc star v ⬝ᵥ (Θ *ᵥ v)
        = star (U *ᵥ w) ⬝ᵥ (Θ *ᵥ (U *ᵥ w)) := by rw [hUw]
      _ = star w ⬝ᵥ ((Uᴴ * Θ * U) *ᵥ w) := by
          rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec]
      _ = star w ⬝ᵥ (Matrix.diagonal (fun i ↦ (hHerm.eigenvalues i : ℂ)) *ᵥ w) := by rw [hUΘ]
      _ = ∑ i : Fin 4, ((hHerm.eigenvalues i * Complex.normSq (w i) : ℝ) : ℂ) := by
          simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.star_def]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          push_cast
          rw [show starRingEnd ℂ (w i) * ((hHerm.eigenvalues i : ℂ) * w i) =
              (hHerm.eigenvalues i : ℂ) * (w i * starRingEnd ℂ (w i)) by ring, Complex.mul_conj]
  have hre_quad : (star v ⬝ᵥ (Θ *ᵥ v)).re =
      ∑ i : Fin 4, hHerm.eigenvalues i * Complex.normSq (w i) := by
    rw [hquad_eq, Complex.re_sum]
    simp only [Complex.ofReal_re]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · calc 8 * μ₁
        = ∑ i : Fin 4, μ₁ * Complex.normSq (w i) := by rw [← Finset.mul_sum, hw_sum]; ring
      _ ≤ ∑ i : Fin 4, hHerm.eigenvalues i * Complex.normSq (w i) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hlo i) (Complex.normSq_nonneg _)
      _ = (star v ⬝ᵥ (Θ *ᵥ v)).re := hre_quad.symm
  · calc (star v ⬝ᵥ (Θ *ᵥ v)).re
        = ∑ i : Fin 4, hHerm.eigenvalues i * Complex.normSq (w i) := hre_quad
      _ ≤ ∑ i : Fin 4, μ₄ * Complex.normSq (w i) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (hhi i) (Complex.normSq_nonneg _)
      _ = 8 * μ₄ := by rw [← Finset.mul_sum, hw_sum]; ring
  · intro heq
    have hsum_zero : ∑ i : Fin 4, (hHerm.eigenvalues i - μ₁) * Complex.normSq (w i) = 0 := by
      have hsub : ∑ i : Fin 4, (hHerm.eigenvalues i - μ₁) * Complex.normSq (w i) =
          (∑ i : Fin 4, hHerm.eigenvalues i * Complex.normSq (w i)) -
            μ₁ * ∑ i : Fin 4, Complex.normSq (w i) := by
        simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsub, ← hre_quad, heq, hw_sum]; ring
    have hterm_zero : ∀ i ∈ Finset.univ,
        (hHerm.eigenvalues i - μ₁) * Complex.normSq (w i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (sub_nonneg.mpr (hlo i)) (Complex.normSq_nonneg _)).mp hsum_zero
    have hdiag_eq : (fun i ↦ (hHerm.eigenvalues i : ℂ) * w i) = fun i ↦ (μ₁ : ℂ) * w i := by
      funext i
      rcases mul_eq_zero.mp (hterm_zero i (Finset.mem_univ i)) with hlam | hw0
      · rw [sub_eq_zero.mp hlam]
      · rw [Complex.normSq_eq_zero.mp hw0, mul_zero, mul_zero]
    calc Θ *ᵥ v
        = (U * Matrix.diagonal (fun i ↦ (hHerm.eigenvalues i : ℂ)) * star U) *ᵥ v := by
          conv_lhs => rw [hspec]
          rfl
      _ = U *ᵥ (Matrix.diagonal (fun i ↦ (hHerm.eigenvalues i : ℂ)) *ᵥ w) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = U *ᵥ (fun i ↦ (hHerm.eigenvalues i : ℂ) * w i) := by
          congr 1; ext i; exact Matrix.mulVec_diagonal _ _ i
      _ = U *ᵥ (fun i ↦ (μ₁ : ℂ) * w i) := by rw [hdiag_eq]
      _ = (μ₁ : ℂ) • (U *ᵥ w) := by
          change U *ᵥ ((μ₁ : ℂ) • w) = _
          exact Matrix.mulVec_smul U (μ₁ : ℂ) w
      _ = (μ₁ : ℂ) • v := by rw [hUw]

private lemma fourLevelOrthP_col_zero_norm :
    (star (fun i : Fin 4 ↦ fourLevelOrthP i 0) ⬝ᵥ
      (fun i : Fin 4 ↦ fourLevelOrthP i 0)).re = 8 := by
  have h00 := congrArg Complex.re (congrFun (congrFun fourLevelOrthP_transpose_mul_self 0) 0)
  have hstar : star (fun i : Fin 4 ↦ fourLevelOrthP i 0) =
      fun i : Fin 4 ↦ fourLevelOrthP i 0 := by
    funext i; fin_cases i <;> simp [fourLevelOrthP, mat4_def]
  rw [hstar]
  simpa [Matrix.mul_apply, dotProduct] using h00

private lemma fourLevelOrthP_col_three_norm :
    (star (fun i : Fin 4 ↦ fourLevelOrthP i 3) ⬝ᵥ
      (fun i : Fin 4 ↦ fourLevelOrthP i 3)).re = 8 := by
  have h33 := congrArg Complex.re (congrFun (congrFun fourLevelOrthP_transpose_mul_self 3) 3)
  have hstar : star (fun i : Fin 4 ↦ fourLevelOrthP i 3) =
      fun i : Fin 4 ↦ fourLevelOrthP i 3 := by
    funext i; fin_cases i <;> simp [fourLevelOrthP, mat4_def]
  rw [hstar]
  simpa [Matrix.mul_apply, dotProduct] using h33

private lemma fourLevel_intertwine_orthP_ratio {t : ℝ} (ht_abs : |t| ≤ 1)
    {Θ : Matrix (Fin 4) (Fin 4) ℂ} (hint : (fourLevelH t)ᴴ * Θ = Θ * fourLevelH t) :
    let s : ℝ := Real.sqrt (1 - t ^ 2)
    let B : Matrix (Fin 4) (Fin 4) ℂ := fourLevelOrthPᵀ * Θ * fourLevelOrthP
    ((1 + (s : ℂ)) ^ 3 * B 0 0 = (1 - (s : ℂ)) ^ 3 * B 3 3) ∧
      ((fourLevelOrthPᵀ * fourLevelH t * fourLevelOrthP)ᵀ * B =
        B * (fourLevelOrthPᵀ * fourLevelH t * fourLevelOrthP)) := by
  have ht1 : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  have hH_sym : (fourLevelH t)ᴴ = (fourLevelH t)ᵀ := by
    rw [fourLevelH_def, mat4_conjTranspose, mat4_transpose]
    have hstar := star_twoLevelSqrt_of_abs_le_one ht_abs
    ext i j; fin_cases i <;> fin_cases j <;> simp [hstar]
  have hintT : (fourLevelH t)ᵀ * Θ = Θ * fourLevelH t := hH_sym ▸ hint
  set H₀ : Matrix (Fin 4) (Fin 4) ℂ := fourLevelOrthPᵀ * fourLevelH t * fourLevelOrthP
  set B : Matrix (Fin 4) (Fin 4) ℂ := fourLevelOrthPᵀ * Θ * fourLevelOrthP
  have hH₀_T : H₀ᵀ = fourLevelOrthPᵀ * (fourLevelH t)ᵀ * fourLevelOrthP := by
    simp only [H₀, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hcomm : H₀ᵀ * B = B * H₀ := by
    calc H₀ᵀ * B
        = fourLevelOrthPᵀ * (fourLevelH t)ᵀ * (fourLevelOrthP * fourLevelOrthPᵀ) *
            Θ * fourLevelOrthP := by
          rw [hH₀_T]; simp only [B, Matrix.mul_assoc]
      _ = (8 : ℂ) • (fourLevelOrthPᵀ * ((fourLevelH t)ᵀ * Θ) * fourLevelOrthP) := by
          rw [fourLevelOrthP_mul_transpose]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = (8 : ℂ) • (fourLevelOrthPᵀ * (Θ * fourLevelH t) * fourLevelOrthP) := by rw [hintT]
      _ = fourLevelOrthPᵀ * Θ * (fourLevelOrthP * fourLevelOrthPᵀ) *
            fourLevelH t * fourLevelOrthP := by
          rw [fourLevelOrthP_mul_transpose]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = B * H₀ := by simp only [B, H₀, Matrix.mul_assoc]
  refine ⟨?_, hcomm⟩
  set sC : ℂ := (Real.sqrt (1 - t ^ 2) : ℂ)
  have hH₀_val : H₀ =
      mat4 32 (8 * sqrt3C * (sC + 1)) 0 0
           (8 * sqrt3C * (1 - sC)) 32 (-16 * (sC + 1)) 0
           0 (16 * (sC - 1)) 32 (8 * sqrt3C * (sC + 1))
           0 0 (8 * sqrt3C * (1 - sC)) 32 := fourLevelOrthP_conj_H ht1
  have hE : H₀ᵀ * B - B * H₀ = 0 := sub_eq_zero.mpr hcomm
  have h01 := congrFun (congrFun hE 0) 1
  have h23 := congrFun (congrFun hE 2) 3
  have h12 := congrFun (congrFun hE 1) 2
  have h03 := congrFun (congrFun hE 0) 3
  simp only [Matrix.sub_apply, Matrix.zero_apply] at h01 h23 h12 h03
  have hid :
      6 * ((1 + sC) ^ 2) * ((H₀ᵀ * B) 0 1 - (B * H₀) 0 1) +
      6 * ((1 - sC) ^ 2) * ((H₀ᵀ * B) 2 3 - (B * H₀) 2 3) -
      3 * sqrt3C * (1 - sC ^ 2) * ((H₀ᵀ * B) 1 2 - (B * H₀) 1 2) +
      sqrt3C * (1 - sC ^ 2) * ((H₀ᵀ * B) 0 3 - (B * H₀) 0 3) =
      (-48 : ℂ) * sqrt3C * ((1 + sC) ^ 3 * B 0 0 - (1 - sC) ^ 3 * B 3 3) := by
    rw [hH₀_val, mat4_transpose]
    simp only [Matrix.mul_apply, Fin.sum_univ_four, mat4_def, Matrix.of_apply]
    ring_nf; simp only [sqrt3C_sq]; ring
  rw [h01, h23, h12, h03] at hid
  have hzero : (-48 : ℂ) * sqrt3C * ((1 + sC) ^ 3 * B 0 0 - (1 - sC) ^ 3 * B 3 3) = 0 := by
    linear_combination -hid
  have hcne : (-48 : ℂ) * sqrt3C ≠ 0 := mul_ne_zero (by norm_num) sqrt3C_ne_zero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hcne)

private lemma charpoly_four_roots_eigenvalue_bounds {Θ : Matrix (Fin 4) (Fin 4) ℂ}
    (hHerm : Θ.IsHermitian) {μ₁ μ₂ μ₃ μ₄ : ℝ} (h₁₂ : μ₁ ≤ μ₂) (h₂₃ : μ₂ ≤ μ₃) (h₃₄ : μ₃ ≤ μ₄)
    (hcp : Θ.charpoly =
      (X - C (μ₁ : ℂ)) * (X - C (μ₂ : ℂ)) * (X - C (μ₃ : ℂ)) * (X - C (μ₄ : ℂ)))
    (i : Fin 4) : μ₁ ≤ hHerm.eigenvalues i ∧ hHerm.eigenvalues i ≤ μ₄ := by
  have hroot : Θ.charpoly.IsRoot (hHerm.eigenvalues i : ℂ) := by
    rw [hHerm.charpoly_eq, Polynomial.IsRoot.def, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [hcp, Polynomial.IsRoot.def] at hroot
  simp only [eval_mul, eval_sub, eval_X, eval_C, mul_eq_zero, sub_eq_zero] at hroot
  rcases hroot with ((h1 | h2) | h3) | h4
  · rw [Complex.ofReal_injective h1]; exact ⟨le_rfl, h₁₂.trans (h₂₃.trans h₃₄)⟩
  · rw [Complex.ofReal_injective h2]; exact ⟨h₁₂, h₂₃.trans h₃₄⟩
  · rw [Complex.ofReal_injective h3]; exact ⟨h₁₂.trans h₂₃, h₃₄⟩
  · rw [Complex.ofReal_injective h4]; exact ⟨h₁₂.trans (h₂₃.trans h₃₄), le_rfl⟩

private lemma fourLevel_charpoly_smul_metric0 {t c : ℝ} (ht1 : t ^ 2 ≤ 1) :
    ((c : ℂ) • fourLevelMetric0 t).charpoly =
      let s : ℝ := Real.sqrt (1 - t ^ 2)
      (X - C ((c * (1 - s) ^ 3 : ℝ) : ℂ)) *
        (X - C ((c * ((1 - s) ^ 2 * (1 + s)) : ℝ) : ℂ)) *
        (X - C ((c * ((1 - s) * (1 + s) ^ 2) : ℝ) : ℂ)) *
        (X - C ((c * (1 + s) ^ 3 : ℝ) : ℂ)) := by
  let s : ℝ := Real.sqrt (1 - t ^ 2)
  let Pinv : Matrix (Fin 4) (Fin 4) ℂ := (1 / 8 : ℂ) • fourLevelOrthPᵀ
  have hPinv : Pinv * fourLevelOrthP = 1 := by
    rw [show Pinv = (1 / 8 : ℂ) • fourLevelOrthPᵀ from rfl, Matrix.smul_mul,
      fourLevelOrthP_transpose_mul_self, smul_smul]; norm_num
  have hPinv' : fourLevelOrthP * Pinv = 1 := by
    rw [show Pinv = (1 / 8 : ℂ) • fourLevelOrthPᵀ from rfl, Matrix.mul_smul,
      fourLevelOrthP_mul_transpose, smul_smul]; norm_num
  have hdiag : Pinv * ((c : ℂ) • fourLevelMetric0 t) * fourLevelOrthP =
      Matrix.diagonal (vec4 ((c * (1 - s) ^ 3 : ℝ) : ℂ)
        ((c * ((1 - s) ^ 2 * (1 + s)) : ℝ) : ℂ) ((c * ((1 - s) * (1 + s) ^ 2) : ℝ) : ℂ)
        ((c * (1 + s) ^ 3 : ℝ) : ℂ)) := by
    have hmul : Pinv * ((c : ℂ) • fourLevelMetric0 t) * fourLevelOrthP =
        ((c : ℂ) * (1 / 8 : ℂ)) • (fourLevelOrthPᵀ * fourLevelMetric0 t * fourLevelOrthP) := by
      ext i j
      simp only [Pinv, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hmul, fourLevelOrthP_conj_metric0 ht1, smul_smul]
    have hcoeff : (c : ℂ) * (1 / 8 : ℂ) * 8 = (c : ℂ) := by ring
    rw [hcoeff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [s, vec4_def]
  have hcp : (Pinv * ((c : ℂ) • fourLevelMetric0 t) * fourLevelOrthP).charpoly =
      ((c : ℂ) • fourLevelMetric0 t).charpoly := by
    rw [Matrix.mul_assoc Pinv, Matrix.charpoly_mul_comm, Matrix.mul_assoc _ fourLevelOrthP Pinv,
      hPinv', Matrix.mul_one]
  rw [← hcp, hdiag, Matrix.charpoly_diagonal, Fin.prod_univ_four]
  simp only [vec4_def]; ring

/-- Minimal-anisotropy theorem for the four-level metric (`Section 5.1`, `13arev.tex:1168`):
among all positive-definite metrics $\Theta$ making `fourLevelH t` ($0 < |t| \le 1$)
quasi-Hermitian, with ordered eigenvalues $0 < \mu_1 \le \mu_2 \le \mu_3 \le \mu_4$, the spectral
condition number $\mu_4 / \mu_1$ is bounded below by
$\bigl(\frac{1 + \sqrt{1 - t^2}}{1 - \sqrt{1 - t^2}}\bigr)^3$, with equality if and only if
$\Theta = c\,\Theta_0^{(4)}(t)$ for some $c > 0$. Moreover, `fourLevelMetric0 t` achieves this
bound. -/
theorem fourLevelMetric0_minimal_anisotropy {t : ℝ} (ht1 : |t| ≤ 1) (ht0 : t ≠ 0) :
    (∀ {Θ : Matrix (Fin 4) (Fin 4) ℂ}, (fourLevelH t).IsQuasiHermitianWith Θ →
      ∀ {μ₁ μ₂ μ₃ μ₄ : ℝ}, 0 < μ₁ → μ₁ ≤ μ₂ → μ₂ ≤ μ₃ → μ₃ ≤ μ₄ →
        Θ.charpoly =
          (X - C (μ₁ : ℂ)) * (X - C (μ₂ : ℂ)) * (X - C (μ₃ : ℂ)) * (X - C (μ₄ : ℂ)) →
        ((1 + Real.sqrt (1 - t ^ 2)) / (1 - Real.sqrt (1 - t ^ 2))) ^ 3 ≤ μ₄ / μ₁ ∧
          (μ₄ / μ₁ = ((1 + Real.sqrt (1 - t ^ 2)) / (1 - Real.sqrt (1 - t ^ 2))) ^ 3 ↔
            ∃ c : ℝ, 0 < c ∧ Θ = (c : ℂ) • fourLevelMetric0 t)) ∧
      (0 < (1 - Real.sqrt (1 - t ^ 2)) ^ 3 ∧
        (1 - Real.sqrt (1 - t ^ 2)) ^ 3 ≤
          (1 - Real.sqrt (1 - t ^ 2)) ^ 2 * (1 + Real.sqrt (1 - t ^ 2)) ∧
        (1 - Real.sqrt (1 - t ^ 2)) ^ 2 * (1 + Real.sqrt (1 - t ^ 2)) ≤
          (1 - Real.sqrt (1 - t ^ 2)) * (1 + Real.sqrt (1 - t ^ 2)) ^ 2 ∧
        (1 - Real.sqrt (1 - t ^ 2)) * (1 + Real.sqrt (1 - t ^ 2)) ^ 2 ≤
          (1 + Real.sqrt (1 - t ^ 2)) ^ 3 ∧
        (fourLevelMetric0 t).charpoly =
          (X - C (((1 - Real.sqrt (1 - t ^ 2)) ^ 3 : ℝ) : ℂ)) *
            (X - C (((1 - Real.sqrt (1 - t ^ 2)) ^ 2 * (1 + Real.sqrt (1 - t ^ 2)) : ℝ) : ℂ)) *
            (X - C (((1 - Real.sqrt (1 - t ^ 2)) * (1 + Real.sqrt (1 - t ^ 2)) ^ 2 : ℝ) : ℂ)) *
            (X - C (((1 + Real.sqrt (1 - t ^ 2)) ^ 3 : ℝ) : ℂ))) := by
  have hsq : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  have ht2_pos : 0 < t ^ 2 := sq_pos_iff.mpr ht0
  set s : ℝ := Real.sqrt (1 - t ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hsq)
  have hs_lt : s < 1 := by nlinarith [hs_nn, hs_sq, ht2_pos]
  have h1ms_pos : 0 < 1 - s := by linarith
  have h1ps_pos : 0 < 1 + s := by linarith
  have hord₁ : 0 < (1 - s) ^ 3 := pow_pos h1ms_pos 3
  have hord₂ : (1 - s) ^ 3 ≤ (1 - s) ^ 2 * (1 + s) := by nlinarith [sq_nonneg (1 - s)]
  have hord₃ : (1 - s) ^ 2 * (1 + s) ≤ (1 - s) * (1 + s) ^ 2 := by nlinarith
  have hord₄ : (1 - s) * (1 + s) ^ 2 ≤ (1 + s) ^ 3 := by nlinarith [sq_nonneg (1 + s)]
  refine ⟨?_, hord₁, hord₂, hord₃, hord₄, fourLevelMetric0_charpoly_factor_of_abs_le_one ht1⟩
  intro Θ hΘ μ₁ μ₂ μ₃ μ₄ hμ₁ hμ₁₂ hμ₂₃ hμ₃₄ hcp
  have hHerm : Θ.IsHermitian := hΘ.posDef_metric.isHermitian
  have hlo : ∀ i : Fin 4, μ₁ ≤ hHerm.eigenvalues i := fun i ↦
    (charpoly_four_roots_eigenvalue_bounds hHerm hμ₁₂ hμ₂₃ hμ₃₄ hcp i).1
  have hhi : ∀ i : Fin 4, hHerm.eigenvalues i ≤ μ₄ := fun i ↦
    (charpoly_four_roots_eigenvalue_bounds hHerm hμ₁₂ hμ₂₃ hμ₃₄ hcp i).2
  set v₀ : Fin 4 → ℂ := fun i ↦ fourLevelOrthP i 0
  set v₃ : Fin 4 → ℂ := fun i ↦ fourLevelOrthP i 3
  obtain ⟨⟨hB00_lo, _⟩, hv₀_eig⟩ := rayleigh_bounds_and_eigenvector_of_hermitian hHerm hlo hhi v₀
    fourLevelOrthP_col_zero_norm
  obtain ⟨⟨_, hB33_hi⟩, _⟩ := rayleigh_bounds_and_eigenvector_of_hermitian hHerm hlo hhi v₃
    fourLevelOrthP_col_three_norm
  set B : Matrix (Fin 4) (Fin 4) ℂ := fourLevelOrthPᵀ * Θ * fourLevelOrthP
  have hP_T_H : (fourLevelOrthPᵀ)ᴴ = fourLevelOrthP := by
    rw [← fourLevelOrthP_conjTranspose, conjTranspose_conjTranspose]
  have hBHerm : B.IsHermitian := by
    rw [IsHermitian, show Bᴴ = fourLevelOrthPᴴ * Θᴴ * (fourLevelOrthPᵀ)ᴴ by
      simp only [B, conjTranspose_mul, Matrix.mul_assoc],
      fourLevelOrthP_conjTranspose, hHerm.eq, hP_T_H]
  have hB00_eq : B 0 0 = star v₀ ⬝ᵥ (Θ *ᵥ v₀) := by
    have hstar : star v₀ = fun i ↦ fourLevelOrthP i 0 := by
      funext i; fin_cases i <;> simp [v₀, fourLevelOrthP, mat4_def]
    rw [hstar]
    simp only [B, v₀, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]
    ring
  have hB33_eq : B 3 3 = star v₃ ⬝ᵥ (Θ *ᵥ v₃) := by
    have hstar : star v₃ = fun i ↦ fourLevelOrthP i 3 := by
      funext i; fin_cases i <;> simp [v₃, fourLevelOrthP, mat4_def]
    rw [hstar]
    simp only [B, v₃, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]
    ring
  obtain ⟨hratioC, hcomm⟩ := fourLevel_intertwine_orthP_ratio ht1 hΘ.conjTranspose_mul_eq
  have hB00_re : B 0 0 = ((B 0 0).re : ℂ) :=
    Complex.ext rfl (Complex.conj_eq_iff_im.mp (by
      simpa [Complex.star_def] using congrFun (congrFun hBHerm.eq 0) 0))
  have hB33_re : B 3 3 = ((B 3 3).re : ℂ) :=
    Complex.ext rfl (Complex.conj_eq_iff_im.mp (by
      simpa [Complex.star_def] using congrFun (congrFun hBHerm.eq 3) 3))
  have hratio_re : (1 + s) ^ 3 * (B 0 0).re = (1 - s) ^ 3 * (B 3 3).re := by
    have hre := congrArg Complex.re hratioC
    change ((1 + (s : ℂ)) ^ 3 * B 0 0).re = ((1 - (s : ℂ)) ^ 3 * B 3 3).re at hre
    have hlhs : ((1 + (s : ℂ)) ^ 3 * B 0 0).re = (1 + s) ^ 3 * (B 0 0).re := by
      rw [hB00_re]
      calc ((1 + (s : ℂ)) ^ 3 * ((B 0 0).re : ℂ)).re
          = ((((1 + s) ^ 3 * (B 0 0).re : ℝ) : ℂ)).re := by push_cast; rfl
        _ = (1 + s) ^ 3 * (B 0 0).re := Complex.ofReal_re _
    have hrhs : ((1 - (s : ℂ)) ^ 3 * B 3 3).re = (1 - s) ^ 3 * (B 3 3).re := by
      rw [hB33_re]
      calc ((1 - (s : ℂ)) ^ 3 * ((B 3 3).re : ℂ)).re
          = ((((1 - s) ^ 3 * (B 3 3).re : ℝ) : ℂ)).re := by push_cast; rfl
        _ = (1 - s) ^ 3 * (B 3 3).re := Complex.ofReal_re _
    rw [hlhs, hrhs] at hre
    exact hre
  have hB00_re_lo : 8 * μ₁ ≤ (B 0 0).re := hB00_eq ▸ hB00_lo
  have hB33_re_hi : (B 3 3).re ≤ 8 * μ₄ := hB33_eq ▸ hB33_hi
  have h1ps3_pos : 0 < (1 + s) ^ 3 := pow_pos h1ps_pos 3
  have h1ms3_pos : 0 < (1 - s) ^ 3 := pow_pos h1ms_pos 3
  have hineq_mul : (1 + s) ^ 3 * μ₁ ≤ μ₄ * (1 - s) ^ 3 := by
    have h1 : (1 + s) ^ 3 * (8 * μ₁) ≤ (1 + s) ^ 3 * (B 0 0).re :=
      mul_le_mul_of_nonneg_left hB00_re_lo h1ps3_pos.le
    have h2 : (1 - s) ^ 3 * (B 3 3).re ≤ (1 - s) ^ 3 * (8 * μ₄) :=
      mul_le_mul_of_nonneg_left hB33_re_hi h1ms3_pos.le
    linarith
  have hbound : ((1 + s) / (1 - s)) ^ 3 ≤ μ₄ / μ₁ := by
    rw [div_pow, div_le_div_iff₀ h1ms3_pos hμ₁]; exact hineq_mul
  refine ⟨hbound, ?_⟩
  constructor
  · intro hReq
    have heq_mul : (1 + s) ^ 3 * μ₁ = (1 - s) ^ 3 * μ₄ := by
      have := hReq.symm
      rw [div_pow, div_eq_div_iff h1ms3_pos.ne' hμ₁.ne'] at this
      linarith
    have hB00_val : (star v₀ ⬝ᵥ (Θ *ᵥ v₀)).re = 8 * μ₁ := by
      rw [← hB00_eq]
      have hle : (1 + s) ^ 3 * (B 0 0).re ≤ (1 + s) ^ 3 * (8 * μ₁) := by
        calc (1 + s) ^ 3 * (B 0 0).re
            = (1 - s) ^ 3 * (B 3 3).re := hratio_re
          _ ≤ (1 - s) ^ 3 * (8 * μ₄) := mul_le_mul_of_nonneg_left hB33_re_hi h1ms3_pos.le
          _ = (1 + s) ^ 3 * (8 * μ₁) := by linarith
      exact le_antisymm ((mul_le_mul_iff_right₀ h1ps3_pos).mp hle) hB00_re_lo
    have hv₀_mul : Θ *ᵥ v₀ = (μ₁ : ℂ) • v₀ := hv₀_eig hB00_val
    have hB_col0 : ∀ i : Fin 4, i ≠ 0 → B i 0 = 0 := fun i hi ↦ by
      have hmul : B i 0 = (μ₁ : ℂ) * ((fourLevelOrthPᵀ * fourLevelOrthP) i 0) := by
        rw [show B = fourLevelOrthPᵀ * (Θ * fourLevelOrthP) from Matrix.mul_assoc _ _ _]
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        calc ∑ x : Fin 4, fourLevelOrthP x i * ∑ y : Fin 4, Θ x y * fourLevelOrthP y 0
            = ∑ x : Fin 4, fourLevelOrthP x i * (Θ *ᵥ v₀) x := rfl
          _ = ∑ x : Fin 4, fourLevelOrthP x i * ((μ₁ : ℂ) * fourLevelOrthP x 0) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [hv₀_mul]; rfl
          _ = (μ₁ : ℂ) * ∑ x : Fin 4, fourLevelOrthP x i * fourLevelOrthP x 0 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hmul, fourLevelOrthP_transpose_mul_self, Matrix.smul_apply, Matrix.one_apply_ne hi,
        smul_zero, mul_zero]
    have hB_row0 : ∀ j : Fin 4, j ≠ 0 → B 0 j = 0 := fun j hj ↦ by
      have hm := congrFun (congrFun hBHerm.eq 0) j
      rw [← hm, Matrix.conjTranspose_apply, hB_col0 j hj, star_zero]
    have hB10 : B 1 0 = 0 := hB_col0 1 (by decide)
    have hB20 : B 2 0 = 0 := hB_col0 2 (by decide)
    have hB30 : B 3 0 = 0 := hB_col0 3 (by decide)
    have hB01 : B 0 1 = 0 := hB_row0 1 (by decide)
    have hB02 : B 0 2 = 0 := hB_row0 2 (by decide)
    have hB03 : B 0 3 = 0 := hB_row0 3 (by decide)
    have hE : (fourLevelOrthPᵀ * fourLevelH t * fourLevelOrthP)ᵀ * B -
        B * (fourLevelOrthPᵀ * fourLevelH t * fourLevelOrthP) = 0 := sub_eq_zero.mpr hcomm
    rw [fourLevelOrthP_conj_H hsq, mat4_transpose] at hE
    set sC : ℂ := (s : ℂ)
    have hsC_ne1m : 1 - sC ≠ 0 := by
      dsimp [sC]
      norm_cast
      exact h1ms_pos.ne'
    have hE01 := congrFun (congrFun hE 0) 1
    have hE02 := congrFun (congrFun hE 0) 2
    have hE03 := congrFun (congrFun hE 0) 3
    have hE12 := congrFun (congrFun hE 1) 2
    have hE13 := congrFun (congrFun hE 1) 3
    have hE23 := congrFun (congrFun hE 2) 3
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_four, mat4_def, Matrix.of_apply,
      Matrix.zero_apply, hB10, hB20, hB01, hB02, hB03] at hE01 hE02 hE03 hE12 hE13 hE23
    have hB12 : B 1 2 = 0 := by
      have hmul : (8 : ℂ) * sqrt3C * (1 - sC) * B 1 2 = 0 := by linear_combination hE02
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num)
        sqrt3C_ne_zero) hsC_ne1m)
    have hB13 : B 1 3 = 0 := by
      have hmul : (8 : ℂ) * sqrt3C * (1 - sC) * B 1 3 = 0 := by linear_combination hE03
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num)
        sqrt3C_ne_zero) hsC_ne1m)
    have hB23 : B 2 3 = 0 := by
      rw [hB12] at hE13
      have hmul : (16 : ℂ) * (1 - sC) * B 2 3 = 0 := by linear_combination -hE13
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hsC_ne1m)
    have hB21 : B 2 1 = 0 := by
      have hm := congrFun (congrFun hBHerm.eq 2) 1
      rw [← hm, Matrix.conjTranspose_apply, hB12, star_zero]
    have hB31 : B 3 1 = 0 := by
      have hm := congrFun (congrFun hBHerm.eq 3) 1
      rw [← hm, Matrix.conjTranspose_apply, hB13, star_zero]
    have hB32 : B 3 2 = 0 := by
      have hm := congrFun (congrFun hBHerm.eq 3) 2
      rw [← hm, Matrix.conjTranspose_apply, hB23, star_zero]
    have hB00_exact : B 0 0 = ((8 * μ₁ : ℝ) : ℂ) := by
      rw [hB00_re, ← hB00_val, ← hB00_eq]
    let c : ℝ := μ₁ / (1 - s) ^ 3
    have hc_pos : 0 < c := div_pos hμ₁ h1ms3_pos
    have hB00_c : B 0 0 = 8 * (c : ℂ) * (1 - sC) ^ 3 := by
      rw [hB00_exact]; dsimp [c, sC]; push_cast
      have hne3 : (1 - (s : ℂ)) ^ 3 ≠ 0 := pow_ne_zero 3 hsC_ne1m
      rw [show (8 : ℂ) * (↑μ₁ / (1 - ↑s) ^ 3) * (1 - ↑s) ^ 3 =
          8 * (↑μ₁ * ((1 - ↑s) ^ 3 / (1 - ↑s) ^ 3)) by ring, div_self hne3]
      ring
    have hB11_c : B 1 1 = 8 * (c : ℂ) * ((1 - sC) ^ 2 * (1 + sC)) := by
      have hrel : (8 : ℂ) * sqrt3C * ((1 - sC) * B 1 1 - (1 + sC) * B 0 0) = 0 := by
        linear_combination hE01
      have hrel' : (1 - sC) * B 1 1 = (1 + sC) * B 0 0 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_left (mul_ne_zero (by norm_num)
          sqrt3C_ne_zero))
      rw [hB00_c] at hrel'
      exact mul_left_cancel₀ hsC_ne1m (by linear_combination hrel')
    have hB22_c : B 2 2 = 8 * (c : ℂ) * ((1 - sC) * (1 + sC) ^ 2) := by
      rw [hB12, hB13] at hE12
      have hrel : (16 : ℂ) * ((1 + sC) * B 1 1 - (1 - sC) * B 2 2) = 0 := by
        linear_combination hE12
      have hrel' : (1 - sC) * B 2 2 = (1 + sC) * B 1 1 :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_left (by norm_num))).symm
      rw [hB11_c] at hrel'
      exact mul_left_cancel₀ hsC_ne1m (by linear_combination hrel')
    have hB33_c : B 3 3 = 8 * (c : ℂ) * (1 + sC) ^ 3 := by
      rw [hB13] at hE23
      have hrel : (8 : ℂ) * sqrt3C * ((1 - sC) * B 3 3 - (1 + sC) * B 2 2) = 0 := by
        linear_combination hE23
      have hrel' : (1 - sC) * B 3 3 = (1 + sC) * B 2 2 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hrel).resolve_left (mul_ne_zero (by norm_num)
          sqrt3C_ne_zero))
      rw [hB22_c] at hrel'
      exact mul_left_cancel₀ hsC_ne1m (by linear_combination hrel')
    have hB_eq : B = (c : ℂ) • (fourLevelOrthPᵀ * fourLevelMetric0 t * fourLevelOrthP) := by
      rw [fourLevelOrthP_conj_metric0 hsq]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.smul_apply,
          Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, Fin.reduceEq,
          not_false_eq_true, mul_zero, vec4_zero, vec4_one, vec4_two, vec4_three, smul_eq_mul,
          hB00_c, hB11_c, hB22_c, hB33_c, hB01, hB02, hB03, hB10, hB12, hB13,
          hB20, hB21, hB23, hB30, hB31, hB32] <;>
        (dsimp only [sC, s]; ring)
    have h64 : (64 : ℂ) • Θ = (64 : ℂ) • ((c : ℂ) • fourLevelMetric0 t) := by
      calc (64 : ℂ) • Θ
          = ((8 : ℂ) • 1) * Θ * ((8 : ℂ) • 1) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
              smul_smul]; norm_num
        _ = fourLevelOrthP * B * fourLevelOrthPᵀ := by
            rw [← fourLevelOrthP_mul_transpose]; simp only [B, Matrix.mul_assoc]
        _ = (c : ℂ) • (fourLevelOrthP * (fourLevelOrthPᵀ * fourLevelMetric0 t * fourLevelOrthP) *
              fourLevelOrthPᵀ) := by
            rw [hB_eq, Matrix.mul_smul, Matrix.smul_mul]
        _ = (64 : ℂ) • ((c : ℂ) • fourLevelMetric0 t) := by
            simp only [Matrix.mul_assoc]; rw [fourLevelOrthP_mul_transpose]
            simp only [← Matrix.mul_assoc fourLevelOrthP fourLevelOrthPᵀ,
              fourLevelOrthP_mul_transpose, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
              Matrix.mul_one, smul_smul]
            congr 1; ring
    refine ⟨c, hc_pos, ?_⟩
    exact smul_right_injective (Matrix (Fin 4) (Fin 4) ℂ) (by norm_num : (64 : ℂ) ≠ 0) h64
  · rintro ⟨c, hc_pos, rfl⟩
    have hcp_c := fourLevel_charpoly_smul_metric0 (c := c) hsq
    have hEq := hcp.symm.trans hcp_c
    have hc2 : c * (1 - s) ^ 3 ≤ c * ((1 - s) ^ 2 * (1 + s)) :=
      mul_le_mul_of_nonneg_left hord₂ hc_pos.le
    have hc3 : c * ((1 - s) ^ 2 * (1 + s)) ≤ c * ((1 - s) * (1 + s) ^ 2) :=
      mul_le_mul_of_nonneg_left hord₃ hc_pos.le
    have hc4 : c * ((1 - s) * (1 + s) ^ 2) ≤ c * (1 + s) ^ 3 :=
      mul_le_mul_of_nonneg_left hord₄ hc_pos.le
    have eval_eq : ∀ x a₁ a₂ a₃ a₄ : ℝ,
        ((x - a₁) * (x - a₂) * (x - a₃) * (x - a₄) = 0) ↔
          (x = a₁ ∨ x = a₂ ∨ x = a₃ ∨ x = a₄) := by
      intro x a₁ a₂ a₃ a₄; simp only [mul_eq_zero, sub_eq_zero, or_assoc]
    have root_mem : ∀ {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ},
        a₁ ≤ a₂ → a₂ ≤ a₃ → a₃ ≤ a₄ → b₁ ≤ b₂ → b₂ ≤ b₃ → b₃ ≤ b₄ →
        (X - C (a₁ : ℂ)) * (X - C (a₂ : ℂ)) * (X - C (a₃ : ℂ)) * (X - C (a₄ : ℂ)) =
          (X - C (b₁ : ℂ)) * (X - C (b₂ : ℂ)) * (X - C (b₃ : ℂ)) * (X - C (b₄ : ℂ)) →
        a₁ = b₁ ∧ a₄ = b₄ := by
      intro a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ ha₁₂ ha₂₃ ha₃₄ hb₁₂ hb₂₃ hb₃₄ hp
      have eval_zero : ∀ x : ℝ,
          ((X - C (b₁ : ℂ)) * (X - C (b₂ : ℂ)) * (X - C (b₃ : ℂ)) * (X - C (b₄ : ℂ))).eval
            (x : ℂ) = 0 → (x - b₁) * (x - b₂) * (x - b₃) * (x - b₄) = 0 := fun x hx ↦
        Complex.ofReal_injective (by
          push_cast
          simpa [eval_mul, eval_sub, eval_X, eval_C] using hx)
      have eval_zero' : ∀ x : ℝ,
          ((X - C (a₁ : ℂ)) * (X - C (a₂ : ℂ)) * (X - C (a₃ : ℂ)) * (X - C (a₄ : ℂ))).eval
            (x : ℂ) = 0 → (x - a₁) * (x - a₂) * (x - a₃) * (x - a₄) = 0 := fun x hx ↦
        Complex.ofReal_injective (by
          push_cast
          simpa [eval_mul, eval_sub, eval_X, eval_C] using hx)
      have ha1_root := eval_zero a₁ (by
        rw [← hp]; simp [eval_mul, eval_sub, eval_X, eval_C])
      have ha4_root := eval_zero a₄ (by
        rw [← hp]; simp [eval_mul, eval_sub, eval_X, eval_C])
      have hb1_root := eval_zero' b₁ (by
        rw [hp]; simp [eval_mul, eval_sub, eval_X, eval_C])
      have hb4_root := eval_zero' b₄ (by
        rw [hp]; simp [eval_mul, eval_sub, eval_X, eval_C])
      have ha1_le : b₁ ≤ a₁ := by
        rcases (eval_eq a₁ b₁ b₂ b₃ b₄).mp ha1_root with h | h | h | h <;> linarith
      have hb1_le : a₁ ≤ b₁ := by
        rcases (eval_eq b₁ a₁ a₂ a₃ a₄).mp hb1_root with h | h | h | h <;> linarith
      have ha4_le : a₄ ≤ b₄ := by
        rcases (eval_eq a₄ b₁ b₂ b₃ b₄).mp ha4_root with h | h | h | h <;> linarith
      have hb4_le : b₄ ≤ a₄ := by
        rcases (eval_eq b₄ a₁ a₂ a₃ a₄).mp hb4_root with h | h | h | h <;> linarith
      exact ⟨le_antisymm hb1_le ha1_le, le_antisymm ha4_le hb4_le⟩
    obtain ⟨hμ₁_eq, hμ₄_eq⟩ := root_mem hμ₁₂ hμ₂₃ hμ₃₄ hc2 hc3 hc4 hEq
    rw [hμ₁_eq, hμ₄_eq, mul_div_mul_left _ _ hc_pos.ne', ← div_pow]

end FourLevelMinimalAnisotropy

/-! ### Part 2: Non-Analyticity of Minimal Metrics at `t = ±1` (`Sections 3.1, 5.1`) -/

section NonAnalyticity

/-- Parity symmetry of `twoLevelSqrt`: $\sqrt{1 - (-t)^2} = \sqrt{1 - t^2}$. -/
theorem twoLevelSqrt_neg (t : ℝ) : twoLevelSqrt (-t) = twoLevelSqrt t := by
  simp only [twoLevelSqrt_def, neg_sq]

private lemma not_differentiableAt_twoLevelSqrt_re_one :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ (twoLevelSqrt t).re) 1 := by
  intro h
  have hd := h.hasDerivAt
  set d := deriv (fun t : ℝ ↦ (twoLevelSqrt t).re) 1
  have hO := (hasDerivAt_iff_isLittleO_nhds_zero.mp hd).bound zero_lt_one
  rw [Metric.eventually_nhds_iff] at hO
  obtain ⟨δ, hδ, hbound⟩ := hO
  let u : ℝ := min (δ / 2) (1 / ((|d| + 2) ^ 2 + 2))
  have hu_pos : 0 < u := lt_min (half_pos hδ) (by positivity)
  have hu_le_half : u ≤ 1 / 2 := le_trans (min_le_right _ _) (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg d])
  have hu_lt_δ : u < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hmem : dist (-u) 0 < δ := by simpa [Real.dist_eq, abs_neg, abs_of_pos hu_pos] using hu_lt_δ
  have hle := hbound hmem
  have h1mu_sq : (1 - u) ^ 2 ≤ 1 := by nlinarith
  have hf1 : (twoLevelSqrt 1).re = 0 := by
    rw [twoLevelSqrt_eq_zero_iff.mpr (by norm_num), Complex.zero_re]
  have hf1mu : (twoLevelSqrt (1 - u)).re = Real.sqrt (u * (2 - u)) := by
    rw [twoLevelSqrt_of_sq_le_one h1mu_sq, Complex.ofReal_re]
    congr 1; ring
  have hstep : Real.sqrt (u * (2 - u)) ≤ (|d| + 1) * u := by
    have habs_val : |(twoLevelSqrt (1 + -u)).re - (twoLevelSqrt 1).re - (-u) * d| ≤ u := by
      simpa [Real.norm_eq_abs, smul_eq_mul, abs_neg, abs_of_pos hu_pos] using hle
    rw [show 1 + -u = 1 - u by ring, hf1, hf1mu, sub_zero] at habs_val
    have h1 := (abs_le.mp habs_val).2
    have hd_bound : (-u) * d ≤ |d| * u := by
      have : -d ≤ |d| := neg_le_abs d
      nlinarith
    linarith
  have hsq_le : u * (2 - u) ≤ ((|d| + 1) * u) ^ 2 := by
    calc u * (2 - u)
        = (Real.sqrt (u * (2 - u))) ^ 2 := (Real.sq_sqrt (by nlinarith)).symm
      _ ≤ ((|d| + 1) * u) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hstep 2
  have hdiv : 2 - u ≤ (|d| + 1) ^ 2 * u := by nlinarith
  have hcontra : 3 / 2 ≤ (|d| + 1) ^ 2 * u := by linarith
  have hlt : (|d| + 1) ^ 2 * u < 1 := by
    have hu_le : u ≤ 1 / ((|d| + 2) ^ 2 + 2) := min_le_right _ _
    have hnum : (|d| + 1) ^ 2 < (|d| + 2) ^ 2 + 2 := by nlinarith [abs_nonneg d]
    calc (|d| + 1) ^ 2 * u
        ≤ (|d| + 1) ^ 2 * (1 / ((|d| + 2) ^ 2 + 2)) :=
          mul_le_mul_of_nonneg_left hu_le (sq_nonneg _)
      _ = (|d| + 1) ^ 2 / ((|d| + 2) ^ 2 + 2) := by ring
      _ < 1 := (div_lt_one (by positivity)).mpr hnum
  linarith

private lemma not_differentiableAt_twoLevelSqrt_re_neg_one :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ (twoLevelSqrt t).re) (-1) := by
  intro h
  apply not_differentiableAt_twoLevelSqrt_re_one
  have hcomp := h.comp (1 : ℝ) (differentiableAt_id.neg)
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [twoLevelSqrt_neg]

/-- Non-differentiability (hence non-analyticity) of `twoLevelSqrt` at $t = \pm 1$. -/
theorem not_differentiableAt_twoLevelSqrt :
    ¬ DifferentiableAt ℝ twoLevelSqrt 1 ∧ ¬ DifferentiableAt ℝ twoLevelSqrt (-1) := by
  constructor
  · intro h
    exact not_differentiableAt_twoLevelSqrt_re_one (Complex.reCLM.differentiableAt.comp 1 h)
  · intro h
    exact not_differentiableAt_twoLevelSqrt_re_neg_one
      (Complex.reCLM.differentiableAt.comp (-1) h)

/-- Entrywise non-differentiability of `twoLevelMetric0` at $t = \pm 1$ (`Section 3.1`). -/
theorem not_differentiableAt_twoLevelMetric0_entry :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ twoLevelMetric0 t 0 1) 1 ∧
      ¬ DifferentiableAt ℝ (fun t : ℝ ↦ twoLevelMetric0 t 0 1) (-1) := by
  have heq : (fun t : ℝ ↦ twoLevelMetric0 t 0 1) = fun t : ℝ ↦ -twoLevelSqrt t := by
    funext t; simp
  rw [heq]
  exact ⟨fun h ↦ not_differentiableAt_twoLevelSqrt.1 (by simpa using h.neg),
    fun h ↦ not_differentiableAt_twoLevelSqrt.2 (by simpa using h.neg)⟩

/-- Entrywise non-differentiability of the piecewise minimal two-level metric
`fun t ↦ if |t| ≤ 1 then twoLevelMetric0 t else 1` at $t = \pm 1$
(`Section 3.1`, `13arev.tex:1232`). -/
theorem not_differentiableAt_twoLevelMinimalMetric_entry :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ (if |t| ≤ 1 then twoLevelMetric0 t else 1) 0 1) 1 ∧
      ¬ DifferentiableAt ℝ (fun t : ℝ ↦ (if |t| ≤ 1 then twoLevelMetric0 t else 1) 0 1) (-1) := by
  have hre : (fun t : ℝ ↦ ((if |t| ≤ 1 then twoLevelMetric0 t else 1) 0 1).re) =
      fun t : ℝ ↦ -(twoLevelSqrt t).re := by
    funext t; by_cases ht : |t| ≤ 1
    · simp [ht]
    · have hsq : 1 < t ^ 2 := by nlinarith [not_le.mp ht, sq_abs t]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), Complex.zero_re,
        twoLevelSqrt_of_one_lt_sq hsq]
      simp
  constructor
  · intro h
    have h' := (Complex.reCLM.differentiableAt.comp 1 h).neg
    refine not_differentiableAt_twoLevelSqrt_re_one (h'.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_))
    simp only [Function.comp_apply, Pi.neg_apply, Complex.reCLM_apply]
    rw [congrFun hre t]; ring
  · intro h
    have h' := (Complex.reCLM.differentiableAt.comp (-1) h).neg
    refine not_differentiableAt_twoLevelSqrt_re_neg_one (h'.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_))
    simp only [Function.comp_apply, Pi.neg_apply, Complex.reCLM_apply]
    rw [congrFun hre t]; ring

/-- Entrywise non-differentiability of `fourLevelMetric0` at $t = \pm 1$ (`Section 5.1`,
`13arev.tex:1232-1236`). -/
theorem not_differentiableAt_fourLevelMetric0_entry :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ fourLevelMetric0 t 0 1) 1 ∧
      ¬ DifferentiableAt ℝ (fun t : ℝ ↦ fourLevelMetric0 t 0 1) (-1) := by
  have hre : (fun t : ℝ ↦ (fourLevelMetric0 t 0 1).re) =
      fun t : ℝ ↦ -Real.sqrt 3 * (twoLevelSqrt t).re := by
    funext t; simp [fourLevelMetric0_def, sqrt3C_def]
  have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  constructor
  · intro h
    have h' := ((Complex.reCLM.differentiableAt.comp 1 h).const_mul (-1 / Real.sqrt 3))
    refine not_differentiableAt_twoLevelSqrt_re_one (h'.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_))
    dsimp; rw [congrFun hre t]; field_simp [hsq3]
  · intro h
    have h' := ((Complex.reCLM.differentiableAt.comp (-1) h).const_mul (-1 / Real.sqrt 3))
    refine not_differentiableAt_twoLevelSqrt_re_neg_one (h'.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_))
    dsimp; rw [congrFun hre t]; field_simp [hsq3]

/-- Entrywise non-differentiability of the piecewise minimal four-level metric
`fun t ↦ if |t| ≤ 1 then fourLevelMetric0 t else 1` at $t = \pm 1$ (`Section 5.1`,
`13arev.tex:1232-1236`). -/
theorem not_differentiableAt_fourLevelMinimalMetric_entry :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ (if |t| ≤ 1 then fourLevelMetric0 t else 1) 0 1) 1 ∧
      ¬ DifferentiableAt ℝ (fun t : ℝ ↦ (if |t| ≤ 1 then fourLevelMetric0 t else 1) 0 1) (-1) := by
  have hre : (fun t : ℝ ↦ ((if |t| ≤ 1 then fourLevelMetric0 t else 1) 0 1).re) =
      fun t : ℝ ↦ -Real.sqrt 3 * (twoLevelSqrt t).re := by
    funext t; by_cases ht : |t| ≤ 1
    · simp [ht, fourLevelMetric0_def, sqrt3C_def]
    · have hsq : 1 < t ^ 2 := by nlinarith [not_le.mp ht, sq_abs t]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht,
        Matrix.one_apply_ne (by decide : (0 : Fin 4) ≠ 1), Complex.zero_re,
        twoLevelSqrt_of_one_lt_sq hsq]
      simp
  have hsq3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  constructor
  · intro h
    have h' := ((Complex.reCLM.differentiableAt.comp 1 h).const_mul (-1 / Real.sqrt 3))
    refine not_differentiableAt_twoLevelSqrt_re_one (h'.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_))
    dsimp; rw [congrFun hre t]; field_simp [hsq3]
  · intro h
    have h' := ((Complex.reCLM.differentiableAt.comp (-1) h).const_mul (-1 / Real.sqrt 3))
    refine not_differentiableAt_twoLevelSqrt_re_neg_one (h'.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ ?_))
    dsimp; rw [congrFun hre t]; field_simp [hsq3]

section MatrixNormNonAnalyticity
open scoped Matrix.Norms.Elementwise

/-- Matrix-valued non-differentiability of `twoLevelMetric0` at $t = \pm 1$ (`Section 3.1`). -/
theorem not_differentiableAt_twoLevelMetric0 :
    ¬ DifferentiableAt ℝ twoLevelMetric0 1 ∧ ¬ DifferentiableAt ℝ twoLevelMetric0 (-1) :=
  ⟨fun h ↦ not_differentiableAt_twoLevelMetric0_entry.1
      (differentiableAt_pi.mp (differentiableAt_pi.mp h 0) 1),
    fun h ↦ not_differentiableAt_twoLevelMetric0_entry.2
      (differentiableAt_pi.mp (differentiableAt_pi.mp h 0) 1)⟩

/-- Matrix-valued non-differentiability of the piecewise minimal two-level metric at $t = \pm 1$. -/
theorem not_differentiableAt_twoLevelMinimalMetric :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ if |t| ≤ 1 then twoLevelMetric0 t else 1) 1 ∧
      ¬ DifferentiableAt ℝ (fun t : ℝ ↦ if |t| ≤ 1 then twoLevelMetric0 t else 1) (-1) :=
  ⟨fun h ↦ not_differentiableAt_twoLevelMinimalMetric_entry.1
      (differentiableAt_pi.mp (differentiableAt_pi.mp h 0) 1),
    fun h ↦ not_differentiableAt_twoLevelMinimalMetric_entry.2
      (differentiableAt_pi.mp (differentiableAt_pi.mp h 0) 1)⟩

/-- Matrix-valued non-differentiability of `fourLevelMetric0` at $t = \pm 1$ (`Section 5.1`,
`13arev.tex:1232-1236`). -/
theorem not_differentiableAt_fourLevelMetric0 :
    ¬ DifferentiableAt ℝ fourLevelMetric0 1 ∧ ¬ DifferentiableAt ℝ fourLevelMetric0 (-1) :=
  ⟨fun h ↦ not_differentiableAt_fourLevelMetric0_entry.1
      (differentiableAt_pi.mp (differentiableAt_pi.mp h 0) 1),
    fun h ↦ not_differentiableAt_fourLevelMetric0_entry.2
      (differentiableAt_pi.mp (differentiableAt_pi.mp h 0) 1)⟩

/-- Matrix-valued non-differentiability of the piecewise minimal four-level metric at $t = \pm 1$
(`Section 5.1`, `13arev.tex:1232-1236`). -/
theorem not_differentiableAt_fourLevelMinimalMetric :
    ¬ DifferentiableAt ℝ (fun t : ℝ ↦ if |t| ≤ 1 then fourLevelMetric0 t else 1) 1 ∧
      ¬ DifferentiableAt ℝ (fun t : ℝ ↦ if |t| ≤ 1 then fourLevelMetric0 t else 1) (-1) :=
  ⟨fun h ↦ not_differentiableAt_fourLevelMinimalMetric_entry.1
      (differentiableAt_pi.mp (differentiableAt_pi.mp h 0) 1),
    fun h ↦ not_differentiableAt_fourLevelMinimalMetric_entry.2
      (differentiableAt_pi.mp (differentiableAt_pi.mp h 0) 1)⟩

end MatrixNormNonAnalyticity

end NonAnalyticity

/-! ### Part 3: Four-Level Near-EP Rescaling and Flatness (`Section 5.2`, `Figure sizacali`) -/

section FourLevelNearEP

/-- Even symmetry of `fourLevelH t` in $t$: $H^{(4)}(-t) = H^{(4)}(t)$. -/
theorem fourLevelH_neg (t : ℝ) : fourLevelH (-t) = fourLevelH t := by
  simp only [fourLevelH_def, twoLevelSqrt_neg]

/-- Even symmetry of `fourLevelMetric0 t` in $t$: $\Theta_0^{(4)}(-t) = \Theta_0^{(4)}(t)$. -/
theorem fourLevelMetric0_neg (t : ℝ) : fourLevelMetric0 (-t) = fourLevelMetric0 t := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fourLevelMetric0_def, twoLevelSqrt_neg]

/-- Even symmetry of `fourLevelMetric ρ t`: $\Theta_\rho^{(4)}(-t) = \Theta_\rho^{(4)}(t)$. -/
theorem fourLevelMetric_neg (ρ : ℕ) (t : ℝ) : fourLevelMetric ρ (-t) = fourLevelMetric ρ t := by
  rw [fourLevelMetric_def, fourLevelMetric_def, hamiltonianMetric_def, hamiltonianMetric_def,
    fourLevelMetric0_neg, fourLevelH_neg]

/-- Rescaled exceptional-point coincidence at $t = 0$ (`Section 5.2`, `13arev.tex:1321-1328`):
$4^{-\rho} \Theta_\rho^{(4)}(0) = \Theta_0^{(4)}(0)$. -/
theorem fourLevelMetric_rescaled_zero (ρ : ℕ) :
    ((4 : ℂ) ^ (-(ρ : ℤ))) • fourLevelMetric ρ 0 = fourLevelMetric0 0 := by
  rw [fourLevelMetric_zero_eq_smul, smul_smul, ← zpow_natCast,
    ← zpow_add₀ (by norm_num : (4 : ℂ) ≠ 0), neg_add_cancel, zpow_zero, one_smul]

/-- Vanishing first derivative of `twoLevelSqrt` at the exceptional point $t = 0$. -/
theorem hasDerivAt_twoLevelSqrt_zero : HasDerivAt twoLevelSqrt 0 0 := by
  have hsq : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) 0 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) 1).fun_sub ((hasDerivAt_id (0 : ℝ)).fun_pow 2)
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) 0 0 := by
    have hcomp := (Real.hasDerivAt_sqrt (by norm_num : (1 - (0 : ℝ) ^ 2) ≠ 0)).comp 0 hsq
    simpa [Function.comp_def] using hcomp
  have hC : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (1 - t ^ 2) : ℂ)) 0 0 := by
    simpa using hsqrt.ofReal_comp
  refine hC.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  exact twoLevelSqrt_of_sq_le_one (by nlinarith [sq_abs t, abs_nonneg t])

private lemma hasDerivAt_of_zero_rule_mul {f g : ℝ → ℂ}
    (hf : HasDerivAt f 0 0) (hg : HasDerivAt g 0 0) : HasDerivAt (fun t ↦ f t * g t) 0 0 := by
  simpa using hf.fun_mul hg

private lemma hasDerivAt_fourLevelH_entry_zero (i j : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ fourLevelH t i j) 0 0 := by
  have hs := hasDerivAt_twoLevelSqrt_zero
  have h1 : HasDerivAt (fun t : ℝ ↦ sqrt3C * twoLevelSqrt t) 0 0 := by
    simpa using hs.const_mul sqrt3C
  have h2 : HasDerivAt (fun t : ℝ ↦ -sqrt3C * twoLevelSqrt t) 0 0 := by
    simpa using hs.const_mul (-sqrt3C)
  have h3 : HasDerivAt (fun t : ℝ ↦ 2 * twoLevelSqrt t) 0 0 := by
    simpa using hs.const_mul 2
  have h4 : HasDerivAt (fun t : ℝ ↦ -2 * twoLevelSqrt t) 0 0 := by
    simpa using hs.const_mul (-2)
  fin_cases i <;> fin_cases j <;> simp only [fourLevelH_apply, mat4_def, Matrix.of_apply]
  all_goals first | exact hasDerivAt_const 0 _ | exact h1 | exact h2 | exact h3 | exact h4

private lemma hasDerivAt_fourLevelMetric0_entry_zero (i j : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ fourLevelMetric0 t i j) 0 0 := by
  have hs := hasDerivAt_twoLevelSqrt_zero
  have ht2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) 0 0 := by
    have htR : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).fun_pow 2
    simpa [Complex.ofReal_pow] using htR.ofReal_comp
  have hs3 : HasDerivAt (fun t : ℝ ↦ twoLevelSqrt t ^ 3) 0 0 := by
    simpa using hs.fun_pow 3
  have ha : HasDerivAt (fun t : ℝ ↦ -sqrt3C * twoLevelSqrt t) 0 0 := by
    simpa using hs.const_mul (-sqrt3C)
  have hb : HasDerivAt (fun t : ℝ ↦ sqrt3C * (1 - (t : ℂ) ^ 2)) 0 0 := by
    simpa using ((hasDerivAt_const 0 (1 : ℂ)).fun_sub ht2).const_mul sqrt3C
  have hc : HasDerivAt (fun t : ℝ ↦ -(twoLevelSqrt t ^ 3)) 0 0 := by
    simpa using hs3.fun_neg
  have hd : HasDerivAt (fun t : ℝ ↦ 3 - 2 * (t : ℂ) ^ 2) 0 0 := by
    simpa using (hasDerivAt_const 0 (3 : ℂ)).fun_sub (ht2.const_mul 2)
  have he : HasDerivAt (fun t : ℝ ↦ -2 * twoLevelSqrt t - twoLevelSqrt t ^ 3) 0 0 := by
    simpa using (hs.const_mul (-2)).fun_sub hs3
  fin_cases i <;> fin_cases j <;> simp only [fourLevelMetric0_def, mat4_def, Matrix.of_apply]
  all_goals first
    | exact hasDerivAt_const 0 _ | exact ha | exact hb | exact hc | exact hd | exact he

/-- Entrywise vanishing first derivative at $t = 0$ for the rescaled four-level metric
$4^{-\rho}\Theta_\rho^{(4)}(t)$, capturing near-EP $O(t^2)$ flatness (`Section 5.2`,
`13arev.tex:1329-1335`). -/
theorem fourLevelMetric_rescaled_entry_hasDerivAt_zero (ρ : ℕ) (i j : Fin 4) :
    HasDerivAt (fun t : ℝ ↦ (((4 : ℂ) ^ (-(ρ : ℤ))) • fourLevelMetric ρ t) i j) 0 0 := by
  suffices h : ∀ k : ℕ, ∀ i j : Fin 4, HasDerivAt (fun t : ℝ ↦ fourLevelMetric k t i j) 0 0 by
    simpa using (h ρ i j).const_mul ((4 : ℂ) ^ (-(ρ : ℤ)))
  intro k
  induction k with
  | zero =>
    intro a b; simpa [fourLevelMetric_zero] using hasDerivAt_fourLevelMetric0_entry_zero a b
  | succ k ih =>
    intro a b
    have hsum : HasDerivAt
        (fun t : ℝ ↦ ∑ m : Fin 4, fourLevelMetric k t a m * fourLevelH t m b) 0 0 := by
      simpa using HasDerivAt.fun_sum fun m _ ↦
        hasDerivAt_of_zero_rule_mul (ih a m) (hasDerivAt_fourLevelH_entry_zero m b)
    simpa [fourLevelMetric_succ, Matrix.mul_apply] using hsum

/-- Vanishing first derivative at $t = 0$ of the rescaled four-level metric trace
(`Figure sizacali`, `13arev.tex:1329-1335`). -/
theorem fourLevelMetric_rescaled_trace_hasDerivAt_zero (ρ : ℕ) :
    HasDerivAt (fun t : ℝ ↦ (((4 : ℂ) ^ (-(ρ : ℤ))) • fourLevelMetric ρ t).trace) 0 0 := by
  have hsum : HasDerivAt
      (fun t : ℝ ↦ ∑ i : Fin 4, (((4 : ℂ) ^ (-(ρ : ℤ))) • fourLevelMetric ρ t) i i) 0 0 := by
    simpa using HasDerivAt.fun_sum fun i _ ↦ fourLevelMetric_rescaled_entry_hasDerivAt_zero ρ i i
  simpa [Matrix.trace, Matrix.diag] using hsum

/-- Determinant of the rescaled four-level metric $4^{-\rho}\Theta_\rho^{(4)}(t)$:
$\det(4^{-\rho}\Theta_\rho^{(4)}(t)) = 4^{-4\rho} t^{12} ((16 - 9t^2)(16 - t^2))^\rho$
(`Section 5.2`, `Figure sizacali`, `13arev.tex:1305-1307, 1321-1335`). -/
theorem fourLevelMetric_rescaled_det (ρ : ℕ) (t : ℝ) :
    (((4 : ℂ) ^ (-(ρ : ℤ))) • fourLevelMetric ρ t).det =
      (((4 : ℝ) ^ (-4 * (ρ : ℤ)) *
        (t ^ 12 * ((16 - 9 * t ^ 2) * (16 - t ^ 2)) ^ ρ) : ℝ) : ℂ) := by
  rw [Matrix.det_smul, Fintype.card_fin, fourLevelMetric_det,
    show ((4 : ℂ) ^ (-(ρ : ℤ))) ^ (4 : ℕ) = (4 : ℂ) ^ (-4 * (ρ : ℤ)) by
      rw [← zpow_natCast, ← _root_.zpow_mul]; congr 1; ring]
  push_cast; ring

/-- Vanishing first derivative at $t = 0$ of the rescaled four-level metric determinant
(`Figure sizacali`, `13arev.tex:1329-1335`). -/
theorem fourLevelMetric_rescaled_det_hasDerivAt_zero (ρ : ℕ) :
    HasDerivAt
      (fun t : ℝ ↦ (4 : ℝ) ^ (-4 * (ρ : ℤ)) *
        (t ^ 12 * ((16 - 9 * t ^ 2) * (16 - t ^ 2)) ^ ρ)) 0 0 := by
  have ht12 : HasDerivAt (fun t : ℝ ↦ t ^ 12) 0 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).fun_pow 12
  have ht2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).fun_pow 2
  have hfac : HasDerivAt (fun t : ℝ ↦ ((16 - 9 * t ^ 2) * (16 - t ^ 2)) ^ ρ)
      ((ρ : ℝ) * (((16 - 9 * (0 : ℝ) ^ 2) * (16 - (0 : ℝ) ^ 2)) ^ (ρ - 1)) * 0) 0 := by
    have hA : HasDerivAt (fun t : ℝ ↦ 16 - 9 * t ^ 2) 0 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) 16).fun_sub (ht2.const_mul 9)
    have hB : HasDerivAt (fun t : ℝ ↦ 16 - t ^ 2) 0 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) 16).fun_sub ht2
    have hAB : HasDerivAt (fun t : ℝ ↦ (16 - 9 * t ^ 2) * (16 - t ^ 2)) 0 0 := by
      simpa using hA.fun_mul hB
    exact hAB.fun_pow ρ
  have hprod := ht12.fun_mul hfac
  simpa using hprod.const_mul ((4 : ℝ) ^ (-4 * (ρ : ℤ)))

section MatrixNormNearEP
open scoped Matrix.Norms.Elementwise

/-- Matrix-valued vanishing first derivative at $t = 0$ of $4^{-\rho}\Theta_\rho^{(4)}(t)$
(`Section 5.2`, `13arev.tex:1329-1335`). -/
theorem fourLevelMetric_rescaled_hasDerivAt_zero (ρ : ℕ) :
    HasDerivAt (fun t : ℝ ↦ ((4 : ℂ) ^ (-(ρ : ℤ))) • fourLevelMetric ρ t) 0 0 :=
  hasDerivAt_pi.mpr fun i ↦
    hasDerivAt_pi.mpr fun j ↦
      fourLevelMetric_rescaled_entry_hasDerivAt_zero ρ i j

end MatrixNormNearEP

/-- Even symmetry in $t$, rescaled coincidence at $t = 0$, and flat $O(t^2)$ near-EP variation
at $t = 0$ for the rescaled four-level metric (`Section 5.2`, `Figure sizacali`,
`13arev.tex:1321-1335`). -/
theorem fourLevelMetric_rescaled_even_in_t (ρ : ℕ) (t : ℝ) :
    (((4 : ℂ) ^ (-(ρ : ℤ))) • fourLevelMetric ρ (-t) =
      ((4 : ℂ) ^ (-(ρ : ℤ))) • fourLevelMetric ρ t) ∧
    (((4 : ℂ) ^ (-(ρ : ℤ))) • fourLevelMetric ρ 0 = fourLevelMetric0 0) ∧
    HasDerivAt (fun s : ℝ ↦ (((4 : ℂ) ^ (-(ρ : ℤ))) • fourLevelMetric ρ s).trace) 0 0 ∧
    HasDerivAt
      (fun s : ℝ ↦ (4 : ℝ) ^ (-4 * (ρ : ℤ)) *
        (s ^ 12 * ((16 - 9 * s ^ 2) * (16 - s ^ 2)) ^ ρ)) 0 0 :=
  ⟨by rw [fourLevelMetric_neg], fourLevelMetric_rescaled_zero ρ,
    fourLevelMetric_rescaled_trace_hasDerivAt_zero ρ,
    fourLevelMetric_rescaled_det_hasDerivAt_zero ρ⟩

end FourLevelNearEP

end Papers.arxiv_2408_02491
