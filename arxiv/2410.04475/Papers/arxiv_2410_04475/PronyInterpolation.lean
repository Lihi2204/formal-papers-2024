module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziao Qin, Haifan Yin, "Partial
   reciprocity-based precoding matrix prediction in FDD massive MIMO with mobility",
   arXiv:2410.04475 (v1), https://arxiv.org/abs/2410.04475v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2410_04475.PrecodingCarriers
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Prony Hankel Recovery and Periodic Exponential Weight Interpolation

Formalizes Prony exponential-sum recovery and periodic channel-weight interpolation from Section
III-A (`bare_jrnl.tex:552-567`) of `arXiv:2410.04475v1`: Vandermonde uniqueness of exponential
sums from `N_svd ≥ 2 * L` consecutive power samples, moment-sequence reduction and Moore–Penrose
Hankel recovery of the Prony polynomial and complex exponential Doppler roots, uniqueness of
cycle-normalized and unscaled exponential channel weights at arbitrary real times and interpolated
subframes, and uniqueness of the reconstructed downlink eigenvector, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_04475.sum_mul_pow_unique_of_samples`: Vandermonde uniqueness of exponential
  power sums from `N_svd ≥ 2 * L` consecutive samples.
- `Papers.arxiv_2410_04475.scaledExponentialWeight_sample_eq_pronyMoment`,
  `Papers.arxiv_2410_04475.prony_hankel_recovery_of_periodic_samples`,
  `Papers.arxiv_2410_04475.isUnit_vandermonde_transpose_of_injective`,
  `Papers.arxiv_2410_04475.prony_vandermonde_amplitude_recovery`,
  `Papers.arxiv_2410_04475.prony_full_recovery_interpolates`,
  `Papers.arxiv_2410_04475.prony_full_recovery_at_interpolatedSubframe`: two-step constructive
  Prony–Hankel–Vandermonde recovery of Doppler frequencies and complex channel-weight amplitudes
  and exact interpolation at arbitrary times and interpolated subframes.
- `Papers.arxiv_2410_04475.scaledExponentialWeight_unique_of_periodic_samples`,
  `Papers.arxiv_2410_04475.scaledExponentialWeight_unique_of_sampleSubframes`,
  `Papers.arxiv_2410_04475.scaledExponentialWeight_unique_at_interpolatedSubframe`,
  `Papers.arxiv_2410_04475.reconstructed_eigenvector_unique_of_periodic_samples`,
  `Papers.arxiv_2410_04475.reconstructed_eigenvector_unique_of_sampleSubframes`,
  `Papers.arxiv_2410_04475.exponentialWeight_unique_of_periodic_samples`: uniqueness of periodic
  exponential weight interpolation and reconstructed eigenvectors from `N_svd ≥ 2 * L` samples.

## Source correspondence

- `channel weight interpolation`, `interpolated subframe`, `predicted eigenvector`
  (`bare_jrnl.tex:552-567`): `sum_mul_pow_unique_of_samples`,
  `scaledExponentialWeight_sample_eq_pronyMoment`, `prony_hankel_recovery_of_periodic_samples`,
  `isUnit_vandermonde_transpose_of_injective`, `prony_vandermonde_amplitude_recovery`,
  `prony_full_recovery_interpolates`, `prony_full_recovery_at_interpolatedSubframe`,
  `scaledExponentialWeight_unique_of_periodic_samples`,
  `scaledExponentialWeight_unique_of_sampleSubframes`,
  `scaledExponentialWeight_unique_at_interpolatedSubframe`,
  `reconstructed_eigenvector_unique_of_periodic_samples`,
  `reconstructed_eigenvector_unique_of_sampleSubframes`,
  `exponentialWeight_unique_of_periodic_samples`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2410_04475

open Matrix
open scoped Matrix ComplexOrder

/-- Type alias for `L × L` complex Hankel matrices supporting Moore–Penrose `.pinv` notation. -/
abbrev HankelMat (L : ℕ) : Type := Matrix (Fin L) (Fin L) ℂ

/-- Moore–Penrose pseudoinverse of an `L × L` complex matrix, defined via
`LinearMap.moorePenroseInverse` on `EuclideanSpace ℂ (Fin L)`. -/
noncomputable def HankelMat.pinv {L : ℕ} (A : HankelMat L) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.toEuclideanLin.symm A.toEuclideanLin.moorePenroseInverse

namespace NumericalAnalysis

/-- `k`-th Prony moment `∑ l, c l * z l ^ k` for nodes `z` and weights `c`. -/
def pronyMoment {L : ℕ} (z c : Fin L → ℂ) (k : ℕ) : ℂ := ∑ l : Fin L, c l * z l ^ k

/-- Definitional unfolding of `pronyMoment`. -/
theorem pronyMoment_def {L : ℕ} (z c : Fin L → ℂ) (k : ℕ) :
    pronyMoment z c k = ∑ l : Fin L, c l * z l ^ k := by rfl

/-- `L × L` Hankel matrix with `(r, s)` entry `y (r + s)`. -/
def hankelMatrix (L : ℕ) (y : ℕ → ℂ) : HankelMat L :=
  Matrix.of fun r s ↦ y (r.val + s.val)

/-- Length-`L` tail vector `r ↦ y (L + r)` for the Prony Hankel system. -/
def hankelTailVec (L : ℕ) (y : ℕ → ℂ) : Fin L → ℂ := fun r ↦ y (L + r.val)

/-- Length-`L` initial vector `r ↦ y r` for the Prony Vandermonde amplitude system. -/
def hankelInitVec (L : ℕ) (y : ℕ → ℂ) : Fin L → ℂ := fun r ↦ y r.val

/-- Entry formula for `hankelInitVec`. -/
theorem hankelInitVec_apply (L : ℕ) (y : ℕ → ℂ) (r : Fin L) :
    hankelInitVec L y r = y r.val := by rfl

/-- Monic Prony annihilating polynomial `∏ l, (X - C (z l))`. -/
noncomputable def pronyPoly {L : ℕ} (z : Fin L → ℂ) : Polynomial ℂ :=
  ∏ l : Fin L, (Polynomial.X - Polynomial.C (z l))

/-- Lower-degree coefficient vector `k ↦ (pronyPoly z).coeff k` of `pronyPoly z`. -/
noncomputable def pronyCoeffVec {L : ℕ} (z : Fin L → ℂ) : Fin L → ℂ :=
  fun k ↦ (pronyPoly z).coeff k.val

/-- Monic expansion `pronyPoly z = X ^ L + ∑ k : Fin L, C (pronyCoeffVec z k) * X ^ k`. -/
theorem pronyPoly_eq_X_pow_add_sum {L : ℕ} (z : Fin L → ℂ) :
    pronyPoly z = Polynomial.X ^ L +
      ∑ k : Fin L, Polynomial.C (pronyCoeffVec z k) * Polynomial.X ^ k.val := by
  have hmonic : (pronyPoly z).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun l _ ↦ Polynomial.monic_X_sub_C (z l)
  have hdeg : (pronyPoly z).natDegree = L := by
    rw [pronyPoly, Polynomial.natDegree_prod_of_monic _ _
      fun l _ ↦ Polynomial.monic_X_sub_C (z l)]
    simp
  have hsum : pronyPoly z =
      ∑ i ∈ Finset.range (L + 1), Polynomial.C ((pronyPoly z).coeff i) * Polynomial.X ^ i := by
    simpa [Polynomial.C_mul_X_pow_eq_monomial] using
      (pronyPoly z).as_sum_range' (L + 1) (by omega)
  rw [hsum, Finset.sum_range_succ, add_comm]
  have hcoeffL : (pronyPoly z).coeff L = 1 := by
    simpa [hdeg] using hmonic.coeff_natDegree
  rw [hcoeffL, map_one, one_mul, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- Roots of `pronyPoly z` are precisely the nodes `z l`. -/
theorem isRoot_pronyPoly_iff {L : ℕ} (z : Fin L → ℂ) (ζ : ℂ) :
    (pronyPoly z).IsRoot ζ ↔ ∃ l : Fin L, ζ = z l := by
  simp only [Polynomial.IsRoot.def, pronyPoly, Polynomial.eval_prod, Finset.prod_eq_zero_iff,
    Finset.mem_univ, true_and, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero]

/-- Transposed Vandermonde matrix applied to weights `c` yields the initial moment vector. -/
theorem vandermonde_transpose_mulVec_weights {L : ℕ} (z c : Fin L → ℂ) :
    (Matrix.vandermonde z).transpose *ᵥ c = hankelInitVec L (pronyMoment z c) := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
    hankelInitVec_apply, pronyMoment_def]
  exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _

private lemma hankelMatrix_pronyMoment_eq_factor {L : ℕ} (z c : Fin L → ℂ) :
    hankelMatrix L (pronyMoment z c) =
      (Matrix.vandermonde z).transpose * Matrix.diagonal c * Matrix.vandermonde z := by
  ext r s
  rw [Matrix.mul_apply]
  simp only [hankelMatrix, Matrix.of_apply, pronyMoment_def, Matrix.mul_diagonal,
    Matrix.transpose_apply, Matrix.vandermonde_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [pow_add]
  ring

private lemma hankelMat_pinv_eq_inv {L : ℕ} {A : HankelMat L} (hdet : IsUnit A.det) :
    A.pinv = A⁻¹ := by
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hAA' : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hMP : A.toEuclideanLin.IsMoorePenroseInverse A⁻¹.toEuclideanLin :=
    Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose
      (by rw [hAA, Matrix.one_mul]) (by rw [hAA', Matrix.one_mul])
      (by rw [hAA]; exact Matrix.isHermitian_one) (by rw [hAA']; exact Matrix.isHermitian_one)
  have heq : A⁻¹.toEuclideanLin = A.toEuclideanLin.moorePenroseInverse :=
    (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse A.toEuclideanLin).mp hMP
  exact Matrix.toEuclideanLin.injective (by simp [HankelMat.pinv, heq])

/-- Moore–Penrose Hankel recovery of `pronyCoeffVec z` from exact Prony moments with distinct
nodes `z` and nonzero weights `c`. -/
theorem neg_pinv_hankelMatrix_mulVec_pronyMoment {L : ℕ} {z c : Fin L → ℂ}
    (hz : Function.Injective z) (hc : ∀ l, c l ≠ 0) :
    -(hankelMatrix L (pronyMoment z c)).pinv *ᵥ hankelTailVec L (pronyMoment z c) =
      pronyCoeffVec z := by
  set H := hankelMatrix L (pronyMoment z c)
  have hVdet : (Matrix.vandermonde z).det ≠ 0 := by
    rw [Matrix.det_vandermonde]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hij ↦
      sub_ne_zero.mpr (hz.ne (Finset.mem_Ioi.mp hij).ne')
  have hHdet : IsUnit H.det := by
    rw [isUnit_iff_ne_zero, show H = (Matrix.vandermonde z).transpose * Matrix.diagonal c *
      Matrix.vandermonde z from hankelMatrix_pronyMoment_eq_factor z c,
      Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero hVdet (Finset.prod_ne_zero_iff.mpr fun l _ ↦ hc l)) hVdet
  have hmul : H *ᵥ pronyCoeffVec z = -hankelTailVec L (pronyMoment z c) := by
    ext r
    simp only [H, hankelMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, pronyMoment_def,
      Pi.neg_apply, hankelTailVec]
    have hcomm :
        ∑ k : Fin L, (∑ l : Fin L, c l * z l ^ (r.val + k.val)) * pronyCoeffVec z k =
        ∑ l : Fin L, c l * z l ^ r.val * ∑ k : Fin L, pronyCoeffVec z k * z l ^ k.val := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_add]
      ring
    rw [hcomm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hroot : Polynomial.evalRingHom (z l) (pronyPoly z) = 0 :=
      (isRoot_pronyPoly_iff z (z l)).mpr ⟨l, rfl⟩
    rw [pronyPoly_eq_X_pow_add_sum z, map_add, map_pow, map_sum] at hroot
    simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X] at hroot
    have hinner : ∑ k : Fin L, pronyCoeffVec z k * z l ^ k.val = -(z l ^ L) :=
      eq_neg_of_add_eq_zero_right hroot
    rw [hinner, pow_add]
    ring
  rw [hankelMat_pinv_eq_inv hHdet, Matrix.neg_mulVec, ← Matrix.mulVec_neg, ← hmul,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul H hHdet, Matrix.one_mulVec]

end NumericalAnalysis

/-! ### Section 1: Vandermonde Uniqueness of Exponential Power Sums -/

section VandermondeSamples
variable {L₁ L₂ L N_svd : ℕ} (hL₁ : L₁ ≤ L) (hL₂ : L₂ ≤ L) (hN : 2 * L ≤ N_svd)
  {z₁ : Fin L₁ → ℂ} {z₂ : Fin L₂ → ℂ} (hz₁ : Function.Injective z₁) (hz₂ : Function.Injective z₂)
  {b₁ : Fin L₁ → ℂ} {b₂ : Fin L₂ → ℂ} (hb₁ : ∀ l, b₁ l ≠ 0) (hb₂ : ∀ l, b₂ l ≠ 0)
  (hsamples : ∀ k : Fin N_svd,
    ∑ l : Fin L₁, b₁ l * z₁ l ^ (k : ℕ) = ∑ l : Fin L₂, b₂ l * z₂ l ^ (k : ℕ))
include hL₁ hL₂ hN hz₁ hz₂ hb₁ hb₂ hsamples

private lemma exists_equiv_of_forall_pow_sum_mul_pow_eq :
    ∃ σ : Fin L₁ ≃ Fin L₂, ∀ l : Fin L₁, z₂ (σ l) = z₁ l ∧ b₂ (σ l) = b₁ l := by
  classical
  let U := Finset.univ.image z₁ ∪ Finset.univ.image z₂
  let e : Fin U.card ≃ U := U.equivFin.symm
  have hcard : U.card ≤ N_svd := by
    have hle : (Finset.univ.image z₁ ∪ Finset.univ.image z₂).card ≤ L₁ + L₂ := by
      simpa using (Finset.card_union_le (Finset.univ.image z₁) (Finset.univ.image z₂)).trans
        (add_le_add Finset.card_image_le Finset.card_image_le)
    change (Finset.univ.image z₁ ∪ Finset.univ.image z₂).card ≤ N_svd
    omega
  let c : ℂ → ℂ := fun z ↦
    (∑ l : Fin L₁, if z₁ l = z then b₁ l else 0) - (∑ l : Fin L₂, if z₂ l = z then b₂ l else 0)
  have hz₁U (l) := Finset.mem_union_left (Finset.univ.image z₂)
    (Finset.mem_image_of_mem z₁ (Finset.mem_univ l))
  have hz₂U (l) := Finset.mem_union_right (Finset.univ.image z₁)
    (Finset.mem_image_of_mem z₂ (Finset.mem_univ l))
  have hcollapse {M : ℕ} (z b : Fin M → ℂ) (hzU : ∀ l, z l ∈ U) (k : ℕ) :
      ∑ x, ∑ y ∈ U, (if z x = y then b x else 0) * y ^ k = ∑ x, b x * z x ^ k :=
    Finset.sum_congr rfl fun l _ ↦ by
      rw [Finset.sum_eq_single (z l) (fun y _ hy ↦ by simp [hy.symm])
        (fun h ↦ absurd (hzU l) h)]
      simp
  have hvan : (fun i : Fin U.card ↦ c (e i)) = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (Subtype.val_injective.comp e.injective) fun k ↦ ?_
    simp only [Function.comp_apply]
    rw [show ∑ i : Fin U.card, c (e i) * (e i : ℂ) ^ (k : ℕ) = ∑ z ∈ U, c z * z ^ (k : ℕ) by
      rw [← Finset.sum_attach U]
      exact Equiv.sum_comp e fun z : U ↦ c z * (z : ℂ) ^ (k : ℕ)]
    simp only [c, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (s := U), Finset.sum_comm (s := U), hcollapse z₁ b₁ hz₁U,
      hcollapse z₂ b₂ hz₂U, sub_eq_zero]
    exact hsamples ⟨k.1, k.2.trans_le hcard⟩
  have hc_eq (z : ℂ) (hz : z ∈ U) : (∑ l, if z₁ l = z then b₁ l else 0) =
      ∑ l, if z₂ l = z then b₂ l else 0 :=
    sub_eq_zero.mp (by simpa [c] using congrFun hvan (e.symm ⟨z, hz⟩))
  have hmatch {M₁ M₂ : ℕ} {u₁ d₁ : Fin M₁ → ℂ} {u₂ d₂ : Fin M₂ → ℂ} (hu₁ : Function.Injective u₁)
      (hu₂ : Function.Injective u₂) (hd₁ : ∀ l, d₁ l ≠ 0) (heq : ∀ l₁,
        (∑ l, if u₁ l = u₁ l₁ then d₁ l else 0) = ∑ l, if u₂ l = u₁ l₁ then d₂ l else 0) (l₁) :
      ∃ l₂, u₂ l₂ = u₁ l₁ ∧ d₂ l₂ = d₁ l₁ := by
    have hc0 := heq l₁
    rw [Finset.sum_eq_single l₁ (fun l _ hl ↦ by simp [hu₁.ne hl]) (by simp)] at hc0
    simp only [↓reduceIte] at hc0
    obtain ⟨l₂, hl₂⟩ : ∃ l₂, u₂ l₂ = u₁ l₁ := by
      by_contra! h
      exact hd₁ l₁ (hc0.trans (by simp [h]))
    rw [Finset.sum_eq_single l₂ (fun l _ hl ↦ by simp [hl₂ ▸ hu₂.ne hl]) (by simp)] at hc0
    exact ⟨l₂, hl₂, by simpa [hl₂] using hc0.symm⟩
  choose σ hσ using hmatch hz₁ hz₂ hb₁ fun l₁ ↦ hc_eq (z₁ l₁) (hz₁U l₁)
  choose τ hτ using hmatch hz₂ hz₁ hb₂ fun l₂ ↦ (hc_eq (z₂ l₂) (hz₂U l₂)).symm
  exact ⟨⟨σ, τ, fun l₁ ↦ hz₁ (by rw [(hτ _).1, (hσ l₁).1]),
    fun l₂ ↦ hz₂ (by rw [(hσ _).1, (hτ l₂).1])⟩, hσ⟩

/-- Vandermonde uniqueness of exponential sums from `N_svd ≥ 2 * L` consecutive power samples. -/
theorem sum_mul_pow_unique_of_samples : Finset.univ.image z₁ = Finset.univ.image z₂ ∧ L₁ = L₂ ∧
    (∀ n : ℕ, ∑ l, b₁ l * z₁ l ^ n = ∑ l, b₂ l * z₂ l ^ n) ∧
    (∀ m : ℤ, ∑ l, b₁ l * z₁ l ^ m = ∑ l, b₂ l * z₂ l ^ m) := by
  obtain ⟨σ, hσ⟩ := exists_equiv_of_forall_pow_sum_mul_pow_eq hL₁ hL₂ hN hz₁ hz₂ hb₁ hb₂ hsamples
  refine ⟨?_, by simpa using Fintype.card_congr σ, fun n ↦ ?_, fun m ↦ ?_⟩
  · ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨l₁, hl₁⟩ ↦ ⟨σ l₁, (hσ l₁).1.trans hl₁⟩,
      fun ⟨l₂, hl₂⟩ ↦ ⟨σ.symm l₂, (hσ (σ.symm l₂)).1.symm.trans (by simp [hl₂])⟩⟩
  · rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [(hσ l).1, (hσ l).2]
  · rw [← Equiv.sum_comp σ]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [(hσ l).1, (hσ l).2]
end VandermondeSamples

private lemma exp_I_mul_inj_of_mem_Ioc {x y : ℝ} (hx : x ∈ Set.Ioc (-Real.pi) Real.pi)
    (hy : y ∈ Set.Ioc (-Real.pi) Real.pi)
    (heq : Complex.exp (Complex.I * (x : ℂ)) = Complex.exp (Complex.I * (y : ℂ))) : x = y :=
  Complex.ofReal_inj.mp <| mul_left_cancel₀ Complex.I_ne_zero <|
    Complex.exp_inj_of_neg_pi_lt_of_le_pi (by simpa using hx.1) (by simpa using hx.2)
      (by simpa using hy.1) (by simpa using hy.2) heq

/-! ### Section 2: Constructive Prony–Hankel Recovery from Periodic Samples -/

/-- Periodic samples `t_in + k * T_svd` of `scaledExponentialWeight b w T_svd` equal the `k`-th
Prony moment `NumericalAnalysis.pronyMoment` with unit-circle nodes `exp(i * w l)` and phase-shifted
amplitudes `b l * exp(i * (w l / T_svd) * t_in)`. -/
theorem scaledExponentialWeight_sample_eq_pronyMoment {L : ℕ} (b : Fin L → ℂ) (w : Fin L → ℝ)
    (T_svd t_in : ℝ) (hT : T_svd ≠ 0) (k : ℕ) :
    scaledExponentialWeight b w T_svd (t_in + (k : ℝ) * T_svd) =
      NumericalAnalysis.pronyMoment (fun l ↦ Complex.exp (Complex.I * (w l : ℂ)))
        (fun l ↦ b l * Complex.exp (Complex.I * ((w l / T_svd : ℝ) : ℂ) * (t_in : ℂ))) k := by
  have hT_ne : (T_svd : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT
  rw [scaledExponentialWeight_def, exponentialWeight_def, NumericalAnalysis.pronyMoment_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mul_assoc (b l), ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 2
  push_cast
  field_simp

/-- Constructive Moore–Penrose Hankel recovery of the Prony polynomial coefficients and complex
exponential Doppler roots `exp(i * w l)` from `2 * L` periodic samples of
`scaledExponentialWeight`. -/
theorem prony_hankel_recovery_of_periodic_samples {L : ℕ} {b : Fin L → ℂ} {w : Fin L → ℝ}
    {T_svd t_in : ℝ} (hT : 0 < T_svd) (hw_inj : Function.Injective w)
    (hw_mem : ∀ l, w l ∈ Set.Ioc (-Real.pi) Real.pi) (hb : ∀ l, b l ≠ 0) {y : ℕ → ℂ}
    (hy : ∀ k < 2 * L, y k = scaledExponentialWeight b w T_svd (t_in + (k : ℝ) * T_svd)) :
    (-(NumericalAnalysis.hankelMatrix L y).pinv *ᵥ NumericalAnalysis.hankelTailVec L y =
      NumericalAnalysis.pronyCoeffVec (fun l ↦ Complex.exp (Complex.I * (w l : ℂ)))) ∧
    (∀ ζ : ℂ, (Polynomial.X ^ L + ∑ k : Fin L, Polynomial.C
      ((-(NumericalAnalysis.hankelMatrix L y).pinv *ᵥ NumericalAnalysis.hankelTailVec L y) k) *
        Polynomial.X ^ k.val).IsRoot ζ ↔
      ∃ l : Fin L, ζ = Complex.exp (Complex.I * (w l : ℂ))) := by
  let z : Fin L → ℂ := fun l ↦ Complex.exp (Complex.I * (w l : ℂ))
  let c : Fin L → ℂ :=
    fun l ↦ b l * Complex.exp (Complex.I * ((w l / T_svd : ℝ) : ℂ) * (t_in : ℂ))
  have hy_eq : ∀ k < 2 * L, y k = NumericalAnalysis.pronyMoment z c k := fun k hk ↦ by
    rw [hy k hk, scaledExponentialWeight_sample_eq_pronyMoment b w T_svd t_in hT.ne' k]
  have hH : NumericalAnalysis.hankelMatrix L y =
      NumericalAnalysis.hankelMatrix L (NumericalAnalysis.pronyMoment z c) := by
    ext r s
    exact hy_eq (r.val + s.val) (by omega)
  have htail : NumericalAnalysis.hankelTailVec L y =
      NumericalAnalysis.hankelTailVec L (NumericalAnalysis.pronyMoment z c) := by
    ext r
    exact hy_eq (L + r.val) (by omega)
  have hz : Function.Injective z :=
    fun i j hij ↦ hw_inj (exp_I_mul_inj_of_mem_Ioc (hw_mem i) (hw_mem j) hij)
  have hc : ∀ l, c l ≠ 0 := fun l ↦ mul_ne_zero (hb l) (Complex.exp_ne_zero _)
  have hcoeff :
      -(NumericalAnalysis.hankelMatrix L y).pinv *ᵥ NumericalAnalysis.hankelTailVec L y =
        NumericalAnalysis.pronyCoeffVec z := by
    rw [hH, htail]
    exact NumericalAnalysis.neg_pinv_hankelMatrix_mulVec_pronyMoment hz hc
  refine ⟨hcoeff, fun ζ ↦ ?_⟩
  rw [hcoeff, ← NumericalAnalysis.pronyPoly_eq_X_pow_add_sum z]
  exact NumericalAnalysis.isRoot_pronyPoly_iff z ζ

/-- Invertibility of the transposed Vandermonde matrix `(Matrix.vandermonde z)ᵀ` for distinct
nodes `z : Fin L → ℂ`. -/
theorem isUnit_vandermonde_transpose_of_injective {L : ℕ} {z : Fin L → ℂ}
    (hz : Function.Injective z) : IsUnit (Matrix.vandermonde z).transpose := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_transpose,
    Matrix.det_vandermonde]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hij ↦
    sub_ne_zero.mpr (hz.ne (Finset.mem_Ioi.mp hij).ne')

/-- Step 2 of constructive Prony interpolation: once the Doppler frequencies `w : Fin L → ℝ` are
recovered, solving the transposed Vandermonde system `V(z)ᵀ * c = hankelInitVec L y` at
`z l = exp(i * w l)` and removing the initial-frame phase factor `exp(i * (w l / T_svd) * t_in)`
recovers the exact complex channel-weight amplitudes `b l` from the first `L` periodic samples. -/
theorem prony_vandermonde_amplitude_recovery {L : ℕ} {b : Fin L → ℂ} {w : Fin L → ℝ}
    {T_svd t_in : ℝ} (hT : 0 < T_svd) (hw_inj : Function.Injective w)
    (hw_mem : ∀ l, w l ∈ Set.Ioc (-Real.pi) Real.pi) {y : ℕ → ℂ}
    (hy : ∀ k < L, y k = scaledExponentialWeight b w T_svd (t_in + (k : ℝ) * T_svd))
    (l : Fin L) :
    ((Matrix.vandermonde (fun l' ↦ Complex.exp (Complex.I * (w l' : ℂ)))).transpose⁻¹ *ᵥ
        NumericalAnalysis.hankelInitVec L y) l *
      Complex.exp (-Complex.I * ((w l / T_svd : ℝ) : ℂ) * (t_in : ℂ)) = b l := by
  let z : Fin L → ℂ := fun l' ↦ Complex.exp (Complex.I * (w l' : ℂ))
  let c : Fin L → ℂ :=
    fun l' ↦ b l' * Complex.exp (Complex.I * ((w l' / T_svd : ℝ) : ℂ) * (t_in : ℂ))
  have hz : Function.Injective z :=
    fun i j hij ↦ hw_inj (exp_I_mul_inj_of_mem_Ioc (hw_mem i) (hw_mem j) hij)
  have hinit : NumericalAnalysis.hankelInitVec L y =
      NumericalAnalysis.hankelInitVec L (NumericalAnalysis.pronyMoment z c) := by
    ext r
    simp only [NumericalAnalysis.hankelInitVec_apply]
    rw [hy r.val r.2, scaledExponentialWeight_sample_eq_pronyMoment b w T_svd t_in hT.ne' r.val]
  have hdet : IsUnit (Matrix.vandermonde z).transpose.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_vandermonde_transpose_of_injective hz)
  have hsol : (Matrix.vandermonde z).transpose⁻¹ *ᵥ NumericalAnalysis.hankelInitVec L y = c := by
    rw [hinit, ← NumericalAnalysis.vandermonde_transpose_mulVec_weights z c,
      Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  rw [hsol]
  dsimp only [c]
  rw [mul_assoc, ← Complex.exp_add]
  have hzero : Complex.I * ((w l / T_svd : ℝ) : ℂ) * (t_in : ℂ) +
      -Complex.I * ((w l / T_svd : ℝ) : ℂ) * (t_in : ℂ) = 0 := by ring
  rw [hzero, Complex.exp_zero, mul_one]

/-- Full two-step constructive Prony recovery and interpolation: given `2 * L` periodic samples
`y 0, …, y (2 * L - 1)` of `scaledExponentialWeight b w T_svd`, any `w_rec : Fin L → ℝ` whose
unit-circle exponentials `exp(i * w_rec l)` are roots of the Hankel Prony polynomial, paired
with Vandermonde-recovered amplitudes `b_rec`, reproduces `scaledExponentialWeight b w T_svd t_p`
at every real time `t_p : ℝ`. -/
theorem prony_full_recovery_interpolates {L : ℕ} {b : Fin L → ℂ} {w : Fin L → ℝ}
    {T_svd t_in : ℝ} (hT : 0 < T_svd) (hw_inj : Function.Injective w)
    (hw_mem : ∀ l, w l ∈ Set.Ioc (-Real.pi) Real.pi) (hb : ∀ l, b l ≠ 0) {y : ℕ → ℂ}
    (hy : ∀ k < 2 * L, y k = scaledExponentialWeight b w T_svd (t_in + (k : ℝ) * T_svd))
    {w_rec : Fin L → ℝ} (hw_rec_inj : Function.Injective w_rec)
    (hw_rec_mem : ∀ l, w_rec l ∈ Set.Ioc (-Real.pi) Real.pi)
    (hroots : ∀ l : Fin L, (Polynomial.X ^ L + ∑ k : Fin L, Polynomial.C
      ((-(NumericalAnalysis.hankelMatrix L y).pinv *ᵥ NumericalAnalysis.hankelTailVec L y) k) *
        Polynomial.X ^ k.val).IsRoot (Complex.exp (Complex.I * (w_rec l : ℂ))))
    {b_rec : Fin L → ℂ}
    (hb_rec : ∀ l : Fin L, b_rec l =
      ((Matrix.vandermonde (fun l' ↦ Complex.exp (Complex.I * (w_rec l' : ℂ)))).transpose⁻¹ *ᵥ
          NumericalAnalysis.hankelInitVec L y) l *
        Complex.exp (-Complex.I * ((w_rec l / T_svd : ℝ) : ℂ) * (t_in : ℂ)))
    (t_p : ℝ) :
    scaledExponentialWeight b_rec w_rec T_svd t_p =
      scaledExponentialWeight b w T_svd t_p := by
  have h_hankel :=
    (prony_hankel_recovery_of_periodic_samples hT hw_inj hw_mem hb hy).2
  have hex : ∀ l : Fin L, ∃ l₀ : Fin L, w_rec l = w l₀ := by
    intro l
    obtain ⟨l₀, hl₀⟩ := (h_hankel _).mp (hroots l)
    exact ⟨l₀, exp_I_mul_inj_of_mem_Ioc (hw_rec_mem l) (hw_mem l₀) hl₀⟩
  choose σ hσ using hex
  have hσ_inj : Function.Injective σ := by
    intro i j hij
    apply hw_rec_inj
    rw [hσ i, hσ j, hij]
  let e : Fin L ≃ Fin L :=
    Equiv.ofBijective σ ((Fintype.bijective_iff_injective_and_card σ).mpr ⟨hσ_inj, rfl⟩)
  have he_w : ∀ l : Fin L, w_rec l = w (e l) := hσ
  have hy_reindex : ∀ k < L,
      y k = scaledExponentialWeight (b ∘ e) w_rec T_svd (t_in + (k : ℝ) * T_svd) := by
    intro k hk
    rw [hy k (by omega), scaledExponentialWeight_def, scaledExponentialWeight_def,
      exponentialWeight_def, exponentialWeight_def, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Function.comp_apply, he_w l]
  have hb_eq : ∀ l : Fin L, b_rec l = b (e l) := fun l ↦
    (hb_rec l).trans (prony_vandermonde_amplitude_recovery hT hw_rec_inj hw_rec_mem hy_reindex l)
  rw [scaledExponentialWeight_def, scaledExponentialWeight_def, exponentialWeight_def,
    exponentialWeight_def]
  have hsum_eq :
      (∑ l : Fin L, b_rec l * Complex.exp (Complex.I * ((w_rec l / T_svd : ℝ) : ℂ) * (t_p : ℂ))) =
      ∑ l : Fin L, b (e l) * Complex.exp (Complex.I * ((w (e l) / T_svd : ℝ) : ℂ) * (t_p : ℂ)) :=
    Finset.sum_congr rfl fun l _ ↦ by rw [hb_eq l, he_w l]
  rw [hsum_eq]
  exact Equiv.sum_comp e
    fun l : Fin L ↦ b l * Complex.exp (Complex.I * ((w l / T_svd : ℝ) : ℂ) * (t_p : ℂ))

/-- Specialization of `prony_full_recovery_interpolates` to integer sample subframes and any
interpolated subframe `t_p : ℤ` satisfying `IsInterpolatedSubframe t_in t_ed T_svd t_p`. -/
theorem prony_full_recovery_at_interpolatedSubframe {L : ℕ} {b : Fin L → ℂ} {w : Fin L → ℝ}
    {T_svd : ℕ} {t_in t_ed : ℤ} (hT : 0 < T_svd) (hw_inj : Function.Injective w)
    (hw_mem : ∀ l, w l ∈ Set.Ioc (-Real.pi) Real.pi) (hb : ∀ l, b l ≠ 0) {y : ℕ → ℂ}
    (hy : ∀ k < 2 * L,
      y k = scaledExponentialWeight b w T_svd ((t_in : ℝ) + (k : ℝ) * (T_svd : ℝ)))
    {w_rec : Fin L → ℝ} (hw_rec_inj : Function.Injective w_rec)
    (hw_rec_mem : ∀ l, w_rec l ∈ Set.Ioc (-Real.pi) Real.pi)
    (hroots : ∀ l : Fin L, (Polynomial.X ^ L + ∑ k : Fin L, Polynomial.C
      ((-(NumericalAnalysis.hankelMatrix L y).pinv *ᵥ NumericalAnalysis.hankelTailVec L y) k) *
        Polynomial.X ^ k.val).IsRoot (Complex.exp (Complex.I * (w_rec l : ℂ))))
    {b_rec : Fin L → ℂ}
    (hb_rec : ∀ l : Fin L, b_rec l =
      ((Matrix.vandermonde (fun l' ↦ Complex.exp (Complex.I * (w_rec l' : ℂ)))).transpose⁻¹ *ᵥ
          NumericalAnalysis.hankelInitVec L y) l *
        Complex.exp (-Complex.I * ((w_rec l / (T_svd : ℝ) : ℝ) : ℂ) * ((t_in : ℝ) : ℂ)))
    {t_p : ℤ} (_ht_p : IsInterpolatedSubframe t_in t_ed T_svd t_p) :
    scaledExponentialWeight b_rec w_rec T_svd t_p =
      scaledExponentialWeight b w T_svd t_p :=
  prony_full_recovery_interpolates (Nat.cast_pos.mpr hT) hw_inj hw_mem hb hy hw_rec_inj
    hw_rec_mem hroots hb_rec t_p

/-! ### Section 3: Periodic and Interpolated Subframe Weight Uniqueness -/

section PeriodicWeightUniqueness
variable {L₁ L₂ L N_svd : ℕ} (hL₁ : L₁ ≤ L) (hL₂ : L₂ ≤ L) (hN : 2 * L ≤ N_svd)
  {b₁ : Fin L₁ → ℂ} {w₁ : Fin L₁ → ℝ} (hw₁_inj : Function.Injective w₁)
  (hw₁_mem : ∀ l, w₁ l ∈ Set.Ioc (-Real.pi) Real.pi) (hb₁ : ∀ l, b₁ l ≠ 0)
  {b₂ : Fin L₂ → ℂ} {w₂ : Fin L₂ → ℝ} (hw₂_inj : Function.Injective w₂)
  (hw₂_mem : ∀ l, w₂ l ∈ Set.Ioc (-Real.pi) Real.pi) (hb₂ : ∀ l, b₂ l ≠ 0)
include hL₁ hL₂ hN hw₁_inj hw₁_mem hb₁ hw₂_inj hw₂_mem hb₂

/-- Uniqueness of `scaledExponentialWeight` at `t_p : ℝ` from `N_svd ≥ 2 * L` periodic samples. -/
theorem scaledExponentialWeight_unique_of_periodic_samples {T_svd t_in : ℝ} (hT : 0 < T_svd)
    (hsamples : ∀ k : Fin N_svd, scaledExponentialWeight b₁ w₁ T_svd (t_in + (k : ℝ) * T_svd) =
      scaledExponentialWeight b₂ w₂ T_svd (t_in + (k : ℝ) * T_svd)) (t_p : ℝ) :
    scaledExponentialWeight b₁ w₁ T_svd t_p = scaledExponentialWeight b₂ w₂ T_svd t_p := by
  obtain ⟨σ, hσ⟩ := exists_equiv_of_forall_pow_sum_mul_pow_eq hL₁ hL₂ hN
    (z₁ := fun l ↦ Complex.exp (Complex.I * (w₁ l : ℂ)))
    (z₂ := fun l ↦ Complex.exp (Complex.I * (w₂ l : ℂ)))
    (b₁ := fun l ↦ b₁ l * Complex.exp (Complex.I * ((w₁ l / T_svd : ℝ) : ℂ) * (t_in : ℂ)))
    (b₂ := fun l ↦ b₂ l * Complex.exp (Complex.I * ((w₂ l / T_svd : ℝ) : ℂ) * (t_in : ℂ)))
    (fun i j hij ↦ hw₁_inj (exp_I_mul_inj_of_mem_Ioc (hw₁_mem i) (hw₁_mem j) hij))
    (fun i j hij ↦ hw₂_inj (exp_I_mul_inj_of_mem_Ioc (hw₂_mem i) (hw₂_mem j) hij))
    (fun l ↦ mul_ne_zero (hb₁ l) (Complex.exp_ne_zero _))
    (fun l ↦ mul_ne_zero (hb₂ l) (Complex.exp_ne_zero _))
    fun k ↦ by
      have hk := hsamples k
      rwa [scaledExponentialWeight_sample_eq_pronyMoment b₁ w₁ T_svd t_in hT.ne' k,
        scaledExponentialWeight_sample_eq_pronyMoment b₂ w₂ T_svd t_in hT.ne' k,
        NumericalAnalysis.pronyMoment_def, NumericalAnalysis.pronyMoment_def] at hk
  rw [scaledExponentialWeight_def, scaledExponentialWeight_def, exponentialWeight_def,
    exponentialWeight_def, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hw_eq : w₂ (σ l) = w₁ l := exp_I_mul_inj_of_mem_Ioc (hw₂_mem (σ l)) (hw₁_mem l) (hσ l).1
  have hc_eq := (hσ l).2
  rw [hw_eq] at hc_eq
  rw [hw_eq, mul_right_cancel₀ (Complex.exp_ne_zero _) hc_eq]

/-- Uniqueness of `scaledExponentialWeight` at `t_p : ℝ` from `N_svd ≥ 2 * L` sample subframes. -/
theorem scaledExponentialWeight_unique_of_sampleSubframes {T_svd : ℕ} {t_in : ℤ} (hT : 0 < T_svd)
    (hsamples : ∀ t : ℤ, IsSampleSubframe t_in T_svd t → t_in ≤ t →
      t < t_in + (N_svd : ℤ) * (T_svd : ℤ) →
      scaledExponentialWeight b₁ w₁ T_svd t = scaledExponentialWeight b₂ w₂ T_svd t) (t_p : ℝ) :
    scaledExponentialWeight b₁ w₁ T_svd t_p = scaledExponentialWeight b₂ w₂ T_svd t_p := by
  refine scaledExponentialWeight_unique_of_periodic_samples hL₁ hL₂ hN hw₁_inj hw₁_mem hb₁
    hw₂_inj hw₂_mem hb₂ (t_in := (t_in : ℝ)) (Nat.cast_pos.mpr hT) (fun k ↦ ?_) t_p
  have hk_nn : (0 : ℤ) ≤ (k : ℕ) * (T_svd : ℤ) := by positivity
  have hk_lt : ((k : ℕ) : ℤ) * (T_svd : ℤ) < (N_svd : ℤ) * (T_svd : ℤ) :=
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr k.2) (Nat.cast_pos.mpr hT)
  simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hsamples
    (t_in + (k : ℕ) * (T_svd : ℤ)) (by simp) (by linarith) (by linarith)

/-- Specialization of `scaledExponentialWeight_unique_of_sampleSubframes` to any interpolated
subframe `t_p : ℤ` satisfying `IsInterpolatedSubframe t_in t_ed T_svd t_p`. -/
theorem scaledExponentialWeight_unique_at_interpolatedSubframe {T_svd : ℕ} {t_in t_ed : ℤ}
    (hT : 0 < T_svd) (hsamples : ∀ t : ℤ, IsSampleSubframe t_in T_svd t → t_in ≤ t →
      t < t_in + (N_svd : ℤ) * (T_svd : ℤ) →
      scaledExponentialWeight b₁ w₁ T_svd t = scaledExponentialWeight b₂ w₂ T_svd t)
    {t_p : ℤ} (_ht_p : IsInterpolatedSubframe t_in t_ed T_svd t_p) :
    scaledExponentialWeight b₁ w₁ T_svd t_p = scaledExponentialWeight b₂ w₂ T_svd t_p :=
  scaledExponentialWeight_unique_of_sampleSubframes hL₁ hL₂ hN hw₁_inj hw₁_mem hb₁
    hw₂_inj hw₂_mem hb₂ hT hsamples t_p
end PeriodicWeightUniqueness

/-- Uniqueness of the reconstructed downlink eigenvector from `N_svd ≥ 2 * L j` periodic samples. -/
theorem reconstructed_eigenvector_unique_of_periodic_samples {ι : Type*} {N_r N_svd : ℕ}
    {L₁ L₂ L : Fin N_r → ℕ} {T_svd t_in : ℝ} (hT : 0 < T_svd) (hL₁ : ∀ j, L₁ j ≤ L j)
    (hL₂ : ∀ j, L₂ j ≤ L j) (hN : ∀ j, 2 * L j ≤ N_svd) {b₁ : (j : Fin N_r) → Fin (L₁ j) → ℂ}
    {w₁ : (j : Fin N_r) → Fin (L₁ j) → ℝ} (hw₁_inj : ∀ j, Function.Injective (w₁ j))
    (hw₁_mem : ∀ j l, w₁ j l ∈ Set.Ioc (-Real.pi) Real.pi) (hb₁ : ∀ j l, b₁ j l ≠ 0)
    {b₂ : (j : Fin N_r) → Fin (L₂ j) → ℂ} {w₂ : (j : Fin N_r) → Fin (L₂ j) → ℝ}
    (hw₂_inj : ∀ j, Function.Injective (w₂ j))
    (hw₂_mem : ∀ j l, w₂ j l ∈ Set.Ioc (-Real.pi) Real.pi) (hb₂ : ∀ j l, b₂ j l ≠ 0)
    (hsamples : ∀ (j : Fin N_r) (k : Fin N_svd), scaledExponentialWeight (b₁ j) (w₁ j) T_svd
      (t_in + (k : ℝ) * T_svd) = scaledExponentialWeight (b₂ j) (w₂ j) T_svd
        (t_in + (k : ℝ) * T_svd)) (h_pred : Fin N_r → EuclideanSpace ℂ ι) (t_p : ℝ) :
    linearCombChannel h_pred (fun j ↦ scaledExponentialWeight (b₁ j) (w₁ j) T_svd t_p) =
      linearCombChannel h_pred (fun j ↦ scaledExponentialWeight (b₂ j) (w₂ j) T_svd t_p) := by
  congr 1
  ext j
  exact scaledExponentialWeight_unique_of_periodic_samples (hL₁ j) (hL₂ j) (hN j) (hw₁_inj j)
    (hw₁_mem j) (hb₁ j) (hw₂_inj j) (hw₂_mem j) (hb₂ j) hT (hsamples j) t_p

/-- Uniqueness of the reconstructed downlink eigenvector from `N_svd ≥ 2 * L j` sample subframes
`t ∈ [t_in, t_in + N_svd * T_svd)` satisfying `IsSampleSubframe t_in T_svd t`. -/
theorem reconstructed_eigenvector_unique_of_sampleSubframes {ι : Type*} {N_r N_svd : ℕ}
    {L₁ L₂ L : Fin N_r → ℕ} {T_svd : ℕ} {t_in : ℤ} (hT : 0 < T_svd) (hL₁ : ∀ j, L₁ j ≤ L j)
    (hL₂ : ∀ j, L₂ j ≤ L j) (hN : ∀ j, 2 * L j ≤ N_svd) {b₁ : (j : Fin N_r) → Fin (L₁ j) → ℂ}
    {w₁ : (j : Fin N_r) → Fin (L₁ j) → ℝ} (hw₁_inj : ∀ j, Function.Injective (w₁ j))
    (hw₁_mem : ∀ j l, w₁ j l ∈ Set.Ioc (-Real.pi) Real.pi) (hb₁ : ∀ j l, b₁ j l ≠ 0)
    {b₂ : (j : Fin N_r) → Fin (L₂ j) → ℂ} {w₂ : (j : Fin N_r) → Fin (L₂ j) → ℝ}
    (hw₂_inj : ∀ j, Function.Injective (w₂ j))
    (hw₂_mem : ∀ j l, w₂ j l ∈ Set.Ioc (-Real.pi) Real.pi) (hb₂ : ∀ j l, b₂ j l ≠ 0)
    (hsamples : ∀ (j : Fin N_r) (t : ℤ), IsSampleSubframe t_in T_svd t → t_in ≤ t →
      t < t_in + (N_svd : ℤ) * (T_svd : ℤ) →
      scaledExponentialWeight (b₁ j) (w₁ j) T_svd t =
        scaledExponentialWeight (b₂ j) (w₂ j) T_svd t)
    (h_pred : Fin N_r → EuclideanSpace ℂ ι) (t_p : ℝ) :
    linearCombChannel h_pred (fun j ↦ scaledExponentialWeight (b₁ j) (w₁ j) T_svd t_p) =
      linearCombChannel h_pred (fun j ↦ scaledExponentialWeight (b₂ j) (w₂ j) T_svd t_p) := by
  congr 1
  ext j
  exact scaledExponentialWeight_unique_of_sampleSubframes (hL₁ j) (hL₂ j) (hN j) (hw₁_inj j)
    (hw₁_mem j) (hb₁ j) (hw₂_inj j) (hw₂_mem j) (hb₂ j) hT (hsamples j) t_p

private lemma scaledExponentialWeight_mul_period {L : ℕ} (b : Fin L → ℂ) (w : Fin L → ℝ)
    {T_svd : ℝ} (hT : T_svd ≠ 0) (t : ℝ) :
    scaledExponentialWeight b (fun l ↦ w l * T_svd) T_svd t = exponentialWeight b w t := by
  simp [scaledExponentialWeight_def, mul_div_cancel_right₀ _ hT]

/-- Uniqueness of unscaled `exponentialWeight b w t` from `N_svd ≥ 2 * L` periodic samples
`t_in + k * T_svd` under the Nyquist condition `∀ l, w l * T_svd ∈ Set.Ioc (-Real.pi) Real.pi`. -/
theorem exponentialWeight_unique_of_periodic_samples {L₁ L₂ L N_svd : ℕ} (hL₁ : L₁ ≤ L)
    (hL₂ : L₂ ≤ L) (hN : 2 * L ≤ N_svd) {T_svd t_in : ℝ} (hT : 0 < T_svd)
    {b₁ : Fin L₁ → ℂ} {w₁ : Fin L₁ → ℝ} (hw₁_inj : Function.Injective w₁)
    (hw₁_mem : ∀ l, w₁ l * T_svd ∈ Set.Ioc (-Real.pi) Real.pi) (hb₁ : ∀ l, b₁ l ≠ 0)
    {b₂ : Fin L₂ → ℂ} {w₂ : Fin L₂ → ℝ} (hw₂_inj : Function.Injective w₂)
    (hw₂_mem : ∀ l, w₂ l * T_svd ∈ Set.Ioc (-Real.pi) Real.pi) (hb₂ : ∀ l, b₂ l ≠ 0)
    (hsamples : ∀ k : Fin N_svd, exponentialWeight b₁ w₁ (t_in + (k : ℝ) * T_svd) =
      exponentialWeight b₂ w₂ (t_in + (k : ℝ) * T_svd)) (t : ℝ) :
    exponentialWeight b₁ w₁ t = exponentialWeight b₂ w₂ t := by
  have hw₁' : Function.Injective (fun l ↦ w₁ l * T_svd) :=
    fun i j hij ↦ hw₁_inj (mul_right_cancel₀ hT.ne' hij)
  have hw₂' : Function.Injective (fun l ↦ w₂ l * T_svd) :=
    fun i j hij ↦ hw₂_inj (mul_right_cancel₀ hT.ne' hij)
  simpa only [scaledExponentialWeight_mul_period _ _ hT.ne'] using
    scaledExponentialWeight_unique_of_periodic_samples hL₁ hL₂ hN hw₁' hw₁_mem hb₁
      hw₂' hw₂_mem hb₂ hT
      (fun k ↦ by simpa only [scaledExponentialWeight_mul_period _ _ hT.ne'] using hsamples k) t

end Papers.arxiv_2410_04475
