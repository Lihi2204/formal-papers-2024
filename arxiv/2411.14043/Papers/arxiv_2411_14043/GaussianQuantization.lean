module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgio Lo Giudice, Lorenzo Leone, Fedele
   Lizzi, "From classical probability densities to quantum states: quantization of Gaussians for
   arbitrary orderings", arXiv:2411.14043 (v1), https://arxiv.org/abs/2411.14043. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_14043.QuantizationMaps

import PaperLib.Analysis.SeipSamplingInterpolation.BargmannFock
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Weyl and Cahill-Glauber Quantization of Classical Gaussians

This module formalizes the exact Fock-diagonal quantization of centered isotropic classical
Gaussian densities `gaussianDensity lam` under both general `γ`-ordered Weyl quantization and
`s`-ordered Cahill-Glauber quantization, including the convergent normal-ordered matrix-element
integral for `s ≤ 1`, the breakdown of boundedness and trace-class summability when `s * lam ≥ 1`,
the critical-line quantum-state threshold `lam ≤ (1 + s)⁻¹`, non-self-adjointness of `weylQuantize`
for `γ ≠ 0`, norm convergence of `cgQuantize (-1)` to the vacuum projector `|0⟩⟨0|`, second-moment
uncertainty identities, and the thermal inverse-temperature shift `thermalBeta`, verified under
standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_14043

open Complex Filter MeasureTheory PaperLib
open scoped ComplexConjugate ENNReal InnerProductSpace lp Topology

/-! ### 1. Cahill-Glauber Gaussian Matrix Elements and Coefficients -/

/-- Critical inverse-variance line `λ_c(s) = (1 + s)⁻¹` for Cahill-Glauber quantization. -/
def cgCriticalLam (s : ℝ) : ℝ := (1 + s)⁻¹

/-- Definitional equation for `cgCriticalLam`. -/
theorem cgCriticalLam_def : cgCriticalLam = fun s : ℝ ↦ (1 + s)⁻¹ := by rfl

/-- Pointwise evaluation of `cgCriticalLam`. -/
@[simp] theorem cgCriticalLam_apply (s : ℝ) : cgCriticalLam s = (1 + s)⁻¹ := by rfl

/-- Diagonal Fock eigenvalue of the `s`-ordered Cahill-Glauber quantization of
`gaussianDensity lam`. -/
def cgGaussianCoeff (s lam : ℝ) (n : ℕ) : ℝ :=
  (2 * lam / (1 + (1 - s) * lam)) * ((1 - (1 + s) * lam) / (1 + (1 - s) * lam)) ^ n

/-- Definitional equation for `cgGaussianCoeff`. -/
theorem cgGaussianCoeff_def :
    cgGaussianCoeff = fun (s lam : ℝ) (n : ℕ) ↦
      (2 * lam / (1 + (1 - s) * lam)) *
        ((1 - (1 + s) * lam) / (1 + (1 - s) * lam)) ^ n := by rfl

/-- Pointwise evaluation of `cgGaussianCoeff`. -/
@[simp] theorem cgGaussianCoeff_apply (s lam : ℝ) (n : ℕ) :
    cgGaussianCoeff s lam n =
      (2 * lam / (1 + (1 - s) * lam)) *
        ((1 - (1 + s) * lam) / (1 + (1 - s) * lam)) ^ n := by rfl

/-- Normal-ordered Fock matrix integral `⟨n | Ω_s(ρ_λ) | m⟩` for Cahill-Glauber quantization of
`gaussianDensity lam`, converging for every `s ≤ 1` and `0 < lam`. -/
def cgGaussianMatrixIntegral (s lam : ℝ) (n m : ℕ) : ℂ :=
  (Real.pi : ℂ)⁻¹ *
    ∫ ξ : ℂ,
      (Real.exp (-((1 - s) / 2 + (2 * lam)⁻¹) * ‖ξ‖ ^ 2) : ℂ) *
        (Real.exp (‖ξ‖ ^ 2 / 2) : ℂ) *
        ⟪fockKet n, SymmetricFock.weylOp ξ (fockKet m)⟫_ℂ

/-- Definitional equation for `cgGaussianMatrixIntegral`. -/
theorem cgGaussianMatrixIntegral_def :
    cgGaussianMatrixIntegral = fun (s lam : ℝ) (n m : ℕ) ↦
      (Real.pi : ℂ)⁻¹ *
        ∫ ξ : ℂ,
          (Real.exp (-((1 - s) / 2 + (2 * lam)⁻¹) * ‖ξ‖ ^ 2) : ℂ) *
            (Real.exp (‖ξ‖ ^ 2 / 2) : ℂ) *
            ⟪fockKet n, SymmetricFock.weylOp ξ (fockKet m)⟫_ℂ := by rfl

/-- Pointwise evaluation of `cgGaussianMatrixIntegral`. -/
@[simp] theorem cgGaussianMatrixIntegral_apply (s lam : ℝ) (n m : ℕ) :
    cgGaussianMatrixIntegral s lam n m =
      (Real.pi : ℂ)⁻¹ *
        ∫ ξ : ℂ,
          (Real.exp (-((1 - s) / 2 + (2 * lam)⁻¹) * ‖ξ‖ ^ 2) : ℂ) *
            (Real.exp (‖ξ‖ ^ 2 / 2) : ℂ) *
            ⟪fockKet n, SymmetricFock.weylOp ξ (fockKet m)⟫_ℂ := by rfl

private lemma integrable_cexp_neg_mul_norm_sq_mul_conj_pow_mul_pow {α : ℝ} (hα : 0 < α)
    (a b : ℕ) :
    Integrable (fun ξ : ℂ ↦ (Real.exp (-α * ‖ξ‖ ^ 2) : ℂ) * (conj ξ ^ a * ξ ^ b)) volume := by
  have hgp := Complex.integrable_norm_pow_gaussianPlanarMeasure hα (a + b)
  have hvol := (Complex.integrable_gaussianPlanarMeasure_iff hα.le).mp hgp
  have hreal : Integrable (fun ξ : ℂ ↦ Real.exp (-α * ‖ξ‖ ^ 2) * ‖ξ‖ ^ (a + b)) volume := by
    have heq : (fun ξ : ℂ ↦ Real.exp (-α * ‖ξ‖ ^ 2) * ‖ξ‖ ^ (a + b)) =
        fun ξ ↦ (Real.pi / α) * (((α / Real.pi) * Real.exp (-α * ‖ξ‖ ^ 2)) • ‖ξ‖ ^ (a + b)) := by
      ext ξ
      rw [smul_eq_mul]
      field_simp [hα.ne', Real.pi_ne_zero]
    rw [heq]
    exact hvol.const_mul (Real.pi / α)
  refine hreal.mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
  · exact (Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable.mul
      ((continuous_conj.pow a).mul (continuous_id.pow b)).aestronglyMeasurable
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_mul, norm_pow,
      norm_pow, Complex.norm_conj, ← pow_add]

private lemma integral_cexp_neg_mul_norm_sq_mul_conj_pow_mul_pow_ne {α : ℝ} (hα : 0 < α)
    {a b : ℕ} (hab : a ≠ b) :
    (∫ ξ : ℂ, (Real.exp (-α * ‖ξ‖ ^ 2) : ℂ) * (conj ξ ^ a * ξ ^ b)) = 0 := by
  have hmom := Complex.integral_conj_pow_mul_pow_gaussianPlanarMeasure hα a b
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hab),
    Complex.integral_gaussianPlanarMeasure hα.le] at hmom
  have hsmul : (fun ξ : ℂ ↦
      ((α / Real.pi) * Real.exp (-α * ‖ξ‖ ^ 2)) • (conj ξ ^ a * ξ ^ b)) =
      fun ξ : ℂ ↦ ((α : ℂ) / (Real.pi : ℂ)) *
        ((Real.exp (-α * ‖ξ‖ ^ 2) : ℂ) * (conj ξ ^ a * ξ ^ b)) := by
    ext ξ
    rw [Complex.real_smul]
    push_cast
    ring
  rw [hsmul, integral_const_mul] at hmom
  have hcoef : ((α : ℂ) / (Real.pi : ℂ)) ≠ 0 :=
    div_ne_zero (Complex.ofReal_ne_zero.mpr hα.ne')
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact (mul_eq_zero.mp hmom).resolve_left hcoef

private lemma cgGaussianMatrixIntegral_eq_of_alpha_pos {s lam : ℝ}
    (hα : 0 < (1 - s) / 2 + (2 * lam)⁻¹) (hlam0 : lam ≠ 0) (n m : ℕ) :
    cgGaussianMatrixIntegral s lam n m =
      if n = m then (cgGaussianCoeff s lam n : ℂ) else 0 := by
  let α : ℝ := (1 - s) / 2 + (2 * lam)⁻¹
  have hα' : 0 < α := hα
  have hαc : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα'.ne'
  have hpic : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlamc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam0
  have hden_r : 1 + (1 - s) * lam = 2 * lam * α := by
    dsimp [α]
    field_simp [hlam0]
    ring
  have hden_ne : (1 + (1 - s) * lam : ℝ) ≠ 0 := by
    rw [hden_r]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hlam0) hα'.ne'
  have hden_c : (1 + (1 - (s : ℂ)) * (lam : ℂ)) ≠ 0 := by
    exact_mod_cast hden_ne
  rw [cgGaussianMatrixIntegral_apply]
  by_cases hnm : n = m
  · subst hnm
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have hfun : (fun ξ : ℂ ↦
        (Real.exp (-α * ‖ξ‖ ^ 2) : ℂ) * (Real.exp (‖ξ‖ ^ 2 / 2) : ℂ) *
          ⟪fockKet n, SymmetricFock.weylOp ξ (fockKet n)⟫_ℂ) =
        fun ξ : ℂ ↦ ∑ i ∈ Finset.range (n + 1),
          ((-1 : ℂ) ^ i / (i.factorial : ℂ)) * (Nat.choose n i : ℂ) *
            ((Real.exp (-α * ‖ξ‖ ^ 2) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ i) := by
      ext ξ
      rw [inner_fockKet_weylOp_fockKet, weylMatrixElem_diag]
      have hexp : (Real.exp (‖ξ‖ ^ 2 / 2) : ℂ) * (Real.exp (-(‖ξ‖ ^ 2 / 2)) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
      rw [mul_assoc _ (Real.exp (‖ξ‖ ^ 2 / 2) : ℂ), ← mul_assoc (Real.exp (‖ξ‖ ^ 2 / 2) : ℂ),
        hexp, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hint_sum : ∀ i ∈ Finset.range (n + 1),
        Integrable (fun ξ : ℂ ↦ ((-1 : ℂ) ^ i / (i.factorial : ℂ)) * (Nat.choose n i : ℂ) *
          ((Real.exp (-α * ‖ξ‖ ^ 2) : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) ^ i)) volume := fun i _ ↦
      (integrable_cexp_neg_mul_norm_sq_mul_norm_sq_pow hα' i).const_mul _
    change (Real.pi : ℂ)⁻¹ * (∫ ξ : ℂ, (Real.exp (-α * ‖ξ‖ ^ 2) : ℂ) *
        (Real.exp (‖ξ‖ ^ 2 / 2) : ℂ) *
        ⟪fockKet n, SymmetricFock.weylOp ξ (fockKet n)⟫_ℂ) = _
    rw [hfun, MeasureTheory.integral_finsetSum _ hint_sum]
    simp_rw [integral_const_mul, integral_cexp_neg_mul_norm_sq_mul_norm_sq_pow hα']
    have hterm : ∀ i ∈ Finset.range (n + 1),
        (((-1 : ℂ) ^ i / (i.factorial : ℂ)) * (Nat.choose n i : ℂ) *
          ((Real.pi : ℂ) * (i.factorial : ℂ) / (α : ℂ) ^ (i + 1))) =
          (Real.pi : ℂ) * (α : ℂ)⁻¹ *
            ((-(α : ℂ)⁻¹) ^ i * (1 : ℂ) ^ (n - i) * (Nat.choose n i : ℂ)) := fun i _ ↦ by
      have hi_ne : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
      rw [one_pow, mul_one, pow_succ', neg_eq_neg_one_mul (α : ℂ)⁻¹, mul_pow, inv_pow]
      field_simp [hi_ne, hαc]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow, ← mul_assoc, ← mul_assoc,
      inv_mul_cancel₀ hpic, one_mul]
    have hα_val : (α : ℂ) = (1 + (1 - (s : ℂ)) * (lam : ℂ)) / (2 * (lam : ℂ)) := by
      have : α = (1 + (1 - s) * lam) / (2 * lam) := by
        dsimp [α]; field_simp [hlam0]; ring
      exact_mod_cast this
    have hinv : (α : ℂ)⁻¹ = 2 * (lam : ℂ) / (1 + (1 - (s : ℂ)) * (lam : ℂ)) := by
      rw [hα_val, inv_div]
    have hratio : -(α : ℂ)⁻¹ + 1 =
        (1 - (1 + (s : ℂ)) * (lam : ℂ)) / (1 + (1 - (s : ℂ)) * (lam : ℂ)) := by
      rw [hinv, neg_add_eq_sub, one_sub_div hden_c]
      congr 1
      ring
    rw [hratio, hinv, cgGaussianCoeff_apply]
    push_cast
    rfl
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnm)]
    have hfun : (fun ξ : ℂ ↦
        (Real.exp (-α * ‖ξ‖ ^ 2) : ℂ) * (Real.exp (‖ξ‖ ^ 2 / 2) : ℂ) *
          ⟪fockKet n, SymmetricFock.weylOp ξ (fockKet m)⟫_ℂ) =
        fun ξ : ℂ ↦ ∑ r ∈ Finset.range (min n m + 1),
          ((Real.sqrt (n.factorial * m.factorial : ℝ) : ℂ) * (-1 : ℂ) ^ (m - r) /
            (((n - r).factorial * (m - r).factorial * r.factorial : ℕ) : ℂ)) *
            ((Real.exp (-α * ‖ξ‖ ^ 2) : ℂ) * (conj ξ ^ (m - r) * ξ ^ (n - r))) := by
      ext ξ
      rw [inner_fockKet_weylOp_fockKet, weylMatrixElem_def]
      have hexp : (Real.exp (‖ξ‖ ^ 2 / 2) : ℂ) * (Real.exp (-(‖ξ‖ ^ 2 / 2)) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
      rw [mul_assoc _ (Real.exp (‖ξ‖ ^ 2 / 2) : ℂ),
        ← mul_assoc (Real.exp (‖ξ‖ ^ 2 / 2) : ℂ),
        ← mul_assoc (Real.exp (‖ξ‖ ^ 2 / 2) : ℂ), hexp, one_mul, Finset.mul_sum,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hneg : (-star ξ) ^ (m - r) = (-1 : ℂ) ^ (m - r) * conj ξ ^ (m - r) := by
        rw [show (-star ξ) = (-1 : ℂ) * conj ξ by rw [Complex.star_def, neg_one_mul], mul_pow]
      rw [hneg]
      ring
    have hint_sum : ∀ r ∈ Finset.range (min n m + 1),
        Integrable (fun ξ : ℂ ↦
          ((Real.sqrt (n.factorial * m.factorial : ℝ) : ℂ) * (-1 : ℂ) ^ (m - r) /
            (((n - r).factorial * (m - r).factorial * r.factorial : ℕ) : ℂ)) *
            ((Real.exp (-α * ‖ξ‖ ^ 2) : ℂ) * (conj ξ ^ (m - r) * ξ ^ (n - r)))) volume :=
      fun r _ ↦
        (integrable_cexp_neg_mul_norm_sq_mul_conj_pow_mul_pow hα' (m - r) (n - r)).const_mul _
    change (Real.pi : ℂ)⁻¹ * (∫ ξ : ℂ, (Real.exp (-α * ‖ξ‖ ^ 2) : ℂ) *
        (Real.exp (‖ξ‖ ^ 2 / 2) : ℂ) *
        ⟪fockKet n, SymmetricFock.weylOp ξ (fockKet m)⟫_ℂ) = 0
    rw [hfun, MeasureTheory.integral_finsetSum _ hint_sum]
    have hzero : ∀ r ∈ Finset.range (min n m + 1),
        (∫ ξ : ℂ, ((Real.sqrt (n.factorial * m.factorial : ℝ) : ℂ) * (-1 : ℂ) ^ (m - r) /
            (((n - r).factorial * (m - r).factorial * r.factorial : ℕ) : ℂ)) *
            ((Real.exp (-α * ‖ξ‖ ^ 2) : ℂ) *
              (conj ξ ^ (m - r) * ξ ^ (n - r)))) = 0 := by
      intro r hr
      have hr_le : r ≤ min n m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hne : m - r ≠ n - r := by omega
      rw [integral_const_mul,
        integral_cexp_neg_mul_norm_sq_mul_conj_pow_mul_pow_ne hα' hne, mul_zero]
    rw [Finset.sum_eq_zero hzero, mul_zero]

/-- Exact evaluation of the normal-ordered Fock matrix integral `cgGaussianMatrixIntegral` for
all `s ≤ 1` and `0 < lam`, matching Appendix C.2 of the paper. -/
theorem cgGaussianMatrixIntegral_eq {s lam : ℝ} (hs : s ≤ 1) (hlam : 0 < lam) (n m : ℕ) :
    cgGaussianMatrixIntegral s lam n m =
      if n = m then (cgGaussianCoeff s lam n : ℂ) else 0 := by
  have hα : 0 < (1 - s) / 2 + (2 * lam)⁻¹ := by
    have h1 : 0 ≤ (1 - s) / 2 := by linarith
    have h2 : 0 < (2 * lam)⁻¹ := by positivity
    linarith
  exact cgGaussianMatrixIntegral_eq_of_alpha_pos hα hlam.ne' n m

/-- For `-1 < s ≤ 1`, crossing the critical line `λ > (1 + s)⁻¹` forces the `n = 1` matrix
element `cgGaussianCoeff s lam 1` to be strictly negative, even when `s * lam ≥ 1`. -/
theorem cgGaussianCoeff_one_lt_zero_of_gt_critical {s lam : ℝ} (hs1 : s ≤ 1) (hsm1 : -1 < s)
    (hcrit : cgCriticalLam s < lam) :
    cgGaussianCoeff s lam 1 < 0 := by
  have h1s : 0 < 1 + s := by linarith
  have hcrit_pos : 0 < cgCriticalLam s := by
    rw [cgCriticalLam_apply]
    exact inv_pos.mpr h1s
  have hlam : 0 < lam := hcrit_pos.trans hcrit
  have hden : 0 < 1 + (1 - s) * lam := by
    have h1ms : 0 ≤ (1 - s) * lam := mul_nonneg (sub_nonneg.mpr hs1) hlam.le
    linarith
  have hmul : 1 < (1 + s) * lam := by
    rw [cgCriticalLam_apply] at hcrit
    linarith [(inv_lt_iff_one_lt_mul₀ h1s).mp hcrit]
  rw [cgGaussianCoeff_apply, pow_one]
  exact mul_neg_of_pos_of_neg (div_pos (by positivity) hden)
    (div_neg_of_neg_of_pos (by linarith) hden)

/-- When `0 < s ≤ 1`, `0 < lam`, and `1 < s * lam`, the Fock eigenvalues `cgGaussianCoeff s lam n`
grow unboundedly in absolute value, reflecting the breakdown of operator-level quantization. -/
theorem cgGaussianCoeff_unbounded_of_mul_gt_one {s lam : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hlam : 0 < lam) (hgt : 1 < s * lam) (C : ℝ) :
    ∃ n : ℕ, C < |cgGaussianCoeff s lam n| := by
  let den : ℝ := 1 + (1 - s) * lam
  have hden : 0 < den := by
    have h1ms : 0 ≤ (1 - s) * lam := mul_nonneg (sub_nonneg.mpr hs1) hlam.le
    dsimp [den]
    linarith
  let c : ℝ := 2 * lam / den
  have hc : 0 < c := div_pos (by positivity) hden
  let r : ℝ := (1 - (1 + s) * lam) / den
  have hlam_ge : 1 < lam :=
    ((one_le_div hs).mpr hs1).trans_lt ((div_lt_iff₀' hs).mpr hgt)
  have hnum_neg : 1 - (1 + s) * lam < 0 := by nlinarith
  have hr_gt_one : 1 < |r| := by
    dsimp [r]
    rw [abs_div, abs_of_pos hden, one_lt_div hden, abs_of_neg hnum_neg]
    dsimp [den]
    linarith
  have htend : Tendsto (fun n : ℕ ↦ c * |r| ^ n) atTop atTop :=
    Tendsto.const_mul_atTop hc (tendsto_pow_atTop_atTop_of_one_lt hr_gt_one)
  obtain ⟨n, hn⟩ := (htend.eventually (eventually_gt_atTop C)).exists
  refine ⟨n, ?_⟩
  rw [cgGaussianCoeff_apply, abs_mul, abs_of_pos hc, abs_pow]
  exact hn

/-- When `0 < s ≤ 1`, `0 < lam`, and `1 ≤ s * lam`, the eigenvalues `cgGaussianCoeff s lam n`
are not absolutely summable (hence not trace-class). -/
theorem cgGaussianCoeff_not_summable_of_mul_ge_one {s lam : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hlam : 0 < lam) (hge : 1 ≤ s * lam) :
    ¬ Summable (fun n ↦ |cgGaussianCoeff s lam n|) := by
  intro hsum
  let den : ℝ := 1 + (1 - s) * lam
  have hden : 0 < den := by
    have h1ms : 0 ≤ (1 - s) * lam := mul_nonneg (sub_nonneg.mpr hs1) hlam.le
    dsimp [den]
    linarith
  let c : ℝ := 2 * lam / den
  have hc : 0 < c := div_pos (by positivity) hden
  let r : ℝ := (1 - (1 + s) * lam) / den
  have hlam_ge : 1 ≤ lam :=
    ((one_le_div hs).mpr hs1).trans ((div_le_iff₀' hs).mpr hge)
  have hnum_neg : 1 - (1 + s) * lam < 0 := by nlinarith
  have hr_ge_one : 1 ≤ |r| := by
    dsimp [r]
    rw [abs_div, abs_of_pos hden, one_le_div hden, abs_of_neg hnum_neg]
    dsimp [den]
    linarith
  have htend : Tendsto (fun n ↦ |cgGaussianCoeff s lam n|) atTop (𝓝 0) :=
    hsum.tendsto_cofinite_zero.mono_left Nat.cofinite_eq_atTop.symm.le
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hc)).exists
  have hge_n : c ≤ |cgGaussianCoeff s lam n| := by
    rw [cgGaussianCoeff_apply, abs_mul, abs_of_pos hc, abs_pow]
    exact le_mul_of_one_le_right hc.le (one_le_pow₀ hr_ge_one)
  linarith

private lemma cgGaussianRatio_abs_lt_one {s lam : ℝ} (hlam : 0 < lam) (hsl : s * lam < 1) :
    |(1 - (1 + s) * lam) / (1 + (1 - s) * lam)| < 1 := by
  have hden : 0 < 1 + (1 - s) * lam := by linarith
  rw [abs_div, abs_of_pos hden, div_lt_one hden, abs_lt]
  constructor <;> linarith

/-- Uniform norm bound on `cgGaussianCoeff s lam n` whenever `0 < lam` and `s * lam < 1`. -/
theorem cgGaussianCoeff_bound {s lam : ℝ} (hlam : 0 < lam) (hsl : s * lam < 1) :
    ∃ C : ℝ, ∀ n : ℕ, ‖(cgGaussianCoeff s lam n : ℂ)‖ ≤ C := by
  have hden : 0 < 1 + (1 - s) * lam := by linarith
  have habs := cgGaussianRatio_abs_lt_one hlam hsl
  refine ⟨2 * lam / (1 + (1 - s) * lam), fun n ↦ ?_⟩
  rw [cgGaussianCoeff_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (div_pos (by positivity) hden), abs_pow]
  exact mul_le_of_le_one_right (div_pos (by positivity) hden).le
    (pow_le_one₀ (abs_nonneg _) habs.le)

/-- Bounded `ℓ^∞(ℕ, ℂ)` eigenvalue sequence for `cgQuantize s (gaussianDensity lam)` when
`0 < lam` and `s * lam < 1`. -/
def cgGaussianSeq (s lam : ℝ) (hlam : 0 < lam) (hsl : s * lam < 1) : ℓ^∞(ℕ, ℂ) :=
  mkLInfty (fun n ↦ (cgGaussianCoeff s lam n : ℂ)) (cgGaussianCoeff_bound hlam hsl)

/-- Definitional equation for `cgGaussianSeq`. -/
theorem cgGaussianSeq_def (s lam : ℝ) (hlam : 0 < lam) (hsl : s * lam < 1) :
    cgGaussianSeq s lam hlam hsl =
      mkLInfty (fun n ↦ (cgGaussianCoeff s lam n : ℂ)) (cgGaussianCoeff_bound hlam hsl) := by
  rfl

/-- Pointwise evaluation of `cgGaussianSeq`. -/
@[simp] theorem cgGaussianSeq_apply (s lam : ℝ) (hlam : 0 < lam) (hsl : s * lam < 1) (n : ℕ) :
    cgGaussianSeq s lam hlam hsl n = (cgGaussianCoeff s lam n : ℂ) := by
  rw [cgGaussianSeq_def, mkLInfty_apply]

/-- For `0 < lam` and `s * lam < 1`, `cgQuantize s (gaussianDensity lam)` equals the
Fock-diagonal operator `fockDiagOp (cgGaussianSeq s lam hlam hsl)`. -/
theorem cgQuantize_gaussianDensity {s lam : ℝ} (hlam : 0 < lam) (hsl : s * lam < 1) :
    cgQuantize s (gaussianDensity lam) = fockDiagOp (cgGaussianSeq s lam hlam hsl) := by
  have hint : Integrable (cgSymbol s (gaussianDensity lam)) volume :=
    (integrable_cgSymbol_gaussianDensity_iff hlam).mpr hsl
  have hrad : ∃ F : ℝ → ℂ, ∀ ξ : ℂ, cgSymbol s (gaussianDensity lam) ξ = F ‖ξ‖ := by
    refine ⟨fun r : ℝ ↦ (Real.pi : ℂ)⁻¹ * Complex.exp (-((r ^ 2 / (2 * lam) : ℝ) : ℂ)) *
        (Real.exp ((s / 2) * r ^ 2) : ℂ), fun ξ ↦ ?_⟩
    rw [cgSymbol_apply, cplxFourier_gaussianDensity hlam ξ]
  have hdiag : ∀ n : ℕ,
      ⟪fockKet n, weylIntOp (cgSymbol s (gaussianDensity lam)) (fockKet n)⟫_ℂ =
        (cgGaussianCoeff s lam n : ℂ) := by
    intro n
    rw [inner_weylIntOp hint]
    have hfun : (fun ξ : ℂ ↦ cgSymbol s (gaussianDensity lam) ξ *
          ⟪fockKet n, SymmetricFock.weylOp ξ (fockKet n)⟫_ℂ) =
        fun ξ : ℂ ↦ (Real.pi : ℂ)⁻¹ *
          ((Real.exp (-((1 - s) / 2 + (2 * lam)⁻¹) * ‖ξ‖ ^ 2) : ℂ) *
            (Real.exp (‖ξ‖ ^ 2 / 2) : ℂ) *
            ⟪fockKet n, SymmetricFock.weylOp ξ (fockKet n)⟫_ℂ) := by
      ext ξ
      rw [cgSymbol_apply, cplxFourier_gaussianDensity hlam ξ]
      have hexp : Complex.exp (-((‖ξ‖ ^ 2 / (2 * lam) : ℝ) : ℂ)) *
            (Real.exp ((s / 2) * ‖ξ‖ ^ 2) : ℂ) =
          (Real.exp (-((1 - s) / 2 + (2 * lam)⁻¹) * ‖ξ‖ ^ 2) : ℂ) *
            (Real.exp (‖ξ‖ ^ 2 / 2) : ℂ) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
          ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
      rw [mul_assoc (Real.pi : ℂ)⁻¹, hexp]
      ring
    rw [hfun, integral_const_mul]
    have hα : 0 < (1 - s) / 2 + (2 * lam)⁻¹ := by
      have h1 : 0 < (1 - s * lam) / (2 * lam) := div_pos (sub_pos.mpr hsl) (by positivity)
      have h2 : (1 - s) / 2 + (2 * lam)⁻¹ = 1 / 2 + (1 - s * lam) / (2 * lam) := by
        field_simp [hlam.ne']
        ring
      linarith
    have hmat := cgGaussianMatrixIntegral_eq_of_alpha_pos hα hlam.ne' n n
    rw [cgGaussianMatrixIntegral_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hmat
    exact hmat
  have hweyl := fockDiagOp_eq_weylIntOp_of_radial hint hrad (cgGaussianCoeff_bound hlam hsl) hdiag
  rw [cgQuantize_def]
  dsimp only
  rw [← hweyl]
  congr 1

/-! ### 2. Quantum-State Critical Line, Antinormal Vacuum Limit, and Second Moments -/

private lemma isQuantumState_cgGaussianSeq_iff {s lam : ℝ} (hlam : 0 < lam) (hsl : s * lam < 1) :
    IsQuantumState (fockDiagOp (cgGaussianSeq s lam hlam hsl)) ↔ 0 ≤ 1 - (1 + s) * lam := by
  have hden : 0 < 1 + (1 - s) * lam := by linarith
  have habs := cgGaussianRatio_abs_lt_one hlam hsl
  let r : ℝ := (1 - (1 + s) * lam) / (1 + (1 - s) * lam)
  constructor
  · intro hqs
    have hp := (isPositive_fockDiagOp_iff _).mp hqs.isPositive 1
    simp only [cgGaussianSeq_apply, Complex.ofReal_im, Complex.ofReal_re, true_and] at hp
    rw [cgGaussianCoeff_apply, pow_one] at hp
    have hr0 : 0 ≤ r := nonneg_of_mul_nonneg_right hp (div_pos (by positivity) hden)
    exact nonneg_of_mul_nonneg_left (by simpa [r, div_eq_mul_inv] using hr0) (inv_pos.mpr hden)
  · intro hnum
    have hr0 : 0 ≤ r := div_nonneg hnum hden.le
    have hnonneg : ∀ n : ℕ, 0 ≤ cgGaussianCoeff s lam n := fun n ↦ by
      rw [cgGaussianCoeff_apply]
      exact mul_nonneg (div_pos (by positivity) hden).le (pow_nonneg hr0 n)
    have hsum_norm : Summable (fun n : ℕ ↦ ‖cgGaussianSeq s lam hlam hsl n‖) := by
      have hgeom := (summable_geometric_of_abs_lt_one habs).mul_left (2 * lam / (1 + (1 - s) * lam))
      refine hgeom.congr fun n ↦ ?_
      dsimp only
      rw [cgGaussianSeq_apply, Complex.norm_real, Real.norm_of_nonneg (hnonneg n),
        cgGaussianCoeff_apply]
    refine ⟨?_, ?_, ?_⟩
    · rw [isPositive_fockDiagOp_iff]
      intro n
      simp only [cgGaussianSeq_apply, Complex.ofReal_im, Complex.ofReal_re, true_and]
      exact hnonneg n
    · exact (mem_traceClass_fockDiagOp_iff _).mpr hsum_norm
    · rw [operatorTrace_fockDiagOp hsum_norm]
      have hgeom : (∑' n : ℕ, cgGaussianCoeff s lam n) = 1 := by
        simp_rw [cgGaussianCoeff_apply]
        rw [tsum_mul_left, tsum_geometric_of_abs_lt_one habs]
        have h1mr : 1 - r = 2 * lam / (1 + (1 - s) * lam) := by
          dsimp [r]
          rw [one_sub_div hden.ne']
          ring_nf
        change (2 * lam / (1 + (1 - s) * lam)) * (1 - r)⁻¹ = 1
        rw [h1mr, ← div_eq_mul_inv, div_self (div_ne_zero (by positivity) hden.ne')]
      have hcoe : (∑' n : ℕ, cgGaussianSeq s lam hlam hsl n) =
          (((∑' n : ℕ, cgGaussianCoeff s lam n : ℝ) : ℂ)) := by
        simpa [cgGaussianSeq_apply] using
          (Complex.ofReal_tsum (fun n : ℕ ↦ cgGaussianCoeff s lam n)).symm
      rw [hcoe, hgeom, Complex.ofReal_one]

/-- For `s ≤ -1`, `cgQuantize s (gaussianDensity lam)` is a quantum state for every `0 < lam`. -/
theorem cgGaussian_isQuantumState_of_le_neg_one {s lam : ℝ} (hs : s ≤ -1) (hlam : 0 < lam) :
    IsQuantumState (cgQuantize s (gaussianDensity lam)) := by
  have hsl : s * lam < 1 := by nlinarith
  rw [cgQuantize_gaussianDensity hlam hsl, isQuantumState_cgGaussianSeq_iff]
  nlinarith

/-- For `-1 < s`, `0 < lam`, and `s * lam < 1`, `cgQuantize s (gaussianDensity lam)` is a
quantum state if and only if `lam ≤ (1 + s)⁻¹` (refuting the reversed inequality in
`submission.tex:403`). -/
theorem cgGaussian_isQuantumState_iff {s lam : ℝ} (hsm1 : -1 < s) (hlam : 0 < lam)
    (hsl : s * lam < 1) :
    IsQuantumState (cgQuantize s (gaussianDensity lam)) ↔ lam ≤ cgCriticalLam s := by
  rw [cgQuantize_gaussianDensity hlam hsl, isQuantumState_cgGaussianSeq_iff]
  have h1s : 0 < 1 + s := by linarith
  rw [cgCriticalLam_apply, inv_eq_one_div, le_div_iff₀ h1s]
  constructor <;> intro h <;> linarith

/-- Above the critical line (`cgCriticalLam s < lam` with `-1 < s ≤ 1` and `s * lam < 1`),
`cgQuantize s (gaussianDensity lam)` fails operator positivity (`submission.tex:371`). -/
theorem cgGaussian_not_isPositive_of_gt_critical {s lam : ℝ} (hsm1 : -1 < s) (hs1 : s ≤ 1)
    (hcrit : cgCriticalLam s < lam) (hsl : s * lam < 1) :
    ¬ (cgQuantize s (gaussianDensity lam)).IsPositive := by
  have h1s : 0 < 1 + s := by linarith
  have hlam : 0 < lam := (inv_pos.mpr h1s).trans hcrit
  have hcoeff : cgGaussianCoeff s lam 1 < 0 :=
    cgGaussianCoeff_one_lt_zero_of_gt_critical hs1 hsm1 hcrit
  intro hpos
  rw [cgQuantize_gaussianDensity hlam hsl, isPositive_fockDiagOp_iff] at hpos
  have h1 := (hpos 1).2
  rw [cgGaussianSeq_apply, Complex.ofReal_re] at h1
  linarith

/-- Above the critical line (`cgCriticalLam s < lam` with `-1 < s ≤ 1` and `s * lam < 1`),
`cgQuantize s (gaussianDensity lam)` is not a quantum state. -/
theorem cgGaussian_not_isQuantumState_of_gt_critical {s lam : ℝ} (hsm1 : -1 < s) (hs1 : s ≤ 1)
    (hcrit : cgCriticalLam s < lam) (hsl : s * lam < 1) :
    ¬ IsQuantumState (cgQuantize s (gaussianDensity lam)) :=
  fun hqs ↦ cgGaussian_not_isPositive_of_gt_critical hsm1 hs1 hcrit hsl hqs.isPositive

private lemma norm_fockDiagOp_le (d : ℓ^∞(ℕ, ℂ)) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ n : ℕ, ‖d n‖ ≤ C) :
    ‖fockDiagOp d‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun Ψ ↦ ?_
  rw [fockDiagOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    fockBasis.repr.symm.norm_map]
  calc
    ‖lp.diagonalCLM (p := 2) d (fockBasis.repr Ψ)‖
        ≤ ‖lp.diagonalCLM (p := 2) d‖ * ‖fockBasis.repr Ψ‖ :=
          (lp.diagonalCLM (p := 2) d).le_opNorm _
    _ = ‖d‖ * ‖Ψ‖ := by rw [lp.norm_diagonalCLM, fockBasis.repr.norm_map]
    _ ≤ C * ‖Ψ‖ := mul_le_mul_of_nonneg_right (lp.norm_le_of_forall_le hC hd) (norm_nonneg _)

private lemma fockDiagOp_sub (d₁ d₂ : ℓ^∞(ℕ, ℂ)) :
    fockDiagOp d₁ - fockDiagOp d₂ = fockDiagOp (d₁ - d₂) := by
  refine ContinuousLinearMap.ext fun Ψ ↦ fockBasis.repr.injective (lp.ext (funext fun n ↦ ?_))
  rw [sub_apply, map_sub, lp.coeFn_sub, Pi.sub_apply,
    fockBasis_repr_fockDiagOp, fockBasis_repr_fockDiagOp, fockBasis_repr_fockDiagOp,
    lp.coeFn_sub, Pi.sub_apply, sub_mul]

private def vacuumSeq : ℓ^∞(ℕ, ℂ) :=
  mkLInfty (fun n : ℕ ↦ if n = 0 then (1 : ℂ) else 0)
    ⟨1, fun n ↦ by split_ifs <;> simp⟩

private lemma vacuumSeq_apply (n : ℕ) :
    vacuumSeq n = if n = 0 then (1 : ℂ) else 0 := by
  rw [vacuumSeq, mkLInfty_apply]

private lemma vacuumProj_eq_fockDiagOp :
    InnerProductSpace.rankOne ℂ SymmetricFock.vacuum SymmetricFock.vacuum =
      fockDiagOp vacuumSeq := by
  refine ContinuousLinearMap.ext fun Ψ ↦ fockBasis.repr.injective (lp.ext (funext fun n ↦ ?_))
  rw [InnerProductSpace.rankOne_apply, ← fockKet_zero, map_smul, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, fockBasis_repr_fockDiagOp, vacuumSeq_apply]
  nth_rw 1 [fockBasis_repr_apply]
  rw [inner_fockKet, fockBasis_repr_apply]
  split_ifs with h
  · subst h; rw [mul_one, one_mul]
  · rw [mul_zero, zero_mul]

/-- Explicit operator-norm bound `‖Ω_{-1}(ρ_λ) - |0⟩⟨0|‖ ≤ (1 + 2 * lam)⁻¹` for `0 < lam`. -/
theorem norm_cgQuantize_neg_one_sub_vacuumProj {lam : ℝ} (hlam : 0 < lam) :
    ‖cgQuantize (-1) (gaussianDensity lam) -
        InnerProductSpace.rankOne ℂ SymmetricFock.vacuum SymmetricFock.vacuum‖ ≤
      (1 + 2 * lam)⁻¹ := by
  have hsl : (-1 : ℝ) * lam < 1 := by linarith
  rw [cgQuantize_gaussianDensity hlam hsl, vacuumProj_eq_fockDiagOp, fockDiagOp_sub]
  have hden : 0 < 1 + 2 * lam := by linarith
  refine norm_fockDiagOp_le _ (inv_nonneg.mpr hden.le) fun n ↦ ?_
  rw [lp.coeFn_sub, Pi.sub_apply, cgGaussianSeq_apply, vacuumSeq_apply, cgGaussianCoeff_apply]
  have hsimp : (2 * lam / (1 + (1 - (-1 : ℝ)) * lam)) *
      ((1 - (1 + (-1 : ℝ)) * lam) / (1 + (1 - (-1 : ℝ)) * lam)) ^ n =
      (2 * lam / (1 + 2 * lam)) * (1 + 2 * lam)⁻¹ ^ n := by
    ring_nf
  rw [hsimp]
  cases n with
  | zero =>
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), pow_zero, mul_one, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hdiff : 2 * lam / (1 + 2 * lam) - 1 = -(1 + 2 * lam)⁻¹ := by
      field_simp [hden.ne']
      ring
    rw [hdiff, abs_neg, abs_of_pos (inv_pos.mpr hden)]
  | succ k =>
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), sub_zero, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_pow]
    have hc1 : 0 ≤ 2 * lam / (1 + 2 * lam) := div_nonneg (by positivity) hden.le
    have hc_le : 2 * lam / (1 + 2 * lam) ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hinv_pos : 0 < (1 + 2 * lam)⁻¹ := inv_pos.mpr hden
    have hinv_le : (1 + 2 * lam)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    rw [abs_of_nonneg hc1, abs_of_pos hinv_pos, pow_succ']
    calc
      (2 * lam / (1 + 2 * lam)) * ((1 + 2 * lam)⁻¹ * (1 + 2 * lam)⁻¹ ^ k)
          ≤ 1 * ((1 + 2 * lam)⁻¹ * 1) :=
            mul_le_mul hc_le (mul_le_mul_of_nonneg_left (pow_le_one₀ hinv_pos.le hinv_le)
              hinv_pos.le) (by positivity) zero_le_one
      _ = (1 + 2 * lam)⁻¹ := by ring

/-- Antinormal (`s = -1`) quantization of `gaussianDensity lam` converges in operator norm to the
vacuum projector `|0⟩⟨0|` as `λ → ∞` (`submission.tex:383`). -/
theorem tendsto_cgQuantize_neg_one_vacuumProj :
    Tendsto (fun lam : ℝ ↦ cgQuantize (-1) (gaussianDensity lam)) atTop
      (𝓝 (InnerProductSpace.rankOne ℂ SymmetricFock.vacuum SymmetricFock.vacuum)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hden_top : Tendsto (fun lam : ℝ ↦ 1 + 2 * lam) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_id.const_mul_atTop two_pos)
  have hinv0 : Tendsto (fun lam : ℝ ↦ (1 + 2 * lam)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden_top
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hinv0
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
  exact norm_cgQuantize_neg_one_sub_vacuumProj hlam

/-- Quantum position second-moment series for `cgQuantize s (gaussianDensity lam)`:
`∑' n, cgGaussianCoeff s lam n * ((2n + 1) / 2) = (1 - lam * s) / (2 * lam)`
(`submission.tex:393`). -/
theorem cgGaussian_secondMoment_eq {s lam : ℝ} (hlam : 0 < lam) (hsl : s * lam < 1) :
    (∑' n : ℕ, cgGaussianCoeff s lam n * ((2 * (n : ℝ) + 1) / 2)) = (1 - lam * s) / (2 * lam) := by
  have hden : 0 < 1 + (1 - s) * lam := by linarith
  have habs := cgGaussianRatio_abs_lt_one hlam hsl
  let r : ℝ := (1 - (1 + s) * lam) / (1 + (1 - s) * lam)
  let c : ℝ := 2 * lam / (1 + (1 - s) * lam)
  have hr_norm : ‖r‖ < 1 := by simpa [Real.norm_eq_abs] using habs
  have h1 : HasSum (fun n : ℕ ↦ (n : ℝ) * r ^ n) (r / (1 - r) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hr_norm
  have h2 : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) * r ^ n) ((1 / 2 : ℝ) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_abs_lt_one habs).mul_left (1 / 2)
  have hsum : HasSum (fun n : ℕ ↦ c * r ^ n * ((2 * (n : ℝ) + 1) / 2))
      (c * (r / (1 - r) ^ 2 + (1 / 2 : ℝ) * (1 - r)⁻¹)) := by
    have hadd := (h1.add h2).mul_left c
    refine hadd.congr_fun fun n ↦ ?_
    ring
  simp_rw [cgGaussianCoeff_apply]
  rw [hsum.tsum_eq]
  have h1mr : 1 - r = 2 * lam / (1 + (1 - s) * lam) := by
    dsimp [r]
    rw [one_sub_div hden.ne']
    ring_nf
  have h1pr : 1 + r = 2 * (1 - s * lam) / (1 + (1 - s) * lam) := by
    dsimp [r]
    rw [one_add_div hden.ne']
    ring_nf
  have h1mr_ne : 1 - r ≠ 0 := by
    rw [h1mr]
    exact div_ne_zero (by positivity) hden.ne'
  have hc_div : c / (1 - r) = 1 := by
    dsimp [c]
    rw [h1mr, div_self (div_ne_zero (by positivity) hden.ne')]
  calc
    c * (r / (1 - r) ^ 2 + (1 / 2 : ℝ) * (1 - r)⁻¹)
        = (c / (1 - r)) * ((1 + r) / (2 * (1 - r))) := by
          field_simp [h1mr_ne]
          ring
    _ = ((2 * (1 - s * lam)) / (1 + (1 - s) * lam)) /
          ((2 * (2 * lam)) / (1 + (1 - s) * lam)) := by
          rw [hc_div, one_mul, h1pr, h1mr, mul_div_assoc']
    _ = (1 - lam * s) / (2 * lam) := by
          rw [div_div_div_cancel_right₀ hden.ne']
          field_simp [hlam.ne']

/-- For `-1 < s` and `0 < lam`, the Cahill-Glauber second-moment Heisenberg inequality
`(1 - lam * s) / (2 * lam) ≥ 1 / 2` holds if and only if `lam ≤ (1 + s)⁻¹`
(`submission.tex:395`). -/
theorem cgGaussian_heisenberg_iff {s lam : ℝ} (hsm1 : -1 < s) (hlam : 0 < lam) :
    (1 - lam * s) / (2 * lam) ≥ 1 / 2 ↔ lam ≤ cgCriticalLam s := by
  have h1s : 0 < 1 + s := by linarith
  have h2lam : 0 < 2 * lam := by positivity
  rw [ge_iff_le, le_div_iff₀ h2lam, cgCriticalLam_apply, inv_eq_one_div, le_div_iff₀ h1s]
  constructor <;> intro h <;> linarith

/-! ### 3. Weyl Quantization of Classical Gaussians -/

/-- Diagonal Fock eigenvalue of symmetric Weyl quantization `weylQuantize 0 (gaussianDensity lam)`
(`submission.tex:302`). -/
def weylGaussianCoeff (lam : ℝ) (n : ℕ) : ℝ :=
  (2 * lam / (1 + lam)) * ((1 - lam) / (1 + lam)) ^ n

/-- Definitional equation for `weylGaussianCoeff`. -/
theorem weylGaussianCoeff_def :
    weylGaussianCoeff = fun (lam : ℝ) (n : ℕ) ↦
      (2 * lam / (1 + lam)) * ((1 - lam) / (1 + lam)) ^ n := by rfl

/-- Pointwise evaluation of `weylGaussianCoeff`. -/
@[simp] theorem weylGaussianCoeff_apply (lam : ℝ) (n : ℕ) :
    weylGaussianCoeff lam n = (2 * lam / (1 + lam)) * ((1 - lam) / (1 + lam)) ^ n := by rfl

private lemma cgGaussianCoeff_zero_eq (lam : ℝ) (n : ℕ) :
    cgGaussianCoeff 0 lam n = weylGaussianCoeff lam n := by
  simp only [cgGaussianCoeff_apply, weylGaussianCoeff_apply, sub_zero, one_mul, add_zero]

/-- Uniform norm bound on the Weyl Fock eigenvalues `weylGaussianCoeff lam n` for `0 < lam`. -/
theorem weylGaussianCoeff_bound {lam : ℝ} (hlam : 0 < lam) :
    ∃ C : ℝ, ∀ n : ℕ, ‖(weylGaussianCoeff lam n : ℂ)‖ ≤ C := by
  simpa only [cgGaussianCoeff_zero_eq] using
    cgGaussianCoeff_bound hlam (by simp : (0 : ℝ) * lam < 1)

/-- Bounded `ℓ^∞(ℕ, ℂ)` eigenvalue sequence for `weylQuantize 0 (gaussianDensity lam)` when
`0 < lam`. -/
def weylGaussianSeq (lam : ℝ) (hlam : 0 < lam) : ℓ^∞(ℕ, ℂ) :=
  mkLInfty (fun n ↦ (weylGaussianCoeff lam n : ℂ)) (weylGaussianCoeff_bound hlam)

/-- Definitional equation for `weylGaussianSeq`. -/
theorem weylGaussianSeq_def (lam : ℝ) (hlam : 0 < lam) :
    weylGaussianSeq lam hlam =
      mkLInfty (fun n ↦ (weylGaussianCoeff lam n : ℂ)) (weylGaussianCoeff_bound hlam) := by
  rfl

/-- Pointwise evaluation of `weylGaussianSeq`. -/
@[simp] theorem weylGaussianSeq_apply (lam : ℝ) (hlam : 0 < lam) (n : ℕ) :
    weylGaussianSeq lam hlam n = (weylGaussianCoeff lam n : ℂ) := by
  rw [weylGaussianSeq_def, mkLInfty_apply]

/-- Symmetric Weyl quantization of `gaussianDensity lam` equals the Fock-diagonal operator
`fockDiagOp (weylGaussianSeq lam hlam)` (`submission.tex:302`). -/
theorem weylQuantize_zero_gaussianDensity {lam : ℝ} (hlam : 0 < lam) :
    weylQuantize 0 (gaussianDensity lam) = fockDiagOp (weylGaussianSeq lam hlam) := by
  rw [weylQuantize_zero_eq_cgQuantize_zero, cgQuantize_gaussianDensity hlam (by simp)]
  congr 1
  ext n
  rw [cgGaussianSeq_apply, weylGaussianSeq_apply, cgGaussianCoeff_zero_eq]

/-- Symmetric Weyl quantization of `gaussianDensity lam` is a quantum state if and only if
`lam ≤ 1` (`submission.tex:307`, refuting `submission.tex:401`). -/
theorem weylGaussian_isQuantumState_iff {lam : ℝ} (hlam : 0 < lam) :
    IsQuantumState (weylQuantize 0 (gaussianDensity lam)) ↔ lam ≤ 1 := by
  rw [weylQuantize_zero_eq_cgQuantize_zero,
    cgGaussian_isQuantumState_iff (by norm_num : (-1 : ℝ) < 0) hlam (by simp),
    cgCriticalLam_apply, add_zero, inv_one]

/-- At `lam = 1`, symmetric Weyl quantization maps `gaussianDensity 1` to the pure vacuum
projector `|0⟩⟨0|` (`submission.tex:307, 479`). -/
theorem weylQuantize_zero_gaussianDensity_one :
    weylQuantize 0 (gaussianDensity 1) =
      InnerProductSpace.rankOne ℂ SymmetricFock.vacuum SymmetricFock.vacuum := by
  rw [weylQuantize_zero_gaussianDensity one_pos, vacuumProj_eq_fockDiagOp]
  congr 1
  ext n
  rw [weylGaussianSeq_apply, vacuumSeq_apply, weylGaussianCoeff_apply]
  cases n with
  | zero => norm_num
  | succ k => simp [zero_pow (Nat.succ_ne_zero k)]

/-- For `0 < lam < 1`, every Fock eigenvalue of `weylQuantize 0 (gaussianDensity lam)` lies
strictly in `(0, 1)` (mixed state). -/
theorem weylGaussianCoeff_strict_pos_lt_one {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) (n : ℕ) :
    0 < weylGaussianCoeff lam n ∧ weylGaussianCoeff lam n < 1 := by
  have h1p : 0 < 1 + lam := by linarith
  have hc0 : 0 < 2 * lam / (1 + lam) := div_pos (by positivity) h1p
  have hc1 : 2 * lam / (1 + lam) < 1 := (div_lt_one h1p).mpr (by linarith)
  have hr0 : 0 < (1 - lam) / (1 + lam) := div_pos (by linarith) h1p
  have hr1 : (1 - lam) / (1 + lam) < 1 := (div_lt_one h1p).mpr (by linarith)
  rw [weylGaussianCoeff_apply]
  refine ⟨mul_pos hc0 (pow_pos hr0 n), ?_⟩
  exact (mul_le_of_le_one_right hc0.le (pow_le_one₀ hr0.le hr1.le)).trans_lt hc1

/-- For `lam > 1`, `weylQuantize 0 (gaussianDensity lam)` fails positivity (`n = 1` eigenvalue is
strictly negative). -/
theorem weylQuantize_zero_gaussianDensity_not_isPositive_of_gt_one {lam : ℝ} (h1 : 1 < lam) :
    ¬ (weylQuantize 0 (gaussianDensity lam)).IsPositive := by
  have hlam : 0 < lam := zero_lt_one.trans h1
  rw [weylQuantize_zero_gaussianDensity hlam, isPositive_fockDiagOp_iff]
  intro hpos
  have h1_nonneg := (hpos 1).2
  rw [weylGaussianSeq_apply, Complex.ofReal_re, weylGaussianCoeff_apply, pow_one] at h1_nonneg
  have h1p : 0 < 1 + lam := by linarith
  have hneg : (2 * lam / (1 + lam)) * ((1 - lam) / (1 + lam)) < 0 :=
    mul_neg_of_pos_of_neg (div_pos (by positivity) h1p) (div_neg_of_neg_of_pos (by linarith) h1p)
  linarith

private lemma integrable_weylSymbol_gaussianDensity (γ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (Function.uncurry (weylSymbol γ (gaussianDensity lam))) volume := by
  have hα : 0 < 1 / (4 * lam) := by positivity
  have hint1 : Integrable (fun x : ℝ ↦ Real.exp (-(1 / (4 * lam)) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq hα
  have hprod : Integrable (fun p : ℝ × ℝ ↦
      Real.exp (-(1 / (4 * lam)) * p.1 ^ 2) * Real.exp (-(1 / (4 * lam)) * p.2 ^ 2)) volume := by
    rw [Measure.volume_eq_prod]
    exact hint1.mul_prod hint1
  have hcont : Continuous (Function.uncurry (weylSymbol γ (gaussianDensity lam))) := by
    have hfun : Function.uncurry (weylSymbol γ (gaussianDensity lam)) = fun p : ℝ × ℝ ↦
        realFourier (fun qp ↦ (gaussianDensity lam qp : ℂ)) p.1 p.2 *
          Complex.exp (Complex.I * ((γ * p.1 * p.2 / 2 : ℝ) : ℂ)) := by
      ext p
      rw [Function.uncurry_apply_pair, weylSymbol_apply]
    rw [hfun]
    refine Continuous.mul ?_ (Complex.continuous_exp.comp (by fun_prop))
    exact continuous_realFourier (isClassicalDensity_gaussianDensity hlam).integrable
  refine (hprod.const_mul (2 * Real.pi)⁻¹).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun p ↦ ?_)
  change ‖weylSymbol γ (gaussianDensity lam) p.1 p.2‖ ≤
    (2 * Real.pi)⁻¹ *
      (Real.exp (-(1 / (4 * lam)) * p.1 ^ 2) * Real.exp (-(1 / (4 * lam)) * p.2 ^ 2))
  rw [weylSymbol_apply, norm_mul,
    show ‖Complex.exp (Complex.I * ((γ * p.1 * p.2 / 2 : ℝ) : ℂ))‖ = 1 by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I],
    mul_one, realFourier_gaussianDensity hlam p.1 p.2, norm_mul, norm_inv, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_exp,
    Complex.neg_re, Complex.ofReal_re, ← Real.exp_add]
  refine le_of_eq ?_
  congr 2
  ring

private lemma norm_inner_expVec_weylQuantize_gaussianDensity (γ : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    ‖⟪SymmetricFock.expVec (Real.sqrt 2 : ℂ),
        weylQuantize γ (gaussianDensity lam)
          (SymmetricFock.expVec ((Real.sqrt 2 : ℂ) * Complex.I))⟫_ℂ‖ =
      ‖(2 * Real.pi : ℂ)⁻¹ *
          ((Real.pi : ℂ) / ((1 / (4 * lam) + 1 / 4 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) *
          ((Real.pi : ℂ) / (((1 / (4 * lam) + 1 / 4) +
            γ ^ 2 / (16 * (1 / (4 * lam) + 1 / 4)) : ℝ) : ℂ)) ^ (1 / 2 : ℂ)‖ *
        Real.exp (4 * γ / (16 * (1 / (4 * lam) + 1 / 4) ^ 2 + γ ^ 2)) := by
  let a : ℝ := 1 / (4 * lam) + 1 / 4
  have ha : 0 < a := by dsimp [a]; positivity
  have ha0 : a ≠ 0 := ha.ne'
  let z : ℂ := (Real.sqrt 2 : ℂ)
  let w : ℂ := (Real.sqrt 2 : ℂ) * Complex.I
  have hint := integrable_weylSymbol_gaussianDensity γ hlam
  rw [weylQuantize_apply hint]
  have hcomm := (innerSL ℂ (SymmetricFock.expVec z)).integral_comp_comm
    (integrable_smul_weylVec hint (SymmetricFock.expVec w))
  simp only [innerSL_apply_apply] at hcomm
  rw [← hcomm]
  have hcongr : (∫ p : ℝ × ℝ, ⟪SymmetricFock.expVec z,
        weylSymbol γ (gaussianDensity lam) p.1 p.2 •
          SymmetricFock.weylOp (weylVec p.1 p.2) (SymmetricFock.expVec w)⟫_ℂ) =
      ∫ p : ℝ × ℝ, weylSymbol γ (gaussianDensity lam) p.1 p.2 *
        ⟪SymmetricFock.expVec z,
          SymmetricFock.weylOp (weylVec p.1 p.2) (SymmetricFock.expVec w)⟫_ℂ := by
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [inner_smul_right]
  rw [hcongr]
  let g : ℝ → ℝ → ℂ := fun x y ↦
    (2 * Real.pi : ℂ)⁻¹ * Complex.exp
      ((-(a : ℂ)) * (y : ℂ) ^ 2 +
        ((1 - Complex.I) + (Complex.I * (γ : ℂ) / 2) * (x : ℂ)) * (y : ℂ) +
        ((-(a : ℂ)) * (x : ℂ) ^ 2 + (1 - Complex.I) * (x : ℂ) + 2 * Complex.I))
  have hfun : (fun p : ℝ × ℝ ↦ weylSymbol γ (gaussianDensity lam) p.1 p.2 *
      ⟪SymmetricFock.expVec z, SymmetricFock.weylOp (weylVec p.1 p.2)
        (SymmetricFock.expVec w)⟫_ℂ) = fun p ↦ g p.1 p.2 := by
    ext p
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt zero_le_two
    have hs2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr two_pos)
    have hnorm_sq : ((‖weylVec p.1 p.2‖ ^ 2 : ℝ) : ℂ) =
        (((p.1 ^ 2 + p.2 ^ 2) / 2 : ℝ) : ℂ) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (weylVec p.1 p.2).re = p.2 / Real.sqrt 2 := by
        simp [weylVec_apply, Complex.div_ofReal_re]
      have him : (weylVec p.1 p.2).im = -p.1 / Real.sqrt 2 := by
        simp [weylVec_apply, Complex.div_ofReal_im]
      rw [hre, him]
      push_cast
      field_simp [hs2_ne]
      rw [hs2]
      ring
    have hinner1 : ⟪weylVec p.1 p.2, w⟫_ℂ = -(p.1 : ℂ) + Complex.I * (p.2 : ℂ) := by
      rw [RCLike.inner_apply, weylVec_apply]
      simp only [w, map_div₀, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
      field_simp [hs2_ne]
      rw [mul_sub, mul_neg, sub_neg_eq_add, ← mul_assoc, Complex.I_mul_I]
      ring
    have hinner2 : ⟪z, w + weylVec p.1 p.2⟫_ℂ =
        2 * Complex.I + (p.2 : ℂ) - Complex.I * (p.1 : ℂ) := by
      rw [RCLike.inner_apply, weylVec_apply]
      simp only [z, w, Complex.conj_ofReal]
      field_simp [hs2_ne]
      rw [hs2]
      ring
    rw [SymmetricFock.weylOp_expVec, inner_smul_right, SymmetricFock.inner_expVec,
      weylSymbol_apply, realFourier_gaussianDensity hlam p.1 p.2, hnorm_sq, hinner1, hinner2]
    simp only [mul_assoc]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    dsimp only [g, a]
    congr 2
    have hlamc : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    push_cast
    field_simp [hlamc]
    ring
  have hg_int : Integrable (fun p : ℝ × ℝ ↦ g p.1 p.2) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod, ← hfun]
    have hwcont : Continuous (fun p : ℝ × ℝ ↦ weylVec p.1 p.2) := by
      simp_rw [weylVec_apply]
      fun_prop
    have hcont : Continuous (fun p : ℝ × ℝ ↦
        SymmetricFock.weylOp (weylVec p.1 p.2) (SymmetricFock.expVec w)) :=
      (continuous_weylOp_apply (SymmetricFock.expVec w)).comp hwcont
    refine (hint.norm.mul_const (‖SymmetricFock.expVec z‖ * ‖SymmetricFock.expVec w‖)).mono' ?_
      (Eventually.of_forall fun p ↦ ?_)
    · exact hint.aestronglyMeasurable.mul
        ((continuous_const.inner hcont).aestronglyMeasurable)
    · rw [norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      calc
        ‖⟪SymmetricFock.expVec z, SymmetricFock.weylOp (weylVec p.1 p.2)
            (SymmetricFock.expVec w)⟫_ℂ‖
            ≤ ‖SymmetricFock.expVec z‖ *
                ‖SymmetricFock.weylOp (weylVec p.1 p.2) (SymmetricFock.expVec w)‖ :=
              norm_inner_le_norm _ _
        _ = ‖SymmetricFock.expVec z‖ * ‖SymmetricFock.expVec w‖ := by
            rw [(SymmetricFock.weylOp _).norm_map]
  rw [hfun, Measure.volume_eq_prod, MeasureTheory.integral_prod _ hg_int]
  let a₂ : ℝ := a + γ ^ 2 / (16 * a)
  have ha₂ : 0 < a₂ := by dsimp [a₂]; positivity
  have hy : ∀ x : ℝ, (∫ y : ℝ, g x y) =
      (2 * Real.pi : ℂ)⁻¹ * ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(a₂ : ℂ) * (x : ℂ) ^ 2 +
          (((1 + γ / (4 * a) : ℝ) : ℂ) + ((γ / (4 * a) - 1 : ℝ) : ℂ) * Complex.I) * (x : ℂ) +
          ((2 - 1 / (2 * a) : ℝ) : ℂ) * Complex.I) := by
    intro x
    simp_rw [g, integral_const_mul]
    have hre1 : (-(a : ℂ)).re < 0 := by simpa using ha
    have hq1 := integral_cexp_quadratic hre1
      ((1 - Complex.I) + (Complex.I * (γ : ℂ) / 2) * (x : ℂ))
      ((-(a : ℂ)) * (x : ℂ) ^ 2 + (1 - Complex.I) * (x : ℂ) + 2 * Complex.I)
    rw [hq1, ← mul_assoc]
    congr 1
    · congr 2; rw [neg_neg]
    · congr 1
      have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      dsimp [a₂]
      push_cast
      field_simp [hac]
      ring_nf
      rw [hI2]
      ring
  simp_rw [hy, integral_const_mul]
  have hre2 : (-(a₂ : ℂ)).re < 0 := by simpa using ha₂
  have hq2 := integral_cexp_quadratic hre2
    (((1 + γ / (4 * a) : ℝ) : ℂ) + ((γ / (4 * a) - 1 : ℝ) : ℂ) * Complex.I)
    (((2 - 1 / (2 * a) : ℝ) : ℂ) * Complex.I)
  rw [hq2, ← mul_assoc, norm_mul, Complex.norm_exp, neg_neg]
  congr 1
  have hden_pos : 0 < 16 * a ^ 2 + γ ^ 2 := by positivity
  have hre_val : (((2 - 1 / (2 * a) : ℝ) : ℂ) * Complex.I -
      (((1 + γ / (4 * a) : ℝ) : ℂ) + ((γ / (4 * a) - 1 : ℝ) : ℂ) * Complex.I) ^ 2 /
        (4 * -(a₂ : ℂ))).re = 4 * γ / (16 * a ^ 2 + γ ^ 2) := by
    have hden : 4 * -(a₂ : ℂ) = -(((4 * a₂ : ℝ) : ℂ)) := by push_cast; ring
    rw [hden, div_neg, sub_neg_eq_add]
    have hc : ((((1 + γ / (4 * a) : ℝ) : ℂ) +
        ((γ / (4 * a) - 1 : ℝ) : ℂ) * Complex.I) ^ 2).re = γ / a := by
      simp only [sq, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
      field_simp [ha0]
      ring
    have hci : (((2 - 1 / (2 * a) : ℝ) : ℂ) * Complex.I).re = 0 := by simp
    rw [Complex.add_re, hci, zero_add, Complex.div_ofReal_re, hc]
    dsimp [a₂]
    field_simp [ha0, hden_pos.ne']
    ring
  rw [hre_val]

/-- Non-symmetric Weyl ordering (`γ ≠ 0`) fails self-adjointness on `gaussianDensity lam` for
every `0 < lam` (`submission.tex:288-294`). -/
theorem weylQuantize_gaussianDensity_not_isSelfAdjoint_of_ne_zero {γ lam : ℝ} (hγ : γ ≠ 0)
    (hlam : 0 < lam) :
    ¬ IsSelfAdjoint (weylQuantize γ (gaussianDensity lam)) := by
  intro hsa
  have hadj : weylQuantize (-γ) (gaussianDensity lam) = weylQuantize γ (gaussianDensity lam) := by
    rw [← weylQuantize_adjoint, hsa.adjoint_eq]
  have hnorm_eq :
      ‖⟪SymmetricFock.expVec (Real.sqrt 2 : ℂ),
          weylQuantize (-γ) (gaussianDensity lam)
            (SymmetricFock.expVec ((Real.sqrt 2 : ℂ) * Complex.I))⟫_ℂ‖ =
        ‖⟪SymmetricFock.expVec (Real.sqrt 2 : ℂ),
          weylQuantize γ (gaussianDensity lam)
            (SymmetricFock.expVec ((Real.sqrt 2 : ℂ) * Complex.I))⟫_ℂ‖ := by
    rw [hadj]
  rw [norm_inner_expVec_weylQuantize_gaussianDensity (-γ) hlam,
    norm_inner_expVec_weylQuantize_gaussianDensity γ hlam] at hnorm_eq
  have hsq : (-γ) ^ 2 = γ ^ 2 := neg_sq γ
  rw [hsq] at hnorm_eq
  let a : ℝ := 1 / (4 * lam) + 1 / 4
  have ha : 0 < a := by dsimp [a]; positivity
  let P : ℂ := (2 * Real.pi : ℂ)⁻¹ * ((Real.pi : ℂ) / (a : ℂ)) ^ (1 / 2 : ℂ) *
    ((Real.pi : ℂ) / ((a + γ ^ 2 / (16 * a) : ℝ) : ℂ)) ^ (1 / 2 : ℂ)
  have hP0 : P ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (inv_ne_zero ?_) ?_) ?_
    · exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    · rw [Complex.cpow_ne_zero_iff]
      left
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        (Complex.ofReal_ne_zero.mpr ha.ne')
    · rw [Complex.cpow_ne_zero_iff]
      left
      exact div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        (Complex.ofReal_ne_zero.mpr (by positivity))
  have hPnorm : 0 < ‖P‖ := norm_pos_iff.mpr hP0
  have hexp_eq : Real.exp (4 * (-γ) / (16 * a ^ 2 + γ ^ 2)) =
      Real.exp (4 * γ / (16 * a ^ 2 + γ ^ 2)) :=
    mul_left_cancel₀ hPnorm.ne' hnorm_eq
  have hval := Real.exp_injective hexp_eq
  have hden_pos : 16 * a ^ 2 + γ ^ 2 ≠ 0 := by positivity
  have hzero : 8 * γ / (16 * a ^ 2 + γ ^ 2) = 0 := by
    have : 4 * γ / (16 * a ^ 2 + γ ^ 2) - 4 * (-γ) / (16 * a ^ 2 + γ ^ 2) = 0 :=
      sub_eq_zero.mpr hval.symm
    linarith [show 8 * γ / (16 * a ^ 2 + γ ^ 2) =
      4 * γ / (16 * a ^ 2 + γ ^ 2) - 4 * (-γ) / (16 * a ^ 2 + γ ^ 2) by ring]
  exact hγ (by
    rcases div_eq_zero_iff.mp hzero with h8 | hden
    · linarith
    · exact absurd hden hden_pos)

/-- Quantum position second-moment series for `weylQuantize 0 (gaussianDensity lam)`
(`submission.tex:319`). -/
theorem weylGaussian_secondMoment_eq {lam : ℝ} (hlam : 0 < lam) :
    (∑' n : ℕ, weylGaussianCoeff lam n * ((2 * (n : ℝ) + 1) / 2)) = (2 * lam)⁻¹ := by
  have h := cgGaussian_secondMoment_eq hlam (by simp : (0 : ℝ) * lam < 1)
  simp_rw [cgGaussianCoeff_zero_eq] at h
  simpa using h

/-- Heisenberg variance threshold `(2 * lam)⁻¹ ≥ 1 / 2 ↔ lam ≤ 1` (`submission.tex:321`). -/
theorem weylGaussian_heisenberg_iff {lam : ℝ} (hlam : 0 < lam) :
    (2 * lam)⁻¹ ≥ 1 / 2 ↔ lam ≤ 1 := by
  have h := cgGaussian_heisenberg_iff (by norm_num : (-1 : ℝ) < 0) hlam
  rw [cgCriticalLam_apply, add_zero, inv_one, mul_zero, sub_zero, one_div] at h
  simpa [one_div] using h

/-! ### 4. Temperature Shift and Bose-Einstein Thermal Spectrum -/

/-- Effective thermal inverse temperature parameter `β = (λ⁻¹ - s - 1) / 2`
(`submission.tex:586`). -/
def thermalBeta (s lam : ℝ) : ℝ := ((lam)⁻¹ - s - 1) / 2

/-- Definitional equation for `thermalBeta`. -/
theorem thermalBeta_def :
    thermalBeta = fun s lam : ℝ ↦ ((lam)⁻¹ - s - 1) / 2 := by rfl

/-- Pointwise evaluation of `thermalBeta`. -/
@[simp] theorem thermalBeta_apply (s lam : ℝ) :
    thermalBeta s lam = ((lam)⁻¹ - s - 1) / 2 := by rfl

/-- For `-1 < s` and `0 < lam`, `0 ≤ thermalBeta s lam` holds if and only if `lam ≤ (1 + s)⁻¹`
(`submission.tex:588`). -/
theorem thermalBeta_nonneg_iff {s lam : ℝ} (hsm1 : -1 < s) (hlam : 0 < lam) :
    0 ≤ thermalBeta s lam ↔ lam ≤ cgCriticalLam s := by
  have h1s : 0 < 1 + s := by linarith
  have h1 : 0 ≤ (lam⁻¹ - s - 1) / 2 ↔ 1 + s ≤ lam⁻¹ := by
    constructor <;> intro h <;> linarith
  rw [thermalBeta_apply, cgCriticalLam_apply, h1, inv_eq_one_div, inv_eq_one_div,
    le_div_iff₀ hlam, le_div_iff₀ h1s]
  constructor <;> intro h <;> linarith

/-- Under `0 < lam` and `s * lam < 1`, the Cahill-Glauber Fock eigenvalues coincide with the
Bose-Einstein thermal distribution `(1 / (β + 1)) * (β / (β + 1)) ^ n` for
`β = thermalBeta s lam`. -/
theorem cgGaussianCoeff_eq_boseEinstein {s lam : ℝ} (hlam : 0 < lam) (hsl : s * lam < 1) (n : ℕ) :
    let β := thermalBeta s lam
    cgGaussianCoeff s lam n = (1 / (β + 1)) * (β / (β + 1)) ^ n := by
  intro β
  have hden : 0 < 1 + (1 - s) * lam := by linarith
  have hβ1 : β + 1 = (1 + (1 - s) * lam) / (2 * lam) := by
    dsimp [β]
    rw [thermalBeta_apply]
    field_simp [hlam.ne']
    ring
  have hβ_num : β = (1 - (1 + s) * lam) / (2 * lam) := by
    dsimp [β]
    rw [thermalBeta_apply]
    field_simp [hlam.ne']
    ring
  rw [cgGaussianCoeff_apply, hβ1, hβ_num]
  have h1 : 1 / ((1 + (1 - s) * lam) / (2 * lam)) = 2 * lam / (1 + (1 - s) * lam) := by
    field_simp [hden.ne', hlam.ne']
  have h2 : ((1 - (1 + s) * lam) / (2 * lam)) / ((1 + (1 - s) * lam) / (2 * lam)) =
      (1 - (1 + s) * lam) / (1 + (1 - s) * lam) := by
    field_simp [hden.ne', hlam.ne']
  rw [h1, h2]

/-! ### 5. Trace-Class Properties and First/Second Moment Expectations for Gaussians -/

private lemma summable_norm_cgGaussianSeq {s lam : ℝ} (hlam : 0 < lam) (hsl : s * lam < 1) :
    Summable (fun n : ℕ ↦ ‖cgGaussianSeq s lam hlam hsl n‖) := by
  have hden : 0 < 1 + (1 - s) * lam := by linarith
  have hc0 : 0 < 2 * lam / (1 + (1 - s) * lam) := div_pos (by positivity) hden
  have habs := cgGaussianRatio_abs_lt_one hlam hsl
  have hgeom := (summable_geometric_of_lt_one (abs_nonneg _) habs).mul_left
    (2 * lam / (1 + (1 - s) * lam))
  refine hgeom.congr fun n ↦ ?_
  rw [cgGaussianSeq_apply, cgGaussianCoeff_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos hc0, abs_pow]

private lemma tsum_cgGaussianSeq {s lam : ℝ} (hlam : 0 < lam) (hsl : s * lam < 1) :
    (∑' n : ℕ, cgGaussianSeq s lam hlam hsl n) = 1 := by
  have hden : 0 < 1 + (1 - s) * lam := by linarith
  have habs := cgGaussianRatio_abs_lt_one hlam hsl
  let r : ℝ := (1 - (1 + s) * lam) / (1 + (1 - s) * lam)
  have hgeom : (∑' n : ℕ, cgGaussianCoeff s lam n) = 1 := by
    simp_rw [cgGaussianCoeff_apply]
    rw [tsum_mul_left, tsum_geometric_of_abs_lt_one habs]
    have h1mr : 1 - r = 2 * lam / (1 + (1 - s) * lam) := by
      dsimp [r]
      rw [one_sub_div hden.ne']
      ring_nf
    change (2 * lam / (1 + (1 - s) * lam)) * (1 - r)⁻¹ = 1
    rw [h1mr, ← div_eq_mul_inv, div_self (div_ne_zero (by positivity) hden.ne')]
  have hcoe : (∑' n : ℕ, cgGaussianSeq s lam hlam hsl n) =
      (((∑' n : ℕ, cgGaussianCoeff s lam n : ℝ) : ℂ)) := by
    simpa [cgGaussianSeq_apply] using
      (Complex.ofReal_tsum (fun n : ℕ ↦ cgGaussianCoeff s lam n)).symm
  rw [hcoe, hgeom, Complex.ofReal_one]

private lemma summable_succ_mul_norm_cgGaussianSeq {s lam : ℝ} (hlam : 0 < lam)
    (hsl : s * lam < 1) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * ‖cgGaussianSeq s lam hlam hsl n‖) := by
  have hden : 0 < 1 + (1 - s) * lam := by linarith
  have habs := cgGaussianRatio_abs_lt_one hlam hsl
  let r : ℝ := |(1 - (1 + s) * lam) / (1 + (1 - s) * lam)|
  let c : ℝ := 2 * lam / (1 + (1 - s) * lam)
  have hc0 : 0 < c := div_pos (by positivity) hden
  have hr_norm : ‖r‖ < 1 := by simpa [r, Real.norm_eq_abs, abs_abs] using habs
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) * r ^ n) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hr_norm).summable
  have h2 : Summable (fun n : ℕ ↦ r ^ n) :=
    summable_geometric_of_lt_one (abs_nonneg _) habs
  refine ((h1.add h2).mul_left c).congr fun n ↦ ?_
  rw [cgGaussianSeq_apply, cgGaussianCoeff_apply, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos hc0, abs_pow]
  dsimp only [r]
  ring

/-- For `0 < lam` and `s * lam < 1`, `cgQuantize s (gaussianDensity lam)` is trace-class
(`submission.tex:378, 582`). -/
theorem mem_traceClass_cgQuantize_gaussianDensity {s lam : ℝ} (hlam : 0 < lam)
    (hsl : s * lam < 1) :
    cgQuantize s (gaussianDensity lam) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (SymmetricFock.SymFock ℂ) (SymmetricFock.SymFock ℂ)).finiteSubmodule := by
  rw [cgQuantize_gaussianDensity hlam hsl, mem_traceClass_fockDiagOp_iff]
  exact summable_norm_cgGaussianSeq hlam hsl

/-- For `0 < lam` and `s * lam < 1`, `(cgQuantize s (gaussianDensity lam)).operatorTrace = 1`
(`submission.tex:378, 582`). -/
theorem operatorTrace_cgQuantize_gaussianDensity {s lam : ℝ} (hlam : 0 < lam)
    (hsl : s * lam < 1) :
    (cgQuantize s (gaussianDensity lam)).operatorTrace = 1 := by
  rw [cgQuantize_gaussianDensity hlam hsl,
    operatorTrace_fockDiagOp (summable_norm_cgGaussianSeq hlam hsl),
    tsum_cgGaussianSeq hlam hsl]

/-- For `0 < lam`, `weylQuantize 0 (gaussianDensity lam)` is trace-class (`submission.tex:478`). -/
theorem mem_traceClass_weylQuantize_zero_gaussianDensity {lam : ℝ} (hlam : 0 < lam) :
    weylQuantize 0 (gaussianDensity lam) ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (SymmetricFock.SymFock ℂ) (SymmetricFock.SymFock ℂ)).finiteSubmodule := by
  rw [weylQuantize_zero_eq_cgQuantize_zero]
  exact mem_traceClass_cgQuantize_gaussianDensity hlam (by simp)

/-- For `0 < lam`, `(weylQuantize 0 (gaussianDensity lam)).operatorTrace = 1`
(`submission.tex:478`). -/
theorem operatorTrace_weylQuantize_zero_gaussianDensity {lam : ℝ} (hlam : 0 < lam) :
    (weylQuantize 0 (gaussianDensity lam)).operatorTrace = 1 := by
  rw [weylQuantize_zero_eq_cgQuantize_zero]
  exact operatorTrace_cgQuantize_gaussianDensity hlam (by simp)

/-- First position moment trace `∑' n, ⟨q̂ |n⟩, Ω_s(ρ_λ) |n⟩⟩ = 0` for `0 < lam`, `s * lam < 1`. -/
theorem tsum_inner_qHat_cgQuantize_gaussianDensity_eq_zero {s lam : ℝ} (hlam : 0 < lam)
    (hsl : s * lam < 1) :
    (∑' n : ℕ, ⟪qHat ⟨fockKet n, qHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain n⟩,
        cgQuantize s (gaussianDensity lam) (fockKet n)⟫_ℂ) = 0 := by
  simp_rw [cgQuantize_gaussianDensity hlam hsl, inner_qHat_fockDiagOp_fockKet_eq_zero, tsum_zero]

/-- First momentum moment trace `∑' n, ⟨p̂ |n⟩, Ω_s(ρ_λ) |n⟩⟩ = 0` for `0 < lam`, `s * lam < 1`. -/
theorem tsum_inner_pHat_cgQuantize_gaussianDensity_eq_zero {s lam : ℝ} (hlam : 0 < lam)
    (hsl : s * lam < 1) :
    (∑' n : ℕ, ⟪pHat ⟨fockKet n, pHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain n⟩,
        cgQuantize s (gaussianDensity lam) (fockKet n)⟫_ℂ) = 0 := by
  simp_rw [cgQuantize_gaussianDensity hlam hsl, inner_pHat_fockDiagOp_fockKet_eq_zero, tsum_zero]

/-- Quantum position second-moment trace `∑' n, ⟨q̂ |n⟩, Ω_s(ρ_λ) (q̂ |n⟩)⟩ = (1 - λs) / (2λ)`
(`submission.tex:393`). -/
theorem tsum_inner_qHat_cgQuantize_gaussianDensity {s lam : ℝ} (hlam : 0 < lam)
    (hsl : s * lam < 1) :
    (∑' n : ℕ, ⟪qHat ⟨fockKet n, qHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain n⟩,
        cgQuantize s (gaussianDensity lam)
          (qHat ⟨fockKet n, qHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain n⟩)⟫_ℂ) =
      (((1 - lam * s) / (2 * lam) : ℝ) : ℂ) := by
  rw [cgQuantize_gaussianDensity hlam hsl,
    tsum_inner_qHat_fockDiagOp_qHat _ (summable_succ_mul_norm_cgGaussianSeq hlam hsl)]
  have hcoe : (∑' n : ℕ,
      (((2 * (n : ℝ) + 1) / 2 : ℝ) : ℂ) * cgGaussianSeq s lam hlam hsl n) =
      (((∑' n : ℕ, cgGaussianCoeff s lam n * ((2 * (n : ℝ) + 1) / 2) : ℝ) : ℂ)) := by
    have hfun : (fun n : ℕ ↦ (((2 * (n : ℝ) + 1) / 2 : ℝ) : ℂ) *
        cgGaussianSeq s lam hlam hsl n) =
        fun n : ℕ ↦ ((cgGaussianCoeff s lam n * ((2 * (n : ℝ) + 1) / 2) : ℝ) : ℂ) := by
      ext n
      rw [cgGaussianSeq_apply, ← Complex.ofReal_mul, mul_comm]
    rw [hfun, Complex.ofReal_tsum]
  rw [hcoe, cgGaussian_secondMoment_eq hlam hsl]

/-- Quantum momentum second-moment trace `∑' n, ⟨p̂ |n⟩, Ω_s(ρ_λ) (p̂ |n⟩)⟩ = (1 - λs) / (2λ)`
(`submission.tex:393`). -/
theorem tsum_inner_pHat_cgQuantize_gaussianDensity {s lam : ℝ} (hlam : 0 < lam)
    (hsl : s * lam < 1) :
    (∑' n : ℕ, ⟪pHat ⟨fockKet n, pHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain n⟩,
        cgQuantize s (gaussianDensity lam)
          (pHat ⟨fockKet n, pHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain n⟩)⟫_ℂ) =
      (((1 - lam * s) / (2 * lam) : ℝ) : ℂ) := by
  rw [cgQuantize_gaussianDensity hlam hsl,
    tsum_inner_pHat_fockDiagOp_pHat _ (summable_succ_mul_norm_cgGaussianSeq hlam hsl)]
  have hcoe : (∑' n : ℕ,
      (((2 * (n : ℝ) + 1) / 2 : ℝ) : ℂ) * cgGaussianSeq s lam hlam hsl n) =
      (((∑' n : ℕ, cgGaussianCoeff s lam n * ((2 * (n : ℝ) + 1) / 2) : ℝ) : ℂ)) := by
    have hfun : (fun n : ℕ ↦ (((2 * (n : ℝ) + 1) / 2 : ℝ) : ℂ) *
        cgGaussianSeq s lam hlam hsl n) =
        fun n : ℕ ↦ ((cgGaussianCoeff s lam n * ((2 * (n : ℝ) + 1) / 2) : ℝ) : ℂ) := by
      ext n
      rw [cgGaussianSeq_apply, ← Complex.ofReal_mul, mul_comm]
    rw [hfun, Complex.ofReal_tsum]
  rw [hcoe, cgGaussian_secondMoment_eq hlam hsl]

/-- First position moment trace `∑' n, ⟨q̂ |n⟩, Ω₀(ρ_λ) |n⟩⟩ = 0` (`submission.tex:311`). -/
theorem tsum_inner_qHat_weylQuantize_zero_gaussianDensity_eq_zero {lam : ℝ} (hlam : 0 < lam) :
    (∑' n : ℕ, ⟪qHat ⟨fockKet n, qHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain n⟩,
        weylQuantize 0 (gaussianDensity lam) (fockKet n)⟫_ℂ) = 0 := by
  rw [weylQuantize_zero_eq_cgQuantize_zero]
  exact tsum_inner_qHat_cgQuantize_gaussianDensity_eq_zero hlam (by simp)

/-- First momentum moment trace `∑' n, ⟨p̂ |n⟩, Ω₀(ρ_λ) |n⟩⟩ = 0` (`submission.tex:311`). -/
theorem tsum_inner_pHat_weylQuantize_zero_gaussianDensity_eq_zero {lam : ℝ} (hlam : 0 < lam) :
    (∑' n : ℕ, ⟪pHat ⟨fockKet n, pHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain n⟩,
        weylQuantize 0 (gaussianDensity lam) (fockKet n)⟫_ℂ) = 0 := by
  rw [weylQuantize_zero_eq_cgQuantize_zero]
  exact tsum_inner_pHat_cgQuantize_gaussianDensity_eq_zero hlam (by simp)

/-- Quantum position second-moment trace `∑' n, ⟨q̂ |n⟩, Ω₀(ρ_λ) (q̂ |n⟩)⟩ = (2λ)⁻¹`
(`submission.tex:319`). -/
theorem tsum_inner_qHat_weylQuantize_zero_gaussianDensity {lam : ℝ} (hlam : 0 < lam) :
    (∑' n : ℕ, ⟪qHat ⟨fockKet n, qHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain n⟩,
        weylQuantize 0 (gaussianDensity lam)
          (qHat ⟨fockKet n, qHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain n⟩)⟫_ℂ) =
      (((2 * lam)⁻¹ : ℝ) : ℂ) := by
  rw [weylQuantize_zero_eq_cgQuantize_zero,
    tsum_inner_qHat_cgQuantize_gaussianDensity hlam (by simp)]
  simp

/-- Quantum momentum second-moment trace `∑' n, ⟨p̂ |n⟩, Ω₀(ρ_λ) (p̂ |n⟩)⟩ = (2λ)⁻¹`
(`submission.tex:319`). -/
theorem tsum_inner_pHat_weylQuantize_zero_gaussianDensity {lam : ℝ} (hlam : 0 < lam) :
    (∑' n : ℕ, ⟪pHat ⟨fockKet n, pHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain n⟩,
        weylQuantize 0 (gaussianDensity lam)
          (pHat ⟨fockKet n, pHat_domain.symm ▸ fockKet_mem_numberOpSqrt_domain n⟩)⟫_ℂ) =
      (((2 * lam)⁻¹ : ℝ) : ℂ) := by
  rw [weylQuantize_zero_eq_cgQuantize_zero,
    tsum_inner_pHat_cgQuantize_gaussianDensity hlam (by simp)]
  simp

end Papers.arxiv_2411_14043
