module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xia Huang, Dong Ye, "On Sharp Anisotropic
   Hardy Inequalities", arXiv:2411.12322, https://arxiv.org/abs/2411.12322, DOI:
   https://doi.org/10.1093/imrn/rnaf110. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12322.AnisotropicCKN
public import Papers.arxiv_2411_12322.AnisotropicCalculus
public import Papers.arxiv_2411_12322.Defs
public import Papers.arxiv_2411_12322.OptimalParameters

import PaperLib.Analysis.Asymptotics.LogCutoff
import PaperLib.MeasureTheory.Integral.CylindricalSpherical
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient

/-!
# Sharpness of Anisotropic $L^p$-Caffarelli–Kohn–Nirenberg Inequalities

This module proves the sharpness (optimality) of the explicit constant in the anisotropic
$L^p$-Caffarelli–Kohn–Nirenberg inequality of Xia Huang and Dong Ye, *On sharp anisotropic
Hardy inequalities* (`arXiv:2411.12322`, IMRN 2025, DOI `10.1093/imrn/rnaf110`), Section 4
(second part of `\label{thm1.3}`):

* `ckn_ratio_of_radial`, `exp_neg_rpow_decay_bound`, `integrableOn_rpow_exp_neg_rpow`,
  `setIntegral_rpow_exp_neg_rpow_pos`, `setIntegral_rpow_exp_neg_rpow_ibp`,
  `ckn_1d_cutoff_at_infinity_pos`: radial cylindrical-spherical reduction, exact 1D extremal
  integration-by-parts identity for `r ↦ exp (-p * r ^ s)`, and cutoff at infinity for `s > 0`
  (also reused by `AnisotropicDFLLOptimality`).
* `anisotropic_ckn_sharp_general`, `anisotropic_ckn_sharp`, `anisotropic_ckn_le_sharpConst`,
  `anisotropic_ckn_sharp_eLpNorm`: sharpness of `(n + p * (α + γ₁)) / p` on `C_c^1(ℝⁿ)` when
  `α = β = μ` and `0 < γ₃ - γ₂ + 1`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2411_12322

/-! ### 1. Radial Cylindrical-Spherical Reduction -/

section RadialReduction

/-- Elementary convexity bound `(a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p)` for `a, b ≥ 0`, `p > 0`. -/
private lemma add_rpow_le_two_rpow_mul {p a b : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hmax : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have hle : (a + b) ^ p ≤ (2 * max a b) ^ p :=
    Real.rpow_le_rpow (add_nonneg ha hb) hmax hp.le
  rw [Real.mul_rpow (by positivity) (le_max_of_le_left ha)] at hle
  have hm : (max a b) ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; linarith [Real.rpow_nonneg ha p]
    · rw [max_eq_left hba]; linarith [Real.rpow_nonneg hb p]
  exact hle.trans (mul_le_mul_of_nonneg_left hm (by positivity))

/-- Positive angular factor from cylindrical-spherical integration on `ℝⁿ = ℝᵏ × ℝⁿ⁻ᵏ`. -/
private def radialAngConst (n k : ℕ) (A : ℝ) : ℝ :=
  TauCeti.roundSphereVolume (k - 1) * TauCeti.roundSphereVolume (n - k - 1) *
    ((1 / 2) * Real.betaIntegral (((k : ℝ) + A) / 2) (((n : ℝ) - k) / 2))

/-- Positivity of `radialAngConst n k A` for `1 ≤ k < n` and `-(k : ℝ) < A`. -/
private lemma radialAngConst_pos {n k : ℕ} (hkn : k < n) {A : ℝ} (hA : -(k : ℝ) < A) :
    0 < radialAngConst n k A := by
  have hd : 0 < (n : ℝ) - k := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  have h1 : 0 < TauCeti.roundSphereVolume (k - 1) := TauCeti.roundSphereVolume_pos _
  have h2 : 0 < TauCeti.roundSphereVolume (n - k - 1) := TauCeti.roundSphereVolume_pos _
  have h3 : 0 < Real.betaIntegral (((k : ℝ) + A) / 2) (((n : ℝ) - k) / 2) :=
    Real.betaIntegral_pos (by linarith) (by linarith)
  dsimp only [radialAngConst]
  positivity

/-- Cylindrical-spherical factorization for purely radial functions multiplied by
`‖x‖ ^ B * ‖projSub n k x‖ ^ A`. -/
private lemma radial_anisotropic_integral {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {A B : ℝ} {F : ℝ → ℝ} (hF_meas : Measurable F) (hA : -(k : ℝ) < A)
    (hR_int : IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1 + A + B) * F r) (Ioi 0)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        ‖x‖ ^ B * ‖projSub n k x‖ ^ A * F ‖x‖) ∧
      ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ B * ‖projSub n k x‖ ^ A * F ‖x‖ =
        radialAngConst n k A *
          ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1 + A + B) * F r := by
  have hn1 : 1 ≤ n := (lt_of_le_of_lt hk1 hkn).le
  have hnk1 : 1 ≤ n - k := Nat.sub_pos_of_lt hkn
  let f : ℝ → ℝ → ℝ := fun s r ↦ r ^ B * s ^ A * F r
  have hf_meas : Measurable (Function.uncurry f) :=
    ((measurable_snd.pow_const B).mul (measurable_fst.pow_const A)).mul
      (hF_meas.comp measurable_snd)
  let R : ℝ → ℝ := fun r ↦ r ^ ((n : ℝ) - 1 + A + B) * F r
  let Φ : ℝ → ℝ := fun φ ↦
    Real.sin φ ^ ((k : ℝ) - 1 + A) * Real.cos φ ^ ((n - k - 1 : ℕ) : ℝ)
  have hΦ_int : IntegrableOn Φ (Ioo 0 (Real.pi / 2)) := by
    rw [Real.integrableOn_sin_rpow_mul_cos_rpow_Ioo_pi_div_two_iff]
    exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) (n - k - 1)]⟩
  have hprod_eq : ∀ q : ℝ × ℝ, q ∈ Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2) →
      q.1 ^ (n - 1) * Real.sin q.2 ^ (k - 1) * Real.cos q.2 ^ (n - k - 1) *
          f (q.1 * Real.sin q.2) q.1 = R q.1 * Φ q.2 := fun q hq ↦ by
    have hr : 0 < q.1 := hq.1
    have hsin : 0 < Real.sin q.2 :=
      Real.sin_pos_of_pos_of_lt_pi hq.2.1 (by linarith [Real.pi_pos, hq.2.2])
    have hcast_n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
    have hcast_k : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    dsimp only [f, R, Φ]
    rw [Real.mul_rpow hr.le hsin.le,
      ← Real.rpow_natCast q.1 (n - 1), hcast_n,
      ← Real.rpow_natCast (Real.sin q.2) (k - 1), hcast_k,
      ← Real.rpow_natCast (Real.cos q.2) (n - k - 1)]
    have hr_comb : q.1 ^ ((n : ℝ) - 1) * q.1 ^ A * q.1 ^ B =
        q.1 ^ ((n : ℝ) - 1 + A + B) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]
    have hs_comb : Real.sin q.2 ^ ((k : ℝ) - 1) * Real.sin q.2 ^ A =
        Real.sin q.2 ^ ((k : ℝ) - 1 + A) := by
      rw [← Real.rpow_add hsin]
    calc q.1 ^ ((n : ℝ) - 1) * Real.sin q.2 ^ ((k : ℝ) - 1) *
            Real.cos q.2 ^ ((n - k - 1 : ℕ) : ℝ) *
            (q.1 ^ B * (q.1 ^ A * Real.sin q.2 ^ A) * F q.1)
        = (q.1 ^ ((n : ℝ) - 1) * q.1 ^ A * q.1 ^ B * F q.1) *
            ((Real.sin q.2 ^ ((k : ℝ) - 1) * Real.sin q.2 ^ A) *
              Real.cos q.2 ^ ((n - k - 1 : ℕ) : ℝ)) := by ring
      _ = R q.1 * Φ q.2 := by rw [hr_comb, hs_comb]
  have hprod_int : IntegrableOn
      (fun q : ℝ × ℝ ↦ q.1 ^ (n - 1) * Real.sin q.2 ^ (k - 1) * Real.cos q.2 ^ (n - k - 1) *
        f (q.1 * Real.sin q.2) q.1)
      (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2)) := by
    have hRP : IntegrableOn (fun q : ℝ × ℝ ↦ R q.1 * Φ q.2)
        (Ioi (0 : ℝ) ×ˢ Ioo (0 : ℝ) (Real.pi / 2)) := by
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact hR_int.mul_prod hΦ_int
    exact hRP.congr_fun (fun q hq ↦ (hprod_eq q hq).symm)
      (measurableSet_Ioi.prod measurableSet_Ioo)
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      f ‖projSub n k x‖ ‖x‖) :=
    (integrable_anisotropic_spherical_iff hk1 hkn hf_meas).mpr hprod_int
  refine ⟨hint, ?_⟩
  rw [integral_anisotropic_spherical hk1 hkn hf_meas hprod_int]
  have hiter : ∫ r in Ioi (0 : ℝ), ∫ φ in Ioo (0 : ℝ) (Real.pi / 2),
      r ^ (n - 1) * Real.sin φ ^ (k - 1) * Real.cos φ ^ (n - k - 1) *
        f (r * Real.sin φ) r =
      (∫ r in Ioi (0 : ℝ), R r) * (∫ φ in Ioo (0 : ℝ) (Real.pi / 2), Φ φ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun r hr ↦
      (setIntegral_congr_fun measurableSet_Ioo fun φ hφ ↦ hprod_eq (r, φ) ⟨hr, hφ⟩).trans
        (integral_const_mul (R r) Φ),
      integral_mul_const]
  rw [hiter]
  have hΦ_eval : ∫ φ in Ioo (0 : ℝ) (Real.pi / 2), Φ φ =
      (1 / 2) * Real.betaIntegral (((k : ℝ) + A) / 2) (((n : ℝ) - k) / 2) := by
    have hcast_nk : ((n - k - 1 : ℕ) : ℝ) = (n : ℝ) - k - 1 := by
      rw [Nat.cast_sub hnk1, Nat.cast_sub hkn.le, Nat.cast_one]
    have h1 : (((k : ℝ) - 1 + A) + 1) / 2 = ((k : ℝ) + A) / 2 := by ring
    have h2 : (((n - k - 1 : ℕ) : ℝ) + 1) / 2 = ((n : ℝ) - k) / 2 := by rw [hcast_nk]; ring
    rw [Real.integral_sin_rpow_mul_cos_rpow_Ioo_pi_div_two, h1, h2]
  rw [hΦ_eval]
  dsimp only [radialAngConst, R]
  ring

/-- Gradient norm of a radial function `x ↦ φ ‖x‖` at `x ≠ 0`. -/
private lemma norm_gradient_radial {n : ℕ} {φ : ℝ → ℝ} {φ' : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) (hφ : HasDerivAt φ φ' ‖x‖) :
    ‖gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ φ ‖y‖) x‖ = |φ'| := by
  have hnorm : HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) ((‖x‖⁻¹) • x) x := by
    have h := hasGradientAt_norm_rpow (b := 1) hx
    simpa only [Real.rpow_one, one_mul, show (1 : ℝ) - 2 = -1 by norm_num,
      Real.rpow_neg_one] using h
  have hg := hφ.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) hnorm
  rw [Function.comp_def, smul_smul] at hg
  rw [hg.gradient, norm_smul, Real.norm_eq_abs, abs_mul, abs_inv,
    abs_of_pos (norm_pos_iff.mpr hx), mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx), mul_one]

/-- Reduction of the $n$-dimensional anisotropic CKN ratio on a radial test function `u x = φ ‖x‖`
to the corresponding one-dimensional radial integrals over `(0, ∞)`. -/
theorem ckn_ratio_of_radial {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p α γ₁ γ₂ γ₃ C : ℝ} (hp : 1 < p) (hα : -(k : ℝ) < p * α)
    {φ φ' : ℝ → ℝ} (hφ_meas : Measurable φ) (hφ'_meas : Measurable φ')
    (hderiv : ∀ r > 0, HasDerivAt φ (φ' r) r)
    (hI₁ : IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1 + p * α + p * γ₁) * |φ r| ^ p) (Ioi 0))
    (hI₂ : IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1 + p * α + p * γ₂) * |φ' r| ^ p) (Ioi 0))
    (hI₃ : IntegrableOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1 + p * α + p * γ₃) * |φ r| ^ p) (Ioi 0))
    (hpos : 0 < ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1 + p * α + p * γ₁) * |φ r| ^ p)
    (hlt :
      (∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1 + p * α + p * γ₂) * |φ' r| ^ p) ^ (1 / p) *
        (∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1 + p * α + p * γ₃) * |φ r| ^ p) ^ ((p - 1) / p) <
      C * (∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1 + p * α + p * γ₁) * |φ r| ^ p)) :
    0 < (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₁) * ‖projSub n k x‖ ^ (p * α) * |φ ‖x‖| ^ p) ∧
      (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₂) * ‖projSub n k x‖ ^ (p * α) *
            ‖gradient (fun y ↦ φ ‖y‖) x‖ ^ p) ^ (1 / p) *
        (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₃) * ‖projSub n k x‖ ^ (p * α) * |φ ‖x‖| ^ p) ^ ((p - 1) / p) <
        C * (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₁) * ‖projSub n k x‖ ^ (p * α) * |φ ‖x‖| ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hω : 0 < radialAngConst n k (p * α) := radialAngConst_pos hkn hα
  have h1 := (radial_anisotropic_integral hk1 hkn
    ((continuous_abs.measurable.comp hφ_meas).pow_const p) hα hI₁).2
  have h2 := (radial_anisotropic_integral hk1 hkn
    ((continuous_abs.measurable.comp hφ'_meas).pow_const p) hα hI₂).2
  have h3 := (radial_anisotropic_integral hk1 hkn
    ((continuous_abs.measurable.comp hφ_meas).pow_const p) hα hI₃).2
  have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n), x ≠ 0 := by
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    rw [ae_iff]
    simp
  have hgrad_ae :
      (fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖x‖ ^ (p * γ₂) * ‖projSub n k x‖ ^ (p * α) * ‖gradient (fun y ↦ φ ‖y‖) x‖ ^ p) =ᵐ[volume]
        fun x : EuclideanSpace ℝ (Fin n) ↦
          ‖x‖ ^ (p * γ₂) * ‖projSub n k x‖ ^ (p * α) * |φ' ‖x‖| ^ p := by
    filter_upwards [hae] with x hx
    rw [norm_gradient_radial hx (hderiv ‖x‖ (norm_pos_iff.mpr hx))]
  dsimp only [Function.comp_def] at h1 h2 h3
  rw [h1, integral_congr_ae hgrad_ae, h2, h3]
  refine ⟨mul_pos hω hpos, ?_⟩
  have hI2_nn : 0 ≤ ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1 + p * α + p * γ₂) * |φ' r| ^ p :=
    setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hI3_nn : 0 ≤ ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1 + p * α + p * γ₃) * |φ r| ^ p :=
    setIntegral_nonneg measurableSet_Ioi fun r hr ↦
      mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [Real.mul_rpow hω.le hI2_nn, Real.mul_rpow hω.le hI3_nn]
  have hω_comb : radialAngConst n k (p * α) ^ (1 / p) *
      radialAngConst n k (p * α) ^ ((p - 1) / p) = radialAngConst n k (p * α) := by
    rw [← Real.rpow_add hω, show (1 : ℝ) / p + (p - 1) / p = 1 by field_simp [hp0.ne']; ring,
      Real.rpow_one]
  calc radialAngConst n k (p * α) ^ (1 / p) *
          (∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1 + p * α + p * γ₂) * |φ' r| ^ p) ^ (1 / p) *
          (radialAngConst n k (p * α) ^ ((p - 1) / p) *
            (∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1 + p * α + p * γ₃) * |φ r| ^ p) ^ ((p - 1) / p))
      = (radialAngConst n k (p * α) ^ (1 / p) * radialAngConst n k (p * α) ^ ((p - 1) / p)) *
          ((∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1 + p * α + p * γ₂) * |φ' r| ^ p) ^ (1 / p) *
            (∫ r in Ioi (0 : ℝ),
              r ^ ((n : ℝ) - 1 + p * α + p * γ₃) * |φ r| ^ p) ^ ((p - 1) / p)) := by ring
    _ = radialAngConst n k (p * α) *
          ((∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1 + p * α + p * γ₂) * |φ' r| ^ p) ^ (1 / p) *
            (∫ r in Ioi (0 : ℝ),
              r ^ ((n : ℝ) - 1 + p * α + p * γ₃) * |φ r| ^ p) ^ ((p - 1) / p)) := by
        rw [hω_comb]
    _ < radialAngConst n k (p * α) *
          (C * ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1 + p * α + p * γ₁) * |φ r| ^ p) :=
        mul_lt_mul_of_pos_left hlt hω
    _ = C * (radialAngConst n k (p * α) *
          ∫ r in Ioi (0 : ℝ), r ^ ((n : ℝ) - 1 + p * α + p * γ₁) * |φ r| ^ p) := by ring

end RadialReduction

/-! ### 2. Exact One-Dimensional Extremal Identity for `r ↦ exp (-p * r ^ s)` -/

section Extremal1D

/-- Super-polynomial decay bound `exp (-p * r ^ s) ≤ (k! / p ^ k) * r ^ (-k * s)` for `r > 0`,
`p > 0`, and any `k : ℕ`, valid for both `s > 0` (decay as `r → ∞`) and `s < 0` (decay as
`r → 0⁺`). -/
theorem exp_neg_rpow_decay_bound {p s r : ℝ} (hp : 0 < p) (hr : 0 < r) (k : ℕ) :
    Real.exp (-p * r ^ s) ≤ ((k.factorial : ℝ) / p ^ k) * r ^ (-(k : ℝ) * s) := by
  have hy : 0 < p * r ^ s := mul_pos hp (Real.rpow_pos_of_pos hr s)
  have h1 := Real.pow_div_factorial_le_exp (p * r ^ s) hy.le k
  have hpow : (p * r ^ s) ^ k = p ^ k * r ^ ((k : ℝ) * s) := by
    rw [mul_pow, ← Real.rpow_natCast (r ^ s) k, ← Real.rpow_mul hr.le, mul_comm s (k : ℝ)]
  have h2 : (p ^ k * r ^ ((k : ℝ) * s)) / (k.factorial : ℝ) ≤ Real.exp (p * r ^ s) := by
    rwa [hpow] at h1
  have hpos_l : 0 < (p ^ k * r ^ ((k : ℝ) * s)) / (k.factorial : ℝ) := by positivity
  have h3 := inv_anti₀ hpos_l h2
  rw [← Real.exp_neg, ← neg_mul] at h3
  have hrhs : ((p ^ k * r ^ ((k : ℝ) * s)) / (k.factorial : ℝ))⁻¹ =
      ((k.factorial : ℝ) / p ^ k) * r ^ (-(k : ℝ) * s) := by
    rw [inv_div, div_mul_eq_div_div, div_eq_mul_inv, ← Real.rpow_neg hr.le, neg_mul]
  exact h3.trans_eq hrhs

/-- `r ^ A * exp (-p * r ^ s) → 0` as `r → +∞` for `p > 0`, `s > 0`, and any `A : ℝ`. -/
private lemma tendsto_rpow_mul_exp_neg_rpow_atTop {p s A : ℝ} (hp : 0 < p) (hs : 0 < s) :
    Tendsto (fun r : ℝ ↦ r ^ A * Real.exp (-p * r ^ s)) atTop (𝓝 0) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((A + 1) / s)
  have hk_gt : A + 1 < (k : ℝ) * s := (div_lt_iff₀ hs).mp hk
  have hlim : Tendsto (fun r : ℝ ↦ ((k.factorial : ℝ) / p ^ k) * r ^ (-1 : ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop zero_lt_one).const_mul ((k.factorial : ℝ) / p ^ k)
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun r hr ↦ by positivity⟩) ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hdec := exp_neg_rpow_decay_bound (s := s) hp hr0 k
  calc r ^ A * Real.exp (-p * r ^ s)
      ≤ r ^ A * (((k.factorial : ℝ) / p ^ k) * r ^ (-(k : ℝ) * s)) :=
        mul_le_mul_of_nonneg_left hdec (Real.rpow_nonneg hr0.le A)
    _ = ((k.factorial : ℝ) / p ^ k) * (r ^ A * r ^ (-(k : ℝ) * s)) := by ring
    _ = ((k.factorial : ℝ) / p ^ k) * r ^ (A + -(k : ℝ) * s) := by rw [← Real.rpow_add hr0]
    _ ≤ ((k.factorial : ℝ) / p ^ k) * r ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hr (by linarith)) (by positivity)

/-- `r ^ A * exp (-p * r ^ s) → 0` as `r → 0⁺` for `p > 0`, `s < 0`, and any `A : ℝ`. -/
private lemma tendsto_rpow_mul_exp_neg_rpow_nhdsGT_zero_of_neg {p s A : ℝ}
    (hp : 0 < p) (hs : s < 0) :
    Tendsto (fun r : ℝ ↦ r ^ A * Real.exp (-p * r ^ s)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((1 - A) / (-s))
  have hk_gt : 1 - A < (k : ℝ) * (-s) := (div_lt_iff₀ (neg_pos.mpr hs)).mp hk
  have hlim : Tendsto (fun r : ℝ ↦ ((k.factorial : ℝ) / p ^ k) * r) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun r : ℝ ↦ r) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using hid.const_mul ((k.factorial : ℝ) / p ^ k)
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hr) A) (Real.exp_pos _).le
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    have hdec := exp_neg_rpow_decay_bound (s := s) hp hr.1 k
    calc r ^ A * Real.exp (-p * r ^ s)
        ≤ r ^ A * (((k.factorial : ℝ) / p ^ k) * r ^ (-(k : ℝ) * s)) :=
          mul_le_mul_of_nonneg_left hdec (Real.rpow_nonneg hr.1.le A)
      _ = ((k.factorial : ℝ) / p ^ k) * (r ^ A * r ^ (-(k : ℝ) * s)) := by ring
      _ = ((k.factorial : ℝ) / p ^ k) * r ^ (A + -(k : ℝ) * s) := by rw [← Real.rpow_add hr.1]
      _ ≤ ((k.factorial : ℝ) / p ^ k) * r ^ (1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2.le (by linarith)) (by positivity)
      _ = ((k.factorial : ℝ) / p ^ k) * r := by rw [Real.rpow_one]

/-- Integrability of `r ↦ r ^ (B - 1) * exp (-p * r ^ s)` on `(0, ∞)` whenever `p > 0` and
`0 < s * B` (covering both `s > 0, B > 0` and `s < 0, B < 0`). -/
theorem integrableOn_rpow_exp_neg_rpow {p s B : ℝ} (hp : 0 < p) (hsB : 0 < s * B) :
    IntegrableOn (fun r : ℝ ↦ r ^ (B - 1) * Real.exp (-p * r ^ s)) (Ioi 0) := by
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hsplit]
  have hmeas : Measurable (fun r : ℝ ↦ r ^ (B - 1) * Real.exp (-p * r ^ s)) :=
    (measurable_id.pow_const (B - 1)).mul ((measurable_const.mul (measurable_id.pow_const s)).exp)
  refine IntegrableOn.union ?_ ?_
  · rcases mul_pos_iff.mp hsB with ⟨hs, hB⟩ | ⟨hs, hB⟩
    · have hdom : IntegrableOn (fun r : ℝ ↦ r ^ (B - 1)) (Ioc 0 1) :=
        (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1) (by linarith)).1
      refine hdom.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.1.le _)
        (Real.exp_pos _).le)]
      have hexp : Real.exp (-p * r ^ s) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (Real.rpow_nonneg hr.1.le s)
      exact mul_le_of_le_one_right (Real.rpow_nonneg hr.1.le _) hexp
    · obtain ⟨k, hk⟩ := exists_nat_gt ((1 - B) / (-s))
      have hk_gt : 1 - B < (k : ℝ) * (-s) := (div_lt_iff₀ (neg_pos.mpr hs)).mp hk
      have hdom : IntegrableOn (fun _ : ℝ ↦ (k.factorial : ℝ) / p ^ k) (Ioc 0 1) :=
        integrableOn_const (by simp)
      refine hdom.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr.1.le _)
        (Real.exp_pos _).le)]
      have hdec := exp_neg_rpow_decay_bound (s := s) hp hr.1 k
      calc r ^ (B - 1) * Real.exp (-p * r ^ s)
          ≤ r ^ (B - 1) * (((k.factorial : ℝ) / p ^ k) * r ^ (-(k : ℝ) * s)) :=
            mul_le_mul_of_nonneg_left hdec (Real.rpow_nonneg hr.1.le _)
        _ = ((k.factorial : ℝ) / p ^ k) * r ^ (B - 1 + -(k : ℝ) * s) := by
            rw [← mul_assoc, mul_comm (r ^ (B - 1)), mul_assoc, ← Real.rpow_add hr.1]
        _ ≤ ((k.factorial : ℝ) / p ^ k) * r ^ (0 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_ge hr.1 hr.2 (by linarith)) (by positivity)
        _ = (k.factorial : ℝ) / p ^ k := by rw [Real.rpow_zero, mul_one]
  · rcases mul_pos_iff.mp hsB with ⟨hs, hB⟩ | ⟨hs, hB⟩
    · obtain ⟨k, hk⟩ := exists_nat_gt ((B + 1) / s)
      have hk_gt : B + 1 < (k : ℝ) * s := (div_lt_iff₀ hs).mp hk
      have hdom : IntegrableOn (fun r : ℝ ↦ ((k.factorial : ℝ) / p ^ k) * r ^ (-2 : ℝ)) (Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) zero_lt_one).const_mul _
      refine hdom.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := zero_lt_one.trans hr
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _)
        (Real.exp_pos _).le)]
      have hdec := exp_neg_rpow_decay_bound (s := s) hp hr0 k
      calc r ^ (B - 1) * Real.exp (-p * r ^ s)
          ≤ r ^ (B - 1) * (((k.factorial : ℝ) / p ^ k) * r ^ (-(k : ℝ) * s)) :=
            mul_le_mul_of_nonneg_left hdec (Real.rpow_nonneg hr0.le _)
        _ = ((k.factorial : ℝ) / p ^ k) * r ^ (B - 1 + -(k : ℝ) * s) := by
            rw [← mul_assoc, mul_comm (r ^ (B - 1)), mul_assoc, ← Real.rpow_add hr0]
        _ ≤ ((k.factorial : ℝ) / p ^ k) * r ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hr.le (by linarith)) (by positivity)
    · have hdom : IntegrableOn (fun r : ℝ ↦ r ^ (B - 1)) (Ioi 1) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
      refine hdom.mono' hmeas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := zero_lt_one.trans hr
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hr0.le _)
        (Real.exp_pos _).le)]
      have hexp : Real.exp (-p * r ^ s) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (Real.rpow_nonneg hr0.le s)
      exact mul_le_of_le_one_right (Real.rpow_nonneg hr0.le _) hexp

/-- Strict positivity of `∫ r in Ioi 0, r ^ (B - 1) * exp (-p * r ^ s)` whenever `p > 0` and
`0 < s * B`. -/
theorem setIntegral_rpow_exp_neg_rpow_pos {p s B : ℝ} (hp : 0 < p) (hsB : 0 < s * B) :
    0 < ∫ r in Ioi (0 : ℝ), r ^ (B - 1) * Real.exp (-p * r ^ s) := by
  have hint := integrableOn_rpow_exp_neg_rpow hp hsB
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi (0 : ℝ) ⊆ Function.support (fun r : ℝ ↦ r ^ (B - 1) * Real.exp (-p * r ^ s)) :=
      fun r hr ↦ mul_ne_zero (Real.rpow_pos_of_pos hr _).ne' (Real.exp_pos _).ne'
    have hinter : Function.support (fun r : ℝ ↦ r ^ (B - 1) * Real.exp (-p * r ^ s)) ∩ Ioi 0 =
        Ioi 0 := inter_eq_right.mpr hsub
    rw [hinter, Real.volume_Ioi]
    exact ENNReal.zero_lt_top
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact mul_nonneg (Real.rpow_nonneg (le_of_lt hr) _) (Real.exp_pos _).le
  · exact hint

/-- Exact integration-by-parts identity on `(0, ∞)` for `r ↦ r ^ A * exp (-p * r ^ s)`:
for `p > 0` and `0 < s * A` (covering both `s > 0, A > 0` and `s < 0, A < 0`),
`|s| * ∫ r^(A + s - 1) exp(-p r^s) = (|A| / p) * ∫ r^(A - 1) exp(-p r^s)`. -/
theorem setIntegral_rpow_exp_neg_rpow_ibp {p s A : ℝ} (hp : 0 < p) (hsA : 0 < s * A) :
    |s| * (∫ r in Ioi (0 : ℝ), r ^ (A + s - 1) * Real.exp (-p * r ^ s)) =
      (|A| / p) * (∫ r in Ioi (0 : ℝ), r ^ (A - 1) * Real.exp (-p * r ^ s)) := by
  have hsAs : 0 < s * (A + s) := by
    rcases mul_pos_iff.mp hsA with ⟨hs, hA⟩ | ⟨hs, hA⟩
    · exact mul_pos hs (add_pos hA hs)
    · exact mul_pos_of_neg_of_neg hs (add_neg hA hs)
  have hI1 : IntegrableOn (fun r : ℝ ↦ r ^ (A - 1) * Real.exp (-p * r ^ s)) (Ioi 0) :=
    integrableOn_rpow_exp_neg_rpow hp hsA
  have hI3 : IntegrableOn (fun r : ℝ ↦ r ^ (A + s - 1) * Real.exp (-p * r ^ s)) (Ioi 0) :=
    integrableOn_rpow_exp_neg_rpow hp hsAs
  let f : ℝ → ℝ := fun r ↦
    A * (r ^ (A - 1) * Real.exp (-p * r ^ s)) -
      (p * s) * (r ^ (A + s - 1) * Real.exp (-p * r ^ s))
  have hf_int : IntegrableOn f (Ioi 0) := (hI1.const_mul A).sub (hI3.const_mul (p * s))
  let F : ℝ → ℝ := fun r ↦ r ^ A * Real.exp (-p * r ^ s)
  have hderiv : ∀ r > 0, HasDerivAt F (f r) r := fun r hr ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ A) (A * r ^ (A - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-p * t ^ s))
        (Real.exp (-p * r ^ s) * (-p * (s * r ^ (s - 1)))) r := by
      have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ s) (s * r ^ (s - 1)) r :=
        Real.hasDerivAt_rpow_const (Or.inl hr.ne')
      exact (hrpow.const_mul (-p)).exp
    convert h1.mul h2 using 1
    have hpow : r ^ A * r ^ (s - 1) = r ^ (A + s - 1) := by
      rw [← Real.rpow_add hr]; congr 1; ring
    dsimp only [f]
    symm
    calc A * r ^ (A - 1) * Real.exp (-p * r ^ s) +
            r ^ A * (Real.exp (-p * r ^ s) * (-p * (s * r ^ (s - 1))))
        = A * (r ^ (A - 1) * Real.exp (-p * r ^ s)) -
            (p * s) * ((r ^ A * r ^ (s - 1)) * Real.exp (-p * r ^ s)) := by ring
      _ = A * (r ^ (A - 1) * Real.exp (-p * r ^ s)) -
            (p * s) * (r ^ (A + s - 1) * Real.exp (-p * r ^ s)) := by rw [hpow]
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    rcases mul_pos_iff.mp hsA with ⟨hs, hA⟩ | ⟨hs, _⟩
    · refine squeeze_zero'
        (eventually_nhdsWithin_of_forall fun r hr ↦
          mul_nonneg (Real.rpow_nonneg (le_of_lt hr) A) (Real.exp_pos _).le)
        (eventually_nhdsWithin_of_forall fun r hr ↦ by
          have hexp : Real.exp (-p * r ^ s) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le)
              (Real.rpow_nonneg (le_of_lt hr) s)
          exact mul_le_of_le_one_right (Real.rpow_nonneg (le_of_lt hr) A) hexp)
        ((Real.continuous_rpow_const hA.le).tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds
          |>.congr' (by filter_upwards with r; rfl) |> fun h ↦ by
          simpa [Real.zero_rpow hA.ne'] using h)
    · exact tendsto_rpow_mul_exp_neg_rpow_nhdsGT_zero_of_neg hp hs
  have hFinf : Tendsto F atTop (𝓝 0) := by
    rcases mul_pos_iff.mp hsA with ⟨hs, _⟩ | ⟨hs, hA⟩
    · exact tendsto_rpow_mul_exp_neg_rpow_atTop hp hs
    · refine squeeze_zero'
        (eventually_atTop.mpr ⟨1, fun r hr ↦
          mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hr) A) (Real.exp_pos _).le⟩)
        (eventually_atTop.mpr ⟨1, fun r hr ↦ by
          have hr0 : 0 < r := lt_of_lt_of_le zero_lt_one hr
          have hexp : Real.exp (-p * r ^ s) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le)
              (Real.rpow_nonneg hr0.le s)
          exact mul_le_of_le_one_right (Real.rpow_nonneg hr0.le A) hexp⟩)
        (by
          have hpos : 0 < -A := neg_pos.mpr hA
          simpa [neg_neg] using tendsto_rpow_neg_atTop hpos)
  have hftc_right : ∀ a > 0, ∫ r in Ioi a, f r = -F a := fun a ha ↦ by
    have hlim1 : Tendsto (fun b : ℝ ↦ ∫ r in a..b, f r) atTop (𝓝 (∫ r in Ioi a, f r)) :=
      intervalIntegral_tendsto_integral_Ioi a (hf_int.mono_set (Ioi_subset_Ioi ha.le)) tendsto_id
    have hlim2 : Tendsto (fun b : ℝ ↦ ∫ r in a..b, f r) atTop (𝓝 (0 - F a)) := by
      refine (hFinf.sub_const (F a)).congr' ?_
      filter_upwards [eventually_gt_atTop a] with b hb
      symm
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr ↦ hderiv r (lt_of_lt_of_le ha (by rw [uIcc_of_le hb.le] at hr; exact hr.1)))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).mpr
          (hf_int.mono_set fun r hr ↦ lt_of_lt_of_le ha hr.1.le))
    have heq := tendsto_nhds_unique hlim1 hlim2
    linarith
  have hftc_full : ∫ r in Ioi (0 : ℝ), f r = 0 := by
    have hlim1 : Tendsto (fun a : ℝ ↦ ∫ r in Ioi a, f r) (𝓝[>] 0)
        (𝓝 (∫ r in Ioi (0 : ℝ), f r)) := by
      have hind_eq : ∀ a > 0, ∫ r in Ioi a, f r =
          ∫ r in Ioi (0 : ℝ), (Ioi a).indicator f r := fun a ha ↦ by
        rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi ha.le)]
      have hdom_lim : Tendsto (fun a : ℝ ↦ ∫ r in Ioi (0 : ℝ), (Ioi a).indicator f r) (𝓝[>] 0)
          (𝓝 (∫ r in Ioi (0 : ℝ), f r)) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun r ↦ ‖f r‖)
          (Eventually.of_forall fun a ↦ hf_int.aestronglyMeasurable.indicator measurableSet_Ioi)
          (Eventually.of_forall fun a ↦
            Filter.Eventually.of_forall fun r ↦ norm_indicator_le_norm_self f r)
          hf_int.norm ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hr] with a ha
        exact (Set.indicator_of_mem ha.2 f).symm
      refine hdom_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact (hind_eq a ha).symm
    have hlim2 : Tendsto (fun a : ℝ ↦ ∫ r in Ioi a, f r) (𝓝[>] 0) (𝓝 0) := by
      refine (hF0.neg.congr' ?_).trans (by simp)
      filter_upwards [self_mem_nhdsWithin] with a ha
      exact (hftc_right a ha).symm
    exact tendsto_nhds_unique hlim1 hlim2
  have hsub_eq : A * (∫ r in Ioi (0 : ℝ), r ^ (A - 1) * Real.exp (-p * r ^ s)) -
      (p * s) * (∫ r in Ioi (0 : ℝ), r ^ (A + s - 1) * Real.exp (-p * r ^ s)) = 0 := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hI1.const_mul A) (hI3.const_mul (p * s))]
    exact hftc_full
  have hrel : (p * s) * (∫ r in Ioi (0 : ℝ), r ^ (A + s - 1) * Real.exp (-p * r ^ s)) =
      A * (∫ r in Ioi (0 : ℝ), r ^ (A - 1) * Real.exp (-p * r ^ s)) := by linarith
  rcases mul_pos_iff.mp hsA with ⟨hs, hA⟩ | ⟨hs, hA⟩
  · rw [abs_of_pos hs, abs_of_pos hA, div_mul_eq_mul_div, eq_div_iff hp.ne']
    linarith [hrel]
  · rw [abs_of_neg hs, abs_of_neg hA, div_mul_eq_mul_div, eq_div_iff hp.ne']
    linarith [hrel]

end Extremal1D

/-! ### 3. One-Dimensional Smooth Radial Approximations -/

section SmoothRadialApprox

/-- Cutoff at infinity for `s > 0`: for `p > 1`, `s > 0`, `E₁ > 0`, `E₃ = E₁ + s`,
`E₂ + p * s = E₃`, and `E₁ / p < C`, there exists `R ≥ 2` such that the truncated exponential
profile `φ r = exp (-r ^ s) * dyadicCutoff (r / R)` satisfies the strict 1D ratio inequality
`I₂ ^ (1 / p) * I₃ ^ ((p - 1) / p) < C * I₁` with `0 < I₁`. -/
theorem ckn_1d_cutoff_at_infinity_pos {p s E₁ E₂ E₃ C : ℝ}
    (hp : 1 < p) (hs : 0 < s) (hE₁ : 0 < E₁) (hE₃ : E₃ = E₁ + s) (hE₂ : E₂ + p * s = E₃)
    (hC : E₁ / p < C) :
    ∃ R : ℝ, 2 ≤ R ∧
      let φ : ℝ → ℝ := fun r ↦ Real.exp (-r ^ s) * Real.dyadicCutoff (r / R)
      let φ' : ℝ → ℝ := fun r ↦
        -s * r ^ (s - 1) * Real.exp (-r ^ s) * Real.dyadicCutoff (r / R) +
          Real.exp (-r ^ s) * (deriv Real.dyadicCutoff (r / R) / R)
      IntegrableOn (fun r : ℝ ↦ r ^ (E₁ - 1) * |φ r| ^ p) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ r ^ (E₂ + p - 1) * |φ' r| ^ p) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ r ^ (E₃ - 1) * |φ r| ^ p) (Ioi 0) ∧
      0 < (∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |φ r| ^ p) ∧
      (∫ r in Ioi (0 : ℝ), r ^ (E₂ + p - 1) * |φ' r| ^ p) ^ (1 / p) *
        (∫ r in Ioi (0 : ℝ), r ^ (E₃ - 1) * |φ r| ^ p) ^ ((p - 1) / p) <
        C * (∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |φ r| ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hE₃_pos : 0 < E₃ := by linarith
  have hI1_int : IntegrableOn (fun r : ℝ ↦ r ^ (E₁ - 1) * Real.exp (-p * r ^ s)) (Ioi 0) :=
    integrableOn_rpow_exp_neg_rpow hp0 (mul_pos hs hE₁)
  have hI3_int : IntegrableOn (fun r : ℝ ↦ r ^ (E₃ - 1) * Real.exp (-p * r ^ s)) (Ioi 0) :=
    integrableOn_rpow_exp_neg_rpow hp0 (mul_pos hs hE₃_pos)
  set I₁ : ℝ := ∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * Real.exp (-p * r ^ s)
  set I₃ : ℝ := ∫ r in Ioi (0 : ℝ), r ^ (E₃ - 1) * Real.exp (-p * r ^ s)
  have hI1_pos : 0 < I₁ := setIntegral_rpow_exp_neg_rpow_pos hp0 (mul_pos hs hE₁)
  have hI3_pos : 0 < I₃ := setIntegral_rpow_exp_neg_rpow_pos hp0 (mul_pos hs hE₃_pos)
  have hibp : s * I₃ = (E₁ / p) * I₁ := by
    have h := setIntegral_rpow_exp_neg_rpow_ibp (p := p) (s := s) (A := E₁) hp0 (mul_pos hs hE₁)
    rw [abs_of_pos hs, abs_of_pos hE₁, ← hE₃] at h
    exact h
  obtain ⟨M, hM0, hM⟩ := Real.exists_abs_deriv_dyadicCutoff_le
  let φ : ℝ → ℝ → ℝ := fun R r ↦ Real.exp (-r ^ s) * Real.dyadicCutoff (r / R)
  let φ' : ℝ → ℝ → ℝ := fun R r ↦
    -s * r ^ (s - 1) * Real.exp (-r ^ s) * Real.dyadicCutoff (r / R) +
      Real.exp (-r ^ s) * (deriv Real.dyadicCutoff (r / R) / R)
  have hφ_abs_rpow : ∀ (R r : ℝ), |φ R r| ^ p =
      Real.exp (-p * r ^ s) * Real.dyadicCutoff (r / R) ^ p := fun R r ↦ by
    dsimp only [φ]
    rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.dyadicCutoff_nonneg _)),
      Real.mul_rpow (Real.exp_pos _).le (Real.dyadicCutoff_nonneg _),
      ← Real.exp_mul, show -r ^ s * p = -p * r ^ s by ring]
  have hlim_body : ∀ {B : ℝ} (hB : 0 < B),
      (∀ R ≥ 2, IntegrableOn (fun r : ℝ ↦ r ^ (B - 1) * |φ R r| ^ p) (Ioi 0)) ∧
      Tendsto (fun R : ℝ ↦ ∫ r in Ioi (0 : ℝ), r ^ (B - 1) * |φ R r| ^ p)
        atTop (𝓝 (∫ r in Ioi (0 : ℝ), r ^ (B - 1) * Real.exp (-p * r ^ s))) := by
    intro B hB
    have hdom := integrableOn_rpow_exp_neg_rpow hp0 (mul_pos hs hB)
    have hmeas : ∀ R : ℝ, AEStronglyMeasurable
        (fun r : ℝ ↦ r ^ (B - 1) * |φ R r| ^ p) (volume.restrict (Ioi 0)) := fun R ↦
      ((measurable_id.pow_const (B - 1)).mul
        ((continuous_abs.measurable.comp (((measurable_id.pow_const s).neg.exp).mul
          (Real.continuous_dyadicCutoff.measurable.comp
            (measurable_id.div_const R)))).pow_const p)).aestronglyMeasurable
    have hbd : ∀ R : ℝ, ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0),
        ‖r ^ (B - 1) * |φ R r| ^ p‖ ≤ r ^ (B - 1) * Real.exp (-p * r ^ s) := fun R ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      have hcut_nn : 0 ≤ Real.dyadicCutoff (r / R) := Real.dyadicCutoff_nonneg _
      rw [hφ_abs_rpow, Real.norm_eq_abs, abs_of_nonneg (by positivity), ← mul_assoc]
      have hcut : Real.dyadicCutoff (r / R) ^ p ≤ 1 := by
        simpa using Real.rpow_le_rpow hcut_nn (Real.dyadicCutoff_le_one _) hp0.le
      exact mul_le_of_le_one_right (by positivity) hcut
    refine ⟨fun R _ ↦ hdom.mono' (hmeas R) (hbd R), ?_⟩
    refine tendsto_integral_filter_of_dominated_convergence
      (fun r : ℝ ↦ r ^ (B - 1) * Real.exp (-p * r ^ s))
      (Eventually.of_forall hmeas) (Eventually.of_forall hbd) hdom ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max r 1)] with R hR
    have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_right r 1).trans hR)
    have hdiv : r / R ≤ 1 := (div_le_one hR0).mpr ((le_max_left r 1).trans hR)
    rw [hφ_abs_rpow, Real.dyadicCutoff_eq_one_of_le hdiv, Real.one_rpow, mul_one]
  obtain ⟨hI1_R, hlim1⟩ := hlim_body hE₁
  obtain ⟨hI3_R, hlim3⟩ := hlim_body hE₃_pos
  have htail_int : IntegrableOn (fun r : ℝ ↦ r ^ (E₂ + p - 1) * Real.exp (-p * r ^ s)) (Ioi 1) := by
    obtain ⟨k, hk⟩ := exists_nat_gt ((E₂ + p + 1) / s)
    have hk_gt : E₂ + p + 1 < (k : ℝ) * s := (div_lt_iff₀ hs).mp hk
    have hdom : IntegrableOn (fun r : ℝ ↦ ((k.factorial : ℝ) / p ^ k) * r ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) zero_lt_one).const_mul _
    refine hdom.mono' (Measurable.aestronglyMeasurable <|
      (measurable_id.pow_const _).mul ((measurable_const.mul (measurable_id.pow_const s)).exp)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := zero_lt_one.trans hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hdec := exp_neg_rpow_decay_bound (s := s) hp0 hr0 k
    calc r ^ (E₂ + p - 1) * Real.exp (-p * r ^ s)
        ≤ r ^ (E₂ + p - 1) * (((k.factorial : ℝ) / p ^ k) * r ^ (-(k : ℝ) * s)) :=
          mul_le_mul_of_nonneg_left hdec (Real.rpow_nonneg hr0.le _)
      _ = ((k.factorial : ℝ) / p ^ k) * r ^ (E₂ + p - 1 + -(k : ℝ) * s) := by
          rw [← mul_assoc, mul_comm (r ^ (E₂ + p - 1)), mul_assoc, ← Real.rpow_add hr0]
      _ ≤ ((k.factorial : ℝ) / p ^ k) * r ^ (-2 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hr.le (by linarith)) (by positivity)
  let dom2 : ℝ → ℝ := fun r ↦
    2 ^ p * (s ^ p * (r ^ (E₃ - 1) * Real.exp (-p * r ^ s)) +
      (Ioi (1 : ℝ)).indicator (fun t ↦ M ^ p * (t ^ (E₂ + p - 1) * Real.exp (-p * t ^ s))) r)
  have hdom2_int : IntegrableOn dom2 (Ioi 0) := by
    have hind : IntegrableOn
        ((Ioi (1 : ℝ)).indicator (fun t ↦ M ^ p * (t ^ (E₂ + p - 1) * Real.exp (-p * t ^ s))))
        (Ioi 0) := by
      rw [integrableOn_indicator_iff
          (measurableSet_Ioi : MeasurableSet (Ioi (1 : ℝ))).nullMeasurableSet,
        inter_eq_left.mpr (Ioi_subset_Ioi zero_le_one)]
      exact htail_int.const_mul (M ^ p)
    exact ((hI3_int.const_mul (s ^ p)).add hind).const_mul (2 ^ p)
  have hmeas2 : ∀ R : ℝ, AEStronglyMeasurable
      (fun r : ℝ ↦ r ^ (E₂ + p - 1) * |φ' R r| ^ p) (volume.restrict (Ioi 0)) := fun R ↦ by
    have h1 : Measurable (fun r : ℝ ↦
        -s * r ^ (s - 1) * Real.exp (-r ^ s) * Real.dyadicCutoff (r / R)) :=
      (((measurable_const.mul (measurable_id.pow_const (s - 1))).mul
        ((measurable_id.pow_const s).neg.exp)).mul
        (Real.continuous_dyadicCutoff.measurable.comp (measurable_id.div_const R)))
    have h2 : Measurable (fun r : ℝ ↦
        Real.exp (-r ^ s) * (deriv Real.dyadicCutoff (r / R) / R)) :=
      ((measurable_id.pow_const s).neg.exp).mul
        (((measurable_deriv Real.dyadicCutoff).comp (measurable_id.div_const R)).div_const R)
    exact ((measurable_id.pow_const _).mul
      ((continuous_abs.measurable.comp (h1.add h2)).pow_const p)).aestronglyMeasurable
  have hbd2 : ∀ R ≥ (2 : ℝ), ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0),
      ‖r ^ (E₂ + p - 1) * |φ' R r| ^ p‖ ≤ dom2 r := fun R hR ↦ by
    have hR0 : 0 < R := by linarith
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have htri : |φ' R r| ≤
        s * r ^ (s - 1) * Real.exp (-r ^ s) +
          (Ioi (1 : ℝ)).indicator (fun t ↦ M * Real.exp (-t ^ s)) r := by
      dsimp only [φ']
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hs,
          abs_of_pos (Real.rpow_pos_of_pos hr0 _), abs_of_pos (Real.exp_pos _),
          abs_of_nonneg (Real.dyadicCutoff_nonneg _)]
        exact mul_le_of_le_one_right (by positivity) (Real.dyadicCutoff_le_one _)
      · rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hR0]
        by_cases hr1 : 1 < r
        · rw [Set.indicator_of_mem hr1]
          have hdiv_le : |deriv Real.dyadicCutoff (r / R)| / R ≤ M := by
            have h1 : |deriv Real.dyadicCutoff (r / R)| / R ≤ M / R :=
              div_le_div_of_nonneg_right (hM _) hR0.le
            exact h1.trans (div_le_self hM0 (by linarith))
          calc Real.exp (-r ^ s) * (|deriv Real.dyadicCutoff (r / R)| / R)
              ≤ Real.exp (-r ^ s) * M := mul_le_mul_of_nonneg_left hdiv_le (Real.exp_pos _).le
            _ = M * Real.exp (-r ^ s) := mul_comm _ _
        · have hle : r / R ≤ 1 := (div_le_one hR0).mpr (by linarith)
          rw [Real.deriv_dyadicCutoff_eq_zero_of_le_one hle, abs_zero, zero_div, mul_zero]
          exact Set.indicator_nonneg (fun _ _ ↦ by positivity) r
    have hpow := (Real.rpow_le_rpow (abs_nonneg _) htri hp0.le).trans
      (add_rpow_le_two_rpow_mul hp0 (by positivity)
        (Set.indicator_nonneg (fun _ _ ↦ by positivity) r))
    have hterm1 : r ^ (E₂ + p - 1) * (s * r ^ (s - 1) * Real.exp (-r ^ s)) ^ p =
        s ^ p * (r ^ (E₃ - 1) * Real.exp (-p * r ^ s)) := by
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,
        Real.mul_rpow hs.le (Real.rpow_nonneg hr0.le _),
        ← Real.rpow_mul hr0.le, ← Real.exp_mul, show -r ^ s * p = -p * r ^ s by ring]
      have hexp : r ^ (E₂ + p - 1) * r ^ ((s - 1) * p) = r ^ (E₃ - 1) := by
        rw [← Real.rpow_add hr0]; congr 1; linarith
      calc r ^ (E₂ + p - 1) * (s ^ p * r ^ ((s - 1) * p) * Real.exp (-p * r ^ s))
          = s ^ p * ((r ^ (E₂ + p - 1) * r ^ ((s - 1) * p)) * Real.exp (-p * r ^ s)) := by ring
        _ = s ^ p * (r ^ (E₃ - 1) * Real.exp (-p * r ^ s)) := by rw [hexp]
    have hterm2 : r ^ (E₂ + p - 1) *
          ((Ioi (1 : ℝ)).indicator (fun t ↦ M * Real.exp (-t ^ s)) r) ^ p =
        (Ioi (1 : ℝ)).indicator
          (fun t ↦ M ^ p * (t ^ (E₂ + p - 1) * Real.exp (-p * t ^ s))) r := by
      by_cases hr1 : 1 < r
      · rw [Set.indicator_of_mem hr1, Set.indicator_of_mem hr1,
          Real.mul_rpow hM0 (Real.exp_pos _).le, ← Real.exp_mul,
          show -r ^ s * p = -p * r ^ s by ring]
        ring
      · rw [Set.indicator_of_notMem hr1, Set.indicator_of_notMem hr1,
          Real.zero_rpow hp0.ne', mul_zero]
    dsimp only [dom2]
    calc r ^ (E₂ + p - 1) * |φ' R r| ^ p
        ≤ r ^ (E₂ + p - 1) * (2 ^ p * ((s * r ^ (s - 1) * Real.exp (-r ^ s)) ^ p +
            ((Ioi (1 : ℝ)).indicator (fun t ↦ M * Real.exp (-t ^ s)) r) ^ p)) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hr0.le _)
      _ = 2 ^ p * (r ^ (E₂ + p - 1) * (s * r ^ (s - 1) * Real.exp (-r ^ s)) ^ p +
            r ^ (E₂ + p - 1) *
              ((Ioi (1 : ℝ)).indicator (fun t ↦ M * Real.exp (-t ^ s)) r) ^ p) := by ring
      _ = 2 ^ p * (s ^ p * (r ^ (E₃ - 1) * Real.exp (-p * r ^ s)) +
            (Ioi (1 : ℝ)).indicator
              (fun t ↦ M ^ p * (t ^ (E₂ + p - 1) * Real.exp (-p * t ^ s))) r) := by
          rw [hterm1, hterm2]
  have hI2_R : ∀ R ≥ (2 : ℝ),
      IntegrableOn (fun r : ℝ ↦ r ^ (E₂ + p - 1) * |φ' R r| ^ p) (Ioi 0) :=
    fun R hR ↦ hdom2_int.mono' (hmeas2 R) (hbd2 R hR)
  have hlim2 : Tendsto (fun R : ℝ ↦ ∫ r in Ioi (0 : ℝ), r ^ (E₂ + p - 1) * |φ' R r| ^ p)
      atTop (𝓝 (s ^ p * I₃)) := by
    rw [show s ^ p * I₃ = ∫ r in Ioi (0 : ℝ), s ^ p * (r ^ (E₃ - 1) * Real.exp (-p * r ^ s)) from
      (integral_const_mul (s ^ p) _).symm]
    refine tendsto_integral_filter_of_dominated_convergence dom2
      (Eventually.of_forall hmeas2) (eventually_ge_atTop (2 : ℝ) |>.mono hbd2) hdom2_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max r 2)] with R hR
    have hR0 : 0 < R := by linarith [le_max_right r 2]
    have hdiv : r / R ≤ 1 := (div_le_one hR0).mpr ((le_max_left r 2).trans hR)
    dsimp only [φ']
    rw [Real.dyadicCutoff_eq_one_of_le hdiv, Real.deriv_dyadicCutoff_eq_zero_of_le_one hdiv,
      zero_div, mul_zero, add_zero, mul_one, abs_mul, abs_mul, abs_neg, abs_of_pos hs,
      abs_of_pos (Real.rpow_pos_of_pos hr0 _), abs_of_pos (Real.exp_pos _),
      Real.mul_rpow (by positivity) (Real.exp_pos _).le,
      Real.mul_rpow hs.le (Real.rpow_nonneg hr0.le _),
      ← Real.rpow_mul hr0.le, ← Real.exp_mul, show -r ^ s * p = -p * r ^ s by ring]
    have hexp : r ^ (E₂ + p - 1) * r ^ ((s - 1) * p) = r ^ (E₃ - 1) := by
      rw [← Real.rpow_add hr0]; congr 1; linarith
    calc s ^ p * (r ^ (E₃ - 1) * Real.exp (-p * r ^ s))
        = s ^ p * ((r ^ (E₂ + p - 1) * r ^ ((s - 1) * p)) * Real.exp (-p * r ^ s)) := by rw [hexp]
      _ = r ^ (E₂ + p - 1) * (s ^ p * r ^ ((s - 1) * p) * Real.exp (-p * r ^ s)) := by ring
  have hprod_lim : Tendsto
      (fun R : ℝ ↦
        (∫ r in Ioi (0 : ℝ), r ^ (E₂ + p - 1) * |φ' R r| ^ p) ^ (1 / p) *
          (∫ r in Ioi (0 : ℝ), r ^ (E₃ - 1) * |φ R r| ^ p) ^ ((p - 1) / p))
      atTop (𝓝 ((E₁ / p) * I₁)) := by
    have hval : (s ^ p * I₃) ^ (1 / p) * I₃ ^ ((p - 1) / p) = (E₁ / p) * I₁ := by
      rw [Real.mul_rpow (by positivity) hI3_pos.le, ← Real.rpow_mul hs.le,
        mul_one_div_cancel hp0.ne', Real.rpow_one, mul_assoc, ← Real.rpow_add hI3_pos,
        show (1 : ℝ) / p + (p - 1) / p = 1 by field_simp [hp0.ne']; ring, Real.rpow_one]
      exact hibp
    rw [← hval]
    exact (hlim2.rpow_const (Or.inr (by positivity))).mul
      (hlim3.rpow_const (Or.inr (by positivity)))
  have hstrict : (E₁ / p) * I₁ < C * I₁ := mul_lt_mul_of_pos_right hC hI1_pos
  have hev_pos : ∀ᶠ R : ℝ in atTop, 0 < ∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |φ R r| ^ p :=
    hlim1.eventually (lt_mem_nhds hI1_pos)
  have hev_lt : ∀ᶠ R : ℝ in atTop,
      (∫ r in Ioi (0 : ℝ), r ^ (E₂ + p - 1) * |φ' R r| ^ p) ^ (1 / p) *
        (∫ r in Ioi (0 : ℝ), r ^ (E₃ - 1) * |φ R r| ^ p) ^ ((p - 1) / p) <
        C * (∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |φ R r| ^ p) := by
    have hd := ((hlim1.const_mul C).sub hprod_lim).eventually (lt_mem_nhds (sub_pos.mpr hstrict))
    filter_upwards [hd] with R hR
    exact sub_pos.mp hR
  have hev : ∀ᶠ R : ℝ in atTop, 2 ≤ R ∧
      0 < (∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |φ R r| ^ p) ∧
      (∫ r in Ioi (0 : ℝ), r ^ (E₂ + p - 1) * |φ' R r| ^ p) ^ (1 / p) *
        (∫ r in Ioi (0 : ℝ), r ^ (E₃ - 1) * |φ R r| ^ p) ^ ((p - 1) / p) <
        C * (∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |φ R r| ^ p) := by
    filter_upwards [eventually_ge_atTop (2 : ℝ), hev_pos, hev_lt] with R h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨R, hR2, hposR, hltR⟩ := hev.exists
  exact ⟨R, hR2, hI1_R R hR2, hI2_R R hR2, hI3_R R hR2, hposR, hltR⟩

/-- Origin smoothing in the positive-exponent regime (`s > 0`, `E₂ + p > 0`): given a fixed cutoff
radius `R ≥ 2` where `φ_R(r) = exp(-r^s) * dyadicCutoff(r/R)` already strictly beats `C`, replacing
`r^s` by `(r^2 + δ^2)^(s/2)` and letting `δ → 0⁺` produces a globally `C¹` compactly supported
radial profile `u x = exp(-(‖x‖^2 + δ^2)^(s/2)) * dyadicCutoff(‖x‖/R)` strictly beating `C`. -/
private lemma ckn_1d_smooth_origin_thm13 {n : ℕ} {p s E₁ E₂ E₃ C R : ℝ}
    (hp : 1 < p) (hs : 0 < s) (hE₁ : 0 < E₁) (hE₂p : 0 < E₂ + p) (hE₃ : E₃ = E₁ + s)
    (hE₂ : E₂ + p * s = E₃) (hR2 : 2 ≤ R)
    (hltR :
      let φ : ℝ → ℝ := fun r ↦ Real.exp (-r ^ s) * Real.dyadicCutoff (r / R)
      let φ' : ℝ → ℝ := fun r ↦
        -s * r ^ (s - 1) * Real.exp (-r ^ s) * Real.dyadicCutoff (r / R) +
          Real.exp (-r ^ s) * (deriv Real.dyadicCutoff (r / R) / R)
      0 < (∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |φ r| ^ p) ∧
      (∫ r in Ioi (0 : ℝ), r ^ (E₂ + p - 1) * |φ' r| ^ p) ^ (1 / p) *
        (∫ r in Ioi (0 : ℝ), r ^ (E₃ - 1) * |φ r| ^ p) ^ ((p - 1) / p) <
        C * (∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |φ r| ^ p)) :
    ∃ (φ φ' : ℝ → ℝ),
      ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ φ ‖x‖) ∧
      HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦ φ ‖x‖) ∧
      Measurable φ ∧ Measurable φ' ∧
      (∀ r > 0, HasDerivAt φ (φ' r) r) ∧
      IntegrableOn (fun r : ℝ ↦ r ^ (E₁ - 1) * |φ r| ^ p) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ r ^ (E₂ + p - 1) * |φ' r| ^ p) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ ↦ r ^ (E₃ - 1) * |φ r| ^ p) (Ioi 0) ∧
      0 < (∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |φ r| ^ p) ∧
      (∫ r in Ioi (0 : ℝ), r ^ (E₂ + p - 1) * |φ' r| ^ p) ^ (1 / p) *
        (∫ r in Ioi (0 : ℝ), r ^ (E₃ - 1) * |φ r| ^ p) ^ ((p - 1) / p) <
        C * (∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |φ r| ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hR0 : 0 < R := by linarith
  have hE₃_pos : 0 < E₃ := by linarith
  obtain ⟨M, hM0, hM⟩ := Real.exists_abs_deriv_dyadicCutoff_le
  let φ0 : ℝ → ℝ := fun r ↦ Real.exp (-r ^ s) * Real.dyadicCutoff (r / R)
  let φ0' : ℝ → ℝ := fun r ↦
    -s * r ^ (s - 1) * Real.exp (-r ^ s) * Real.dyadicCutoff (r / R) +
      Real.exp (-r ^ s) * (deriv Real.dyadicCutoff (r / R) / R)
  let φδ : ℝ → ℝ → ℝ := fun δ r ↦
    Real.exp (-(r ^ 2 + δ ^ 2) ^ (s / 2)) * Real.dyadicCutoff (r / R)
  let φδ' : ℝ → ℝ → ℝ := fun δ r ↦
    -s * r * (r ^ 2 + δ ^ 2) ^ (s / 2 - 1) * Real.exp (-(r ^ 2 + δ ^ 2) ^ (s / 2)) *
        Real.dyadicCutoff (r / R) +
      Real.exp (-(r ^ 2 + δ ^ 2) ^ (s / 2)) * (deriv Real.dyadicCutoff (r / R) / R)
  have hcont_radial : ∀ δ > 0,
      ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ φδ δ ‖x‖) ∧
      HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦ φδ δ ‖x‖) := fun δ hδ ↦ by
    have h1 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-((‖x‖ ^ 2 + δ ^ 2) ^ (s / 2)))) := by
      have hsq : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2 + δ ^ 2) :=
        (contDiff_id.norm_sq ℝ).add contDiff_const
      have hpow : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦
          (‖x‖ ^ 2 + δ ^ 2) ^ (s / 2)) :=
        hsq.rpow_const_of_ne fun x ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hδ)).ne'
      exact hpow.neg.exp
    have h2 : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦
        Real.dyadicCutoff (‖x‖ / R)) := by
      refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
      by_cases hx : x = 0
      · subst hx
        have hev : (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.dyadicCutoff (‖y‖ / R)) =ᶠ[𝓝 0]
            fun _ ↦ (1 : ℝ) := by
          filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin n)) hR0] with y hy
          rw [Metric.mem_ball, dist_zero_right] at hy
          exact Real.dyadicCutoff_eq_one_of_le ((div_le_one hR0).mpr hy.le)
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · exact (Real.contDiff_dyadicCutoff (n := 1)).contDiffAt.comp x
          ((contDiffAt_id.norm ℝ hx).div_const R)
    refine ⟨h1.mul h2, ?_⟩
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
      fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    have hge : 2 ≤ ‖x‖ / R := (le_div_iff₀ hR0).mpr (by linarith [not_le.mp hgt])
    exact hx (by dsimp only [φδ]; rw [Real.dyadicCutoff_eq_zero_of_le hge, mul_zero])
  have hderiv_δ : ∀ δ > 0, ∀ r > 0, HasDerivAt (φδ δ) (φδ' δ r) r := fun δ hδ r hr ↦ by
    have hpos : 0 < r ^ 2 + δ ^ 2 := by positivity
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + δ ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).add_const (δ ^ 2)
    have hpow : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + δ ^ 2) ^ (s / 2))
        ((s / 2) * (r ^ 2 + δ ^ 2) ^ (s / 2 - 1) * (2 * r)) r := by
      convert hsq.rpow_const (p := s / 2) (Or.inl hpos.ne') using 1
      ring
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-((t ^ 2 + δ ^ 2) ^ (s / 2))))
        (Real.exp (-((r ^ 2 + δ ^ 2) ^ (s / 2))) *
          (-((s / 2) * (r ^ 2 + δ ^ 2) ^ (s / 2 - 1) * (2 * r)))) r :=
      hpow.neg.exp
    have hcut : HasDerivAt (fun t : ℝ ↦ Real.dyadicCutoff (t / R))
        (deriv Real.dyadicCutoff (r / R) * (1 / R)) r := by
      have hd :=
        ((Real.contDiff_dyadicCutoff (n := 1)).differentiable one_ne_zero (r / R)).hasDerivAt
      have hdiv : HasDerivAt (fun t : ℝ ↦ t / R) (1 / R) r := (hasDerivAt_id r).div_const R
      exact HasDerivAt.comp (h₂ := Real.dyadicCutoff) (h := fun t : ℝ ↦ t / R) r hd hdiv
    convert hexp.mul hcut using 1
    dsimp only [φδ']
    ring
  have hmeas_δ : ∀ δ : ℝ, Measurable (φδ δ) ∧ Measurable (φδ' δ) := fun δ ↦ by
    refine ⟨(((measurable_id.pow_const 2).add measurable_const).pow_const (s / 2)).neg.exp.mul
      (Real.continuous_dyadicCutoff.measurable.comp (measurable_id.div_const R)), ?_⟩
    have h1 : Measurable (fun r : ℝ ↦
        -s * r * (r ^ 2 + δ ^ 2) ^ (s / 2 - 1) * Real.exp (-(r ^ 2 + δ ^ 2) ^ (s / 2)) *
          Real.dyadicCutoff (r / R)) :=
      (((((measurable_const.mul measurable_id).mul
        (((measurable_id.pow_const 2).add measurable_const).pow_const (s / 2 - 1))).mul
        (((measurable_id.pow_const 2).add measurable_const).pow_const (s / 2)).neg.exp).mul
        (Real.continuous_dyadicCutoff.measurable.comp (measurable_id.div_const R))))
    have h2 : Measurable (fun r : ℝ ↦
        Real.exp (-(r ^ 2 + δ ^ 2) ^ (s / 2)) * (deriv Real.dyadicCutoff (r / R) / R)) :=
      ((((measurable_id.pow_const 2).add measurable_const).pow_const (s / 2)).neg.exp).mul
        (((measurable_deriv Real.dyadicCutoff).comp (measurable_id.div_const R)).div_const R)
    exact h1.add h2
  have hlim_body : ∀ {B : ℝ} (hB : 0 < B),
      (∀ δ > 0, IntegrableOn (fun r : ℝ ↦ r ^ (B - 1) * |φδ δ r| ^ p) (Ioi 0)) ∧
      Tendsto (fun δ : ℝ ↦ ∫ r in Ioi (0 : ℝ), r ^ (B - 1) * |φδ δ r| ^ p)
        (𝓝[>] 0) (𝓝 (∫ r in Ioi (0 : ℝ), r ^ (B - 1) * |φ0 r| ^ p)) := by
    intro B hB
    let domB : ℝ → ℝ := (Ioc (0 : ℝ) (2 * R)).indicator (fun r : ℝ ↦ r ^ (B - 1))
    have hdomB_int : IntegrableOn domB (Ioi 0) := by
      dsimp only [domB]
      rw [integrableOn_indicator_iff
          (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) (2 * R))).nullMeasurableSet,
        inter_eq_left.mpr Ioc_subset_Ioi_self]
      exact (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 2 * R) (by linarith)).1
    have hmeasB : ∀ δ : ℝ, AEStronglyMeasurable
        (fun r : ℝ ↦ r ^ (B - 1) * |φδ δ r| ^ p) (volume.restrict (Ioi 0)) := fun δ ↦
      ((measurable_id.pow_const (B - 1)).mul
        ((continuous_abs.measurable.comp (hmeas_δ δ).1).pow_const p)).aestronglyMeasurable
    have hbdB : ∀ δ : ℝ, ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0),
        ‖r ^ (B - 1) * |φδ δ r| ^ p‖ ≤ domB r := fun δ ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      dsimp only [domB]
      by_cases h2R : r ≤ 2 * R
      · rw [Set.indicator_of_mem (show r ∈ Ioc (0 : ℝ) (2 * R) from ⟨hr0, h2R⟩)]
        have hφ_le : |φδ δ r| ≤ 1 := by
          dsimp only [φδ]
          rw [abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.dyadicCutoff_nonneg _))]
          have hexp : Real.exp (-((r ^ 2 + δ ^ 2) ^ (s / 2))) ≤ 1 := by
            rw [Real.exp_le_one_iff]; exact neg_nonpos.mpr (Real.rpow_nonneg (by positivity) _)
          calc Real.exp (-((r ^ 2 + δ ^ 2) ^ (s / 2))) * Real.dyadicCutoff (r / R)
              ≤ 1 * 1 := mul_le_mul hexp (Real.dyadicCutoff_le_one _)
                (Real.dyadicCutoff_nonneg _) zero_le_one
            _ = 1 := one_mul 1
        have hpow : |φδ δ r| ^ p ≤ 1 := by
          simpa using Real.rpow_le_rpow (abs_nonneg _) hφ_le hp0.le
        exact mul_le_of_le_one_right (Real.rpow_nonneg hr0.le _) hpow
      · rw [Set.indicator_of_notMem (show r ∉ Ioc (0 : ℝ) (2 * R) from fun h ↦ h2R h.2)]
        have hge : 2 ≤ r / R := (le_div_iff₀ hR0).mpr (by linarith)
        dsimp only [φδ]
        rw [Real.dyadicCutoff_eq_zero_of_le hge, mul_zero, abs_zero, Real.zero_rpow hp0.ne',
          mul_zero]
    refine ⟨fun δ _ ↦ hdomB_int.mono' (hmeasB δ) (hbdB δ), ?_⟩
    refine tendsto_integral_filter_of_dominated_convergence domB
      (Eventually.of_forall hmeasB) (Eventually.of_forall hbdB) hdomB_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    have hinner : Tendsto (fun δ : ℝ ↦ (r ^ 2 + δ ^ 2) ^ (s / 2)) (𝓝[>] 0) (𝓝 (r ^ s)) := by
      have h1 : Tendsto (fun δ : ℝ ↦ r ^ 2 + δ ^ 2) (𝓝[>] 0) (𝓝 (r ^ 2)) := by
        have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) :=
          (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
        simpa using (tendsto_const_nhds (x := r ^ 2)).add (hid.pow 2)
      have h2 := h1.rpow_const (p := s / 2) (Or.inl (sq_pos_of_pos hr0).ne')
      have hpow : (r ^ 2) ^ (s / 2) = r ^ s := by
        rw [← Real.rpow_two r, ← Real.rpow_mul hr0.le]; congr 1; ring
      rwa [hpow] at h2
    have hφ_lim : Tendsto (fun δ : ℝ ↦ φδ δ r) (𝓝[>] 0) (𝓝 (φ0 r)) :=
      ((Real.continuous_exp.tendsto _).comp hinner.neg).mul tendsto_const_nhds
    exact tendsto_const_nhds.mul ((hφ_lim.abs).rpow_const (Or.inr hp0.le))
  obtain ⟨hI1_δ, hlim1⟩ := hlim_body hE₁
  obtain ⟨hI3_δ, hlim3⟩ := hlim_body hE₃_pos
  -- Dominated convergence for the gradient integral on (0, 2R]
  let K_grad : ℝ := (2 * R) * ((2 * R) ^ 2 + 1) ^ (s / 2 - 1)
  let dom2 : ℝ → ℝ := (Ioc (0 : ℝ) (2 * R)).indicator fun r : ℝ ↦
    2 ^ p * (s ^ p * (r ^ (E₃ - 1) + K_grad ^ p * r ^ (E₂ + p - 1)) +
      (M / R) ^ p * r ^ (E₂ + p - 1))
  have hdom2_int : IntegrableOn dom2 (Ioi 0) := by
    dsimp only [dom2]
    rw [integrableOn_indicator_iff
        (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) (2 * R))).nullMeasurableSet,
      inter_eq_left.mpr Ioc_subset_Ioi_self]
    have h1 : IntegrableOn (fun r : ℝ ↦ r ^ (E₃ - 1)) (Ioc 0 (2 * R)) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 2 * R) (by linarith)).1
    have h2 : IntegrableOn (fun r : ℝ ↦ r ^ (E₂ + p - 1)) (Ioc 0 (2 * R)) :=
      (intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 2 * R) (by linarith)).1
    exact (((h1.add (h2.const_mul _)).const_mul _).add (h2.const_mul _)).const_mul _
  have hmeas2 : ∀ δ : ℝ, AEStronglyMeasurable
      (fun r : ℝ ↦ r ^ (E₂ + p - 1) * |φδ' δ r| ^ p) (volume.restrict (Ioi 0)) := fun δ ↦
    ((measurable_id.pow_const _).mul
      ((continuous_abs.measurable.comp (hmeas_δ δ).2).pow_const p)).aestronglyMeasurable
  have hbd2 : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ᵐ r : ℝ ∂volume.restrict (Ioi 0),
      ‖r ^ (E₂ + p - 1) * |φδ' δ r| ^ p‖ ≤ dom2 r := fun δ hδ ↦ by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    dsimp only [dom2]
    by_cases h2R : r ≤ 2 * R
    · rw [Set.indicator_of_mem (show r ∈ Ioc (0 : ℝ) (2 * R) from ⟨hr0, h2R⟩)]
      have hrad_p : (r * (r ^ 2 + δ ^ 2) ^ (s / 2 - 1)) ^ p ≤
          r ^ ((s - 1) * p) + K_grad ^ p := by
        by_cases hs2 : s ≤ 2
        · have hle : (r ^ 2 + δ ^ 2) ^ (s / 2 - 1) ≤ (r ^ 2) ^ (s / 2 - 1) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr0)
              (by linarith [sq_nonneg δ]) (by linarith)
          have hpow : r * (r ^ 2) ^ (s / 2 - 1) = r ^ (s - 1) := by
            rw [← Real.rpow_two r, ← Real.rpow_mul hr0.le, mul_comm,
              ← Real.rpow_add_one hr0.ne']
            congr 1; ring
          have h1 : r * (r ^ 2 + δ ^ 2) ^ (s / 2 - 1) ≤ r ^ (s - 1) :=
            (mul_le_mul_of_nonneg_left hle hr0.le).trans_eq hpow
          have h2 : (r * (r ^ 2 + δ ^ 2) ^ (s / 2 - 1)) ^ p ≤ r ^ ((s - 1) * p) := by
            rw [Real.rpow_mul hr0.le]
            exact Real.rpow_le_rpow (by positivity) h1 hp0.le
          have hK_nn : 0 ≤ K_grad ^ p := Real.rpow_nonneg (by dsimp only [K_grad]; positivity) p
          linarith
        · push Not at hs2
          have hsq : r ^ 2 + δ ^ 2 ≤ (2 * R) ^ 2 + 1 := by
            nlinarith [hδ.1, hδ.2]
          have hle : (r ^ 2 + δ ^ 2) ^ (s / 2 - 1) ≤ ((2 * R) ^ 2 + 1) ^ (s / 2 - 1) :=
            Real.rpow_le_rpow (by positivity) hsq (by linarith)
          have h1 : r * (r ^ 2 + δ ^ 2) ^ (s / 2 - 1) ≤ K_grad :=
            mul_le_mul h2R hle (by positivity) (by positivity)
          have h2 := Real.rpow_le_rpow (by positivity) h1 hp0.le
          linarith [Real.rpow_nonneg hr0.le ((s - 1) * p)]
      have htri : |φδ' δ r| ≤ s * (r * (r ^ 2 + δ ^ 2) ^ (s / 2 - 1)) + M / R := by
        dsimp only [φδ']
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos hs, abs_of_pos hr0,
            abs_of_pos (Real.rpow_pos_of_pos (by positivity) _), abs_of_pos (Real.exp_pos _),
            abs_of_nonneg (Real.dyadicCutoff_nonneg _)]
          have hexp : Real.exp (-((r ^ 2 + δ ^ 2) ^ (s / 2))) ≤ 1 := by
            rw [Real.exp_le_one_iff]; exact neg_nonpos.mpr (Real.rpow_nonneg (by positivity) _)
          have hprod1 : Real.exp (-((r ^ 2 + δ ^ 2) ^ (s / 2))) *
              Real.dyadicCutoff (r / R) ≤ 1 := by
            calc Real.exp (-((r ^ 2 + δ ^ 2) ^ (s / 2))) * Real.dyadicCutoff (r / R)
                ≤ 1 * 1 := mul_le_mul hexp (Real.dyadicCutoff_le_one _)
                  (Real.dyadicCutoff_nonneg _) zero_le_one
              _ = 1 := one_mul 1
          calc s * r * (r ^ 2 + δ ^ 2) ^ (s / 2 - 1) *
                  Real.exp (-((r ^ 2 + δ ^ 2) ^ (s / 2))) * Real.dyadicCutoff (r / R)
              = (s * (r * (r ^ 2 + δ ^ 2) ^ (s / 2 - 1))) *
                  (Real.exp (-((r ^ 2 + δ ^ 2) ^ (s / 2))) * Real.dyadicCutoff (r / R)) := by ring
            _ ≤ s * (r * (r ^ 2 + δ ^ 2) ^ (s / 2 - 1)) :=
                mul_le_of_le_one_right (by positivity) hprod1
        · rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hR0]
          have hexp : Real.exp (-((r ^ 2 + δ ^ 2) ^ (s / 2))) ≤ 1 := by
            rw [Real.exp_le_one_iff]; exact neg_nonpos.mpr (Real.rpow_nonneg (by positivity) _)
          calc Real.exp (-((r ^ 2 + δ ^ 2) ^ (s / 2))) *
                  (|deriv Real.dyadicCutoff (r / R)| / R)
              ≤ 1 * (M / R) := mul_le_mul hexp (div_le_div_of_nonneg_right (hM _) hR0.le)
                (by positivity) zero_le_one
            _ = M / R := one_mul _
      have hpow := (Real.rpow_le_rpow (abs_nonneg _) htri hp0.le).trans
        (add_rpow_le_two_rpow_mul hp0 (by positivity) (by positivity))
      rw [Real.mul_rpow hs.le (by positivity)] at hpow
      have hexp : r ^ (E₂ + p - 1) * r ^ ((s - 1) * p) = r ^ (E₃ - 1) := by
        rw [← Real.rpow_add hr0]; congr 1; linarith
      calc r ^ (E₂ + p - 1) * |φδ' δ r| ^ p
          ≤ r ^ (E₂ + p - 1) * (2 ^ p *
              (s ^ p * (r * (r ^ 2 + δ ^ 2) ^ (s / 2 - 1)) ^ p + (M / R) ^ p)) :=
            mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hr0.le _)
        _ ≤ r ^ (E₂ + p - 1) * (2 ^ p *
              (s ^ p * (r ^ ((s - 1) * p) + K_grad ^ p) + (M / R) ^ p)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (Real.rpow_nonneg hr0.le _)
            linarith [mul_le_mul_of_nonneg_left hrad_p (Real.rpow_nonneg hs.le p)]
        _ = 2 ^ p * (s ^ p * ((r ^ (E₂ + p - 1) * r ^ ((s - 1) * p)) +
              K_grad ^ p * r ^ (E₂ + p - 1)) + (M / R) ^ p * r ^ (E₂ + p - 1)) := by ring
        _ = 2 ^ p * (s ^ p * (r ^ (E₃ - 1) + K_grad ^ p * r ^ (E₂ + p - 1)) +
              (M / R) ^ p * r ^ (E₂ + p - 1)) := by rw [hexp]
    · rw [Set.indicator_of_notMem (show r ∉ Ioc (0 : ℝ) (2 * R) from fun h ↦ h2R h.2)]
      have hge : 2 ≤ r / R := (le_div_iff₀ hR0).mpr (by linarith)
      dsimp only [φδ']
      rw [Real.dyadicCutoff_eq_zero_of_le hge, Real.deriv_dyadicCutoff_eq_zero_of_two_le hge,
        mul_zero, zero_div, mul_zero, add_zero, abs_zero, Real.zero_rpow hp0.ne', mul_zero]
  have hI2_δ : ∀ δ ∈ Ioc (0 : ℝ) 1,
      IntegrableOn (fun r : ℝ ↦ r ^ (E₂ + p - 1) * |φδ' δ r| ^ p) (Ioi 0) :=
    fun δ hδ ↦ hdom2_int.mono' (hmeas2 δ) (hbd2 δ hδ)
  have hlim2 : Tendsto (fun δ : ℝ ↦ ∫ r in Ioi (0 : ℝ), r ^ (E₂ + p - 1) * |φδ' δ r| ^ p)
      (𝓝[>] 0) (𝓝 (∫ r in Ioi (0 : ℝ), r ^ (E₂ + p - 1) * |φ0' r| ^ p)) := by
    refine tendsto_integral_filter_of_dominated_convergence dom2
      (Eventually.of_forall hmeas2)
      (Filter.eventually_of_mem (Ioc_mem_nhdsGT zero_lt_one) hbd2) hdom2_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 < r := hr
    have hsq_lim : Tendsto (fun δ : ℝ ↦ r ^ 2 + δ ^ 2) (𝓝[>] 0) (𝓝 (r ^ 2)) := by
      have hid : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) :=
        (tendsto_id (x := 𝓝 (0 : ℝ))).mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := r ^ 2)).add (hid.pow 2)
    have hpow1 : Tendsto (fun δ : ℝ ↦ (r ^ 2 + δ ^ 2) ^ (s / 2)) (𝓝[>] 0) (𝓝 (r ^ s)) := by
      have h := hsq_lim.rpow_const (p := s / 2) (Or.inl (sq_pos_of_pos hr0).ne')
      have heq : (r ^ 2) ^ (s / 2) = r ^ s := by
        rw [← Real.rpow_two r, ← Real.rpow_mul hr0.le]; congr 1; ring
      rwa [heq] at h
    have hpow2 : Tendsto (fun δ : ℝ ↦ (r ^ 2 + δ ^ 2) ^ (s / 2 - 1))
        (𝓝[>] 0) (𝓝 (r ^ (s - 2))) := by
      have h := hsq_lim.rpow_const (p := s / 2 - 1) (Or.inl (sq_pos_of_pos hr0).ne')
      have heq : (r ^ 2) ^ (s / 2 - 1) = r ^ (s - 2) := by
        rw [← Real.rpow_two r, ← Real.rpow_mul hr0.le]; congr 1; ring
      rwa [heq] at h
    have hexp_lim : Tendsto (fun δ : ℝ ↦ Real.exp (-((r ^ 2 + δ ^ 2) ^ (s / 2))))
        (𝓝[>] 0) (𝓝 (Real.exp (-r ^ s))) :=
      (Real.continuous_exp.tendsto _).comp hpow1.neg
    have ht1 : Tendsto (fun δ : ℝ ↦
          -s * r * (r ^ 2 + δ ^ 2) ^ (s / 2 - 1) * Real.exp (-(r ^ 2 + δ ^ 2) ^ (s / 2)) *
            Real.dyadicCutoff (r / R))
        (𝓝[>] 0) (𝓝 (-s * r ^ (s - 1) * Real.exp (-r ^ s) * Real.dyadicCutoff (r / R))) := by
      have h := (((tendsto_const_nhds (x := -s * r)).mul hpow2).mul hexp_lim).mul
        (tendsto_const_nhds (x := Real.dyadicCutoff (r / R)))
      have heq : -s * r * r ^ (s - 2) * Real.exp (-r ^ s) * Real.dyadicCutoff (r / R) =
          -s * r ^ (s - 1) * Real.exp (-r ^ s) * Real.dyadicCutoff (r / R) := by
        have hr1 : r * r ^ (s - 2) = r ^ (s - 1) := by
          rw [mul_comm, ← Real.rpow_add_one hr0.ne']; congr 1; ring
        calc -s * r * r ^ (s - 2) * Real.exp (-r ^ s) * Real.dyadicCutoff (r / R)
            = -s * (r * r ^ (s - 2)) * Real.exp (-r ^ s) * Real.dyadicCutoff (r / R) := by ring
          _ = -s * r ^ (s - 1) * Real.exp (-r ^ s) * Real.dyadicCutoff (r / R) := by rw [hr1]
      rwa [heq] at h
    have ht2 : Tendsto (fun δ : ℝ ↦
          Real.exp (-(r ^ 2 + δ ^ 2) ^ (s / 2)) * (deriv Real.dyadicCutoff (r / R) / R))
        (𝓝[>] 0) (𝓝 (Real.exp (-r ^ s) * (deriv Real.dyadicCutoff (r / R) / R))) :=
      hexp_lim.mul tendsto_const_nhds
    exact tendsto_const_nhds.mul (((ht1.add ht2).abs).rpow_const (Or.inr hp0.le))
  have hprod_lim : Tendsto
      (fun δ : ℝ ↦
        (∫ r in Ioi (0 : ℝ), r ^ (E₂ + p - 1) * |φδ' δ r| ^ p) ^ (1 / p) *
          (∫ r in Ioi (0 : ℝ), r ^ (E₃ - 1) * |φδ δ r| ^ p) ^ ((p - 1) / p))
      (𝓝[>] 0)
      (𝓝 ((∫ r in Ioi (0 : ℝ), r ^ (E₂ + p - 1) * |φ0' r| ^ p) ^ (1 / p) *
        (∫ r in Ioi (0 : ℝ), r ^ (E₃ - 1) * |φ0 r| ^ p) ^ ((p - 1) / p))) :=
    (hlim2.rpow_const (Or.inr (by positivity))).mul (hlim3.rpow_const (Or.inr (by positivity)))
  have hev_pos : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < ∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |φδ δ r| ^ p :=
    hlim1.eventually (lt_mem_nhds hltR.1)
  have hev_lt : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      (∫ r in Ioi (0 : ℝ), r ^ (E₂ + p - 1) * |φδ' δ r| ^ p) ^ (1 / p) *
        (∫ r in Ioi (0 : ℝ), r ^ (E₃ - 1) * |φδ δ r| ^ p) ^ ((p - 1) / p) <
        C * (∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |φδ δ r| ^ p) := by
    have hd := ((hlim1.const_mul C).sub hprod_lim).eventually (lt_mem_nhds (sub_pos.mpr hltR.2))
    filter_upwards [hd] with δ hδ
    exact sub_pos.mp hδ
  have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ∈ Ioc (0 : ℝ) 1 ∧
      0 < (∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |φδ δ r| ^ p) ∧
      (∫ r in Ioi (0 : ℝ), r ^ (E₂ + p - 1) * |φδ' δ r| ^ p) ^ (1 / p) *
        (∫ r in Ioi (0 : ℝ), r ^ (E₃ - 1) * |φδ δ r| ^ p) ^ ((p - 1) / p) <
        C * (∫ r in Ioi (0 : ℝ), r ^ (E₁ - 1) * |φδ δ r| ^ p) := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one, hev_pos, hev_lt] with δ h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨δ, hδ_mem, hpos_δ, hlt_δ⟩ := hev.exists
  obtain ⟨hcd, hsupp⟩ := hcont_radial δ hδ_mem.1
  exact ⟨φδ δ, φδ' δ, hcd, hsupp, (hmeas_δ δ).1, (hmeas_δ δ).2, hderiv_δ δ hδ_mem.1,
    hI1_δ δ hδ_mem.1, hI2_δ δ hδ_mem, hI3_δ δ hδ_mem.1, hpos_δ, hlt_δ⟩

end SmoothRadialApprox

/-! ### 4. Sharpness of the Anisotropic $L^p$-CKN Inequality on `C_c^1(ℝⁿ)` -/

section Theorem13Sharpness

/-- Sharpness of the explicit constant `(n + p * (α + γ₁)) / p` in the general-codimension
anisotropic $L^p$-Caffarelli–Kohn–Nirenberg inequality on `C_c^1(ℝⁿ)` when `α = β = μ` and
`0 < γ₃ - γ₂ + 1`. -/
theorem anisotropic_ckn_sharp_general {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {p α γ₁ γ₂ γ₃ C : ℝ} (hp : 1 < p)
    (hα : -(k : ℝ) / p < α)
    (hsum : -(n : ℝ) / p < min (α + γ₁) (min (α + γ₂) (α + γ₃)))
    (hγ : γ₁ * p = γ₃ * (p - 1) + γ₂ - 1)
    (hs : 0 < γ₃ - γ₂ + 1)
    (hC : ((n : ℝ) + p * (α + γ₁)) / p < C) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧
      0 < (∫ x : EuclideanSpace ℝ (Fin n),
            ‖x‖ ^ (p * γ₁) * ‖projSub n k x‖ ^ (p * α) * |u x| ^ p) ∧
      (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₂) * ‖projSub n k x‖ ^ (p * α) * ‖gradient u x‖ ^ p) ^ (1 / p) *
        (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₃) * ‖projSub n k x‖ ^ (p * α) * |u x| ^ p) ^ ((p - 1) / p) <
        C * (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₁) * ‖projSub n k x‖ ^ (p * α) * |u x| ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hα' : -(k : ℝ) < p * α := by
    have h := (div_lt_iff₀ hp0).mp hα
    linarith
  have hsum' := hsum
  rw [lt_min_iff, lt_min_iff] at hsum'
  have h1 : -(n : ℝ) < p * (α + γ₁) := by
    have h := (div_lt_iff₀ hp0).mp hsum'.1
    linarith
  have h2 : -(n : ℝ) < p * (α + γ₂) := by
    have h := (div_lt_iff₀ hp0).mp hsum'.2.1
    linarith
  set s : ℝ := γ₃ - γ₂ + 1
  set E₁ : ℝ := (n : ℝ) + p * α + p * γ₁
  set E₂ : ℝ := (n : ℝ) - p + p * α + p * γ₂
  set E₃ : ℝ := (n : ℝ) + p * α + p * γ₃
  have hE₁ : 0 < E₁ := by dsimp only [E₁]; linarith
  have hE₂p : 0 < E₂ + p := by dsimp only [E₂]; linarith
  have hE₃ : E₃ = E₁ + s := by dsimp only [E₁, E₃, s]; linarith
  have hE₂ : E₂ + p * s = E₃ := by dsimp only [E₂, E₃, s]; ring
  have hC' : E₁ / p < C := by
    have heq : E₁ / p = ((n : ℝ) + p * (α + γ₁)) / p := by dsimp only [E₁]; ring
    rwa [heq]
  obtain ⟨R, hR2, _, _, _, hposR, hltR⟩ :=
    ckn_1d_cutoff_at_infinity_pos hp hs hE₁ hE₃ hE₂ hC'
  obtain ⟨φ, φ', hcd, hsupp, hφ_m, hφ'_m, hderiv, hI₁, hI₂, hI₃, hpos, hlt⟩ :=
    ckn_1d_smooth_origin_thm13 (n := n) hp hs hE₁ hE₂p hE₃ hE₂ hR2 ⟨hposR, hltR⟩
  have hE₁_eq : E₁ - 1 = (n : ℝ) - 1 + p * α + p * γ₁ := by dsimp only [E₁]; ring
  have hE₂_eq : E₂ + p - 1 = (n : ℝ) - 1 + p * α + p * γ₂ := by dsimp only [E₂]; ring
  have hE₃_eq : E₃ - 1 = (n : ℝ) - 1 + p * α + p * γ₃ := by dsimp only [E₃]; ring
  rw [hE₁_eq] at hI₁ hpos hlt
  rw [hE₂_eq] at hI₂ hlt
  rw [hE₃_eq] at hI₃ hlt
  obtain ⟨hpos_n, hlt_n⟩ :=
    ckn_ratio_of_radial hk1 hkn hp hα' hφ_m hφ'_m hderiv hI₁ hI₂ hI₃ hpos hlt
  exact ⟨fun x ↦ φ ‖x‖, hcd, hsupp, hpos_n, hlt_n⟩

/-- Sharpness of the explicit constant `(n + p * (α + γ₁)) / p` in the codimension-one anisotropic
$L^p$-Caffarelli–Kohn–Nirenberg inequality on `C_c^1(ℝⁿ)` when `α = β = μ` and
`0 < γ₃ - γ₂ + 1`. -/
theorem anisotropic_ckn_sharp {n : ℕ} (hn : 2 ≤ n)
    {p α γ₁ γ₂ γ₃ C : ℝ} (hp : 1 < p)
    (hα : (1 - (n : ℝ)) / p < α)
    (hsum : -(n : ℝ) / p < min (α + γ₁) (min (α + γ₂) (α + γ₃)))
    (hγ : γ₁ * p = γ₃ * (p - 1) + γ₂ - 1)
    (hs : 0 < γ₃ - γ₂ + 1)
    (hC : ((n : ℝ) + p * (α + γ₁)) / p < C) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧
      0 < (∫ x : EuclideanSpace ℝ (Fin n),
            ‖x‖ ^ (p * γ₁) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p) ∧
      (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₂) * ‖projPrime n x‖ ^ (p * α) * ‖gradient u x‖ ^ p) ^ (1 / p) *
        (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₃) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p) ^ ((p - 1) / p) <
        C * (∫ x : EuclideanSpace ℝ (Fin n),
          ‖x‖ ^ (p * γ₁) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p) := by
  have hk1 : 1 ≤ n - 1 := by omega
  have hkn : n - 1 < n := by omega
  have hcast : -((n - 1 : ℕ) : ℝ) / p = (1 - (n : ℝ)) / p := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
  simpa only [projPrime_def] using
    anisotropic_ckn_sharp_general hk1 hkn hp (hcast.symm ▸ hα) hsum hγ hs hC

/-- Upper bound on the best constant in the codimension-one anisotropic $L^p$-CKN inequality on
`C_c^1(ℝⁿ)` when `α = β = μ` and `0 < γ₃ - γ₂ + 1`: any constant valid for all `u ∈ C_c^1(ℝⁿ)`
satisfies `C ≤ (n + p * (α + γ₁)) / p`. -/
theorem anisotropic_ckn_le_sharpConst {n : ℕ} (hn : 2 ≤ n)
    {p α γ₁ γ₂ γ₃ C : ℝ} (hp : 1 < p)
    (hα : (1 - (n : ℝ)) / p < α)
    (hsum : -(n : ℝ) / p < min (α + γ₁) (min (α + γ₂) (α + γ₃)))
    (hγ : γ₁ * p = γ₃ * (p - 1) + γ₂ - 1)
    (hs : 0 < γ₃ - γ₂ + 1)
    (hC : ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 u → HasCompactSupport u →
      C * (∫ x : EuclideanSpace ℝ (Fin n),
            ‖x‖ ^ (p * γ₁) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p) ≤
        (∫ x : EuclideanSpace ℝ (Fin n),
            ‖x‖ ^ (p * γ₂) * ‖projPrime n x‖ ^ (p * α) * ‖gradient u x‖ ^ p) ^ (1 / p) *
          (∫ x : EuclideanSpace ℝ (Fin n),
            ‖x‖ ^ (p * γ₃) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p) ^ ((p - 1) / p)) :
    C ≤ ((n : ℝ) + p * (α + γ₁)) / p := by
  by_contra hlt
  push Not at hlt
  obtain ⟨u, hu, hsupp, _, hstrict⟩ := anisotropic_ckn_sharp hn hp hα hsum hγ hs hlt
  linarith [hC u hu hsupp]

/-- `eLpNorm` sharpness of the constant `(n + p * (α + γ₁)) / p` in the codimension-one
anisotropic $L^p$-CKN inequality on `C_c^1(ℝⁿ)` when `α = β = μ` and `0 < γ₃ - γ₂ + 1`. -/
theorem anisotropic_ckn_sharp_eLpNorm {n : ℕ} (hn : 2 ≤ n)
    {p α γ₁ γ₂ γ₃ C : ℝ} (hp : 1 < p)
    (hα : (1 - (n : ℝ)) / p < α)
    (hsum : -(n : ℝ) / p < min (α + γ₁) (min (α + γ₂) (α + γ₃)))
    (hγ : γ₁ * p = γ₃ * (p - 1) + γ₂ - 1)
    (hs : 0 < γ₃ - γ₂ + 1)
    (hC : ((n : ℝ) + p * (α + γ₁)) / p < C) :
    ∃ u : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ 1 u ∧ HasCompactSupport u ∧
      0 < eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ γ₁ * ‖projPrime n x‖ ^ α * u x)
            (ENNReal.ofReal p) volume ∧
      eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦
            (‖x‖ ^ γ₂ * ‖projPrime n x‖ ^ α) • gradient u x)
          (ENNReal.ofReal p) volume *
        eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ γ₃ * ‖projPrime n x‖ ^ α * u x)
          (ENNReal.ofReal p) volume ^ (p - 1) <
        ENNReal.ofReal C *
          eLpNorm (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ γ₁ * ‖projPrime n x‖ ^ α * u x)
            (ENNReal.ofReal p) volume ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hk1 : 1 ≤ n - 1 := by omega
  have hkn : n - 1 < n := by omega
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hαp : 1 - (n : ℝ) < p * α := by
    have h := (div_lt_iff₀ hp0).mp hα
    linarith
  have hsum' := hsum
  rw [lt_min_iff, lt_min_iff] at hsum'
  have hs1 : -(n : ℝ) < p * (α + γ₁) := by linarith [(div_lt_iff₀ hp0).mp hsum'.1]
  have hs2 : -(n : ℝ) < p * (α + γ₂) := by linarith [(div_lt_iff₀ hp0).mp hsum'.2.1]
  have hs3 : -(n : ℝ) < p * (α + γ₃) := by linarith [(div_lt_iff₀ hp0).mp hsum'.2.2]
  have hC0 : 0 < C := lt_trans (div_pos (by linarith) hp0) hC
  obtain ⟨u, hu, hsupp, hpos, hstrict⟩ := anisotropic_ckn_sharp hn hp hα hsum hγ hs hC
  have hup_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ |u x| ^ p) :=
    (hu.continuous.abs).rpow_const fun _ ↦ Or.inr hp0.le
  have hup_supp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦ |u x| ^ p) :=
    hsupp.comp_left (g := fun t : ℝ ↦ |t| ^ p) (by simp [Real.zero_rpow hp0.ne'])
  have hgp_cont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖gradient u x‖ ^ p) :=
    (hu.continuous_gradient one_ne_zero).norm.rpow_const fun _ ↦ Or.inr hp0.le
  have hgp_supp : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖gradient u x‖ ^ p) :=
    hsupp.mono_of_forall_gradient fun _ _ hg ↦ by simp [hg, Real.zero_rpow hp0.ne']
  have hpow_smul : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (γ : ℝ) (v : F) (x : EuclideanSpace ℝ (Fin n)),
      ‖(‖x‖ ^ γ * ‖projPrime n x‖ ^ α) • v‖ ^ p =
        ‖x‖ ^ (p * γ) * ‖projPrime n x‖ ^ (p * α) * ‖v‖ ^ p := fun γ v x ↦ by
    rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)),
      Real.mul_rpow (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _)) (norm_nonneg _),
      Real.mul_rpow (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _),
      mul_comm γ p, mul_comm α p]
  have hnorm_sc : ∀ (γ : ℝ) (x : EuclideanSpace ℝ (Fin n)),
      ‖‖x‖ ^ γ * ‖projPrime n x‖ ^ α * u x‖ ^ p =
        ‖x‖ ^ (p * γ) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p := fun γ x ↦ by
    simpa only [smul_eq_mul, Real.norm_eq_abs] using hpow_smul (F := ℝ) γ (u x) x
  have hf1_m : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ γ₁ * ‖projPrime n x‖ ^ α * u x) volume :=
    (((continuous_norm.measurable.pow_const _).mul
      ((continuous_norm.comp (projPrime n).continuous).measurable.pow_const _)).mul
      hu.continuous.measurable).aestronglyMeasurable
  have hf2_m : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (‖x‖ ^ γ₂ * ‖projPrime n x‖ ^ α) • gradient u x)
      volume :=
    (((continuous_norm.measurable.pow_const _).mul
      ((continuous_norm.comp (projPrime n).continuous).measurable.pow_const _)).smul
      (hu.continuous_gradient one_ne_zero).measurable).aestronglyMeasurable
  have hf3_m : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ γ₃ * ‖projPrime n x‖ ^ α * u x) volume :=
    (((continuous_norm.measurable.pow_const _).mul
      ((continuous_norm.comp (projPrime n).continuous).measurable.pow_const _)).mul
      hu.continuous.measurable).aestronglyMeasurable
  have hf1_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖‖x‖ ^ γ₁ * ‖projPrime n x‖ ^ α * u x‖ ^ p) volume :=
    (integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn (a := p * α) (b := p * γ₁)
      (by linarith [hcast]) (by linarith) hup_cont hup_supp).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hnorm_sc γ₁ x, projPrime_def]; ring)
  have hf2_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖(‖x‖ ^ γ₂ * ‖projPrime n x‖ ^ α) • gradient u x‖ ^ p) volume :=
    (integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn (a := p * α) (b := p * γ₂)
      (by linarith [hcast]) (by linarith) hgp_cont hgp_supp).congr
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [hpow_smul γ₂ (gradient u x) x, projPrime_def]; ring)
  have hf3_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖‖x‖ ^ γ₃ * ‖projPrime n x‖ ^ α * u x‖ ^ p) volume :=
    (integrable_anisotropic_weight_mul_of_hasCompactSupport hk1 hkn (a := p * α) (b := p * γ₃)
      (by linarith [hcast]) (by linarith) hup_cont hup_supp).congr
      (Filter.Eventually.of_forall fun x ↦ by dsimp only; rw [hnorm_sc γ₃ x, projPrime_def]; ring)
  refine ⟨u, hu, hsupp, ?_, ?_⟩
  · rw [eLpNorm_rpow_eq_ofReal_integral hp0 hf1_m hf1_int]
    simp_rw [hnorm_sc]
    exact ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hpos _)
  · rw [eLpNorm_rpow_eq_ofReal_integral hp0 hf1_m hf1_int,
      eLpNorm_rpow_eq_ofReal_integral hp0 hf2_m hf2_int,
      eLpNorm_rpow_eq_ofReal_integral hp0 hf3_m hf3_int]
    simp_rw [hnorm_sc, hpow_smul]
    have hI0 : 0 ≤ ∫ x, ‖x‖ ^ (p * γ₁) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p := hpos.le
    have hI1 : 0 ≤ ∫ x, ‖x‖ ^ (p * γ₂) * ‖projPrime n x‖ ^ (p * α) * ‖gradient u x‖ ^ p :=
      integral_nonneg fun x ↦ by positivity
    have hI2 : 0 ≤ ∫ x, ‖x‖ ^ (p * γ₃) * ‖projPrime n x‖ ^ (p * α) * |u x| ^ p :=
      integral_nonneg fun x ↦ by positivity
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hI0 _) hp0.le,
      ← Real.rpow_mul hI0, one_div_mul_cancel hp0.ne', Real.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hI2 _) hp1.le,
      ← Real.rpow_mul hI2, one_div_mul_eq_div,
      ← ENNReal.ofReal_mul hC0.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hI1 _)]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hC0 hpos)).mpr hstrict

end Theorem13Sharpness

end Papers.arxiv_2411_12322
