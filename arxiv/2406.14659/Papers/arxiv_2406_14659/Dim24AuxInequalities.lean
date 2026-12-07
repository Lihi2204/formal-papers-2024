module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seewoo Lee, "Algebraic proof of modular
   form inequalities for optimal sphere packings", arXiv:2406.14659,
   https://arxiv.org/abs/2406.14659v4. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14659.ExtremalDepthTwo
public import Papers.arxiv_2406_14659.PositiveQuasiModular

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Auxiliary Quasimodular Inequalities and Positivity of `h(t)` in Dimension `24`

Formalizes the auxiliary quasimodular and trigonometric estimates of Section 6.3 of
`arXiv:2406.14659v4` under standard Lean axioms: Remark 6.10
(`tan (π / 8) = √2 - 1` and `π < 8 tan (π / 8) = 8 (√2 - 1) < 10 / 3`), Lemma 6.9
(Fourier expansions and positivity of `J₁` and `J₂`), monotonicity of
`t ↦ e^{2πt} J₃(it)` and positivity `J₃(it) > 0` for `t ≥ 1`, and the `S`-inversion formula
Eq. (71) and inhomogeneous inequality Eq. (72) yielding `h(t) > 0` on `(0, 3π / 10]`.

## Main declarations

- `tan_pi_div_eight`, `rem_pi_lt_octagon_lt_ten_thirds`, `pi_lt_ten_thirds`,
  `one_lt_ten_div_three_pi`, `three_pi_div_ten_mem_Ioo`.
- `J1_d24`, `J2_d24`, `J3_d24`, `J1_d24_eq_deriv_E2`, `J3_d24_eq_deriv_E4`,
  `qExpansion_one_J1_d24_coeff`, `qExpansion_one_J2_d24_coeff`, `lem_auxineq_J1`, `lem_auxineq_J2`.
- `J3_d24_coeff`, `qExpansion_one_J3_d24_coeff`, `sigma_three_le_sq_choose_two`,
  `J3_d24_coeff_neg`, `J3_d24_im_eq_zero`, `exp_two_pi_mul_J3_d24_re_eq_tsum`,
  `strictMonoOn_exp_two_pi_mul_J3_d24_re`, `J3_d24_I_re`, `J3_d24_re_pos_of_one_le`,
  `J3_d24_re_pos_of_ten_div_three_pi_le`.
- `h_d24`, `htinv`, `d24hardernonhomo2`, `d24hardernonhomo`, `h_d24_pos_on_Ioc`.
- Source: `main.tex` (`arXiv:2406.14659v4`), §6.3.
-/

public section

open UpperHalfPlane hiding I σ
open Real Complex Filter Topology ArithmeticFunction Derivative
open scoped MatrixGroups ModularForm Manifold

namespace Papers.arxiv_2406_14659

/-! ### 1. Octagon Estimate `π < 8 tan (π / 8) = 8 (√2 - 1) < 10 / 3` (Remark 6.10) -/

/-- Exact value `tan (π / 8) = √2 - 1` from the double-angle formula at `π / 4`. -/
theorem tan_pi_div_eight : Real.tan (Real.pi / 8) = Real.sqrt 2 - 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos; set t := Real.tan (Real.pi / 8)
  have ht_pos : 0 < t := (by positivity : 0 < Real.pi / 8).trans
    (Real.lt_tan (by linarith) (by linarith))
  have ht_lt_one : t < 1 := Real.tan_pi_div_four ▸
    Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by linarith) (by linarith) (by linarith)
  have hden : 1 - t ^ 2 ≠ 0 := by nlinarith
  have h2 : 1 = 2 * t / (1 - t ^ 2) := by
    have h := Real.tan_two_mul (x := Real.pi / 8)
    rwa [show 2 * (Real.pi / 8) = Real.pi / 4 by ring, Real.tan_pi_div_four] at h
  have hsq : (t + 1) ^ 2 = 2 := by
    have hmul : 1 - t ^ 2 = 2 * t := by field_simp at h2; linarith
    nlinarith
  have hsqrt : Real.sqrt 2 = t + 1 := by rw [← hsq, Real.sqrt_sq (by linarith)]
  linarith

/-- Circumscribed regular octagon chain `π < 8 tan (π / 8)` and `8 (√2 - 1) < 10 / 3`. -/
theorem rem_pi_lt_octagon_lt_ten_thirds :
    Real.pi < 8 * Real.tan (Real.pi / 8) ∧ 8 * (Real.sqrt 2 - 1) < 10 / 3 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have htan : Real.pi / 8 < Real.tan (Real.pi / 8) := Real.lt_tan (by linarith) (by linarith)
  have hsqrt2 : Real.sqrt 2 < 17 / 12 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨by linarith, by linarith⟩

/-- Upper bound `π < 10 / 3` from the circumscribed regular octagon estimate. -/
theorem pi_lt_ten_thirds : Real.pi < 10 / 3 := by
  obtain ⟨h1, h2⟩ := rem_pi_lt_octagon_lt_ten_thirds; rw [tan_pi_div_eight] at h1; linarith

/-- Lower bound `1 < 10 / (3π)` deduced from `π < 10 / 3`. -/
theorem one_lt_ten_div_three_pi : 1 < 10 / (3 * Real.pi) :=
  (one_lt_div (by positivity)).mpr (by linarith [pi_lt_ten_thirds])

/-- Membership `3π / 10 ∈ (0, 1)` deduced from `0 < π < 10 / 3`. -/
theorem three_pi_div_ten_mem_Ioo : 3 * Real.pi / 10 ∈ Set.Ioo 0 1 :=
  ⟨by positivity, (div_lt_one (by norm_num)).mpr (by linarith [pi_lt_ten_thirds])⟩

/-! ### 2. Nonhomogeneous Forms `J₁`, `J₂`, `J₃` and Lemma 6.9 -/

/-- First auxiliary nonhomogeneous quasimodular form
`J₁ = (5 / 36) E₂² + (1 / 9) E₄ - (1 / 4) E₂`. -/
@[nolint defsWithUnderscore]
noncomputable def J1_d24 : ℍ → ℂ :=
  (5 / 36 : ℂ) • EisensteinSeries.E2 ^ 2 + (1 / 9 : ℂ) • (ModularForm.E₄ : ℍ → ℂ) -
    (1 / 4 : ℂ) • EisensteinSeries.E2

/-- Unapplied defining equation for `J1_d24`. -/
theorem J1_d24_def :
    J1_d24 = (5 / 36 : ℂ) • EisensteinSeries.E2 ^ 2 + (1 / 9 : ℂ) • (ModularForm.E₄ : ℍ → ℂ) -
      (1 / 4 : ℂ) • EisensteinSeries.E2 := by rfl

/-- Pointwise evaluation of `J1_d24`. -/
@[simp] theorem J1_d24_apply (τ : ℍ) :
    J1_d24 τ = (5 / 36 : ℂ) * EisensteinSeries.E2 τ ^ 2 + (1 / 9 : ℂ) * ModularForm.E₄ τ -
      (1 / 4 : ℂ) * EisensteinSeries.E2 τ := by simp [J1_d24_def]

/-- Second auxiliary nonhomogeneous quasimodular form `J₂ = E₂ - E₆`. -/
@[nolint defsWithUnderscore]
noncomputable def J2_d24 : ℍ → ℂ := EisensteinSeries.E2 - (ModularForm.E₆ : ℍ → ℂ)

/-- Unapplied defining equation for `J2_d24`. -/
theorem J2_d24_def : J2_d24 = EisensteinSeries.E2 - (ModularForm.E₆ : ℍ → ℂ) := by rfl

/-- Pointwise evaluation of `J2_d24`. -/
@[simp] theorem J2_d24_apply (τ : ℍ) : J2_d24 τ = EisensteinSeries.E2 τ - ModularForm.E₆ τ := by
  rfl

/-- Third auxiliary nonhomogeneous quasimodular form `J₃ = E₂ E₄ - (1 / 10) E₆ - (9 / 10) E₄`. -/
@[nolint defsWithUnderscore]
noncomputable def J3_d24 : ℍ → ℂ :=
  EisensteinSeries.E2 * (ModularForm.E₄ : ℍ → ℂ) - (1 / 10 : ℂ) • (ModularForm.E₆ : ℍ → ℂ) -
    (9 / 10 : ℂ) • (ModularForm.E₄ : ℍ → ℂ)

/-- Unapplied defining equation for `J3_d24`. -/
theorem J3_d24_def :
    J3_d24 = EisensteinSeries.E2 * (ModularForm.E₄ : ℍ → ℂ) -
      (1 / 10 : ℂ) • (ModularForm.E₆ : ℍ → ℂ) -
      (9 / 10 : ℂ) • (ModularForm.E₄ : ℍ → ℂ) := by rfl

/-- Pointwise evaluation of `J3_d24`. -/
@[simp] theorem J3_d24_apply (τ : ℍ) :
    J3_d24 τ = EisensteinSeries.E2 τ * ModularForm.E₄ τ - (1 / 10 : ℂ) * ModularForm.E₆ τ -
      (9 / 10 : ℂ) * ModularForm.E₄ τ := by simp [J3_d24_def]

/-- Ramanujan rewrite `J₁ = (5 / 3) D E₂ - (1 / 4) E₂ + (1 / 4) E₄`. -/
theorem J1_d24_eq_deriv_E2 :
    J1_d24 = (5 / 3 : ℂ) • D EisensteinSeries.E2 - (1 / 4 : ℂ) • EisensteinSeries.E2 +
      (1 / 4 : ℂ) • (ModularForm.E₄ : ℍ → ℂ) := by
  rw [normalizedDerivOfComplex_E₂]; ext τ
  simp only [J1_d24_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
  ring

/-- Ramanujan rewrite `J₃ = 3 D E₄ + (9 / 10) E₆ - (9 / 10) E₄`. -/
theorem J3_d24_eq_deriv_E4 :
    J3_d24 = (3 : ℂ) • D (ModularForm.E₄ : ℍ → ℂ) + (9 / 10 : ℂ) • (ModularForm.E₆ : ℍ → ℂ) -
      (9 / 10 : ℂ) • (ModularForm.E₄ : ℍ → ℂ) := by
  rw [normalizedDerivOfComplex_E₄]; ext τ
  simp only [J3_d24_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  ring

private structure IsCuspAnalyticOne (F : ℍ → ℂ) : Prop where
  periodic : Function.Periodic (F ∘ ofComplex) 1
  mdiff : MDiff F
  bdd : IsBoundedAtImInfty F

private lemma isCuspAnalyticOne_of_mem {w : ℤ} {s : ℕ} {F : ℍ → ℂ}
    (hF : F ∈ ModularForm.quasiModularSubmodule ⊤ w s) : IsCuspAnalyticOne F :=
  ⟨periodic_one_of_mem_quasiModularSubmodule (by trivial) hF,
    mdifferentiable_of_mem_quasiModularSubmodule hF,
    isBoundedAtImInfty_of_mem_quasiModularSubmodule (by trivial) hF⟩
private lemma IsCuspAnalyticOne.analyticAt {F : ℍ → ℂ} (hF : IsCuspAnalyticOne F) :
    AnalyticAt ℂ (cuspFunction 1 F) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hF.periodic hF.mdiff hF.bdd
private lemma IsCuspAnalyticOne.hasSum {F : ℍ → ℂ} (hF : IsCuspAnalyticOne F) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (qExpansion 1 F).coeff m • Function.Periodic.qParam 1 τ ^ m) (F τ) :=
  UpperHalfPlane.hasSum_qExpansion one_pos hF.periodic hF.mdiff hF.bdd τ
private lemma IsCuspAnalyticOne.add {F G : ℍ → ℂ} (hF : IsCuspAnalyticOne F)
    (hG : IsCuspAnalyticOne G) : IsCuspAnalyticOne (F + G) :=
  ⟨fun z ↦ congrArg₂ (· + ·) (hF.periodic z) (hG.periodic z),
    hF.mdiff.add hG.mdiff, hF.bdd.add hG.bdd⟩
private lemma IsCuspAnalyticOne.sub {F G : ℍ → ℂ} (hF : IsCuspAnalyticOne F)
    (hG : IsCuspAnalyticOne G) : IsCuspAnalyticOne (F - G) :=
  ⟨fun z ↦ congrArg₂ (· - ·) (hF.periodic z) (hG.periodic z),
    hF.mdiff.sub hG.mdiff, hF.bdd.sub hG.bdd⟩
private lemma IsCuspAnalyticOne.const_smul {F : ℍ → ℂ} (hF : IsCuspAnalyticOne F) (c : ℂ) :
    IsCuspAnalyticOne (c • F) :=
  ⟨fun z ↦ congrArg (c • ·) (hF.periodic z), hF.mdiff.const_smul c, hF.bdd.const_mul_left c⟩
private lemma qCoeff_add {F G : ℍ → ℂ} (hF : IsCuspAnalyticOne F) (hG : IsCuspAnalyticOne G)
    (n : ℕ) :
    (qExpansion 1 (F + G)).coeff n = (qExpansion 1 F).coeff n + (qExpansion 1 G).coeff n := by
  rw [UpperHalfPlane.qExpansion_add hF.analyticAt hG.analyticAt, map_add]
private lemma qCoeff_sub {F G : ℍ → ℂ} (hF : IsCuspAnalyticOne F) (hG : IsCuspAnalyticOne G)
    (n : ℕ) :
    (qExpansion 1 (F - G)).coeff n = (qExpansion 1 F).coeff n - (qExpansion 1 G).coeff n := by
  rw [UpperHalfPlane.qExpansion_sub hF.analyticAt hG.analyticAt, map_sub]
private lemma qCoeff_smul {F : ℍ → ℂ} (hF : IsCuspAnalyticOne F) (c : ℂ) (n : ℕ) :
    (qExpansion 1 (c • F)).coeff n = c * (qExpansion 1 F).coeff n := by
  rw [UpperHalfPlane.qExpansion_smul hF.analyticAt, PowerSeries.coeff_smul, smul_eq_mul]
private lemma qCoeff_D {F : ℍ → ℂ} (hF : IsCuspAnalyticOne F) (n : ℕ) :
    (qExpansion 1 (D F)).coeff n = (n : ℂ) * (qExpansion 1 F).coeff n :=
  qExpansion_one_normalizedDerivOfComplex_coeff hF.periodic hF.mdiff hF.bdd n
private lemma isCuspAnalyticOne_E2 : IsCuspAnalyticOne EisensteinSeries.E2 :=
  isCuspAnalyticOne_of_mem (ModularForm.E2_mem_quasiModularSubmodule ⊤)
private lemma isCuspAnalyticOne_DE2 : IsCuspAnalyticOne (D EisensteinSeries.E2) :=
  isCuspAnalyticOne_of_mem (ModularForm.normalizedDerivOfComplex_mem_quasiModularSubmodule
    (ModularForm.E2_mem_quasiModularSubmodule ⊤))
private lemma E4_mem_qm : (ModularForm.E₄ : ℍ → ℂ) ∈ ModularForm.quasiModularSubmodule ⊤ 4 0 :=
  ModularForm.mem_quasiModularSubmodule_zero_iff.mpr
    ⟨ModularForm.E₄.mcast rfl (MonoidHom.range_eq_map _).symm, rfl⟩
private lemma E6_mem_qm : (ModularForm.E₆ : ℍ → ℂ) ∈ ModularForm.quasiModularSubmodule ⊤ 6 0 :=
  ModularForm.mem_quasiModularSubmodule_zero_iff.mpr
    ⟨ModularForm.E₆.mcast rfl (MonoidHom.range_eq_map _).symm, rfl⟩
private lemma isCuspAnalyticOne_E4 : IsCuspAnalyticOne (ModularForm.E₄ : ℍ → ℂ) :=
  isCuspAnalyticOne_of_mem E4_mem_qm
private lemma isCuspAnalyticOne_DE4 : IsCuspAnalyticOne (D (ModularForm.E₄ : ℍ → ℂ)) :=
  isCuspAnalyticOne_of_mem
    (ModularForm.normalizedDerivOfComplex_mem_quasiModularSubmodule E4_mem_qm)
private lemma isCuspAnalyticOne_E6 : IsCuspAnalyticOne (ModularForm.E₆ : ℍ → ℂ) :=
  isCuspAnalyticOne_of_mem E6_mem_qm

private lemma qCoeff_E4 (n : ℕ) : (qExpansion 1 (ModularForm.E₄ : ℍ → ℂ)).coeff n =
    if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℂ) := by
  rw [TauCeti.ModularForm.qExpansion_E₄_eq]; simp only [map_add, map_mul, map_one, map_ofNat,
    PowerSeries.coeff_one, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_map,
    TauCeti.coeff_divisorSumSeries]
  rcases eq_or_ne n 0 with rfl | hn <;> [simp; simp [hn]]

private lemma qCoeff_E6 (n : ℕ) : (qExpansion 1 (ModularForm.E₆ : ℍ → ℂ)).coeff n =
    if n = 0 then 1 else -504 * (ArithmeticFunction.sigma 5 n : ℂ) := by
  rw [TauCeti.ModularForm.qExpansion_E₆_eq]; simp only [map_sub, map_mul, map_one, map_ofNat,
    PowerSeries.coeff_one, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_map,
    TauCeti.coeff_divisorSumSeries]
  rcases eq_or_ne n 0 with rfl | hn <;> [simp; simp [hn]]

private lemma isCuspAnalyticOne_J1 : IsCuspAnalyticOne J1_d24 := by
  rw [J1_d24_eq_deriv_E2]
  exact ((isCuspAnalyticOne_DE2.const_smul _).sub (isCuspAnalyticOne_E2.const_smul _)).add
    (isCuspAnalyticOne_E4.const_smul _)
private lemma isCuspAnalyticOne_J2 : IsCuspAnalyticOne J2_d24 := by
  rw [J2_d24_def]; exact isCuspAnalyticOne_E2.sub isCuspAnalyticOne_E6
private lemma isCuspAnalyticOne_J3 : IsCuspAnalyticOne J3_d24 := by
  rw [J3_d24_eq_deriv_E4]
  exact ((isCuspAnalyticOne_DE4.const_smul _).add (isCuspAnalyticOne_E6.const_smul _)).sub
    (isCuspAnalyticOne_E4.const_smul _)

private lemma hasSum_imagAxis_of_real_qExpansion {F : ℍ → ℂ} (hF : IsCuspAnalyticOne F)
    (a : ℕ → ℝ) (ha : ∀ n : ℕ, (qExpansion 1 F).coeff n = (a n : ℂ)) {t : ℝ} (ht : 0 < t) :
    (F (imagAxis t ht)).im = 0 ∧
      HasSum (fun n : ℕ ↦ a n * Real.exp (-2 * Real.pi * t) ^ n) (F (imagAxis t ht)).re := by
  have hc' : HasSum (fun n : ℕ ↦ ((a n * Real.exp (-2 * Real.pi * t) ^ n : ℝ) : ℂ))
      (F (imagAxis t ht)) := (hF.hasSum (imagAxis t ht)).congr_fun fun n ↦ by
    have hq : Function.Periodic.qParam 1 (imagAxis t ht : ℂ) =
        (Real.exp (-2 * Real.pi * t) : ℂ) := by
      simpa [Function.Periodic.qParam] using cexp_two_pi_I_imagAxis t ht
    rw [smul_eq_mul, ha n, hq]; push_cast; rfl
  have him : HasSum (fun _ : ℕ ↦ (0 : ℝ)) (F (imagAxis t ht)).im :=
    (Complex.imCLM.hasSum hc').congr_fun fun _ ↦ by simp only [Complex.imCLM_apply, ofReal_im]
  have hre : HasSum (fun n : ℕ ↦ a n * Real.exp (-2 * Real.pi * t) ^ n) (F (imagAxis t ht)).re :=
    (Complex.reCLM.hasSum hc').congr_fun fun _ ↦ by simp only [Complex.reCLM_apply, ofReal_re]
  exact ⟨him.unique hasSum_zero, hre⟩

private lemma isImagAxisPos_of_hasNonnegFourierCoeffs {F : ℍ → ℂ} (hF : IsCuspAnalyticOne F)
    (hnn : HasNonnegFourierCoeffs F) (hpos1 : 0 < ((qExpansion 1 F).coeff 1).re) :
    IsImagAxisPos F := by
  rw [hasNonnegFourierCoeffs_iff] at hnn
  have ha : ∀ n : ℕ, (qExpansion 1 F).coeff n = (((qExpansion 1 F).coeff n).re : ℂ) := fun n ↦ by
    apply Complex.ext <;> simp [(hnn n).1]
  rw [isImagAxisPos_iff]; intro t ht
  obtain ⟨him, hre⟩ := hasSum_imagAxis_of_real_qExpansion hF
    (fun n ↦ ((qExpansion 1 F).coeff n).re) ha ht
  refine ⟨(F (imagAxis t ht)).re, ?_, by apply Complex.ext <;> simp [him]⟩
  have h1 : 0 < ((qExpansion 1 F).coeff 1).re * Real.exp (-2 * Real.pi * t) ^ 1 :=
    mul_pos hpos1 (pow_pos (Real.exp_pos _) 1)
  have hle := hre.summable.le_tsum 1 fun n _ ↦
    mul_nonneg (hnn n).2 (pow_nonneg (Real.exp_pos _).le n)
  rw [hre.tsum_eq] at hle; linarith

/-- Explicit `q`-expansion coefficients of `J₁`:
`(qExpansion 1 J1_d24).coeff n = 60 σ₃(n) - 40 n σ₁(n) + 6 σ₁(n)`. -/
theorem qExpansion_one_J1_d24_coeff (n : ℕ) : (qExpansion 1 J1_d24).coeff n =
    60 * (ArithmeticFunction.sigma 3 n : ℂ) -
      40 * (n : ℂ) * (ArithmeticFunction.sigma 1 n : ℂ) +
      6 * (ArithmeticFunction.sigma 1 n : ℂ) := by
  rw [J1_d24_eq_deriv_E2,
    qCoeff_add ((isCuspAnalyticOne_DE2.const_smul _).sub (isCuspAnalyticOne_E2.const_smul _))
      (isCuspAnalyticOne_E4.const_smul _),
    qCoeff_sub (isCuspAnalyticOne_DE2.const_smul _) (isCuspAnalyticOne_E2.const_smul _),
    qCoeff_smul isCuspAnalyticOne_DE2, qCoeff_smul isCuspAnalyticOne_E2,
    qCoeff_smul isCuspAnalyticOne_E4, qCoeff_D isCuspAnalyticOne_E2,
    qExpansion_one_E2_coeff, qCoeff_E4]
  rcases eq_or_ne n 0 with rfl | hn <;> [simp; (simp only [hn, ↓reduceIte]; ring)]

/-- Explicit `q`-expansion coefficients of `J₂`:
`(qExpansion 1 J2_d24).coeff n = 504 σ₅(n) - 24 σ₁(n)`. -/
theorem qExpansion_one_J2_d24_coeff (n : ℕ) : (qExpansion 1 J2_d24).coeff n =
    504 * (ArithmeticFunction.sigma 5 n : ℂ) - 24 * (ArithmeticFunction.sigma 1 n : ℂ) := by
  rw [J2_d24_def, qCoeff_sub isCuspAnalyticOne_E2 isCuspAnalyticOne_E6,
    qExpansion_one_E2_coeff, qCoeff_E6]
  rcases eq_or_ne n 0 with rfl | hn <;> [simp; (simp only [hn, ↓reduceIte]; ring)]

private lemma divisors_subset_Icc {n : ℕ} (hn : n ≠ 0) : n.divisors ⊆ Finset.Icc 1 n := fun _ hd ↦
  let ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd
  Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn),
    Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd⟩
private lemma pow_le_sigma (k : ℕ) {n : ℕ} (hn : n ≠ 0) : n ^ k ≤ ArithmeticFunction.sigma k n := by
  rw [ArithmeticFunction.sigma_apply]
  exact Finset.single_le_sum (fun d _ ↦ Nat.zero_le (d ^ k)) (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)
private lemma one_le_sigma (k : ℕ) {n : ℕ} (hn : n ≠ 0) : 1 ≤ ArithmeticFunction.sigma k n := by
  rw [ArithmeticFunction.sigma_apply, ← one_pow k]
  exact Finset.single_le_sum (fun d _ ↦ Nat.zero_le (d ^ k)) (Nat.mem_divisors.mpr ⟨one_dvd n, hn⟩)
private lemma sum_Icc_one_id (n : ℕ) : 2 * ∑ k ∈ Finset.Icc 1 n, k = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by ext x; simp; omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]; ring
private lemma sigma_one_le_sq (n : ℕ) : ArithmeticFunction.sigma 1 n ≤ n ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  have hsub : ArithmeticFunction.sigma 1 n ≤ ∑ k ∈ Finset.Icc 1 n, k := by
    rw [ArithmeticFunction.sigma_apply]
    simpa using Finset.sum_le_sum_of_subset (f := fun k ↦ k) (divisors_subset_Icc hn)
  nlinarith [sum_Icc_one_id n, Nat.pos_of_ne_zero hn]

/-- Nonnegativity of the Fourier coefficients of `J₁` and strict positivity of `J₁(it)` for
`t > 0`. -/
theorem lem_auxineq_J1 : HasNonnegFourierCoeffs J1_d24 ∧ IsImagAxisPos J1_d24 := by
  have hnn : HasNonnegFourierCoeffs J1_d24 := by
    rw [hasNonnegFourierCoeffs_iff]; intro n
    have hc : (qExpansion 1 J1_d24).coeff n =
        ((60 * (ArithmeticFunction.sigma 3 n : ℝ) -
          40 * (n : ℝ) * (ArithmeticFunction.sigma 1 n : ℝ) +
          6 * (ArithmeticFunction.sigma 1 n : ℝ) : ℝ) : ℂ) := by
      rw [qExpansion_one_J1_d24_coeff]; push_cast; rfl
    rw [hc]; refine ⟨Complex.ofReal_im _, ?_⟩; rw [Complex.ofReal_re]
    rcases eq_or_ne n 0 with rfl | hn; · simp
    have hs3 : (n : ℝ) ^ 3 ≤ (ArithmeticFunction.sigma 3 n : ℝ) := mod_cast pow_le_sigma 3 hn
    have hs1 : (ArithmeticFunction.sigma 1 n : ℝ) ≤ (n : ℝ) ^ 2 := mod_cast sigma_one_le_sq n
    nlinarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) (ArithmeticFunction.sigma 1 n)]
  refine ⟨hnn, isImagAxisPos_of_hasNonnegFourierCoeffs isCuspAnalyticOne_J1 hnn ?_⟩
  rw [qExpansion_one_J1_d24_coeff 1, show ArithmeticFunction.sigma 3 1 = 1 by decide,
    show ArithmeticFunction.sigma 1 1 = 1 by decide]; norm_num

/-- Nonnegativity of the Fourier coefficients of `J₂ = E₂ - E₆` and strict positivity of `J₂(it)`
for `t > 0`. -/
theorem lem_auxineq_J2 : HasNonnegFourierCoeffs J2_d24 ∧ IsImagAxisPos J2_d24 := by
  have hnn : HasNonnegFourierCoeffs J2_d24 := by
    rw [hasNonnegFourierCoeffs_iff]; intro n
    have hc : (qExpansion 1 J2_d24).coeff n =
        ((504 * (ArithmeticFunction.sigma 5 n : ℝ) -
          24 * (ArithmeticFunction.sigma 1 n : ℝ) : ℝ) : ℂ) := by
      rw [qExpansion_one_J2_d24_coeff]; push_cast; rfl
    rw [hc]; refine ⟨Complex.ofReal_im _, ?_⟩; rw [Complex.ofReal_re]
    have hle_nat : ArithmeticFunction.sigma 1 n ≤ ArithmeticFunction.sigma 5 n := by
      rw [ArithmeticFunction.sigma_apply, ArithmeticFunction.sigma_apply]
      refine Finset.sum_le_sum fun d _ ↦ ?_
      rcases eq_or_ne d 0 with rfl | hd <;>
        [simp; exact pow_le_pow_right₀ (Nat.pos_of_ne_zero hd) (by omega)]
    have hle : (ArithmeticFunction.sigma 1 n : ℝ) ≤ (ArithmeticFunction.sigma 5 n : ℝ) :=
      mod_cast hle_nat
    linarith [Nat.cast_nonneg (α := ℝ) (ArithmeticFunction.sigma 1 n)]
  refine ⟨hnn, isImagAxisPos_of_hasNonnegFourierCoeffs isCuspAnalyticOne_J2 hnn ?_⟩
  rw [qExpansion_one_J2_d24_coeff 1, show ArithmeticFunction.sigma 5 1 = 1 by decide,
    show ArithmeticFunction.sigma 1 1 = 1 by decide]; norm_num

/-! ### 3. Monotonicity of `e^{2πt} J₃(it)` and Positivity of `J₃(it)` for `t ≥ 1` -/

/-- `n`-th Fourier coefficient `a_n = 720 n σ₃(n) - (2268 / 5) σ₅(n) - 216 σ₃(n)` of `J₃`. -/
@[nolint defsWithUnderscore]
noncomputable def J3_d24_coeff (n : ℕ) : ℝ :=
  720 * (n : ℝ) * (ArithmeticFunction.sigma 3 n : ℝ) -
    (2268 / 5) * (ArithmeticFunction.sigma 5 n : ℝ) - 216 * (ArithmeticFunction.sigma 3 n : ℝ)

/-- Defining equation for `J3_d24_coeff`. -/
theorem J3_d24_coeff_def (n : ℕ) : J3_d24_coeff n =
    720 * (n : ℝ) * (ArithmeticFunction.sigma 3 n : ℝ) -
      (2268 / 5) * (ArithmeticFunction.sigma 5 n : ℝ) -
      216 * (ArithmeticFunction.sigma 3 n : ℝ) := by rfl

/-- Pointwise evaluation of `J3_d24_coeff`. -/
@[simp] theorem J3_d24_coeff_apply (n : ℕ) : J3_d24_coeff n =
    720 * (n : ℝ) * (ArithmeticFunction.sigma 3 n : ℝ) -
      (2268 / 5) * (ArithmeticFunction.sigma 5 n : ℝ) -
      216 * (ArithmeticFunction.sigma 3 n : ℝ) := by rfl

/-- Explicit `q`-expansion coefficients of `J₃`:
`(qExpansion 1 J3_d24).coeff n = J3_d24_coeff n`. -/
theorem qExpansion_one_J3_d24_coeff (n : ℕ) :
    (qExpansion 1 J3_d24).coeff n = (J3_d24_coeff n : ℂ) := by
  rw [J3_d24_eq_deriv_E4,
    qCoeff_sub ((isCuspAnalyticOne_DE4.const_smul _).add (isCuspAnalyticOne_E6.const_smul _))
      (isCuspAnalyticOne_E4.const_smul _),
    qCoeff_add (isCuspAnalyticOne_DE4.const_smul _) (isCuspAnalyticOne_E6.const_smul _),
    qCoeff_smul isCuspAnalyticOne_DE4, qCoeff_smul isCuspAnalyticOne_E6,
    qCoeff_smul isCuspAnalyticOne_E4, qCoeff_D isCuspAnalyticOne_E4,
    qCoeff_E4, qCoeff_E6, J3_d24_coeff_apply]
  rcases eq_or_ne n 0 with rfl | hn <;> [simp; (simp only [hn, ↓reduceIte]; push_cast; ring)]

private lemma four_mul_sum_Icc_one_cube (n : ℕ) :
    4 * ∑ k ∈ Finset.Icc 1 n, k ^ 3 = (n * (n + 1)) ^ 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by ext x; simp; omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]; ring

/-- Divisor-cube bound `σ₃(n) ≤ (n(n + 1) / 2)²` via `∑_{k=1}^n k³ = (n(n + 1) / 2)²`. -/
theorem sigma_three_le_sq_choose_two (n : ℕ) :
    ArithmeticFunction.sigma 3 n ≤ (n * (n + 1) / 2) ^ 2 := by
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
    rw [← sum_Icc_one_id n, Nat.mul_div_right _ (by omega)]
  have hsum : ∑ k ∈ Finset.Icc 1 n, k ^ 3 = (n * (n + 1) / 2) ^ 2 := by
    have h4 := four_mul_sum_Icc_one_cube n
    have hsq : 4 * (n * (n + 1) / 2) ^ 2 = (n * (n + 1)) ^ 2 := by
      calc 4 * (n * (n + 1) / 2) ^ 2 = (2 * (n * (n + 1) / 2)) ^ 2 := by ring
        _ = (n * (n + 1)) ^ 2 := by rw [h2]
    omega
  rcases eq_or_ne n 0 with rfl | hn; · simp
  calc ArithmeticFunction.sigma 3 n ≤ ∑ k ∈ Finset.Icc 1 n, k ^ 3 := by
        rw [ArithmeticFunction.sigma_apply]
        exact Finset.sum_le_sum_of_subset (divisors_subset_Icc hn)
    _ = (n * (n + 1) / 2) ^ 2 := hsum

/-- Strict negativity `a_n < 0` of the Fourier coefficients of `J₃` for all `n ≥ 2`. -/
theorem J3_d24_coeff_neg {n : ℕ} (hn : 2 ≤ n) : J3_d24_coeff n < 0 := by
  have h2 : 2 * (n * (n + 1) / 2) = n * (n + 1) := by
    rw [← sum_Icc_one_id n, Nat.mul_div_right _ (by omega)]
  have hs3_nat := sigma_three_le_sq_choose_two n
  have hs3 : 4 * (ArithmeticFunction.sigma 3 n : ℝ) ≤ ((n : ℝ) * ((n : ℝ) + 1)) ^ 2 := by
    have h4 : 4 * ArithmeticFunction.sigma 3 n ≤ (n * (n + 1)) ^ 2 := by
      calc 4 * ArithmeticFunction.sigma 3 n ≤ 4 * (n * (n + 1) / 2) ^ 2 := by omega
        _ = (2 * (n * (n + 1) / 2)) ^ 2 := by ring
        _ = (n * (n + 1)) ^ 2 := by rw [h2]
    exact_mod_cast h4
  have h94 : 4 * ((n : ℝ) + 1) ^ 2 ≤ 9 * (n : ℝ) ^ 2 := by
    nlinarith [show (2 : ℝ) ≤ n from mod_cast hn]
  have hns3 : 16 * ((n : ℝ) * (ArithmeticFunction.sigma 3 n : ℝ)) ≤ 9 * (n : ℝ) ^ 5 := by
    have step1 : 16 * ((n : ℝ) * (ArithmeticFunction.sigma 3 n : ℝ)) ≤
        4 * (n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
    have hm := mul_le_mul_of_nonneg_left h94 (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) 3)
    linarith [show (n : ℝ) ^ 3 * (4 * ((n : ℝ) + 1) ^ 2) =
        4 * (n : ℝ) ^ 3 * ((n : ℝ) + 1) ^ 2 by ring,
      show (n : ℝ) ^ 3 * (9 * (n : ℝ) ^ 2) = 9 * (n : ℝ) ^ 5 by ring]
  have hs5_gt : 1 + n ^ 5 ≤ ArithmeticFunction.sigma 5 n := by
    rw [ArithmeticFunction.sigma_apply]
    have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := fun d hd ↦ by
      rcases Finset.mem_insert.mp hd with rfl | hd'
      · exact Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
      · rw [Finset.mem_singleton.mp hd']; exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    calc 1 + n ^ 5 = ∑ d ∈ ({1, n} : Finset ℕ), d ^ 5 := by rw [Finset.sum_pair (by omega)]; ring
      _ ≤ ∑ d ∈ n.divisors, d ^ 5 := Finset.sum_le_sum_of_subset hsub
  have hs5_r : (n : ℝ) ^ 5 + 1 ≤ (ArithmeticFunction.sigma 5 n : ℝ) := by
    have h : ((1 + n ^ 5 : ℕ) : ℝ) ≤ (ArithmeticFunction.sigma 5 n : ℝ) := mod_cast hs5_gt
    push_cast at h; linarith
  have hs3_pos : (0 : ℝ) < ArithmeticFunction.sigma 3 n :=
    mod_cast one_le_sigma 3 (by omega : n ≠ 0)
  rw [J3_d24_coeff_apply]
  linarith [show (0 : ℝ) ≤ (n : ℝ) ^ 5 from pow_nonneg (Nat.cast_nonneg n) 5]

/-- Vanishing imaginary part `(J3_d24 (imagAxis t ht)).im = 0` on the positive imaginary axis. -/
theorem J3_d24_im_eq_zero {t : ℝ} (ht : 0 < t) : (J3_d24 (imagAxis t ht)).im = 0 :=
  (hasSum_imagAxis_of_real_qExpansion isCuspAnalyticOne_J3 J3_d24_coeff
    qExpansion_one_J3_d24_coeff ht).1

private lemma hasSum_shifted_J3_d24 {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ ↦ J3_d24_coeff (m + 2) * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * t))
      (Real.exp (2 * Real.pi * t) * (J3_d24 (imagAxis t ht)).re - 252 / 5) := by
  have hshift := (hasSum_nat_add_iff' 2).mpr
    (hasSum_imagAxis_of_real_qExpansion isCuspAnalyticOne_J3 J3_d24_coeff
      qExpansion_one_J3_d24_coeff ht).2
  have h01 : (∑ i ∈ Finset.range 2, J3_d24_coeff i * Real.exp (-2 * Real.pi * t) ^ i) =
      (252 / 5) * Real.exp (-2 * Real.pi * t) := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [J3_d24_coeff_apply, ArithmeticFunction.map_zero, Nat.cast_zero, mul_zero, sub_self,
      zero_mul, zero_add, pow_one, Nat.cast_one, show ArithmeticFunction.sigma 3 1 = 1 by decide,
      show ArithmeticFunction.sigma 5 1 = 1 by decide]; ring
  rw [h01] at hshift
  have hexp_inv : Real.exp (2 * Real.pi * t) * Real.exp (-2 * Real.pi * t) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hmul := hshift.mul_left (Real.exp (2 * Real.pi * t))
  rw [show Real.exp (2 * Real.pi * t) *
      ((J3_d24 (imagAxis t ht)).re - (252 / 5) * Real.exp (-2 * Real.pi * t)) =
      Real.exp (2 * Real.pi * t) * (J3_d24 (imagAxis t ht)).re - 252 / 5 by
    linear_combination -(252 / 5) * hexp_inv] at hmul
  refine hmul.congr_fun fun m ↦ ?_
  rw [show Real.exp (-2 * Real.pi * t) ^ (m + 2) =
      Real.exp (-2 * Real.pi * t) * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * t) by
    rw [pow_succ', ← Real.exp_nat_mul]; congr 2; ring]
  linear_combination -J3_d24_coeff (m + 2) *
    Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * t) * hexp_inv

/-- Shifted Fourier expansion
`e^{2πt} J₃(it) = 252 / 5 + ∑_{m ≥ 0} a_{m + 2} e^{-2π(m + 1)t}` for `t > 0`. -/
theorem exp_two_pi_mul_J3_d24_re_eq_tsum {t : ℝ} (ht : 0 < t) :
    Real.exp (2 * Real.pi * t) * (J3_d24 (imagAxis t ht)).re =
      252 / 5 + ∑' m : ℕ, J3_d24_coeff (m + 2) *
        Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * t) := by
  linarith [(hasSum_shifted_J3_d24 ht).tsum_eq]

/-- Strict monotonicity of `t ↦ e^{2πt} Re(J₃(it))` on `(0, ∞)`. -/
theorem strictMonoOn_exp_two_pi_mul_J3_d24_re :
    StrictMonoOn (fun t : ℝ ↦
      if ht : 0 < t then Real.exp (2 * Real.pi * t) * (J3_d24 (imagAxis t ht)).re else 0)
      (Set.Ioi 0) := by
  intro t₁ (ht₁ : 0 < t₁) t₂ (ht₂ : 0 < t₂) hlt
  simp only [ht₁, ht₂, ↓reduceDIte, exp_two_pi_mul_J3_d24_re_eq_tsum ht₁,
    exp_two_pi_mul_J3_d24_re_eq_tsum ht₂]
  have hs₁ := (hasSum_shifted_J3_d24 ht₁).summable
  have hs₂ := (hasSum_shifted_J3_d24 ht₂).summable
  have hterm_pos : ∀ m : ℕ, 0 < J3_d24_coeff (m + 2) *
      Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * t₂) -
      J3_d24_coeff (m + 2) * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * t₁) := fun m ↦ by
    have hneg : J3_d24_coeff (m + 2) < 0 := J3_d24_coeff_neg (by omega)
    have hpos : 0 < 2 * Real.pi * ((m + 1 : ℕ) : ℝ) := by positivity
    have hexp : Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * t₂) <
        Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * t₁) := Real.exp_lt_exp.mpr (by nlinarith)
    nlinarith
  have hdiff : 0 < (∑' m : ℕ, J3_d24_coeff (m + 2) *
        Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * t₂)) -
      ∑' m : ℕ, J3_d24_coeff (m + 2) * Real.exp (-2 * Real.pi * ((m + 1 : ℕ) : ℝ) * t₁) := by
    rw [← hs₂.tsum_sub hs₁]
    exact lt_of_lt_of_le (hterm_pos 0) ((hs₂.sub hs₁).le_tsum 0 fun m _ ↦ (hterm_pos m).le)
  linarith

/-- Special value and positivity of `J₃` at `z = i`:
`Re(J₃(i)) = (3 / π - 9 / 10) Re(E₄(i)) > 0`. -/
theorem J3_d24_I_re : (J3_d24 UpperHalfPlane.I).re =
    (3 / Real.pi - 9 / 10) * (ModularForm.E₄ UpperHalfPlane.I).re ∧
      0 < (J3_d24 UpperHalfPlane.I).re := by
  have hc : J3_d24 UpperHalfPlane.I =
      ((3 / Real.pi - 9 / 10 : ℝ) : ℂ) * ModularForm.E₄ UpperHalfPlane.I := by
    rw [J3_d24_apply, E2_I_eq, E6_I_eq]; push_cast; ring
  have hre : (J3_d24 UpperHalfPlane.I).re =
      (3 / Real.pi - 9 / 10) * (ModularForm.E₄ UpperHalfPlane.I).re := by
    rw [hc, Complex.re_ofReal_mul]
  refine ⟨hre, hre ▸ mul_pos ?_ ?_⟩
  · linarith [(div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 10) Real.pi_pos).mpr
      (by linarith [pi_lt_ten_thirds] : 9 * Real.pi < 3 * 10)]
  · rw [← imagAxis_one]; exact isImagAxisPos_E4.re_pos 1 one_pos

/-- Strict positivity `Re(J₃(it)) > 0` for all `t ≥ 1`. -/
theorem J3_d24_re_pos_of_one_le {t : ℝ} (ht1 : 1 ≤ t) (ht : 0 < t) :
    0 < (J3_d24 (imagAxis t ht)).re := by
  have hI : 0 < Real.exp (2 * Real.pi * 1) * (J3_d24 (imagAxis 1 one_pos)).re := by
    rw [imagAxis_one]; exact mul_pos (Real.exp_pos _) J3_d24_I_re.2
  have hle : Real.exp (2 * Real.pi * 1) * (J3_d24 (imagAxis 1 one_pos)).re ≤
      Real.exp (2 * Real.pi * t) * (J3_d24 (imagAxis t ht)).re := by
    simpa [one_pos, ht] using strictMonoOn_exp_two_pi_mul_J3_d24_re.monotoneOn one_pos ht ht1
  exact pos_of_mul_pos_right (lt_of_lt_of_le hI hle) (Real.exp_pos _).le

/-- Strict positivity `Re(J₃(it)) > 0` for all `t ≥ 10 / (3π)`. -/
theorem J3_d24_re_pos_of_ten_div_three_pi_le {t : ℝ} (ht_ge : 10 / (3 * Real.pi) ≤ t)
    (ht : 0 < t) : 0 < (J3_d24 (imagAxis t ht)).re :=
  J3_d24_re_pos_of_one_le (one_lt_ten_div_three_pi.le.trans ht_ge) ht

/-! ### 4. Function `h(t)`, Inversion (Eq. (71)), and Eq. (72) -/

/-- Auxiliary imaginary-axis factor `h(t)` (`0` for `t ≤ 0`). -/
@[nolint defsWithUnderscore]
noncomputable def h_d24 (t : ℝ) : ℝ :=
  if ht : 0 < t then
    7560 * (X8_2 (imagAxis t ht)).re -
      (37 * (ModularForm.E₄ (imagAxis t ht)).re - e2ImagAxis t ^ 2) / 24 *
        (1 / (Real.pi * t ^ 3) - 10 / (3 * Real.pi ^ 2 * t ^ 2)) -
      e2ImagAxis t * (3 / (4 * Real.pi ^ 2 * t ^ 4) - 5 / (3 * Real.pi ^ 3 * t ^ 3)) +
      (3 / (Real.pi ^ 3 * t ^ 5) - 5 / (Real.pi ^ 4 * t ^ 4))
  else 0

/-- Defining equation for `h_d24`. -/
theorem h_d24_def (t : ℝ) : h_d24 t =
    if ht : 0 < t then
      7560 * (X8_2 (imagAxis t ht)).re -
        (37 * (ModularForm.E₄ (imagAxis t ht)).re - e2ImagAxis t ^ 2) / 24 *
          (1 / (Real.pi * t ^ 3) - 10 / (3 * Real.pi ^ 2 * t ^ 2)) -
        e2ImagAxis t * (3 / (4 * Real.pi ^ 2 * t ^ 4) - 5 / (3 * Real.pi ^ 3 * t ^ 3)) +
        (3 / (Real.pi ^ 3 * t ^ 5) - 5 / (Real.pi ^ 4 * t ^ 4))
    else 0 := by rfl

/-- Formula for `h_d24 t` on `(0, ∞)`. -/
theorem h_d24_of_pos {t : ℝ} (ht : 0 < t) : h_d24 t =
    7560 * (X8_2 (imagAxis t ht)).re -
      (37 * (ModularForm.E₄ (imagAxis t ht)).re - e2ImagAxis t ^ 2) / 24 *
        (1 / (Real.pi * t ^ 3) - 10 / (3 * Real.pi ^ 2 * t ^ 2)) -
      e2ImagAxis t * (3 / (4 * Real.pi ^ 2 * t ^ 4) - 5 / (3 * Real.pi ^ 3 * t ^ 3)) +
      (3 / (Real.pi ^ 3 * t ^ 5) - 5 / (Real.pi ^ 4 * t ^ 4)) := by simp [h_d24_def, ht]

/-- Vanishing `h_d24 t = 0` for `t ≤ 0`. -/
theorem h_d24_of_nonpos {t : ℝ} (ht : t ≤ 0) : h_d24 t = 0 := by simp [h_d24_def, not_lt.mpr ht]

private lemma exists_E4_E6_imagAxis_real {t : ℝ} (ht : 0 < t) :
    (∃ e4 : ℝ, (ModularForm.E₄ (imagAxis t ht) : ℂ) = e4) ∧
      ∃ e6 : ℝ, (ModularForm.E₆ (imagAxis t ht) : ℂ) = e6 := by
  refine ⟨⟨(ModularForm.E₄ (imagAxis t ht)).re, Complex.ext (Complex.ofReal_re _).symm
    ((isImagAxisPos_E4.im_eq_zero t ht).trans (Complex.ofReal_im _).symm)⟩, ?_⟩
  have hc : ∀ n : ℕ+, (ArithmeticFunction.sigma 5 n : ℂ) *
      (Real.exp (-2 * Real.pi * t) : ℂ) ^ (n : ℕ) =
      (((ArithmeticFunction.sigma 5 n : ℝ) * Real.exp (-2 * Real.pi * t) ^ (n : ℕ) : ℝ) : ℂ) :=
    fun _ ↦ by simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]
  refine ⟨1 - 504 * ∑' n : ℕ+,
      (ArithmeticFunction.sigma 5 n : ℝ) * Real.exp (-2 * Real.pi * t) ^ (n : ℕ), ?_⟩
  rw [E6_eq_tsum, cexp_two_pi_I_imagAxis, (tsum_congr hc).trans (Complex.ofReal_tsum _).symm]
  push_cast; rfl

private lemma smul_7560_X8_2_re {t : ℝ} (ht : 0 < t) : 7560 * (X8_2 (imagAxis t ht)).re =
    (-7 * e2ImagAxis t ^ 2 * (ModularForm.E₄ (imagAxis t ht)).re +
      2 * e2ImagAxis t * (ModularForm.E₆ (imagAxis t ht)).re +
      5 * (ModularForm.E₄ (imagAxis t ht)).re ^ 2) / 48 := by
  obtain ⟨⟨e4, he4⟩, ⟨e6, he6⟩⟩ := exists_E4_E6_imagAxis_real ht
  have h := congrFun smul_7560_X8_2_eq (imagAxis t ht)
  simp only [Pi.smul_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul, zsmul_eq_mul,
    nsmul_eq_mul, E2_imagAxis_eq_ofReal ht, he4, he6] at h
  have hr : 7560 * (X8_2 (imagAxis t ht)).re =
      ((1 / 48 : ℂ) * (-7 * ((e2ImagAxis t : ℂ) ^ 2 * e4) +
        2 * ((e2ImagAxis t : ℂ) * e6) + 5 * (e4 : ℂ) ^ 2)).re := by
    simpa [Complex.re_ofReal_mul] using congrArg Complex.re h
  have hcast : ((1 / 48 : ℂ) * (-7 * ((e2ImagAxis t : ℂ) ^ 2 * e4) +
      2 * ((e2ImagAxis t : ℂ) * e6) + 5 * (e4 : ℂ) ^ 2)) =
      (((-7 * e2ImagAxis t ^ 2 * e4 + 2 * e2ImagAxis t * e6 + 5 * e4 ^ 2) / 48 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hr, hcast, Complex.ofReal_re, he4, he6, Complex.ofReal_re, Complex.ofReal_re]

private lemma E4_re_imagAxis_inv {t : ℝ} (ht : 0 < t) :
    (ModularForm.E₄ (imagAxis (1 / t) (one_div_pos.mpr ht))).re =
      t ^ 4 * (ModularForm.E₄ (imagAxis t ht)).re := by
  obtain ⟨⟨e4, he4⟩, _⟩ := exists_E4_E6_imagAxis_real ht
  have h := congrArg Complex.re (E4_imagAxis_inv t ht)
  rw [he4, show (t : ℂ) ^ 4 * (e4 : ℂ) = ((t ^ 4 * e4 : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re] at h
  rw [he4, Complex.ofReal_re, h]

private lemma E6_re_imagAxis_inv {t : ℝ} (ht : 0 < t) :
    (ModularForm.E₆ (imagAxis (1 / t) (one_div_pos.mpr ht))).re =
      -t ^ 6 * (ModularForm.E₆ (imagAxis t ht)).re := by
  obtain ⟨_, ⟨e6, he6⟩⟩ := exists_E4_E6_imagAxis_real ht
  have h := congrArg Complex.re (E6_imagAxis_inv t ht)
  rw [he6, show -(t : ℂ) ^ 6 * (e6 : ℂ) = ((-t ^ 6 * e6 : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re] at h
  rw [he6, Complex.ofReal_re, h]

/-- `S`-inversion identity for `t⁻⁸ h(1 / t)` along the positive imaginary axis. -/
theorem htinv {t : ℝ} (ht : 0 < t) : t ^ (-8 : ℤ) * h_d24 (1 / t) =
    7560 * (X8_2 (imagAxis t ht)).re + (1 / (Real.pi * t)) *
      (((7 * e2ImagAxis t * (ModularForm.E₄ (imagAxis t ht)).re -
          (ModularForm.E₆ (imagAxis t ht)).re) / 4 -
        (37 * (ModularForm.E₄ (imagAxis t ht)).re - e2ImagAxis t ^ 2) / 24) -
        (1 / (Real.pi * t)) *
          ((5 * e2ImagAxis t ^ 2 + 4 * (ModularForm.E₄ (imagAxis t ht)).re) / 36 -
            e2ImagAxis t / 4)) := by
  have ht' : 0 < 1 / t := one_div_pos.mpr ht
  have ht0 : t ≠ 0 := ht.ne'; have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  rw [h_d24_of_pos ht', smul_7560_X8_2_re ht', smul_7560_X8_2_re ht,
    e2ImagAxis_inv ht, E4_re_imagAxis_inv ht, E6_re_imagAxis_inv ht,
    show t ^ (-8 : ℤ) = (t ^ 8)⁻¹ by simp]
  field_simp; ring

/-- Reduction of the inhomogeneous expression to `(7 / 4) Re(J₃(it))` for `t ≥ 10 / (3π)`. -/
theorem d24hardernonhomo2 {t : ℝ} (ht_ge : 10 / (3 * Real.pi) ≤ t) (ht : 0 < t) :
    (7 / 4 : ℝ) * (J3_d24 (imagAxis t ht)).re <
      ((7 * e2ImagAxis t * (ModularForm.E₄ (imagAxis t ht)).re -
          (ModularForm.E₆ (imagAxis t ht)).re) / 4 -
        (37 * (ModularForm.E₄ (imagAxis t ht)).re - e2ImagAxis t ^ 2) / 24) -
        (1 / (Real.pi * t)) *
          ((5 * e2ImagAxis t ^ 2 + 4 * (ModularForm.E₄ (imagAxis t ht)).re) / 36 -
            e2ImagAxis t / 4) := by
  obtain ⟨⟨e4, he4⟩, ⟨e6, he6⟩⟩ := exists_E4_E6_imagAxis_real ht
  have hJ1_re : (J1_d24 (imagAxis t ht)).re =
      (5 * e2ImagAxis t ^ 2 + 4 * e4) / 36 - e2ImagAxis t / 4 := by
    have hc : J1_d24 (imagAxis t ht) =
        (((5 * e2ImagAxis t ^ 2 + 4 * e4) / 36 - e2ImagAxis t / 4 : ℝ) : ℂ) := by
      rw [J1_d24_apply, E2_imagAxis_eq_ofReal ht, he4]; push_cast; ring
    rw [hc, Complex.ofReal_re]
  have hJ2_re : (J2_d24 (imagAxis t ht)).re = e2ImagAxis t - e6 := by
    have hc : J2_d24 (imagAxis t ht) = ((e2ImagAxis t - e6 : ℝ) : ℂ) := by
      rw [J2_d24_apply, E2_imagAxis_eq_ofReal ht, he6]; push_cast; rfl
    rw [hc, Complex.ofReal_re]
  have hJ3_re : (J3_d24 (imagAxis t ht)).re =
      e2ImagAxis t * e4 - (1 / 10) * e6 - (9 / 10) * e4 := by
    have hc : J3_d24 (imagAxis t ht) =
        ((e2ImagAxis t * e4 - (1 / 10) * e6 - (9 / 10) * e4 : ℝ) : ℂ) := by
      rw [J3_d24_apply, E2_imagAxis_eq_ofReal ht, he4, he6]; push_cast; ring
    rw [hc, Complex.ofReal_re]
  have hinv_le : 1 / (Real.pi * t) ≤ 3 / 10 := by
    have hm := mul_le_mul_of_nonneg_left ht_ge (by positivity : 0 ≤ 3 * Real.pi)
    rw [mul_div_cancel₀ _ (by positivity)] at hm
    exact (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hJ1_pos : 0 < (J1_d24 (imagAxis t ht)).re := lem_auxineq_J1.2.re_pos t ht
  have hJ2_pos : 0 < (J2_d24 (imagAxis t ht)).re := lem_auxineq_J2.2.re_pos t ht
  have hmul_le := mul_le_mul_of_nonneg_right hinv_le hJ1_pos.le
  rw [hJ1_re] at hmul_le; rw [hJ2_re] at hJ2_pos
  rw [he4, he6, Complex.ofReal_re, Complex.ofReal_re, hJ3_re]; linarith

/-- Positivity of the inhomogeneous Eisenstein combination in `htinv` for `t ≥ 10 / (3π)`. -/
theorem d24hardernonhomo {t : ℝ} (ht_ge : 10 / (3 * Real.pi) ≤ t) (ht : 0 < t) :
    0 < ((7 * e2ImagAxis t * (ModularForm.E₄ (imagAxis t ht)).re -
        (ModularForm.E₆ (imagAxis t ht)).re) / 4 -
      (37 * (ModularForm.E₄ (imagAxis t ht)).re - e2ImagAxis t ^ 2) / 24) -
      (1 / (Real.pi * t)) *
        ((5 * e2ImagAxis t ^ 2 + 4 * (ModularForm.E₄ (imagAxis t ht)).re) / 36 -
          e2ImagAxis t / 4) :=
  lt_trans (mul_pos (by norm_num) (J3_d24_re_pos_of_ten_div_three_pi_le ht_ge ht))
    (d24hardernonhomo2 ht_ge ht)

/-- Strict positivity `0 < h(t)` for all `t ∈ (0, 3π / 10]`. -/
theorem h_d24_pos_on_Ioc {t : ℝ} (ht : t ∈ Set.Ioc 0 (3 * Real.pi / 10)) : 0 < h_d24 t := by
  set u := 1 / t; have hu : 0 < u := one_div_pos.mpr ht.1
  have hu_ge : 10 / (3 * Real.pi) ≤ u := by
    have hle := one_div_le_one_div_of_le ht.1 ht.2; rwa [one_div_div] at hle
  have hinv := htinv hu; rw [one_div_one_div] at hinv
  have hX8 : 0 < (X8_2 (imagAxis u hu)).re := isImagAxisPos_X8_2.re_pos u hu
  have hnh : 0 < (1 / (Real.pi * u)) *
      (((7 * e2ImagAxis u * (ModularForm.E₄ (imagAxis u hu)).re -
          (ModularForm.E₆ (imagAxis u hu)).re) / 4 -
        (37 * (ModularForm.E₄ (imagAxis u hu)).re - e2ImagAxis u ^ 2) / 24) -
        (1 / (Real.pi * u)) *
          ((5 * e2ImagAxis u ^ 2 + 4 * (ModularForm.E₄ (imagAxis u hu)).re) / 36 -
            e2ImagAxis u / 4)) :=
    mul_pos (by positivity) (d24hardernonhomo hu_ge hu)
  exact pos_of_mul_pos_right (by linarith : 0 < u ^ (-8 : ℤ) * h_d24 t) (zpow_pos hu (-8 : ℤ)).le

end Papers.arxiv_2406_14659
