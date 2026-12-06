module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seewoo Lee, "Algebraic proof of modular
   form inequalities for optimal sphere packings", arXiv:2406.14659,
   https://arxiv.org/abs/2406.14659v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_14659.QuasiModularPosDefs

import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic

/-!
# Imaginary-Axis Calculus for Quasimodular Forms, `E₂`, `Δ`, and `η`

Imaginary-axis derivatives and real restrictions (`e2ImagAxis`, `deltaImagAxis`, `etaImagAxis`)
of holomorphic functions on `ℍ`, together with the unique zero of `D Δ = E₂ Δ` on `(0, ∞)` and
asymptotic/uniform bounds on `η(it)` needed for improper-integral anti-Serre solutions in
Section 3 of `arXiv:2406.14659`.

## Main declarations

- `hasDerivAt_comp_imagAxis`, `hasDerivAt_clm_comp_imagAxis`, `hasDerivAt_re_comp_imagAxis`,
  `hasDerivAt_im_comp_imagAxis`, `contDiffOn_clm_comp_imagAxis`, `contDiffOn_re_comp_imagAxis`,
  `iteratedDeriv_re_comp_imagAxis`.
- `e2ImagAxis`, `E2_imagAxis_eq_ofReal`, `e2ImagAxis_one`, `e2ImagAxis_inv`,
  `contDiffOn_e2ImagAxis`, `strictMonoOn_e2ImagAxis`.
- `existsUnique_imagAxis_zero_normalizedDerivOfComplex_discriminant`,
  `normalizedDerivOfComplex_discriminant_has_zero_on_imagAxis`.
- `deltaImagAxis`, `discriminant_imagAxis_eq_ofReal`, `deltaImagAxis_pos`, `deltaImagAxis_lt_exp`,
  `deltaImagAxis_inv`, `hasDerivAt_deltaImagAxis`, `contDiffOn_deltaImagAxis`.
- `etaImagAxis`, `eta_imagAxis_eq_ofReal`, `etaImagAxis_pos`,
  `deltaImagAxis_rpow_eq_etaImagAxis_rpow`, `contDiffOn_etaImagAxis`,
  `etaImagAxis_inv_rpow_bound`.
-/

public section

open UpperHalfPlane hiding I σ
open Real Complex Filter Topology Derivative
open scoped MatrixGroups ModularForm Manifold ContDiff

namespace Papers.arxiv_2406_14659

/-- Along `u ↦ i u`, any holomorphic `F : ℍ → ℂ` satisfies `d/dt F(it) = -2π (D F)(it)`. -/
theorem hasDerivAt_comp_imagAxis {F : ℍ → ℂ} (hF : MDiff F) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ if hu : 0 < u then F (imagAxis u hu) else 0)
      (-2 * Real.pi * D F (imagAxis t ht)) t := by
  have hFdiff : DifferentiableAt ℂ (F ∘ ofComplex) (Complex.I * (t : ℂ)) := by
    rw [← coe_imagAxis t ht]; exact UpperHalfPlane.mdifferentiableAt_iff.mp (hF (imagAxis t ht))
  have hφ : HasDerivAt (fun u : ℝ ↦ Complex.I * (u : ℂ)) Complex.I t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul Complex.I
  have hval : Complex.I • deriv (F ∘ ofComplex) (Complex.I * (t : ℂ)) =
      -2 * Real.pi * D F (imagAxis t ht) := by
    rw [smul_eq_mul, ← coe_imagAxis t ht]
    change Complex.I * _ = -2 * Real.pi * ((2 * Real.pi * Complex.I)⁻¹ * _)
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    field_simp; rw [Complex.I_sq]; ring
  refine ((hFdiff.hasDerivAt.scomp t hφ).congr_deriv hval).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u)
  have him : 0 < (Complex.I * (u : ℂ)).im := by simpa using hu
  simp only [hu, ↓reduceDIte, Function.comp_apply, ofComplex_apply_of_im_pos him, imagAxis_def]

theorem hasDerivAt_clm_comp_imagAxis (L : ℂ →L[ℝ] ℝ) {F : ℍ → ℂ} (hF : MDiff F)
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ if hu : 0 < u then L (F (imagAxis u hu)) else 0)
      (-2 * Real.pi * L (D F (imagAxis t ht))) t := by
  have hlin : L (-2 * (Real.pi : ℂ) * D F (imagAxis t ht)) =
      -2 * Real.pi * L (D F (imagAxis t ht)) := by
    rw [show -2 * (Real.pi : ℂ) * D F (imagAxis t ht) = (-2 * Real.pi : ℝ) • D F (imagAxis t ht)
      by rw [Complex.real_smul]; push_cast; ring, L.map_smul, smul_eq_mul]
  refine ((L.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_comp_imagAxis hF ht)).congr_deriv
    hlin).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u); simp [hu]

theorem hasDerivAt_re_comp_imagAxis {F : ℍ → ℂ} (hF : MDiff F) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ if hu : 0 < u then (F (imagAxis u hu)).re else 0)
      (-2 * Real.pi * (D F (imagAxis t ht)).re) t :=
  hasDerivAt_clm_comp_imagAxis Complex.reCLM hF ht

theorem hasDerivAt_im_comp_imagAxis {F : ℍ → ℂ} (hF : MDiff F) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ if hu : 0 < u then (F (imagAxis u hu)).im else 0)
      (-2 * Real.pi * (D F (imagAxis t ht)).im) t :=
  hasDerivAt_clm_comp_imagAxis Complex.imCLM hF ht

theorem contDiffOn_clm_comp_imagAxis (L : ℂ →L[ℝ] ℝ) {F : ℍ → ℂ} (hF : MDiff F) :
    ContDiffOn ℝ ∞ (fun u : ℝ ↦ if hu : 0 < u then L (F (imagAxis u hu)) else 0) (Set.Ioi 0) := by
  have hcF : ContDiffOn ℝ ∞ (F ∘ ofComplex) upperHalfPlaneSet :=
    (((UpperHalfPlane.mdifferentiable_iff.mp hF).analyticOnNhd isOpen_upperHalfPlaneSet).contDiffOn
      isOpen_upperHalfPlaneSet.uniqueDiffOn).restrict_scalars ℝ
  have hφ : ContDiff ℝ ∞ (fun u : ℝ ↦ Complex.I * (u : ℂ)) :=
    contDiff_const.mul Complex.ofRealCLM.contDiff
  have hmaps : Set.MapsTo (fun u : ℝ ↦ Complex.I * (u : ℂ)) (Set.Ioi 0) upperHalfPlaneSet :=
    fun _ (hu : 0 < _) ↦ by simpa using hu
  refine (L.contDiff.comp_contDiffOn (hcF.comp hφ.contDiffOn hmaps)).congr fun u (hu : 0 < u) ↦ ?_
  have him : 0 < (Complex.I * (u : ℂ)).im := by simpa using hu
  simp only [hu, ↓reduceDIte, Function.comp_apply, ofComplex_apply_of_im_pos him, imagAxis_def]

theorem contDiffOn_re_comp_imagAxis {F : ℍ → ℂ} (hF : MDiff F) :
    ContDiffOn ℝ ∞ (fun u : ℝ ↦ if hu : 0 < u then (F (imagAxis u hu)).re else 0) (Set.Ioi 0) :=
  contDiffOn_clm_comp_imagAxis Complex.reCLM hF

theorem iteratedDeriv_re_comp_imagAxis {F : ℍ → ℂ} (hF : MDiff F) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv k (fun u : ℝ ↦ if hu : 0 < u then (F (imagAxis u hu)).re else 0) t =
      (-2 * Real.pi) ^ k * ((D^[k] F) (imagAxis t ht)).re := by
  induction k generalizing F with
  | zero => simp [ht]
  | succ k ih =>
    have hev : deriv (fun u : ℝ ↦ if hu : 0 < u then (F (imagAxis u hu)).re else 0) =ᶠ[𝓝 t]
        fun u : ℝ ↦ (-2 * Real.pi) * (if hu : 0 < u then (D F (imagAxis u hu)).re else 0) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with u (hu : 0 < u)
      simp only [hu, ↓reduceDIte, (hasDerivAt_re_comp_imagAxis hF hu).deriv]
    rw [iteratedDeriv_succ', (hev.iteratedDeriv k).eq_of_nhds, iteratedDeriv_const_mul_field,
      ih (normalizedDerivOfComplex_mdifferentiable hF), Function.iterate_succ_apply, pow_succ]; ring

/-- Real restriction `t ↦ Re(E₂(it))` of `E₂` to `(0, ∞)` (`0` for `t ≤ 0`). -/
@[nolint defsWithUnderscore]
noncomputable def e2ImagAxis (t : ℝ) : ℝ :=
  if ht : 0 < t then (EisensteinSeries.E2 (imagAxis t ht)).re else 0

theorem e2ImagAxis_def (t : ℝ) :
    e2ImagAxis t = if ht : 0 < t then (EisensteinSeries.E2 (imagAxis t ht)).re else 0 := by rfl

theorem e2ImagAxis_of_pos {t : ℝ} (ht : 0 < t) :
    e2ImagAxis t = (EisensteinSeries.E2 (imagAxis t ht)).re := by simp [e2ImagAxis_def, ht]

private lemma E2_imagAxis_series {t : ℝ} (ht : 0 < t) :
    EisensteinSeries.E2 (imagAxis t ht) = ((1 - 24 * ∑' n : ℕ+,
      (ArithmeticFunction.sigma 1 n : ℝ) * Real.exp (-2 * Real.pi * t) ^ (n : ℕ) : ℝ) : ℂ) ∧
      Summable (fun n : ℕ+ ↦
        (ArithmeticFunction.sigma 1 n : ℝ) * Real.exp (-2 * Real.pi * t) ^ (n : ℕ)) := by
  have hc : ∀ n : ℕ+, (ArithmeticFunction.sigma 1 n : ℂ) *
      (Real.exp (-2 * Real.pi * t) : ℂ) ^ (n : ℕ) =
      (((ArithmeticFunction.sigma 1 n : ℝ) * Real.exp (-2 * Real.pi * t) ^ (n : ℕ) : ℝ) : ℂ) :=
    fun _ ↦ by simp only [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow]
  refine ⟨by rw [E2_eq_tsum, cexp_two_pi_I_imagAxis,
    (tsum_congr hc).trans (Complex.ofReal_tsum _).symm]; push_cast; rfl, ?_⟩
  exact (Complex.reCLM.summable (summable_sigma_mul_cexp_pnat (le_refl 1) (imagAxis t ht))).congr
    fun n ↦ by rw [Complex.reCLM_apply, cexp_two_pi_I_imagAxis, hc n, Complex.ofReal_re]

theorem E2_imagAxis_eq_ofReal {t : ℝ} (ht : 0 < t) :
    EisensteinSeries.E2 (imagAxis t ht) = (e2ImagAxis t : ℂ) :=
  Complex.ext (by rw [Complex.ofReal_re, ← e2ImagAxis_of_pos ht])
    (by rw [(E2_imagAxis_series ht).1, Complex.ofReal_im, Complex.ofReal_im])

@[simp] theorem e2ImagAxis_one : e2ImagAxis 1 = 3 / Real.pi := by
  rw [e2ImagAxis_of_pos one_pos, imagAxis_one, E2_I_eq]; norm_cast

theorem e2ImagAxis_inv {t : ℝ} (ht : 0 < t) :
    e2ImagAxis (1 / t) = -t ^ 2 * e2ImagAxis t + 6 * t / Real.pi := by
  have h := congrArg Complex.re (E2_imagAxis_inv t ht)
  rwa [← e2ImagAxis_of_pos (one_div_pos.mpr ht), E2_imagAxis_eq_ofReal ht,
    show -(t : ℂ) ^ 2 * (e2ImagAxis t : ℂ) + 6 * (t : ℂ) / Real.pi =
      ((-t ^ 2 * e2ImagAxis t + 6 * t / Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re] at h

theorem contDiffOn_e2ImagAxis : ContDiffOn ℝ ∞ e2ImagAxis (Set.Ioi 0) :=
  (contDiffOn_re_comp_imagAxis E2_mdifferentiable).congr fun _ (hu : 0 < _) ↦ by
    rw [e2ImagAxis_of_pos hu]; simp [hu]

/-- Strict monotonicity of `t ↦ E₂(it)` on `(0, ∞)`. -/
theorem strictMonoOn_e2ImagAxis : StrictMonoOn e2ImagAxis (Set.Ioi 0) := by
  intro t₁ (ht₁ : 0 < t₁) t₂ (ht₂ : 0 < t₂) hlt
  obtain ⟨he₁, hs₁⟩ := E2_imagAxis_series ht₁; obtain ⟨he₂, hs₂⟩ := E2_imagAxis_series ht₂
  have hsig1 : ArithmeticFunction.sigma 1 1 = 1 := by decide
  have h1 : 0 < (ArithmeticFunction.sigma 1 (1 : ℕ+) : ℝ) * Real.exp (-2 * Real.pi * t₁) ^ (1 : ℕ) -
      (ArithmeticFunction.sigma 1 (1 : ℕ+) : ℝ) * Real.exp (-2 * Real.pi * t₂) ^ (1 : ℕ) := by
    simp only [PNat.one_coe, hsig1, pow_one, Nat.cast_one, one_mul, sub_pos]
    exact Real.exp_lt_exp.mpr (by nlinarith [Real.pi_pos])
  have hts : 0 < (∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℝ) *
        Real.exp (-2 * Real.pi * t₁) ^ (n : ℕ)) -
      ∑' n : ℕ+, (ArithmeticFunction.sigma 1 n : ℝ) * Real.exp (-2 * Real.pi * t₂) ^ (n : ℕ) := by
    rw [← hs₁.tsum_sub hs₂]
    refine lt_of_lt_of_le h1 ((hs₁.sub hs₂).le_tsum (1 : ℕ+) fun n _ ↦ sub_nonneg.mpr ?_)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le
      (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])) _) (Nat.cast_nonneg _)
  rw [e2ImagAxis_of_pos ht₁, e2ImagAxis_of_pos ht₂, he₁, he₂, Complex.ofReal_re, Complex.ofReal_re]
  linarith

/-- Unique zero of `D Δ = E₂ Δ` on `(0, ∞)` (`Δ ∈ \QM_{12}^{0, +}`, while `D Δ` vanishes once). -/
theorem existsUnique_imagAxis_zero_normalizedDerivOfComplex_discriminant :
    ∃! t : ℝ, ∃ ht : 0 < t, D ModularForm.discriminant (imagAxis t ht) = 0 := by
  have h13_pos : (0 : ℝ) < 1 / 3 := by positivity
  have h3_pos : (0 : ℝ) < 3 := by positivity
  have he2_1 : 0 < e2ImagAxis 1 := by rw [e2ImagAxis_one]; positivity
  have he2_3 : 3 / Real.pi < e2ImagAxis 3 := by
    rw [← e2ImagAxis_one]; exact strictMonoOn_e2ImagAxis one_pos h3_pos (by norm_num)
  have he2_13 : e2ImagAxis (1 / 3) < 0 := by
    rw [e2ImagAxis_inv h3_pos]; linarith [neg_neg_of_pos (by positivity : 0 < 9 / Real.pi),
      show -9 * (3 / Real.pi) + 6 * 3 / Real.pi = -(9 / Real.pi) by ring]
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := intermediate_value_Icc (by norm_num : (1 / 3 : ℝ) ≤ 1)
    (contDiffOn_e2ImagAxis.continuousOn.mono fun _ hx ↦ lt_of_lt_of_le h13_pos hx.1)
    ⟨he2_13.le, he2_1.le⟩
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le h13_pos ht₀_mem.1
  have hzero_iff : ∀ {t : ℝ} (ht : 0 < t),
      D ModularForm.discriminant (imagAxis t ht) = 0 ↔ e2ImagAxis t = 0 := fun ht ↦ by
    rw [normalizedDerivOfComplex_discriminant, Pi.mul_apply,
      mul_eq_zero_iff_right (isImagAxisPos_discriminant.ne_zero _ ht),
      E2_imagAxis_eq_ofReal ht, Complex.ofReal_eq_zero]
  exact ⟨t₀, ⟨ht₀_pos, (hzero_iff ht₀_pos).mpr ht₀_eq⟩, fun y ⟨hy_pos, hy_z⟩ ↦
    strictMonoOn_e2ImagAxis.injOn hy_pos ht₀_pos (((hzero_iff hy_pos).mp hy_z).trans ht₀_eq.symm)⟩

theorem normalizedDerivOfComplex_discriminant_has_zero_on_imagAxis :
    IsPosQuasiModular ⊤ 12 0 ModularForm.discriminant ∧
      ∃ t > 0, ∀ ht : 0 < t, D ModularForm.discriminant (imagAxis t ht) = 0 := by
  obtain ⟨t₀, ⟨ht₀, hz₀⟩, _⟩ := existsUnique_imagAxis_zero_normalizedDerivOfComplex_discriminant
  exact ⟨discriminant_posQuasiModular_not_completelyPos.1, t₀, ht₀, fun _ ↦ hz₀⟩

/-- Real restriction `t ↦ Re(Δ(it))` of `Δ` to `(0, ∞)` (`0` for `t ≤ 0`). -/
@[nolint defsWithUnderscore]
noncomputable def deltaImagAxis (t : ℝ) : ℝ :=
  if ht : 0 < t then (ModularForm.discriminant (imagAxis t ht)).re else 0

theorem deltaImagAxis_def (t : ℝ) :
    deltaImagAxis t = if ht : 0 < t then (ModularForm.discriminant (imagAxis t ht)).re else 0 := by
  rfl

theorem deltaImagAxis_of_pos {t : ℝ} (ht : 0 < t) :
    deltaImagAxis t = (ModularForm.discriminant (imagAxis t ht)).re := by
  simp [deltaImagAxis_def, ht]

theorem discriminant_imagAxis_eq_ofReal {t : ℝ} (ht : 0 < t) :
    ModularForm.discriminant (imagAxis t ht) = (deltaImagAxis t : ℂ) :=
  Complex.ext (by rw [Complex.ofReal_re, ← deltaImagAxis_of_pos ht])
    (by rw [isImagAxisPos_discriminant.im_eq_zero t ht, Complex.ofReal_im])

theorem deltaImagAxis_pos {t : ℝ} (ht : 0 < t) : 0 < deltaImagAxis t := by
  rw [deltaImagAxis_of_pos ht]; exact isImagAxisPos_discriminant.re_pos t ht

theorem deltaImagAxis_lt_exp {t : ℝ} (ht : 0 < t) :
    deltaImagAxis t < Real.exp (-2 * Real.pi * t) := by
  rw [deltaImagAxis_of_pos ht]; exact (discriminant_imagAxis_lt_exp t ht).2

theorem deltaImagAxis_inv {t : ℝ} (ht : 0 < t) :
    deltaImagAxis (1 / t) = t ^ 12 * deltaImagAxis t := by
  have h := congrArg Complex.re (discriminant_imagAxis_inv t ht)
  rwa [← deltaImagAxis_of_pos (one_div_pos.mpr ht), discriminant_imagAxis_eq_ofReal ht,
    show (t : ℂ) ^ 12 * (deltaImagAxis t : ℂ) = ((t ^ 12 * deltaImagAxis t : ℝ) : ℂ) by
      push_cast; rfl, Complex.ofReal_re] at h

theorem hasDerivAt_deltaImagAxis {t : ℝ} (ht : 0 < t) :
    HasDerivAt deltaImagAxis (-2 * Real.pi * e2ImagAxis t * deltaImagAxis t) t := by
  have hΔ : MDiff ModularForm.discriminant := CuspForm.discriminant.holo'
  refine ((hasDerivAt_re_comp_imagAxis hΔ ht).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ (deltaImagAxis_def u).symm)
  rw [normalizedDerivOfComplex_discriminant, Pi.mul_apply, E2_imagAxis_eq_ofReal ht,
    discriminant_imagAxis_eq_ofReal ht, ← Complex.ofReal_mul, Complex.ofReal_re]; ring

theorem contDiffOn_deltaImagAxis : ContDiffOn ℝ ∞ deltaImagAxis (Set.Ioi 0) :=
  (contDiffOn_re_comp_imagAxis (F := ModularForm.discriminant) CuspForm.discriminant.holo').congr
    fun _ (hu : 0 < _) ↦ by rw [deltaImagAxis_of_pos hu]; simp [hu]

/-- Real restriction `t ↦ Re(η(it))` of Dedekind `η` to `(0, ∞)` (`0` for `t ≤ 0`). -/
@[nolint defsWithUnderscore]
noncomputable def etaImagAxis (t : ℝ) : ℝ :=
  if ht : 0 < t then (ModularForm.eta (imagAxis t ht)).re else 0

theorem etaImagAxis_def (t : ℝ) :
    etaImagAxis t = if ht : 0 < t then (ModularForm.eta (imagAxis t ht)).re else 0 := by rfl

theorem etaImagAxis_of_pos {t : ℝ} (ht : 0 < t) :
    etaImagAxis t = (ModularForm.eta (imagAxis t ht)).re := by simp [etaImagAxis_def, ht]

private lemma eta_imagAxis_eq_real_prod {t : ℝ} (ht : 0 < t) :
    ModularForm.eta (imagAxis t ht) = ((Real.exp (-Real.pi * t / 12) *
      ∏' n : ℕ, (1 - Real.exp (-2 * Real.pi * t) ^ (n + 1)) : ℝ) : ℂ) := by
  set r := Real.exp (-2 * Real.pi * t)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hmult : Multipliable fun n : ℕ ↦ 1 - r ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul (𝕜 := ℝ)
      (by simpa [Real.norm_of_nonneg hr0.le] using hr1) 1
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (imagAxis t ht : ℂ) / 24) =
      (Real.exp (-Real.pi * t / 12) : ℂ) := by
    rw [coe_imagAxis, Complex.ofReal_exp]; congr 1; push_cast
    linear_combination (Real.pi * t / 12) * Complex.I_mul_I
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, hexp, cexp_two_pi_I_imagAxis,
    show Real.exp (-2 * Real.pi * t) = r from rfl,
    show (∏' n : ℕ, (1 - (r : ℂ) ^ (n + 1))) = ((∏' n : ℕ, (1 - r ^ (n + 1)) : ℝ) : ℂ) by
      simpa using (hmult.hasProd.map Complex.ofRealHom Complex.continuous_ofReal).tprod_eq,
    Complex.ofReal_mul]

theorem eta_imagAxis_eq_ofReal {t : ℝ} (ht : 0 < t) :
    ModularForm.eta (imagAxis t ht) = (etaImagAxis t : ℂ) := by
  rw [etaImagAxis_of_pos ht, eta_imagAxis_eq_real_prod ht, Complex.ofReal_re]

theorem etaImagAxis_pos {t : ℝ} (ht : 0 < t) : 0 < etaImagAxis t := by
  obtain ⟨hp, _⟩ := tprod_one_sub_pow_pos_and_lt_one (Real.exp_pos (-2 * Real.pi * t))
    (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
  rw [etaImagAxis_of_pos ht, eta_imagAxis_eq_real_prod ht, Complex.ofReal_re]
  exact mul_pos (Real.exp_pos _) hp

theorem deltaImagAxis_rpow_eq_etaImagAxis_rpow {t : ℝ} (ht : 0 < t) (k : ℝ) :
    deltaImagAxis t ^ (k / 12) = etaImagAxis t ^ (2 * k) := by
  have hpow : deltaImagAxis t = etaImagAxis t ^ 24 := by
    have h := congrArg Complex.re (discriminant_eq_eta_pow (imagAxis t ht))
    rwa [discriminant_imagAxis_eq_ofReal ht, eta_imagAxis_eq_ofReal ht, ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.ofReal_re] at h
  rw [hpow, ← Real.rpow_natCast (etaImagAxis t) 24, ← Real.rpow_mul (etaImagAxis_pos ht).le]
  congr 1; ring

theorem contDiffOn_etaImagAxis : ContDiffOn ℝ ∞ etaImagAxis (Set.Ioi 0) := by
  refine (contDiffOn_deltaImagAxis.rpow_const_of_ne (p := (1 / 24 : ℝ)) fun _ ht ↦
    (deltaImagAxis_pos ht).ne').congr fun t (ht : 0 < t) ↦ ?_
  rw [show (1 / 24 : ℝ) = (1 / 2 : ℝ) / 12 by norm_num,
    deltaImagAxis_rpow_eq_etaImagAxis_rpow ht (1 / 2)]; norm_num [Real.rpow_one]

private lemma etaImagAxis_bounds_of_one_le :
    let cEta := ∏' n : ℕ, (1 - Real.exp (-2 * Real.pi) ^ (n + 1))
    0 < cEta ∧ ∀ {u : ℝ}, 1 ≤ u →
      cEta * Real.exp (-Real.pi * u / 12) ≤ etaImagAxis u ∧
        etaImagAxis u ≤ Real.exp (-Real.pi * u / 12) := by
  intro cEta
  set r₁ := Real.exp (-2 * Real.pi)
  have hr₁0 : 0 < r₁ := Real.exp_pos _
  have hr₁1 : r₁ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  obtain ⟨hcpos, _⟩ := tprod_one_sub_pow_pos_and_lt_one hr₁0 hr₁1
  have hmult₁ : Multipliable fun n : ℕ ↦ 1 - r₁ ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul (𝕜 := ℝ)
      (by simpa [Real.norm_of_nonneg hr₁0.le] using hr₁1) 1
  refine ⟨hcpos, fun {u} hu1 ↦ ?_⟩
  have hu : 0 < u := by linarith
  set r₂ := Real.exp (-2 * Real.pi * u)
  have hr₂0 : 0 < r₂ := Real.exp_pos _
  have hr₂1 : r₂ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hr₂_le : r₂ ≤ r₁ := Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  obtain ⟨_, hP_lt1⟩ := tprod_one_sub_pow_pos_and_lt_one hr₂0 hr₂1
  have hmult₂ : Multipliable fun n : ℕ ↦ 1 - r₂ ^ (n + 1) := by
    simpa using TauCeti.multipliable_one_sub_pow_mul (𝕜 := ℝ)
      (by simpa [Real.norm_of_nonneg hr₂0.le] using hr₂1) 1
  have hP_ge : cEta ≤ ∏' n : ℕ, (1 - r₂ ^ (n + 1)) := by
    refine le_of_tendsto_of_tendsto' hmult₁.hasProd.tendsto_prod_nat
      hmult₂.hasProd.tendsto_prod_nat fun M ↦ ?_
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact mul_le_mul ih (sub_le_sub_left (pow_le_pow_left₀ hr₂0.le hr₂_le _) 1)
        (sub_nonneg.mpr (pow_le_one₀ hr₁0.le hr₁1.le))
        (Finset.prod_nonneg fun _ _ ↦ sub_nonneg.mpr (pow_le_one₀ hr₂0.le hr₂1.le))
  have heta : etaImagAxis u = Real.exp (-Real.pi * u / 12) * ∏' n : ℕ, (1 - r₂ ^ (n + 1)) := by
    rw [etaImagAxis_of_pos hu, eta_imagAxis_eq_real_prod hu, Complex.ofReal_re]
  rw [heta]
  exact ⟨(mul_comm cEta _).trans_le (mul_le_mul_of_nonneg_left hP_ge (Real.exp_pos _).le),
    mul_le_of_le_one_right (Real.exp_pos _).le hP_lt1.le⟩

theorem etaImagAxis_inv_rpow_bound (k : ℝ) :
    ∃ C > 0, ∀ {u : ℝ}, 1 ≤ u →
      etaImagAxis u ^ (-2 * k) ≤ C * Real.exp (2 * Real.pi * (k / 12) * u) := by
  obtain ⟨hcpos, hbounds⟩ := etaImagAxis_bounds_of_one_le
  set cEta := ∏' n : ℕ, (1 - Real.exp (-2 * Real.pi) ^ (n + 1))
  refine ⟨max (cEta ^ (-2 * k)) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun {u} hu1 ↦ ?_⟩
  have hu : 0 < u := by linarith
  have hexp_eq : Real.exp (-Real.pi * u / 12) ^ (-2 * k) =
      Real.exp (2 * Real.pi * (k / 12) * u) := by
    rw [← Real.exp_mul]; congr 1; ring
  rcases le_total (-2 * k) 0 with hk_neg | hk_pos
  · have hle := Real.rpow_le_rpow_of_nonpos (mul_pos hcpos (Real.exp_pos _))
      (hbounds hu1).1 hk_neg
    rw [Real.mul_rpow hcpos.le (Real.exp_pos _).le, hexp_eq] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hle := Real.rpow_le_rpow (etaImagAxis_pos hu).le (hbounds hu1).2 hk_pos
    rw [hexp_eq] at hle
    exact hle.trans (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_right _ _))

end Papers.arxiv_2406_14659
