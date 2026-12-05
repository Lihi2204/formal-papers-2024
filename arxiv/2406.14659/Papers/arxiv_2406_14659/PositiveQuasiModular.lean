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
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
public import TauCeti.NumberTheory.ModularForms.Degeneracy

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Theorem
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.EisensteinSeries.WeightTwo.Basic
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Positive and Completely Positive Quasimodular Forms (`\QM_w^{s, +}`, `\QM_w^{s, ++}`)

Formalizes Sections 3.1–3.3 of `arXiv:2406.14659`: imaginary-axis derivatives of holomorphic
functions on `ℍ`, the unique zero of `D Δ = E₂ Δ` on `(0, ∞)`, antiderivative positivity
(`\label{prop:dpos}`), Bernstein's theorem on `(0, ∞)` (`\label{thm:bernstein}` with representing
measure on `[0, ∞)` / `ℝ≥0`, plus the `(0, ∞)` support specialization under `g(t) → 0` and
constant-`1` atom-at-`0` counterexample), higher-derivative characterization of complete positivity
(`\label{prop:composder}`), anti-Serre positivity and ODE solution (`\label{prop:serrepos}`,
`\label{cor:serrepos}`, `\label{rem:serrepos}`, `\label{eqn:antiserresolinit}`), the `∂₄ E₄`
counterexample, and level raising to `Γ₀(N)` (`\label{prop:poslevelincrease}`).

## Main declarations

- `hasDerivAt_comp_imagAxis`, `hasDerivAt_re_comp_imagAxis`, `contDiffOn_re_comp_imagAxis`,
  `iteratedDeriv_re_comp_imagAxis`, `e2ImagAxis`, `deltaImagAxis`, `etaImagAxis`,
  `normalizedDerivOfComplex_discriminant_has_zero_on_imagAxis`, `prop_dpos`.
- `thm_bernstein`, `measure_singleton_zero_eq_zero_of_tendsto_zero`,
  `thm_bernstein_const_one_atom_at_zero`, `thm_bernstein_open_Ioi_of_tendsto_zero`,
  `prop_composder_nonneg`, `prop_composder_of_T_mem`, `prop_composder`.
- `imagAxisSerreDeriv`, `hasDerivAt_div_deltaImagAxis_rpow`, `antiSerre_pos_on_Ioc`,
  `antiSerre_integral_solution`, `prop_serrepos`, `cor_serrepos`,
  `cor_serrepos_of_leading_coeff_pos`, `E4_completelyPos_serreDerivative_not_completelyPos`.
- `levelIncrease`, `levelIncrease_mem_quasiModularSubmodule`, `qExpansion_levelIncrease`,
  `prop_poslevelincrease_pos`, `prop_poslevelincrease_completelyPos`.

## Source correspondence & errata

- `main.tex` (`arXiv:2406.14659`), Sections 3.1–3.3.
- Theorem 3.3 (`\label{thm:bernstein}`, `main.tex` lines 385–399) states a representing measure
  on `(0, ∞)` for arbitrary completely monotone functions on `(0, ∞)`; `thm_bernstein` states
  the sharp theorem on `ℝ≥0` (`[0, ∞)`), `thm_bernstein_const_one_atom_at_zero` refutes `(0, ∞)`
  support for `g ≡ 1`, and `thm_bernstein_open_Ioi_of_tendsto_zero` proves `(0, ∞)` support when
  `g(t) → 0` as `t → ∞`.
-/

public section

open UpperHalfPlane hiding I σ
open Real Complex Filter Topology Asymptotics MeasureTheory Derivative
open scoped MatrixGroups ModularForm Manifold NNReal ContDiff Pointwise

namespace Papers.arxiv_2406_14659

/-! ### 1. Imaginary-Axis Derivatives and Real Restrictions of `E₂`, `Δ`, and `η` -/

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

private lemma hasDerivAt_clm_comp_imagAxis (L : ℂ →L[ℝ] ℝ) {F : ℍ → ℂ} (hF : MDiff F)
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

private lemma contDiffOn_clm_comp_imagAxis (L : ℂ →L[ℝ] ℝ) {F : ℍ → ℂ} (hF : MDiff F) :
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

/-! ### 2. Antiderivative Positivity (`\label{prop:dpos}`) -/

private lemma eq_of_deriv_eq_zero_on_convex {s : Set ℝ} (hs : Convex ℝ s) {f : ℝ → ℝ}
    (hcont : ContinuousOn f s) (hdiff : DifferentiableOn ℝ f (interior s))
    (hder : ∀ u ∈ interior s, deriv f u = 0) {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) :
    f x = f y :=
  le_antisymm
    (monotoneOn_of_deriv_nonneg hs hcont hdiff (fun u hu ↦ (hder u hu).ge) hx hy hxy)
    (antitoneOn_of_deriv_nonpos hs hcont hdiff (fun u hu ↦ (hder u hu).le) hx hy hxy)

theorem isImagAxisPos_of_normalizedDerivOfComplex {F : ℍ → ℂ} (hF : MDiff F)
    (hcusp : IsZeroAtImInfty F) (hDF : IsImagAxisPos (D F)) : IsImagAxisPos F := by
  have htendC : Tendsto (fun u : ℝ ↦ if hu : 0 < u then F (imagAxis u hu) else 0) atTop (𝓝 0) :=
    (hcusp.comp tendsto_imagAxis_atImInfty).congr' <| by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu; simp [hu]
  set f_re : ℝ → ℝ := fun u ↦ if hu : 0 < u then (F (imagAxis u hu)).re else 0
  set f_im : ℝ → ℝ := fun u ↦ if hu : 0 < u then (F (imagAxis u hu)).im else 0
  have htend_re : Tendsto f_re atTop (𝓝 0) :=
    (Complex.continuous_re.continuousAt.tendsto.comp htendC).congr' <| by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu; simp [f_re, hu]
  have htend_im : Tendsto f_im atTop (𝓝 0) :=
    (Complex.continuous_im.continuousAt.tendsto.comp htendC).congr' <| by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu; simp [f_im, hu]
  have hstrict_re : StrictAntiOn f_re (Set.Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0) (contDiffOn_re_comp_imagAxis hF).continuousOn
      fun u hu ↦ by
        rw [interior_Ioi] at hu; rw [(hasDerivAt_re_comp_imagAxis hF hu).deriv]
        nlinarith [Real.pi_pos, hDF.re_pos u hu]
  intro t ht
  have him0 : (F (imagAxis t ht)).im = 0 := by
    have hconst : Tendsto f_im atTop (𝓝 (f_im t)) := tendsto_const_nhds.congr' <| by
      filter_upwards [eventually_ge_atTop t] with u hu
      exact eq_of_deriv_eq_zero_on_convex (f := f_im) (convex_Ioi 0)
        (contDiffOn_clm_comp_imagAxis Complex.imCLM hF).continuousOn
        (fun v hv ↦ by
          rw [interior_Ioi] at hv
          exact (hasDerivAt_im_comp_imagAxis hF hv).differentiableAt.differentiableWithinAt)
        (fun v hv ↦ by
          rw [interior_Ioi] at hv
          rw [(hasDerivAt_im_comp_imagAxis hF hv).deriv, hDF.im_eq_zero v hv, mul_zero])
        ht (lt_of_lt_of_le ht hu) hu
    simpa [f_im, ht] using tendsto_nhds_unique hconst htend_im
  have ht1 : 0 < t + 1 := by linarith
  have hge : 0 ≤ f_re (t + 1) := le_of_tendsto htend_re <| by
    filter_upwards [eventually_ge_atTop (t + 1)] with u hu
    exact hstrict_re.antitoneOn ht1 (lt_of_lt_of_le ht1 hu) hu
  refine ⟨(F (imagAxis t ht)).re, ?_, by apply Complex.ext <;> simp [him0]⟩
  simpa [f_re, ht] using lt_of_le_of_lt hge (hstrict_re ht ht1 (by linarith))

/-- Antiderivative positivity: if `F ∈ \QM_w^s(Γ)` vanishes at `i∞` and
`D F ∈ \QM_{w+2}^{s+1, +}(Γ)`, then `F ∈ \QM_w^{s, +}(Γ)`. -/
theorem prop_dpos {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ} {F : ℍ → ℂ}
    (hF : F ∈ ModularForm.quasiModularSubmodule Γ w s) (hcusp : IsZeroAtImInfty F)
    (hDF : IsPosQuasiModular Γ (w + 2) (s + 1) (D F)) :
    IsPosQuasiModular Γ w s F := by
  rw [isPosQuasiModular_iff] at hDF ⊢
  exact ⟨hF, isImagAxisPos_of_normalizedDerivOfComplex
    (mdifferentiable_of_mem_quasiModularSubmodule hF) hcusp hDF.2⟩

/-! ### 3. Bernstein's Theorem and Higher-Derivative Characterization -/

/-- Characterization of smooth completely monotone functions on `(0, ∞)`: a smooth function
`g : ℝ → ℝ` on `(0, ∞)` satisfies `(-1)^n g^{(n)}(t) ≥ 0` for all `n : ℕ` and `t > 0` iff there is a
unique nonnegative measure `μ` on `[0, ∞)` (`ℝ≥0`) representing `g` as `∫ p, exp (-t * p) ∂μ`
for all `t > 0`. -/
theorem thm_bernstein {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Set.Ioi 0)) :
    (∀ n : ℕ, ∀ t > 0, 0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n g t) ↔
      ∃! μ : Measure ℝ≥0, TauCeti.RepresentsLaplaceOnIoi μ g := by
  rw [← TauCeti.hausdorff_bernstein_widder_onIoi_existsUnique,
    TauCeti.isCompletelyMonotoneOnIoi_iff_completelyMonotoneOn,
    TauCeti.CompletelyMonotoneOn.iff_neg_one_pow_mul_iteratedDerivWithin_nonneg
      isOpen_Ioi.uniqueDiffOn]
  refine ⟨fun h ↦ ⟨hg, fun n t ht ↦ ?_⟩, fun ⟨_, h⟩ n t ht ↦ ?_⟩
  · rw [iteratedDerivWithin_of_isOpen isOpen_Ioi ht]; exact h n t ht
  · have h' := h n t ht; rwa [iteratedDerivWithin_of_isOpen isOpen_Ioi ht] at h'

/-- If `μ` represents `g` via the Laplace transform on `(0, ∞)` and `g(t) → 0` as `t → ∞`, then
`μ` assigns measure `0` to `{0}` (so `μ` is supported on `(0, ∞)`). -/
theorem measure_singleton_zero_eq_zero_of_tendsto_zero {μ : Measure ℝ≥0} {g : ℝ → ℝ}
    (hμ : TauCeti.RepresentsLaplaceOnIoi μ g) (hg0 : Tendsto g atTop (𝓝 0)) :
    μ {0} = 0 := by
  have hfin : μ {0} < ⊤ := lt_of_le_of_lt (by
    calc μ {0} = ∫⁻ _ in ({0} : Set ℝ≥0), 1 ∂μ := by simp
      _ = ∫⁻ p in ({0} : Set ℝ≥0), ‖Real.exp (-(1 * (p : ℝ)))‖ₑ ∂μ :=
        setLIntegral_congr_fun (MeasurableSet.singleton 0) fun p hp ↦ by
          rw [Set.mem_singleton_iff.mp hp]; simp
      _ ≤ ∫⁻ p, ‖Real.exp (-(1 * (p : ℝ)))‖ₑ ∂μ :=
        lintegral_mono' Measure.restrict_le_self le_rfl) (hμ.integrable one_pos).2
  have hle_g : ∀ t : ℝ, 0 < t → (μ {0}).toReal ≤ g t := fun t ht ↦ by
    rw [hμ.eq_laplaceTransform ht, TauCeti.laplaceTransform_apply]
    simpa [Measure.restrict_singleton, integral_smul_measure, integral_dirac, Measure.real] using
      setIntegral_le_integral (hμ.integrable ht) (s := ({0} : Set ℝ≥0))
        (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  have hle0 := ge_of_tendsto hg0
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using hle_g t ht)
  exact (ENNReal.toReal_eq_zero_iff (μ {0})).mp
    (le_antisymm hle0 ENNReal.toReal_nonneg) |>.resolve_right hfin.ne

/-- Counterexample for restricting the representing measure in Bernstein's theorem to `(0, ∞)`
without a decay hypothesis: the constant function `g(t) = 1` is smooth and completely monotone on
`(0, ∞)`, its unique representing measure on `ℝ≥0` is `Measure.dirac 0`, and therefore no measure
`μ` on `ℝ≥0` satisfying `μ {0} = 0` represents `g`. -/
theorem thm_bernstein_const_one_atom_at_zero :
    ContDiffOn ℝ ∞ (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi 0) ∧
      (∀ n : ℕ, ∀ t > 0, 0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n (fun _ : ℝ ↦ (1 : ℝ)) t) ∧
      TauCeti.RepresentsLaplaceOnIoi (Measure.dirac (0 : ℝ≥0)) (fun _ : ℝ ↦ (1 : ℝ)) ∧
      ¬ ∃ μ : Measure ℝ≥0, μ {0} = 0 ∧ TauCeti.RepresentsLaplaceOnIoi μ (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hdirac : TauCeti.RepresentsLaplaceOnIoi (Measure.dirac (0 : ℝ≥0)) (fun _ : ℝ ↦ (1 : ℝ)) :=
    TauCeti.representsLaplaceOnIoi_iff.mpr ⟨fun _ _ ↦ integrable_dirac (by norm_num), fun _ _ ↦ by
      rw [TauCeti.laplaceTransform_apply, integral_dirac]; simp⟩
  have hcm : ∀ n : ℕ, ∀ t > 0, 0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n (fun _ : ℝ ↦ (1 : ℝ)) t := by
    intro n t _
    rcases n with _ | m
    · simp
    · simp [iteratedDeriv_succ', deriv_const']
  refine ⟨contDiffOn_const, hcm, hdirac, fun ⟨μ, hμ0, hμ⟩ ↦ ?_⟩
  have hEq : μ = Measure.dirac (0 : ℝ≥0) := hμ.unique hdirac
  rw [hEq, Measure.dirac_apply' _ (MeasurableSet.singleton 0)] at hμ0
  simp at hμ0

/-- When `g : ℝ → ℝ` is smooth on `(0, ∞)` and tends to `0` as `t → ∞`, complete monotonicity on
`(0, ∞)` is equivalent to unique Laplace representation by a nonnegative measure `μ` on `ℝ≥0`
assigning measure `0` to `{0}` (equivalently supported on `(0, ∞)`). -/
theorem thm_bernstein_open_Ioi_of_tendsto_zero {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Set.Ioi 0))
    (hg0 : Tendsto g atTop (𝓝 0)) :
    (∀ n : ℕ, ∀ t > 0, 0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n g t) ↔
      ∃! μ : Measure ℝ≥0, μ {0} = 0 ∧ TauCeti.RepresentsLaplaceOnIoi μ g := by
  constructor
  · intro hcm
    obtain ⟨μ, hμ, huniq⟩ := (thm_bernstein hg).mp hcm
    exact ⟨μ, ⟨measure_singleton_zero_eq_zero_of_tendsto_zero hμ hg0, hμ⟩,
      fun ν ⟨_, hν⟩ ↦ huniq ν hν⟩
  · rintro ⟨μ, ⟨_, hμ⟩, _⟩
    exact (thm_bernstein hg).mpr ⟨μ, hμ, fun ν hν ↦ hν.unique hμ⟩

private noncomputable def fourierGridMeasure (w : ℕ → ℝ) : Measure ℝ≥0 :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal (w n) • Measure.dirac (Real.toNNReal (2 * Real.pi * n))

private lemma nonneg_of_tsum_exp_eq_laplace {d : ℕ → ℝ}
    (hd : Summable fun n : ℕ ↦ |d n| * Real.exp (-(2 * Real.pi)) ^ n) {ν : Measure ℝ≥0}
    [IsFiniteMeasure ν] (heq : ∀ m : ℕ, (∑' n : ℕ, d n * Real.exp (-2 * Real.pi * (m + 1)) ^ n) =
      TauCeti.laplaceTransform ν m) (n : ℕ) : 0 ≤ d n := by
  have hinj : Function.Injective (fun k : ℕ ↦ Real.toNNReal (2 * Real.pi * k)) := fun i j h ↦ by
    have hv := congrArg NNReal.toReal h
    rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)] at hv
    exact Nat.cast_injective (mul_left_cancel₀ (by positivity) hv)
  have hfin : ∀ {w : ℕ → ℝ}, (∀ k, 0 ≤ w k) → Summable w →
      IsFiniteMeasure (fourierGridMeasure w) := fun {w} hw0 hw ↦ ⟨by
    rw [fourierGridMeasure, Measure.sum_apply _ MeasurableSet.univ]
    simp_rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one, ← ENNReal.ofReal_tsum_of_nonneg hw0 hw]
    exact ENNReal.ofReal_lt_top⟩
  have hsum_s : ∀ {w : ℕ → ℝ}, (∀ k, 0 ≤ w k) → Summable w → ∀ m : ℕ,
      Summable fun k : ℕ ↦ w k * Real.exp (-2 * Real.pi * (m : ℝ)) ^ k := fun {w} hw0 hw m ↦
    hw.of_nonneg_of_le (fun k ↦ mul_nonneg (hw0 k) (pow_nonneg (Real.exp_pos _).le k)) fun k ↦
      mul_le_of_le_one_right (hw0 k) (pow_le_one₀ (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) m])))
  have hlap : ∀ {w : ℕ → ℝ} (hw0 : ∀ k, 0 ≤ w k) (hw : Summable w) (m : ℕ),
      TauCeti.laplaceTransform (fourierGridMeasure w) m =
        ∑' k : ℕ, w k * Real.exp (-2 * Real.pi * (m : ℝ)) ^ k := fun {w} hw0 hw m ↦ by
    rw [TauCeti.laplaceTransform_apply, integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le) (by fun_prop),
      fourierGridMeasure, lintegral_sum_measure]
    have ht : ∀ k : ℕ, (∫⁻ x, ENNReal.ofReal (Real.exp (-((m : ℝ) * (x : ℝ))))
          ∂(ENNReal.ofReal (w k) • Measure.dirac (Real.toNNReal (2 * Real.pi * k)))) =
          ENNReal.ofReal (w k * Real.exp (-2 * Real.pi * (m : ℝ)) ^ k) := fun k ↦ by
      rw [lintegral_smul_measure, lintegral_dirac' _ (by fun_prop), smul_eq_mul,
        ← ENNReal.ofReal_mul (hw0 k)]
      congr 2; rw [Real.coe_toNNReal _ (by positivity), ← Real.exp_nat_mul]; congr 1; ring
    have hnn : ∀ k, 0 ≤ w k * Real.exp (-2 * Real.pi * (m : ℝ)) ^ k := fun k ↦
      mul_nonneg (hw0 k) (pow_nonneg (Real.exp_pos _).le k)
    simp_rw [ht, ← ENNReal.ofReal_tsum_of_nonneg hnn (hsum_s hw0 hw m),
      ENNReal.toReal_ofReal (tsum_nonneg hnn)]
  set b : ℕ → ℝ := fun k ↦ d k * Real.exp (-(2 * Real.pi)) ^ k
  have hb_abs : Summable fun k ↦ |b k| := hd.congr fun k ↦ by
    simp only [b, abs_mul, abs_of_pos (pow_pos (Real.exp_pos _) k)]
  have hb_pos : Summable fun k ↦ max (b k) 0 :=
    hb_abs.of_nonneg_of_le (fun _ ↦ le_max_right _ _) fun _ ↦ max_le (le_abs_self _) (abs_nonneg _)
  have hb_neg : Summable fun k ↦ max (-b k) 0 :=
    hb_abs.of_nonneg_of_le (fun _ ↦ le_max_right _ _) fun _ ↦ max_le (neg_le_abs _) (abs_nonneg _)
  have _ := hfin (fun _ ↦ le_max_right _ _) hb_pos
  have _ := hfin (fun _ ↦ le_max_right _ _) hb_neg
  have hmeas : ν + fourierGridMeasure (fun k ↦ max (-b k) 0) =
      fourierGridMeasure (fun k ↦ max (b k) 0) := by
    refine TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq fun m ↦ ?_
    have hint : ∀ κ : Measure ℝ≥0, [IsFiniteMeasure κ] →
        Integrable (fun p : ℝ≥0 ↦ Real.exp (-((m : ℝ) * (p : ℝ)))) κ := fun κ _ ↦
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (mul_nonneg (Nat.cast_nonneg m) p.2))
    rw [TauCeti.laplaceTransform_add_measure _ _ (hint ν) (hint _), ← heq m,
      hlap (fun _ ↦ le_max_right _ _) hb_neg m, hlap (fun _ ↦ le_max_right _ _) hb_pos m]
    have hdiff : (∑' k : ℕ, max (b k) 0 * Real.exp (-2 * Real.pi * (m : ℝ)) ^ k) -
        ∑' k : ℕ, max (-b k) 0 * Real.exp (-2 * Real.pi * (m : ℝ)) ^ k =
        ∑' k : ℕ, d k * Real.exp (-2 * Real.pi * ((m : ℝ) + 1)) ^ k := by
      rw [← (hsum_s (fun _ ↦ le_max_right _ _) hb_pos m).tsum_sub
        (hsum_s (fun _ ↦ le_max_right _ _) hb_neg m)]
      refine tsum_congr fun k ↦ ?_
      have hmax : max (b k) 0 - max (-b k) 0 = b k := by
        rcases le_total 0 (b k) with h | h
        · rw [max_eq_left h, max_eq_right (by linarith), sub_zero]
        · rw [max_eq_right h, max_eq_left (by linarith), zero_sub, neg_neg]
      rw [← sub_mul, hmax]; simp only [b]; rw [mul_assoc, ← mul_pow, ← Real.exp_add]
      congr 2; congr 1; ring
    linarith
  by_contra! hneg
  have hbn : b n < 0 := mul_neg_of_neg_of_pos hneg (pow_pos (Real.exp_pos _) n)
  have hsing : ∀ w : ℕ → ℝ, fourierGridMeasure w {Real.toNNReal (2 * Real.pi * n)} =
      ENNReal.ofReal (w n) := fun w ↦ by
    rw [fourierGridMeasure, Measure.sum_apply _ (MeasurableSet.singleton _)]
    have h1 : ∀ k : ℕ, (ENNReal.ofReal (w k) • Measure.dirac (Real.toNNReal (2 * Real.pi * k)))
        {Real.toNNReal (2 * Real.pi * n)} = if k = n then ENNReal.ofReal (w n) else 0 := fun k ↦ by
      rw [smul_apply, Measure.dirac_apply' _ (MeasurableSet.singleton _), smul_eq_mul]
      by_cases hkn : k = n
      · subst hkn; simp
      · simp [hkn, Set.indicator_of_notMem, hinj.ne hkn]
    simp_rw [h1]; exact tsum_ite_eq n _
  have heval := congrArg (fun κ : Measure ℝ≥0 ↦ κ {Real.toNNReal (2 * Real.pi * n)}) hmeas
  rw [FunLike.coe_add, Pi.add_apply, hsing, hsing, max_eq_right hbn.le, ENNReal.ofReal_zero,
    max_eq_left (by linarith)] at heval
  exact (ENNReal.ofReal_pos.mpr (by linarith)).ne' (add_eq_zero.mp heval).2

private lemma summable_norm_coeff_mul_exp {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ}
    (hT : ModularGroup.T ∈ Γ) {F : ℍ → ℂ}
    (hF : F ∈ ModularForm.quasiModularSubmodule Γ w s) {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ ↦ ‖(qExpansion 1 F).coeff n‖ * Real.exp (-c) ^ n := by
  have ht : 0 < c / (2 * Real.pi) := div_pos hc (by positivity)
  refine (hasSum_qExpansion_of_mem_quasiModularSubmodule hT hF (imagAxis _ ht)).summable.norm.congr
    fun n ↦ ?_
  have hq : Function.Periodic.qParam 1 (imagAxis (c / (2 * Real.pi)) ht : ℂ) =
      (Real.exp (-c) : ℂ) := by
    have h1 := cexp_two_pi_I_imagAxis (c / (2 * Real.pi)) ht
    rw [show -2 * Real.pi * (c / (2 * Real.pi)) = -c by field_simp] at h1
    simpa [Function.Periodic.qParam] using h1
  rw [smul_eq_mul, norm_mul, hq, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

private lemma iterate_isCompletelyPos {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ}
    (hT : ModularGroup.T ∈ Γ) {F : ℍ → ℂ} (hcp : IsCompletelyPosQuasiModular Γ w s F) :
    ∀ k : ℕ, IsCompletelyPosQuasiModular Γ (w + 2 * k) (s + k) (D^[k] F)
  | 0 => by simpa using hcp
  | k + 1 => by
    have ih := iterate_isCompletelyPos hT hcp k
    rw [isCompletelyPosQuasiModular_iff, hasNonnegFourierCoeffs_iff] at ih ⊢
    rw [Function.iterate_succ_apply',
      show w + 2 * ((k + 1 : ℕ) : ℤ) = w + 2 * (k : ℤ) + 2 by push_cast; ring,
      show s + (k + 1) = s + k + 1 by omega]
    refine ⟨ModularForm.normalizedDerivOfComplex_mem_quasiModularSubmodule ih.1, fun n ↦ ?_⟩
    rw [qExpansion_one_normalizedDerivOfComplex_coeff
      (periodic_one_of_mem_quasiModularSubmodule hT ih.1)
      (mdifferentiable_of_mem_quasiModularSubmodule ih.1)
      (isBoundedAtImInfty_of_mem_quasiModularSubmodule hT ih.1) n]
    exact ⟨by simp [(ih.2 n).1], by simp [(ih.2 n).1, mul_nonneg (Nat.cast_nonneg n) (ih.2 n).2]⟩

/-- Unconditional higher-derivative characterization of complete positivity: for any
`F ∈ \QM_w^s(Γ)` with `T ∈ Γ`, `F ∈ \QM_w^{s, ++}(Γ)` iff every `D^[k] F` (`k ≥ 0`) is real and
nonnegative along the positive imaginary axis. -/
theorem prop_composder_nonneg {Γ : Subgroup SL(2, ℤ)} (hT : ModularGroup.T ∈ Γ)
    {w : ℤ} {s : ℕ} {F : ℍ → ℂ} (hF : F ∈ ModularForm.quasiModularSubmodule Γ w s) :
    IsCompletelyPosQuasiModular Γ w s F ↔ ∀ k : ℕ, IsImagAxisNonneg (D^[k] F) := by
  constructor
  · intro hcp k
    by_cases h0 : D^[k] F = 0
    · rw [h0]; exact isImagAxisNonneg_zero
    · exact ((iterate_isCompletelyPos hT hcp k).isPosQuasiModular_of_ne_zero hT h0).2.nonneg
  · intro hall
    rw [isCompletelyPosQuasiModular_iff, hasNonnegFourierCoeffs_iff]; refine ⟨hF, ?_⟩
    set g : ℝ → ℝ := fun u ↦ if hu : 0 < u then (F (imagAxis u hu)).re else 0
    have hFmd : MDiff F := mdifferentiable_of_mem_quasiModularSubmodule hF
    have hcm : TauCeti.IsCompletelyMonotoneOnIoi g := by
      rw [TauCeti.isCompletelyMonotoneOnIoi_iff_completelyMonotoneOn,
        TauCeti.CompletelyMonotoneOn.iff_neg_one_pow_mul_iteratedDerivWithin_nonneg
          isOpen_Ioi.uniqueDiffOn]
      refine ⟨contDiffOn_re_comp_imagAxis hFmd, fun k t ht ↦ ?_⟩
      rw [iteratedDerivWithin_of_isOpen isOpen_Ioi ht, iteratedDeriv_re_comp_imagAxis hFmd k ht,
        show (-1 : ℝ) ^ k * ((-2 * Real.pi) ^ k * ((D^[k] F) (imagAxis t ht)).re) =
          (2 * Real.pi) ^ k * ((D^[k] F) (imagAxis t ht)).re by
            rw [← mul_assoc, ← mul_pow]; ring_nf]
      exact mul_nonneg (pow_nonneg (by positivity) k) ((hall k).re_nonneg t ht)
    obtain ⟨ν, hν⟩ := TauCeti.exists_representsLaplace_of_isCompletelyMonotone
      (hcm.isCompletelyMonotone_comp_add_const one_pos)
    have _ : IsFiniteMeasure ν := hν.isFiniteMeasure
    have hsum1 := summable_norm_coeff_mul_exp hT hF (by positivity : 0 < 2 * Real.pi)
    have hq_sum : ∀ {t : ℝ} (ht : 0 < t),
        HasSum (fun n : ℕ ↦ (qExpansion 1 F).coeff n * (Real.exp (-2 * Real.pi * t) : ℂ) ^ n)
          (F (imagAxis t ht)) := fun {t} ht ↦
      (hasSum_qExpansion_of_mem_quasiModularSubmodule hT hF (imagAxis t ht)).congr_fun fun n ↦ by
        rw [smul_eq_mul, show Function.Periodic.qParam 1 (imagAxis t ht : ℂ) =
          (Real.exp (-2 * Real.pi * t) : ℂ) by
            simpa [Function.Periodic.qParam] using cexp_two_pi_I_imagAxis t ht]
    have him_tsum : ∀ m : ℕ, (∑' n : ℕ, ((qExpansion 1 F).coeff n).im *
        Real.exp (-2 * Real.pi * ((m : ℝ) + 1)) ^ n) = 0 := fun m ↦ by
      have hm1 : 0 < (m : ℝ) + 1 := by positivity
      have hs := (Complex.imCLM.hasSum (hq_sum hm1)).congr_fun fun n ↦ by
        rw [Complex.imCLM_apply, ← Complex.ofReal_pow, mul_comm, Complex.im_ofReal_mul, mul_comm]
      exact hs.tsum_eq.trans (by simpa [Complex.imCLM_apply] using (hall 0).im_eq_zero _ hm1)
    have hre_tsum : ∀ m : ℕ, (∑' n : ℕ, ((qExpansion 1 F).coeff n).re *
        Real.exp (-2 * Real.pi * ((m : ℝ) + 1)) ^ n) = TauCeti.laplaceTransform ν m := fun m ↦ by
      have hm1 : 0 < (m : ℝ) + 1 := by positivity
      have hs := (Complex.reCLM.hasSum (hq_sum hm1)).congr_fun fun n ↦ by
        rw [Complex.reCLM_apply, ← Complex.ofReal_pow, mul_comm, Complex.re_ofReal_mul, mul_comm]
      exact hs.tsum_eq.trans
        (by simpa [g, hm1, Complex.reCLM_apply] using hν.eq_laplaceTransform (Nat.cast_nonneg m))
    have hdom_im : Summable fun n ↦
        |((qExpansion 1 F).coeff n).im| * Real.exp (-(2 * Real.pi)) ^ n :=
      hsum1.of_nonneg_of_le (fun _ ↦ by positivity) fun _ ↦
        mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm _) (by positivity)
    have hdom_re : Summable fun n ↦
        |((qExpansion 1 F).coeff n).re| * Real.exp (-(2 * Real.pi)) ^ n :=
      hsum1.of_nonneg_of_le (fun _ ↦ by positivity) fun _ ↦
        mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (by positivity)
    intro n
    have him1 := nonneg_of_tsum_exp_eq_laplace hdom_im (ν := 0)
      (fun m ↦ by rw [him_tsum m, TauCeti.laplaceTransform_zero_measure]) n
    have him2 := nonneg_of_tsum_exp_eq_laplace (d := fun k ↦ -((qExpansion 1 F).coeff k).im)
      (hdom_im.congr fun _ ↦ by rw [abs_neg]) (ν := 0) (fun m ↦ by
        rw [show (fun k : ℕ ↦ -((qExpansion 1 F).coeff k).im *
              Real.exp (-2 * Real.pi * ((m : ℝ) + 1)) ^ k) =
            fun k : ℕ ↦ -(((qExpansion 1 F).coeff k).im *
              Real.exp (-2 * Real.pi * ((m : ℝ) + 1)) ^ k) from funext fun _ ↦ neg_mul _ _,
          tsum_neg, him_tsum m, neg_zero, TauCeti.laplaceTransform_zero_measure]) n
    exact ⟨by linarith, nonneg_of_tsum_exp_eq_laplace hdom_re hre_tsum n⟩

/-- Strict higher-derivative characterization of complete positivity: a nonzero quasimodular cusp
form `F ∈ \QM_w^s(Γ)` (`T ∈ Γ`) is completely positive iff all `D^[k] F` (`k ≥ 0`) belong to
`\QM_{w + 2k}^{s + k, +}(Γ)`. -/
theorem prop_composder_of_T_mem {Γ : Subgroup SL(2, ℤ)} (hT : ModularGroup.T ∈ Γ)
    {w : ℤ} {s : ℕ} {F : ℍ → ℂ} (hF : F ∈ ModularForm.quasiModularSubmodule Γ w s)
    (hcusp : IsZeroAtImInfty F) (hF0 : F ≠ 0) :
    IsCompletelyPosQuasiModular Γ w s F ↔
      ∀ k : ℕ, IsPosQuasiModular Γ (w + 2 * k) (s + k) (D^[k] F) := by
  refine ⟨fun hcp k ↦ ?_, fun hall ↦
    (prop_composder_nonneg hT hF).mpr fun k ↦ (isPosQuasiModular_iff.mp (hall k)).2.nonneg⟩
  have hstep : ∀ {w' : ℤ} {s' : ℕ} {G : ℍ → ℂ},
      G ∈ ModularForm.quasiModularSubmodule Γ w' s' → IsZeroAtImInfty G → G ≠ 0 →
        IsZeroAtImInfty (D G) ∧ D G ≠ 0 := fun {w' s' G} hG hG0 hGne ↦ by
    have hDG := ModularForm.normalizedDerivOfComplex_mem_quasiModularSubmodule hG
    have hcG : ∀ n, (qExpansion 1 (D G)).coeff n = (n : ℂ) * (qExpansion 1 G).coeff n :=
      qExpansion_one_normalizedDerivOfComplex_coeff
        (periodic_one_of_mem_quasiModularSubmodule hT hG)
        (mdifferentiable_of_mem_quasiModularSubmodule hG)
        (isBoundedAtImInfty_of_mem_quasiModularSubmodule hT hG)
    refine ⟨(isZeroAtImInfty_iff_qExpansion_coeff_zero hT hDG).mpr (by simp [hcG 0]),
      fun h0 ↦ hGne ?_⟩
    exact (qExpansion_eq_zero_iff_of_mem_quasiModularSubmodule hT hG).mp <| PowerSeries.ext
      fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn
        · simpa using (isZeroAtImInfty_iff_qExpansion_coeff_zero hT hG).mp hG0
        · have hcn := congrArg (PowerSeries.coeff n)
            ((qExpansion_eq_zero_iff_of_mem_quasiModularSubmodule hT hDG).mpr h0)
          rw [hcG n, map_zero] at hcn
          exact (mul_eq_zero.mp hcn).resolve_left (Nat.cast_ne_zero.mpr hn)
  have hit : ∀ j : ℕ, IsZeroAtImInfty (D^[j] F) ∧ D^[j] F ≠ 0 := fun j ↦ by
    induction j with
    | zero => exact ⟨hcusp, hF0⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact hstep (iterate_isCompletelyPos hT hcp j).1 ih.1 ih.2
  exact (iterate_isCompletelyPos hT hcp k).isPosQuasiModular_of_ne_zero hT (hit k).2

/-- Higher-derivative characterization of complete positivity: a nonzero level-one quasimodular
cusp form `F ∈ \QM_w^s` is completely positive iff all iterated `q`-derivatives `D^[k] F` (`k ≥ 0`)
belong to `\QM_{w + 2k}^{s + k, +}`. -/
theorem prop_composder {w : ℤ} {s : ℕ} {F : ℍ → ℂ}
    (hF : F ∈ ModularForm.quasiModularSubmodule ⊤ w s) (hcusp : IsZeroAtImInfty F) (hF0 : F ≠ 0) :
    IsCompletelyPosQuasiModular ⊤ w s F ↔
      ∀ k : ℕ, IsPosQuasiModular ⊤ (w + 2 * k) (s + k) (D^[k] F) :=
  prop_composder_of_T_mem (by trivial) hF hcusp hF0

/-! ### 4. Imaginary-Axis Serre Operator, Anti-Serre Positivity, and Explicit Solution -/

/-- Real imaginary-axis Serre derivative operator
`∂_k f(t) = -(1 / (2π)) f'(t) - (k / 12) E₂(it) f(t)`. -/
noncomputable def imagAxisSerreDeriv (k : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(1 / (2 * Real.pi)) * deriv f t - (k / 12) * e2ImagAxis t * f t

theorem imagAxisSerreDeriv_def (k : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    imagAxisSerreDeriv k f t =
      -(1 / (2 * Real.pi)) * deriv f t - (k / 12) * e2ImagAxis t * f t := by rfl

@[simp] theorem imagAxisSerreDeriv_apply (k : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    imagAxisSerreDeriv k f t =
      -(1 / (2 * Real.pi)) * deriv f t - (k / 12) * e2ImagAxis t * f t := by rfl

theorem imagAxisSerreDeriv_of_hasDerivAt (k : ℝ) {f : ℝ → ℝ} {f' t : ℝ} (hf : HasDerivAt f f' t) :
    imagAxisSerreDeriv k f t = -(1 / (2 * Real.pi)) * f' - (k / 12) * e2ImagAxis t * f t := by
  rw [imagAxisSerreDeriv_apply, hf.deriv]

theorem imagAxisSerreDeriv_congr_nhds (k : ℝ) {f₁ f₂ : ℝ → ℝ} {t : ℝ} (h : f₁ =ᶠ[𝓝 t] f₂) :
    imagAxisSerreDeriv k f₁ t = imagAxisSerreDeriv k f₂ t := by
  rw [imagAxisSerreDeriv_apply, imagAxisSerreDeriv_apply, h.deriv_eq, h.eq_of_nhds]

theorem imagAxisSerreDeriv_add (k : ℝ) {f g : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    imagAxisSerreDeriv k (fun u ↦ f u + g u) t =
      imagAxisSerreDeriv k f t + imagAxisSerreDeriv k g t := by
  change imagAxisSerreDeriv k (f + g) t = _
  rw [imagAxisSerreDeriv_of_hasDerivAt k (hf.hasDerivAt.add hg.hasDerivAt), Pi.add_apply,
    imagAxisSerreDeriv_apply, imagAxisSerreDeriv_apply]; ring

theorem imagAxisSerreDeriv_sub (k : ℝ) {f g : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    imagAxisSerreDeriv k (fun u ↦ f u - g u) t =
      imagAxisSerreDeriv k f t - imagAxisSerreDeriv k g t := by
  change imagAxisSerreDeriv k (f - g) t = _
  rw [imagAxisSerreDeriv_of_hasDerivAt k (hf.hasDerivAt.sub hg.hasDerivAt), Pi.sub_apply,
    imagAxisSerreDeriv_apply, imagAxisSerreDeriv_apply]; ring

theorem imagAxisSerreDeriv_const_mul (k c : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    imagAxisSerreDeriv k (fun u ↦ c * f u) t = c * imagAxisSerreDeriv k f t := by
  simp only [imagAxisSerreDeriv_apply, deriv_const_mul_field]; ring

theorem imagAxisSerreDeriv_neg (k : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    imagAxisSerreDeriv k (fun u ↦ -f u) t = -imagAxisSerreDeriv k f t := by
  simpa using imagAxisSerreDeriv_const_mul k (-1) f t

theorem imagAxisSerreDeriv_mul (k₁ k₂ : ℝ) {f g : ℝ → ℝ} {t : ℝ}
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    imagAxisSerreDeriv (k₁ + k₂) (fun u ↦ f u * g u) t =
      imagAxisSerreDeriv k₁ f t * g t + f t * imagAxisSerreDeriv k₂ g t := by
  change imagAxisSerreDeriv (k₁ + k₂) (f * g) t = _
  rw [imagAxisSerreDeriv_of_hasDerivAt (k₁ + k₂) (hf.hasDerivAt.mul hg.hasDerivAt), Pi.mul_apply,
    imagAxisSerreDeriv_apply, imagAxisSerreDeriv_apply]; ring

theorem imagAxisSerreDeriv_deltaImagAxis {t : ℝ} (ht : 0 < t) :
    imagAxisSerreDeriv 12 deltaImagAxis t = 0 := by
  rw [imagAxisSerreDeriv_of_hasDerivAt 12 (hasDerivAt_deltaImagAxis ht)]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp; ring

theorem imagAxisSerreDeriv_deltaImagAxis_mul (w : ℝ) {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : DifferentiableAt ℝ f t) :
    imagAxisSerreDeriv w (fun u ↦ deltaImagAxis u * f u) t =
      deltaImagAxis t * imagAxisSerreDeriv (w - 12) f t := by
  conv_lhs => rw [show w = 12 + (w - 12) by ring]
  rw [imagAxisSerreDeriv_mul 12 (w - 12) (hasDerivAt_deltaImagAxis ht).differentiableAt hf,
    imagAxisSerreDeriv_deltaImagAxis ht, zero_mul, zero_add]

private lemma imagAxisSerreDeriv_clm_comp_imagAxis (L : ℂ →L[ℝ] ℝ) {F : ℍ → ℂ} (hF : MDiff F)
    (k : ℝ) {t : ℝ} (ht : 0 < t) :
    imagAxisSerreDeriv k (fun u : ℝ ↦ if hu : 0 < u then L (F (imagAxis u hu)) else 0) t =
      L (serreDerivative (k : ℂ) F (imagAxis t ht)) := by
  rw [imagAxisSerreDeriv_of_hasDerivAt k (hasDerivAt_clm_comp_imagAxis L hF ht),
    serreDerivative_apply, E2_imagAxis_eq_ofReal ht]
  simp only [ht, ↓reduceDIte]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsmul : L ((k : ℂ) * 12⁻¹ * (e2ImagAxis t : ℂ) * F (imagAxis t ht)) =
      (k / 12) * e2ImagAxis t * L (F (imagAxis t ht)) := by
    rw [show (k : ℂ) * 12⁻¹ * (e2ImagAxis t : ℂ) * F (imagAxis t ht) =
      ((k / 12 * e2ImagAxis t : ℝ) • F (imagAxis t ht)) by
        rw [Complex.real_smul]; push_cast; ring, L.map_smul, smul_eq_mul, mul_assoc]
  rw [map_sub, hsmul]; field_simp

theorem imagAxisSerreDeriv_re_comp_imagAxis {F : ℍ → ℂ} (hF : MDiff F) (k : ℝ)
    {t : ℝ} (ht : 0 < t) :
    imagAxisSerreDeriv k (fun u : ℝ ↦ if hu : 0 < u then (F (imagAxis u hu)).re else 0) t =
      (serreDerivative (k : ℂ) F (imagAxis t ht)).re :=
  imagAxisSerreDeriv_clm_comp_imagAxis Complex.reCLM hF k ht

/-- Quotient derivative `d/dt (f(t) / Δ(it)^{k/12}) = -2π (∂_k f(t)) / Δ(it)^{k/12}` on `(0, ∞)`. -/
theorem hasDerivAt_div_deltaImagAxis_rpow (k : ℝ) {f : ℝ → ℝ} {f' t : ℝ} (ht : 0 < t)
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun u : ℝ ↦ f u / deltaImagAxis u ^ (k / 12))
      (-2 * Real.pi * (-(1 / (2 * Real.pi)) * f' - (k / 12) * e2ImagAxis t * f t) /
        deltaImagAxis t ^ (k / 12)) t := by
  have hΔpos : 0 < deltaImagAxis t := deltaImagAxis_pos ht
  have hrpow_pos : 0 < deltaImagAxis t ^ (k / 12) := Real.rpow_pos_of_pos hΔpos _
  have hmul : deltaImagAxis t ^ (k / 12 - 1) * deltaImagAxis t = deltaImagAxis t ^ (k / 12) := by
    conv_lhs => rhs; rw [← Real.rpow_one (deltaImagAxis t)]
    rw [← Real.rpow_add hΔpos, sub_add_cancel]
  have hΔrpow : HasDerivAt (fun u : ℝ ↦ deltaImagAxis u ^ (k / 12))
      (-2 * Real.pi * (k / 12) * e2ImagAxis t * deltaImagAxis t ^ (k / 12)) t :=
    ((hasDerivAt_deltaImagAxis ht).rpow_const (Or.inl hΔpos.ne')).congr_deriv <| by
      linear_combination (-2 * Real.pi * (k / 12) * e2ImagAxis t) * hmul
  refine (hf.div hΔrpow hrpow_pos.ne').congr_deriv ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hrne : deltaImagAxis t ^ (k / 12) ≠ 0 := hrpow_pos.ne'
  field_simp; ring

/-- General differentiable anti-Serre positivity on `(0, t₀]`: if `f` is continuous on `(0, t₀]`,
differentiable on `(0, t₀)`, positive at `t₀`, and satisfies `0 < imagAxisSerreDeriv k f t` for all
`t ∈ (0, t₀)`, then `0 < f t` for all `t ∈ (0, t₀]`. -/
theorem antiSerre_pos_on_Ioc {k t₀ : ℝ} {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Set.Ioc 0 t₀)) (hdiff : DifferentiableOn ℝ f (Set.Ioo 0 t₀))
    (ht₀ : 0 < f t₀) (hserre : ∀ t ∈ Set.Ioo 0 t₀, 0 < imagAxisSerreDeriv k f t) :
    ∀ t ∈ Set.Ioc 0 t₀, 0 < f t := by
  set q : ℝ → ℝ := fun u ↦ f u / deltaImagAxis u ^ (k / 12)
  have hq_cont : ContinuousOn q (Set.Ioc 0 t₀) :=
    hcont.div ((contDiffOn_deltaImagAxis.continuousOn.mono Set.Ioc_subset_Ioi_self).rpow_const
      fun _ hu ↦ Or.inl (deltaImagAxis_pos hu.1).ne')
      fun _ hu ↦ (Real.rpow_pos_of_pos (deltaImagAxis_pos hu.1) _).ne'
  have hq_anti : StrictAntiOn q (Set.Ioc 0 t₀) :=
    strictAntiOn_of_deriv_neg (convex_Ioc 0 t₀) hq_cont fun u hu ↦ by
      rw [interior_Ioc] at hu
      have hfu := hdiff.differentiableAt (isOpen_Ioo.mem_nhds hu)
      rw [(hasDerivAt_div_deltaImagAxis_rpow k hu.1 hfu.hasDerivAt).deriv,
        ← imagAxisSerreDeriv_apply]
      exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos, hserre u hu])
        (Real.rpow_pos_of_pos (deltaImagAxis_pos hu.1) _)
  intro t ht
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le ht.1 ht.2
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · exact ht₀
  · exact (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos (deltaImagAxis_pos ht.1) _)).mp
      (lt_trans (div_pos ht₀ (Real.rpow_pos_of_pos (deltaImagAxis_pos ht₀_pos) _))
        (hq_anti ht ⟨ht₀_pos, le_rfl⟩ hlt))

/-- Explicit integral solution formula `f(t) = (η(it)/η(it₀))^{2k} f(t₀) +
2π ∫_t^{t₀} (η(it)/η(iu))^{2k} ∂_k f(u) du` on `(0, ∞)`. -/
theorem antiSerre_integral_solution {k : ℝ} {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Ioi 0))
    {t t₀ : ℝ} (ht : 0 < t) (ht₀ : 0 < t₀) :
    f t = (etaImagAxis t / etaImagAxis t₀) ^ (2 * k) * f t₀ +
      2 * Real.pi * ∫ u in t..t₀,
        (etaImagAxis t / etaImagAxis u) ^ (2 * k) * imagAxisSerreDeriv k f u := by
  have huIcc : Set.uIcc t t₀ ⊆ Set.Ioi (0 : ℝ) := fun _ hu ↦ lt_of_lt_of_le (lt_min ht ht₀) hu.1
  set q : ℝ → ℝ := fun u ↦ f u / deltaImagAxis u ^ (k / 12)
  set q' : ℝ → ℝ := fun u ↦ -2 * Real.pi * imagAxisSerreDeriv k f u / deltaImagAxis u ^ (k / 12)
  have hderiv_q : ∀ u ∈ Set.uIcc t t₀, HasDerivAt q (q' u) u := fun u hu ↦
    (hasDerivAt_div_deltaImagAxis_rpow k (huIcc hu)
      ((hf.differentiableOn one_ne_zero).differentiableAt
        (isOpen_Ioi.mem_nhds (huIcc hu))).hasDerivAt).congr_deriv
      (by simp [q', imagAxisSerreDeriv_apply])
  have hcont_df : ContinuousOn (deriv f) (Set.Ioi 0) :=
    (hf.continuousOn_derivWithin isOpen_Ioi.uniqueDiffOn le_rfl).congr fun _ hu ↦
      (derivWithin_of_isOpen isOpen_Ioi hu).symm
  have hcont_serre : ContinuousOn (imagAxisSerreDeriv k f) (Set.Ioi 0) :=
    ((continuousOn_const.mul hcont_df).sub
      ((continuousOn_const.mul contDiffOn_e2ImagAxis.continuousOn).mul hf.continuousOn)).congr
      fun u _ ↦ imagAxisSerreDeriv_apply k f u
  have hcont_q' : ContinuousOn q' (Set.uIcc t t₀) :=
    ((continuousOn_const.mul hcont_serre).mono huIcc).div
      ((contDiffOn_deltaImagAxis.continuousOn.mono huIcc).rpow_const fun _ hu ↦
        Or.inl (deltaImagAxis_pos (huIcc hu)).ne')
      fun _ hu ↦ (Real.rpow_pos_of_pos (deltaImagAxis_pos (huIcc hu)) _).ne'
  have hftc : ∫ u in t..t₀, q' u = q t₀ - q t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_q hcont_q'.intervalIntegrable
  have hqt : q t * etaImagAxis t ^ (2 * k) = f t := by
    rw [← deltaImagAxis_rpow_eq_etaImagAxis_rpow ht k]
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (deltaImagAxis_pos ht) _).ne'
  have hqt₀ : q t₀ * etaImagAxis t ^ (2 * k) =
      (etaImagAxis t / etaImagAxis t₀) ^ (2 * k) * f t₀ := by
    simp only [q, deltaImagAxis_rpow_eq_etaImagAxis_rpow ht₀ k,
      Real.div_rpow (etaImagAxis_pos ht).le (etaImagAxis_pos ht₀).le]; ring
  have hint_eq : -(etaImagAxis t ^ (2 * k) * ∫ u in t..t₀, q' u) =
      2 * Real.pi * ∫ u in t..t₀,
        (etaImagAxis t / etaImagAxis u) ^ (2 * k) * imagAxisSerreDeriv k f u := by
    rw [show -(etaImagAxis t ^ (2 * k) * ∫ u in t..t₀, q' u) =
        (-etaImagAxis t ^ (2 * k)) * ∫ u in t..t₀, q' u by ring,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    simp only [q', deltaImagAxis_rpow_eq_etaImagAxis_rpow (huIcc hu) k,
      Real.div_rpow (etaImagAxis_pos ht).le (etaImagAxis_pos (huIcc hu)).le]; ring
  linarith [congrArg (fun x ↦ x * etaImagAxis t ^ (2 * k)) hftc]

theorem serreDerivative_mem_quasiModularSubmodule_succ {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ}
    (k : ℂ) {F : ℍ → ℂ} (hF : F ∈ ModularForm.quasiModularSubmodule Γ w s) :
    serreDerivative k F ∈ ModularForm.quasiModularSubmodule Γ (w + 2) (s + 1) := by
  have hE2F : EisensteinSeries.E2 * F ∈ ModularForm.quasiModularSubmodule Γ (w + 2) (s + 1) := by
    simpa [add_comm] using
      ModularForm.mul_mem_quasiModularSubmodule (ModularForm.E2_mem_quasiModularSubmodule Γ) hF
  rw [show serreDerivative k F = D F - (k * 12⁻¹ : ℂ) • (EisensteinSeries.E2 * F) by
    ext; simp [serreDerivative_apply, smul_eq_mul, mul_assoc]]
  exact Submodule.sub_mem _ (ModularForm.normalizedDerivOfComplex_mem_quasiModularSubmodule hF)
    (Submodule.smul_mem _ _ hE2F)

theorem isImagAxisPos_on_Ioc_of_serreDerivative {F : ℍ → ℂ} (hF : MDiff F) {k t₀ : ℝ}
    (ht₀ : 0 < t₀)
    (hserre : ∀ t : ℝ, (ht : 0 < t) → t < t₀ →
      ∃ x : ℝ, 0 < x ∧ serreDerivative (k : ℂ) F (imagAxis t ht) = x)
    (hFt₀ : ∃ x : ℝ, 0 < x ∧ F (imagAxis t₀ ht₀) = x) :
    ∀ t : ℝ, (ht : 0 < t) → t ≤ t₀ → ∃ x : ℝ, 0 < x ∧ F (imagAxis t ht) = x := by
  set f_re : ℝ → ℝ := fun u ↦ if hu : 0 < u then (F (imagAxis u hu)).re else 0
  set f_im : ℝ → ℝ := fun u ↦ if hu : 0 < u then (F (imagAxis u hu)).im else 0
  obtain ⟨x₀, hx₀, hFx₀⟩ := hFt₀
  have hf_re_t₀ : 0 < f_re t₀ := by
    have : f_re t₀ = (F (imagAxis t₀ ht₀)).re := by simp [f_re, ht₀]
    rwa [this, hFx₀, Complex.ofReal_re]
  have hre_pos := antiSerre_pos_on_Ioc (k := k)
    ((contDiffOn_re_comp_imagAxis hF).continuousOn.mono Set.Ioc_subset_Ioi_self)
    (fun _ hu ↦ (hasDerivAt_re_comp_imagAxis hF hu.1).differentiableAt.differentiableWithinAt)
    hf_re_t₀ fun u hu ↦ by
      rw [imagAxisSerreDeriv_re_comp_imagAxis hF k hu.1]
      obtain ⟨y, hy, hSy⟩ := hserre u hu.1 hu.2; rwa [hSy, Complex.ofReal_re]
  set q_im : ℝ → ℝ := fun u ↦ f_im u / deltaImagAxis u ^ (k / 12)
  have hq_cont : ContinuousOn q_im (Set.Ioc 0 t₀) :=
    ((contDiffOn_clm_comp_imagAxis Complex.imCLM hF).continuousOn.mono
      Set.Ioc_subset_Ioi_self).div
      ((contDiffOn_deltaImagAxis.continuousOn.mono Set.Ioc_subset_Ioi_self).rpow_const
        fun _ hu ↦ Or.inl (deltaImagAxis_pos hu.1).ne')
      fun _ hu ↦ (Real.rpow_pos_of_pos (deltaImagAxis_pos hu.1) _).ne'
  intro t ht hle
  have hqt_eq : q_im t = q_im t₀ :=
    eq_of_deriv_eq_zero_on_convex (convex_Ioc 0 t₀) hq_cont
      (by rw [interior_Ioc]; exact fun u hu ↦ (hasDerivAt_div_deltaImagAxis_rpow k hu.1
        (hasDerivAt_im_comp_imagAxis hF hu.1)).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [interior_Ioc] at hu
        rw [(hasDerivAt_div_deltaImagAxis_rpow k hu.1
            (hasDerivAt_im_comp_imagAxis hF hu.1)).deriv,
          ← imagAxisSerreDeriv_of_hasDerivAt k (hasDerivAt_im_comp_imagAxis hF hu.1)]
        have himS := imagAxisSerreDeriv_clm_comp_imagAxis Complex.imCLM hF k hu.1
        dsimp only [Complex.imCLM_apply] at himS
        obtain ⟨y, _, hSy⟩ := hserre u hu.1 hu.2; rw [himS, hSy]; simp)
      ⟨ht, hle⟩ ⟨ht₀, le_rfl⟩ hle
  have hqt0 : q_im t = 0 := hqt_eq.trans (by simp [q_im, f_im, ht₀, hFx₀])
  have him0 : (F (imagAxis t ht)).im = 0 := by
    simpa [f_im, ht] using (div_eq_zero_iff.mp hqt0).resolve_right
      (Real.rpow_pos_of_pos (deltaImagAxis_pos ht) _).ne'
  exact ⟨(F (imagAxis t ht)).re, by simpa [f_re, ht] using hre_pos t ⟨ht, hle⟩,
    by apply Complex.ext <;> simp [him0]⟩

/-- Anti-Serre positivity on `(0, t₀]` for quasimodular forms: if `∂_k F(it) > 0` on `(0, t₀)` and
`F(it₀) > 0`, then `F(it) > 0` for all `t ∈ (0, t₀]`. -/
theorem prop_serrepos {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ} {F : ℍ → ℂ}
    (hF : F ∈ ModularForm.quasiModularSubmodule Γ w s) {k t₀ : ℝ} (ht₀ : 0 < t₀)
    (hserre : ∀ t : ℝ, (ht : 0 < t) → t < t₀ →
      ∃ x : ℝ, 0 < x ∧ serreDerivative (k : ℂ) F (imagAxis t ht) = x)
    (hFt₀ : ∃ x : ℝ, 0 < x ∧ F (imagAxis t₀ ht₀) = x) :
    ∀ t : ℝ, (ht : 0 < t) → t ≤ t₀ → ∃ x : ℝ, 0 < x ∧ F (imagAxis t ht) = x :=
  isImagAxisPos_on_Ioc_of_serreDerivative (mdifferentiable_of_mem_quasiModularSubmodule hF)
    ht₀ hserre hFt₀

theorem isImagAxisPos_of_serreDerivative_pos {F : ℍ → ℂ} (hF : MDiff F) {k : ℝ}
    (hserre : IsImagAxisPos (serreDerivative (k : ℂ) F))
    (hlarge : ∀ᶠ t : ℝ in atTop, ∃ ht : 0 < t, ∃ x : ℝ, 0 < x ∧ F (imagAxis t ht) = x) :
    IsImagAxisPos F := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp hlarge
  rw [isImagAxisPos_iff] at hserre ⊢
  intro t ht; obtain ⟨ht₀, hx₀⟩ := hM (max t M) (le_max_right t M)
  exact isImagAxisPos_on_Ioc_of_serreDerivative hF ht₀ (fun u hu _ ↦ hserre u hu) hx₀
    t ht (le_max_left t M)

/-- Global anti-Serre positivity: if `F ∈ \QM_w^s(Γ)` satisfies `∂_k F(it) > 0` for all `t > 0`
and `F(it) > 0` for sufficiently large `t`, then `F ∈ \QM_w^{s, +}(Γ)`. -/
theorem cor_serrepos {Γ : Subgroup SL(2, ℤ)} {w : ℤ} {s : ℕ} {F : ℍ → ℂ} {k : ℝ}
    (hF : F ∈ ModularForm.quasiModularSubmodule Γ w s)
    (hserre : IsImagAxisPos (serreDerivative (k : ℂ) F))
    (hlarge : ∀ᶠ t : ℝ in atTop, ∃ ht : 0 < t, ∃ x : ℝ, 0 < x ∧ F (imagAxis t ht) = x) :
    IsPosQuasiModular Γ w s F :=
  isPosQuasiModular_iff.mpr ⟨hF,
    isImagAxisPos_of_serreDerivative_pos (mdifferentiable_of_mem_quasiModularSubmodule hF)
      hserre hlarge⟩

/-- Leading Fourier-coefficient asymptotic `lim_{t → +∞} exp(2π n₀ t) F(it) = a_{n₀}` when
`(qExpansion 1 F).coeff m = 0` for `m < n₀`. -/
theorem tendsto_exp_mul_imagAxis_qExpansion_leading_coeff {Γ : Subgroup SL(2, ℤ)}
    (hT : ModularGroup.T ∈ Γ) {w : ℤ} {s n₀ : ℕ} {F : ℍ → ℂ}
    (hF : F ∈ ModularForm.quasiModularSubmodule Γ w s)
    (hvan : ∀ m < n₀, (qExpansion 1 F).coeff m = 0) :
    Tendsto (fun t : ℝ ↦ if ht : 0 < t then
        (Real.exp (2 * Real.pi * n₀ * t) : ℂ) * F (imagAxis t ht) else 0)
      atTop (𝓝 ((qExpansion 1 F).coeff n₀)) := by
  set r₀ := Real.exp (-Real.pi)
  have hshift_sum : Summable fun k : ℕ ↦ ‖(qExpansion 1 F).coeff (k + (n₀ + 1))‖ * r₀ ^ k := by
    have hr₀_ne : r₀ ^ (n₀ + 1) ≠ 0 := pow_ne_zero _ (Real.exp_ne_zero _)
    refine (((summable_nat_add_iff (n₀ + 1)).mpr
      (summable_norm_coeff_mul_exp hT hF Real.pi_pos)).mul_right (r₀ ^ (n₀ + 1))⁻¹).congr
      fun k ↦ by rw [pow_add, mul_assoc, mul_assoc, mul_inv_cancel₀ hr₀_ne, mul_one]
  set C := ∑' k : ℕ, ‖(qExpansion 1 F).coeff (k + (n₀ + 1))‖ * r₀ ^ k
  have hexp0 : Tendsto (fun t : ℝ ↦ C * Real.exp (-2 * Real.pi * t)) atTop (𝓝 0) := by
    simpa [neg_mul] using (Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (by positivity)))).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hexp0
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht1
  have ht : 0 < t := by linarith
  simp only [ht, ↓reduceDIte]
  set r := Real.exp (-2 * Real.pi * t)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le : r ≤ r₀ := Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  have hF_sum : HasSum (fun m : ℕ ↦ (qExpansion 1 F).coeff m * (r : ℂ) ^ m) (F (imagAxis t ht)) :=
    (hasSum_qExpansion_of_mem_quasiModularSubmodule hT hF (imagAxis t ht)).congr_fun fun m ↦ by
      rw [smul_eq_mul, show Function.Periodic.qParam 1 (imagAxis t ht : ℂ) = (r : ℂ) by
        simpa [Function.Periodic.qParam, r] using cexp_two_pi_I_imagAxis t ht]
  have hexp_cancel : (Real.exp (2 * Real.pi * n₀ * t) : ℂ) * (r : ℂ) ^ n₀ = 1 := mod_cast (by
    simp only [r, ← Real.exp_nat_mul, ← Real.exp_add]
    rw [show 2 * Real.pi * (n₀ : ℝ) * t + (n₀ : ℝ) * (-2 * Real.pi * t) = 0 by ring, Real.exp_zero])
  have hinit : (∑ i ∈ Finset.range (n₀ + 1), (qExpansion 1 F).coeff i * (r : ℂ) ^ i) =
      (qExpansion 1 F).coeff n₀ * (r : ℂ) ^ n₀ := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun i hi ↦ by
      rw [hvan i (Finset.mem_range.mp hi), zero_mul], zero_add]
  have htail : HasSum (fun k : ℕ ↦ (qExpansion 1 F).coeff (k + (n₀ + 1)) * (r : ℂ) ^ (k + 1))
      ((Real.exp (2 * Real.pi * n₀ * t) : ℂ) * F (imagAxis t ht) - (qExpansion 1 F).coeff n₀) := by
    have hs := ((hasSum_nat_add_iff' (n₀ + 1)).mpr hF_sum).mul_left
      (Real.exp (2 * Real.pi * n₀ * t) : ℂ)
    rw [hinit, show (Real.exp (2 * Real.pi * n₀ * t) : ℂ) *
        (F (imagAxis t ht) - (qExpansion 1 F).coeff n₀ * (r : ℂ) ^ n₀) =
        (Real.exp (2 * Real.pi * n₀ * t) : ℂ) * F (imagAxis t ht) - (qExpansion 1 F).coeff n₀ by
      linear_combination -(qExpansion 1 F).coeff n₀ * hexp_cancel] at hs
    exact hs.congr_fun fun k ↦ by
      rw [show (r : ℂ) ^ (k + (n₀ + 1)) = (r : ℂ) ^ (k + 1) * (r : ℂ) ^ n₀ by
        rw [← pow_add]; congr 1; omega]
      linear_combination -(qExpansion 1 F).coeff (k + (n₀ + 1)) * (r : ℂ) ^ (k + 1) * hexp_cancel
  have hdom : ∀ k : ℕ, ‖(qExpansion 1 F).coeff (k + (n₀ + 1)) * (r : ℂ) ^ (k + 1)‖ ≤
      (‖(qExpansion 1 F).coeff (k + (n₀ + 1))‖ * r₀ ^ k) * r := fun k ↦ by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos.le hr_le k) (norm_nonneg _)) hr_pos.le
  have htail_norm := (hshift_sum.mul_right r).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
  rw [← htail.tsum_eq]
  exact (norm_tsum_le_tsum_norm htail_norm).trans
    ((htail_norm.tsum_le_tsum hdom (hshift_sum.mul_right r)).trans tsum_mul_right.le)

/-- Anti-Serre positivity criterion using Fourier coefficients: if `F ∈ \QM_w^s(Γ)` (`T ∈ Γ`) has
real Fourier coefficients with positive leading coefficient and `∂_k F(it) > 0` for all `t > 0`,
then `F ∈ \QM_w^{s, +}(Γ)`. -/
theorem cor_serrepos_of_leading_coeff_pos {Γ : Subgroup SL(2, ℤ)} (hT : ModularGroup.T ∈ Γ)
    {w : ℤ} {s n₀ : ℕ} {F : ℍ → ℂ} {k : ℝ}
    (hF : F ∈ ModularForm.quasiModularSubmodule Γ w s)
    (hreal : ∀ n : ℕ, ((qExpansion 1 F).coeff n).im = 0)
    (hvan : ∀ m < n₀, (qExpansion 1 F).coeff m = 0)
    (hlead : 0 < ((qExpansion 1 F).coeff n₀).re)
    (hserre : IsImagAxisPos (serreDerivative (k : ℂ) F)) :
    IsPosQuasiModular Γ w s F := by
  refine cor_serrepos hF hserre ?_
  have htend_re : Tendsto (fun t : ℝ ↦ if ht : 0 < t then
      Real.exp (2 * Real.pi * n₀ * t) * (F (imagAxis t ht)).re else 0)
      atTop (𝓝 (((qExpansion 1 F).coeff n₀).re)) :=
    (Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_exp_mul_imagAxis_qExpansion_leading_coeff hT hF hvan)).congr' <| by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      simp only [Function.comp_apply, ht, ↓reduceDIte, Complex.re_ofReal_mul]
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    htend_re.eventually (isOpen_Ioi.mem_nhds hlead)] with t ht hpos
  simp only [ht, ↓reduceDIte] at hpos
  have him0 : (F (imagAxis t ht)).im = 0 := by
    have hs := (Complex.imCLM.hasSum
      (hasSum_qExpansion_of_mem_quasiModularSubmodule hT hF (imagAxis t ht))).congr_fun fun m ↦ by
      have hc : (qExpansion 1 F).coeff m = (((qExpansion 1 F).coeff m).re : ℂ) := by
        apply Complex.ext <;> simp [hreal m]
      rw [Complex.imCLM_apply, smul_eq_mul, hc, show Function.Periodic.qParam 1 (imagAxis t ht : ℂ)
        = (Real.exp (-2 * Real.pi * t) : ℂ) by
          simpa [Function.Periodic.qParam] using cexp_two_pi_I_imagAxis t ht,
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]
    exact hs.tsum_eq.symm.trans tsum_zero
  exact ⟨ht, (F (imagAxis t ht)).re, pos_of_mul_pos_right hpos (Real.exp_pos _).le,
    by apply Complex.ext <;> simp [him0]⟩

theorem qExpansion_one_E4_coeff (n : ℕ) :
    (qExpansion 1 (ModularForm.E₄ : ℍ → ℂ)).coeff n =
      if n = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 n : ℂ) := by
  split_ifs with hn
  · subst hn; exact EisensteinSeries.E_qExpansion_coeff_zero _ ⟨2, rfl⟩
  · exact TauCeti.ModularForm.E₄_qExpansion_coeff_of_ne_zero hn

/-- Counterexample showing that Serre derivatives do not preserve complete positivity without the
cusp-vanishing bound: `E₄ ∈ \QM_4^{0, ++}`, whereas `∂₄ E₄ = -E₆ / 3 ∉ \QM_6^{1, ++}`. -/
theorem E4_completelyPos_serreDerivative_not_completelyPos :
    IsCompletelyPosQuasiModular ⊤ 4 0 (ModularForm.E₄ : ℍ → ℂ) ∧
      ¬ IsCompletelyPosQuasiModular ⊤ 6 1 (serreDerivative 4 (ModularForm.E₄ : ℍ → ℂ)) := by
  have hE4mem : (ModularForm.E₄ : ℍ → ℂ) ∈ ModularForm.quasiModularSubmodule ⊤ 4 0 :=
    ModularForm.mem_quasiModularSubmodule_zero_iff.mpr
      ⟨ModularForm.E₄.mcast rfl (MonoidHom.range_eq_map _).symm, rfl⟩
  have hE4cp : IsCompletelyPosQuasiModular ⊤ 4 0 (ModularForm.E₄ : ℍ → ℂ) := by
    rw [isCompletelyPosQuasiModular_iff, hasNonnegFourierCoeffs_iff]; refine ⟨hE4mem, fun n ↦ ?_⟩
    rw [qExpansion_one_E4_coeff n]; split_ifs with hn
    · simp
    · rw [show (240 * (ArithmeticFunction.sigma 3 n : ℂ)) =
        ((240 * (ArithmeticFunction.sigma 3 n : ℝ) : ℝ) : ℂ) by push_cast; rfl]
      exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩
  refine ⟨hE4cp, fun hcp ↦ ?_⟩
  rw [isCompletelyPosQuasiModular_iff, hasNonnegFourierCoeffs_iff] at hcp
  have h0 := (hcp.2 0).2
  rw [qExpansion_one_serreDerivative_coeff
      (periodic_one_of_mem_quasiModularSubmodule (by trivial) hE4mem)
      (mdifferentiable_of_mem_quasiModularSubmodule hE4mem)
      (isBoundedAtImInfty_of_mem_quasiModularSubmodule (by trivial) hE4mem) 4 0,
    qExpansion_one_E4_coeff 0, show Finset.Icc 1 0 = ∅ by decide] at h0
  norm_num at h0

/-! ### 5. Level Raising and Positivity (`\label{prop:poslevelincrease}`) -/

/-- Level-raising operator `G(z) = F(N z)` (`z ↦ F (scaleGL N • z)`). -/
noncomputable def levelIncrease (N : ℕ) [NeZero N] (F : ℍ → ℂ) : ℍ → ℂ :=
  fun z ↦ F (TauCeti.scaleGL N • z)

theorem levelIncrease_def (N : ℕ) [NeZero N] (F : ℍ → ℂ) :
    levelIncrease N F = fun z ↦ F (TauCeti.scaleGL N • z) := by rfl

@[simp] theorem levelIncrease_apply (N : ℕ) [NeZero N] (F : ℍ → ℂ) (z : ℍ) :
    levelIncrease N F z = F (TauCeti.scaleGL N • z) := by rfl

theorem levelIncrease_imagAxis (N : ℕ) [NeZero N] (F : ℍ → ℂ) (t : ℝ) (ht : 0 < t) :
    levelIncrease N F (imagAxis t ht) =
      F (imagAxis (N * t) (mul_pos (Nat.cast_pos.mpr (NeZero.pos N)) ht)) := by
  rw [levelIncrease_apply]; congr 1; ext
  rw [TauCeti.coe_scaleGL_smul, coe_imagAxis, coe_imagAxis]; push_cast; ring

private lemma E2_scaleGL_pow_mem_quasiModularSubmodule (N : ℕ) [NeZero N] :
    ∀ j : ℕ, levelIncrease N EisensteinSeries.E2 ^ j ∈
      ModularForm.quasiModularSubmodule (CongruenceSubgroup.Gamma0 N) (2 * (j : ℤ)) j
  | 0 => by
    rw [pow_zero, Nat.cast_zero, mul_zero, ModularForm.mem_quasiModularSubmodule_zero_iff]
    exact ⟨1, rfl⟩
  | j + 1 => by
    have hcorr : (TauCeti.EisensteinSeries.correctedE2 N : ℍ → ℂ) ∈
        ModularForm.quasiModularSubmodule (CongruenceSubgroup.Gamma0 N) 2 1 :=
      ModularForm.mono_depth_quasiModularSubmodule (Nat.zero_le 1)
        (ModularForm.mem_quasiModularSubmodule_zero_iff.mpr
          ⟨TauCeti.EisensteinSeries.correctedE2 N, rfl⟩)
    have hE2N : levelIncrease N EisensteinSeries.E2 ∈
        ModularForm.quasiModularSubmodule (CongruenceSubgroup.Gamma0 N) 2 1 := by
      rw [show levelIncrease N EisensteinSeries.E2 =
          ((N : ℂ)⁻¹) • (EisensteinSeries.E2 - ⇑(TauCeti.EisensteinSeries.correctedE2 N)) by
        ext z; have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
        simp only [levelIncrease_apply, Pi.smul_apply, Pi.sub_apply,
          TauCeti.EisensteinSeries.correctedE2_apply, smul_eq_mul]; field_simp; ring]
      exact Submodule.smul_mem _ _
        (Submodule.sub_mem _ (ModularForm.E2_mem_quasiModularSubmodule _) hcorr)
    rw [pow_succ]
    have hm := ModularForm.mul_mem_quasiModularSubmodule
      (E2_scaleGL_pow_mem_quasiModularSubmodule N j) hE2N
    rwa [show 2 * (j : ℤ) + 2 = 2 * ((j + 1 : ℕ) : ℤ) by push_cast; ring] at hm

theorem levelIncrease_mem_quasiModularSubmodule (N : ℕ) [NeZero N] {w : ℤ} {s : ℕ} {F : ℍ → ℂ}
    (hF : F ∈ ModularForm.quasiModularSubmodule ⊤ w s) :
    levelIncrease N F ∈ ModularForm.quasiModularSubmodule (CongruenceSubgroup.Gamma0 N) w s := by
  let g := (ModularForm.kanekoZagierEquiv ⊤ w s).symm ⟨F, hF⟩
  have hF_eq : F = ∑ j : Fin (s + 1), (g j : ℍ → ℂ) * EisensteinSeries.E2 ^ (j : ℕ) := by
    have hk : ((ModularForm.kanekoZagierEquiv ⊤ w s) g : ℍ → ℂ) = F :=
      congrArg Subtype.val ((ModularForm.kanekoZagierEquiv ⊤ w s).apply_symm_apply ⟨F, hF⟩)
    rw [ModularForm.kanekoZagierEquiv_apply] at hk; exact hk.symm
  rw [show levelIncrease N F = ∑ j : Fin (s + 1),
      levelIncrease N (g j) * levelIncrease N EisensteinSeries.E2 ^ (j : ℕ) by
    ext z; simp [levelIncrease_apply, hF_eq]]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have hle : ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) ≤
      ConjAct.toConjAct (TauCeti.scaleGL N)⁻¹ •
        ((CongruenceSubgroup.Gamma0 1).map (Matrix.SpecialLinearGroup.mapGL ℝ)) := by
    simpa using TauCeti.Gamma0_map_le_conjAct_scaleGL 1 N
  have htop := congrArg (Subgroup.map (Matrix.SpecialLinearGroup.mapGL ℝ))
    CongruenceSubgroup.Gamma0_one_top
  let gj1 : ModularForm ((CongruenceSubgroup.Gamma0 1).map (Matrix.SpecialLinearGroup.mapGL ℝ))
      (w - 2 * (j : ℤ)) := (g j).mcast rfl htop
  have hgj_mem : levelIncrease N (g j) ∈
      ModularForm.quasiModularSubmodule (CongruenceSubgroup.Gamma0 N) (w - 2 * (j : ℤ)) 0 :=
    ModularForm.mem_quasiModularSubmodule_zero_iff.mpr
      ⟨TauCeti.ModularForm.levelRaise N hle gj1, by
        ext z; rw [TauCeti.ModularForm.levelRaise_apply, levelIncrease_apply]; rfl⟩
  have hprod := ModularForm.mul_mem_quasiModularSubmodule hgj_mem
    (E2_scaleGL_pow_mem_quasiModularSubmodule N (j : ℕ))
  rw [show w - 2 * (j : ℤ) + 2 * (j : ℤ) = w by ring, zero_add] at hprod
  exact ModularForm.mono_depth_quasiModularSubmodule (Nat.le_of_lt_succ j.isLt) hprod

theorem qExpansion_levelIncrease (N : ℕ) [NeZero N] {w : ℤ} {s : ℕ} {F : ℍ → ℂ}
    (hF : F ∈ ModularForm.quasiModularSubmodule ⊤ w s) :
    qExpansion 1 (levelIncrease N F) = (qExpansion 1 F).expand N (NeZero.ne N) := by
  have hN : N ≠ 0 := NeZero.ne N
  have hT0 : ModularGroup.T ∈ CongruenceSubgroup.Gamma0 N :=
    CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr ⟨0, by simp [ModularGroup.T]⟩
  have han := analyticAt_cuspFunction_of_mem_quasiModularSubmodule hT0
    (levelIncrease_mem_quasiModularSubmodule N hF)
  have hsum : ∀ τ : ℍ, HasSum (fun m : ℕ ↦ ((qExpansion 1 F).expand N hN).coeff m •
      Function.Periodic.qParam 1 τ ^ m) (levelIncrease N F τ) := fun τ ↦ by
    have h1 := hasSum_qExpansion_of_mem_quasiModularSubmodule (by trivial) hF
      (TauCeti.scaleGL N • τ)
    rw [levelIncrease_apply]
    refine (Function.Injective.hasSum_iff (mul_right_injective₀ hN) ?_).mp ?_
    · exact fun m hm ↦ by
        simp [PowerSeries.coeff_expand_of_not_dvd _ hN _ fun ⟨k, hk⟩ ↦ hm ⟨k, hk.symm⟩]
    · exact h1.congr_fun fun k ↦ by
        have hq : Function.Periodic.qParam 1 (τ : ℂ) ^ N =
            Function.Periodic.qParam 1 ↑(TauCeti.scaleGL N • τ) := by
          simp only [Function.Periodic.qParam, TauCeti.coe_scaleGL_smul, ← Complex.exp_nat_mul]
          congr 1; push_cast; ring
        simp only [Function.comp_apply, PowerSeries.coeff_expand_mul, smul_eq_mul, pow_mul, hq]
  exact PowerSeries.ext fun m ↦
    (TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos han hsum m).symm

theorem qExpansion_levelIncrease_coeff (N : ℕ) [NeZero N] {w : ℤ} {s : ℕ} {F : ℍ → ℂ}
    (hF : F ∈ ModularForm.quasiModularSubmodule ⊤ w s) (m : ℕ) :
    (qExpansion 1 (levelIncrease N F)).coeff m =
      if N ∣ m then (qExpansion 1 F).coeff (m / N) else 0 := by
  rw [qExpansion_levelIncrease N hF, PowerSeries.coeff_expand]

/-- Level raising `z ↦ F (N z)` preserves imaginary-axis positivity from `SL(2, ℤ)` to `Γ₀(N)`. -/
theorem prop_poslevelincrease_pos (N : ℕ) [NeZero N] {w : ℤ} {s : ℕ} {F : ℍ → ℂ}
    (hF : IsPosQuasiModular ⊤ w s F) :
    IsPosQuasiModular (CongruenceSubgroup.Gamma0 N) w s (levelIncrease N F) := by
  rw [isPosQuasiModular_iff] at hF ⊢
  refine ⟨levelIncrease_mem_quasiModularSubmodule N hF.1, ?_⟩
  rw [isImagAxisPos_iff] at hF ⊢
  intro t ht; rw [levelIncrease_imagAxis]
  exact hF.2 (N * t) (mul_pos (Nat.cast_pos.mpr (NeZero.pos N)) ht)

/-- Level raising `z ↦ F (N z)` preserves complete positivity from `SL(2, ℤ)` to `Γ₀(N)`. -/
theorem prop_poslevelincrease_completelyPos (N : ℕ) [NeZero N] {w : ℤ} {s : ℕ} {F : ℍ → ℂ}
    (hF : IsCompletelyPosQuasiModular ⊤ w s F) :
    IsCompletelyPosQuasiModular (CongruenceSubgroup.Gamma0 N) w s (levelIncrease N F) := by
  rw [isCompletelyPosQuasiModular_iff, hasNonnegFourierCoeffs_iff] at hF ⊢
  refine ⟨levelIncrease_mem_quasiModularSubmodule N hF.1, fun m ↦ ?_⟩
  rw [qExpansion_levelIncrease_coeff N hF.1 m]
  split_ifs with hd
  · exact hF.2 (m / N)
  · simp

end Papers.arxiv_2406_14659
