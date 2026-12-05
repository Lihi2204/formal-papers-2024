module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Spodarev, "A Fubini-type limit
   theorem for the integrated hyperuniform infinitely divisible moving averages",
   arXiv:2407.06806, https://arxiv.org/abs/2407.06806. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Defs
public import Papers.arxiv_2407_06806.Defs

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Probability.Kernel.Basic
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Probability.Kernel.MeasurableLIntegral
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Poisson Integral Preliminaries and Jointly Measurable Modification

Poisson stochastic integral utilities (`integral_add_const_prob`, `integrable_cexp_I_mul`,
`poissonIntegral_ae_eq_of_integrable`, `shiftKernel_integrable`, `drift_add_shotNoise_gen`),
`\eqref{eqCharFLambda}`, equivalence of Rajput–Rosiński conditions `(ii)`–`(iii)` with
`IsPoissonIntegrable`, general Rosiński characteristic function (`main.tex` L170–175), and
jointly measurable modification `idMovingAverageJoint` / `idMovingAverageRealJoint`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2407_06806

/-! ### Reusable Poisson integral, complex exponential, and shift-kernel utilities -/

section Utilities

/-- Any `ℓ`-integrable measurable function is Poisson integrable with respect to `ℓ`. -/
theorem isPoissonIntegrable_of_integrable {L : Type*} [MeasurableSpace L]
    {ℓ : Measure L} {g : L → ℝ} (hg : Measurable g) (hint : Integrable g ℓ) :
    IsPoissonIntegrable g ℓ := by
  refine isPoissonIntegrable_iff_integrable.mpr ⟨hg, hint.norm.mono' (((continuous_abs.measurable
    |>.comp hg).pow_const 2).min measurable_const).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)⟩
  rw [Real.norm_of_nonneg (le_min (sq_nonneg _) zero_le_one), Real.norm_eq_abs]
  exact min_le_iff.mpr <| (le_total |g x| 1).imp
    (fun _ ↦ by nlinarith [abs_nonneg (g x), sq_abs (g x)]) fun hx ↦ hx

/-- Norm of `exp (I * a * b)` for real `a, b`. -/
theorem norm_exp_I_mul_real (a b : ℝ) : ‖Complex.exp (Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show Complex.I * (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Real and imaginary parts of `exp (I * a * b)` for real `a, b`. -/
theorem cexp_I_mul_mul_re_im (a b : ℝ) :
    (Complex.exp (Complex.I * (a : ℂ) * (b : ℂ))).re = Real.cos (a * b) ∧
      (Complex.exp (Complex.I * (a : ℂ) * (b : ℂ))).im = Real.sin (a * b) := by
  rw [show Complex.I * (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩

/-- Quadratic bounds `0 ≤ 1 - cos y ≤ y ^ 2 / 2`. -/
theorem one_sub_cos_bounds (y : ℝ) : 0 ≤ 1 - Real.cos y ∧ 1 - Real.cos y ≤ y ^ 2 / 2 := by
  have hcos : 1 - Real.cos y = 2 * Real.sin (y / 2) ^ 2 := by
    have := Real.cos_two_mul (y / 2); rw [show 2 * (y / 2) = y by ring] at this
    linarith [Real.sin_sq_add_cos_sq (y / 2)]
  refine ⟨sub_nonneg.mpr (Real.cos_le_one y), ?_⟩; have : Real.sin (y / 2) ^ 2 ≤ (y / 2) ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := y / 2)) 2
  rw [hcos]; linarith

/-- Linear Lipschitz bound `‖exp (I * z * u) - 1‖ ≤ |z| * |u|`. -/
theorem norm_exp_I_mul_sub_one_le_mul (z u : ℝ) :
    ‖Complex.exp (Complex.I * (z : ℂ) * (u : ℂ)) - 1‖ ≤ |z| * |u| := by
  rw [show Complex.I * (z : ℂ) * (u : ℂ) = ((z * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
    ← abs_mul z u]
  have h1 : ‖Complex.exp (((z * u : ℝ) : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |z * u| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.one_re,
      Complex.sub_im, Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      sub_zero, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (z * u), (one_sub_cos_bounds (z * u)).2]
  simpa [abs_of_nonneg (norm_nonneg _), abs_abs] using sq_le_sq.mp h1

/-- Squeeze convergence from a norm error bound tending to `0`. -/
theorem tendsto_of_norm_sub_le {α : Type*} [NormedAddCommGroup α] {u : ℕ → α} {L : α}
    {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0)) (hle : ∀ n, ‖u n - L‖ ≤ b n) :
    Tendsto u atTop (𝓝 L) := tendsto_iff_norm_sub_tendsto_zero.mpr
  (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb (fun _ ↦ norm_nonneg _) hle)

/-- Expectation of `f + c` under a probability measure. -/
theorem integral_add_const_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Integrable f P) (c : ℝ) :
    ∫ ω, (f ω + c) ∂P = (∫ ω, f ω ∂P) + c := by
  rw [integral_add hf (integrable_const c), integral_const, probReal_univ, smul_eq_mul, one_mul]

/-- Variance identity `𝔼[(Y - 𝔼[Y])^2] = 𝔼[Y^2] - (𝔼[Y])^2`. -/
theorem integral_sub_mean_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hYi : Integrable Y P)
    (hY2 : Integrable (fun ω ↦ Y ω ^ 2) P) :
    (∫ ω, (Y ω - ∫ ω', Y ω' ∂P) ^ 2 ∂P) = (∫ ω, Y ω ^ 2 ∂P) - (∫ ω, Y ω ∂P) ^ 2 := by
  let m := ∫ ω', Y ω' ∂P
  have h1 := integral_add (hY2.add (hYi.const_mul (-2 * m))) (integrable_const (m ^ 2))
  have h2 := integral_add hY2 (hYi.const_mul (-2 * m))
  simp only [Pi.add_apply, integral_const_mul, integral_const, probReal_univ, smul_eq_mul,
    one_mul] at h1 h2; rw [integral_congr_ae (ae_of_all _ fun ω ↦
      show (Y ω - m) ^ 2 = Y ω ^ 2 + (-2 * m) * Y ω + m ^ 2 by ring)]; linarith

/-- Integrability of `exp (I * c * Y)` on a finite measure space. -/
theorem integrable_cexp_I_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {Y : Ω → ℝ} (hY : Measurable Y) (c : ℝ) :
    Integrable (fun ω ↦ Complex.exp (Complex.I * (c : ℂ) * (Y ω : ℂ))) P :=
  Integrable.of_bound ((hY.complex_ofReal.const_mul _).cexp).aestronglyMeasurable 1
    (ae_of_all _ fun _ ↦ by rw [norm_exp_I_mul_real])

/-- Integrability of `exp (I * ∑ r, c r * Y r)` on a finite measure space. -/
theorem integrable_cexp_I_sum_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} {Y : Fin m → Ω → ℝ} (hY : ∀ r, Measurable (Y r)) (c : Fin m → ℝ) :
    Integrable (fun ω ↦ Complex.exp (Complex.I * ∑ r, (c r : ℂ) * (Y r ω : ℂ))) P :=
  Integrable.of_bound (((Finset.measurable_sum Finset.univ fun r _ ↦ measurable_const.mul
      (hY r).complex_ofReal).const_mul Complex.I).cexp).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by rw [show (∑ r, (c r : ℂ) * (Y r ω : ℂ)) =
      ((∑ r, c r * Y r ω : ℝ) : ℂ) by push_cast; rfl, mul_comm, Complex.norm_exp_ofReal_mul_I])

private lemma isPoissonRandomMeasure_poissonLaw_local {L : Type*} [MeasurableSpace L]
    (ℓ : Measure L) [SigmaFinite ℓ] : IsPoissonRandomMeasure ℓ.poissonLaw id ℓ :=
  isPoissonRandomMeasure_of_laplaceFunctional measurable_id fun _ hf ↦
    Measure.laplaceFunctional_poissonLaw ℓ hf

/-- Campbell's formula for nonnegative measurable functions under `ℓ.poissonLaw`. -/
theorem lintegral_lintegral_poissonLaw {L : Type*} [MeasurableSpace L]
    (ℓ : Measure L) [SigmaFinite ℓ] {f : L → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ θ, ∫⁻ x, f x ∂θ ∂ℓ.poissonLaw = ∫⁻ x, f x ∂ℓ := by
  have h := isPoissonRandomMeasure_poissonLaw_local ℓ; have := h.isProbabilityMeasure
  refine (Measure.lintegral_bind measurable_id.aemeasurable hf.aemeasurable).symm.trans ?_
  congr 1; ext A hA; rw [Measure.bind_apply hA measurable_id.aemeasurable]
  by_cases hfin : ℓ A < ∞
  · rw [← lintegral_congr_ae (h.ae_natCast_natFloor_eq hA hfin), (h.hasLaw_natFloor hA hfin
      ).lintegral_comp (f := fun k : ℕ ↦ (k : ℝ≥0∞)) .of_discrete,
      lintegral_natCast_poissonMeasure, ENNReal.coe_toNNReal hfin.ne]
  · rw [top_unique (not_lt.mp hfin),
      lintegral_congr_ae (h.ae_eq_top hA (top_unique (not_lt.mp hfin)))]; simp

/-- An `ℓ`-integrable measurable function is `θ`-integrable for `ℓ.poissonLaw`-a.e. `θ`. -/
theorem ae_integrable_poissonLaw {L : Type*} [MeasurableSpace L] (ℓ : Measure L) [SigmaFinite ℓ]
    {g : L → ℝ} (hg : Measurable g) (hint : Integrable g ℓ) :
    ∀ᵐ θ ∂ℓ.poissonLaw, Integrable g θ :=
  (MeasureTheory.ae_lt_top (Measure.measurable_lintegral hg.eNorm)
    (by rw [lintegral_lintegral_poissonLaw ℓ hg.eNorm]; exact hint.2.ne)).mono
    fun _ hθ ↦ ⟨hg.aestronglyMeasurable, hθ⟩

private def giryInt {L : Type*} [MeasurableSpace L] (g : L → ℝ) (θ : Measure L) : ℝ :=
  (∫⁻ x, ENNReal.ofReal (max (g x) 0) ∂θ).toReal -
    (∫⁻ x, ENNReal.ofReal (max (-g x) 0) ∂θ).toReal

private lemma measurable_giryInt {L : Type*} [MeasurableSpace L] {g : L → ℝ}
    (hg : Measurable g) : Measurable (giryInt g) :=
  ((Measure.measurable_lintegral (hg.max measurable_const).ennreal_ofReal).ennreal_toReal).sub
    ((Measure.measurable_lintegral (hg.neg.max measurable_const).ennreal_ofReal).ennreal_toReal)

private lemma giryInt_eq_integral {L : Type*} [MeasurableSpace L] {g : L → ℝ}
    (hg : Measurable g) {θ : Measure L} (hint : Integrable g θ) : giryInt g θ = ∫ x, g x ∂θ := by
  rw [giryInt, ← integral_eq_lintegral_of_nonneg_ae (f := fun x ↦ max (g x) 0)
      (ae_of_all _ fun _ ↦ le_max_right _ _) (hg.max measurable_const).aestronglyMeasurable,
    ← integral_eq_lintegral_of_nonneg_ae (f := fun x ↦ max (-g x) 0) (ae_of_all _ fun _ ↦
      le_max_right _ _) (hg.neg.max measurable_const).aestronglyMeasurable,
    ← integral_sub hint.pos_part hint.neg_part]
  exact integral_congr_ae (ae_of_all _ fun x ↦ max_zero_sub_max_neg_zero_eq_self (g x))

/-- Campbell's formula for signed `ℓ`-integrable measurable functions under `ℓ.poissonLaw`. -/
theorem integrable_and_integral_poissonLaw {L : Type*} [MeasurableSpace L]
    (ℓ : Measure L) [SigmaFinite ℓ] {g : L → ℝ} (hg : Measurable g) (hint : Integrable g ℓ) :
    Integrable (fun θ ↦ ∫ x, g x ∂θ) ℓ.poissonLaw ∧
      ∫ θ, (∫ x, g x ∂θ) ∂ℓ.poissonLaw = ∫ x, g x ∂ℓ := by
  have hnn {u : L → ℝ} (hu : Measurable u) (hu0 : ∀ x, 0 ≤ u x) (hu1 : Integrable u ℓ) :
      Integrable (fun θ ↦ (∫⁻ x, ENNReal.ofReal (u x) ∂θ).toReal) ℓ.poissonLaw ∧
        ∫ θ, (∫⁻ x, ENNReal.ofReal (u x) ∂θ).toReal ∂ℓ.poissonLaw = ∫ x, u x ∂ℓ := by
    have hFm := Measure.measurable_lintegral hu.ennreal_ofReal
    have hFlt : ∫⁻ θ, (∫⁻ x, ENNReal.ofReal (u x) ∂θ) ∂ℓ.poissonLaw < ∞ := by
      rw [lintegral_lintegral_poissonLaw ℓ hu.ennreal_ofReal]; refine lt_of_eq_of_lt ?_ hu1.2
      exact lintegral_congr fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hu0 x)]
    exact ⟨integrable_toReal_of_lintegral_ne_top hFm.aemeasurable hFlt.ne, by
      rw [integral_toReal hFm.aemeasurable (MeasureTheory.ae_lt_top hFm hFlt.ne),
        lintegral_lintegral_poissonLaw ℓ hu.ennreal_ofReal,
        ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hu0) hu.aestronglyMeasurable]⟩
  have h1 := hnn (hg.max measurable_const) (fun _ ↦ le_max_right _ _) hint.pos_part
  have h2 := hnn (hg.neg.max measurable_const) (fun _ ↦ le_max_right _ _) hint.neg_part
  simp only [Pi.neg_apply] at h2; have hae : (fun θ ↦ ∫ x, g x ∂θ) =ᵐ[ℓ.poissonLaw] giryInt g :=
    (ae_integrable_poissonLaw ℓ hg hint).mono fun _ hθ ↦ (giryInt_eq_integral hg hθ).symm
  exact ⟨(h1.1.sub h2.1).congr hae.symm, (integral_congr_ae hae).trans ((integral_sub h1.1 h2.1
    ).trans (by rw [h1.2, h2.2, ← integral_sub hint.pos_part hint.neg_part]; exact
      integral_congr_ae (ae_of_all _ fun x ↦ max_zero_sub_max_neg_zero_eq_self (g x))))⟩

/-- For `g ∈ L^1(ℓ)`, `poissonIntegral ℓ g =ᵐ[ℓ.poissonLaw] ∫ g - ∫_{|g|≤1} g ∂ℓ`. -/
theorem poissonIntegral_ae_eq_of_integrable {L : Type*} [MeasurableSpace L]
    (ℓ : Measure L) [SigmaFinite ℓ] {g : L → ℝ} (hg : Measurable g) (hg1 : Integrable g ℓ) :
    poissonIntegral ℓ g =ᵐ[ℓ.poissonLaw]
      fun θ ↦ (∫ x, g x ∂θ) - ∫ x in {y | |g y| ≤ 1}, g x ∂ℓ := by
  have hg_pi := isPoissonIntegrable_of_integrable hg hg1
  have hle1 : MeasurableSet {y : L | |g y| ≤ 1} :=
    measurableSet_le (continuous_abs.measurable.comp hg) measurable_const
  let D (θ : Measure L) : ℝ :=
    poissonIntegral ℓ g θ - (giryInt g θ - ∫ x in {y | |g y| ≤ 1}, g x ∂ℓ)
  have hDm : Measurable D :=
    (measurable_poissonIntegral ℓ g).sub ((measurable_giryInt hg).sub measurable_const)
  let A (n : ℕ) : Set L := {x | (2 : ℝ)⁻¹ ^ n < |g x|}
  have hAm (n : ℕ) : MeasurableSet (A n) :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hg)
  have htend_tail : Tendsto (fun n : ℕ ↦ ∫ x in (A n)ᶜ, |g x| ∂ℓ) atTop (𝓝 0) := by
    simp_rw [← integral_indicator (hAm _).compl]
    simpa using tendsto_integral_of_dominated_convergence (f := 0) (fun x ↦ |g x|)
      (fun n ↦ hg1.norm.aestronglyMeasurable.indicator (hAm n).compl) hg1.norm
      (fun _ ↦ ae_of_all _ fun _ ↦ by
        simp only [Real.norm_eq_abs, Set.indicator_apply]; split_ifs <;> simp [abs_nonneg])
      (ae_of_all _ fun x ↦ by
        by_cases hx : g x = 0; · simp [A, hx]
        exact tendsto_const_nhds.congr' (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by norm_num : (2 : ℝ)⁻¹ < 1)).eventually (Iio_mem_nhds (abs_pos.mpr hx))).mono
          fun n hn ↦ by simp [Set.notMem_compl_iff.mpr (show x ∈ A n from hn)]))
  have hchar_one (u : ℝ) :
      ∫ θ, Complex.exp (Complex.I * (u : ℂ) * (D θ : ℂ)) ∂ℓ.poissonLaw = 1 := by
    let e (x : ℝ) : ℂ := Complex.exp (Complex.I * (u : ℂ) * (x : ℂ))
    let ℓc (n : ℕ) : Measure L := ℓ.restrict (A n)ᶜ
    have hchar_eq (n : ℕ) : ∫ θ, e (D θ) ∂ℓ.poissonLaw =
        e (∫ x in (A n)ᶜ ∩ {y | |g y| ≤ 1}, g x ∂ℓ) *
          ∫ θ₂, e (poissonIntegral (ℓc n) g θ₂ - giryInt g θ₂) ∂(ℓc n).poissonLaw := by
      let ℓ₁ := ℓ.restrict (A n); let ℓ₂ := ℓc n
      have : IsFiniteMeasure ℓ₁ :=
        isFiniteMeasure_restrict.mpr (hg_pi.measure_abs_gt_lt_top (pow_pos (by norm_num) n)).ne
      have hadd : ℓ₁ + ℓ₂ = ℓ := Measure.restrict_add_restrict_compl (hAm n)
      have hset : (∫ x in {y | |g y| ≤ 1}, g x ∂ℓ) = (∫ x, {y | |g y| ≤ 1}.indicator g x ∂ℓ₁) +
          ∫ x in (A n)ᶜ ∩ {y | |g y| ≤ 1}, g x ∂ℓ := by
        rw [← integral_indicator hle1]; conv_lhs => rw [← hadd,
          integral_add_measure (hg1.indicator hle1).restrict (hg1.indicator hle1).restrict]
        simp [ℓ₁, integral_indicator hle1, Measure.restrict_restrict hle1, Set.inter_comm]
      have hmp : MeasurePreserving (fun p : Measure L × Measure L ↦ p.1 + p.2)
          (ℓ₁.poissonLaw.prod ℓ₂.poissonLaw) ℓ.poissonLaw :=
        ⟨measurable_add, by rw [MeasureTheory.poissonLaw_add_eq_map_add ℓ₁ ℓ₂]; simp [hadd]⟩
      rw [← hmp.map_eq, integral_map measurable_add.aemeasurable
        ((hDm.complex_ofReal.const_mul _).cexp).aestronglyMeasurable, integral_congr_ae (by
          filter_upwards [poissonIntegral_add_ae_eq_restrict ℓ (hAm n) hg_pi,
            measurePreserving_fst.quasiMeasurePreserving.ae
              ((poissonIntegral_ae_eq_of_isFiniteMeasure ℓ₁ (hg_pi.restrict (A n))).and
              (ae_integrable_poissonLaw ℓ₁ hg hg1.restrict)),
            measurePreserving_snd.quasiMeasurePreserving.ae
              (ae_integrable_poissonLaw ℓ₂ hg hg1.restrict)] with ⟨θ₁, θ₂⟩ hsp ⟨hfin₁, hi₁⟩ hi₂
          dsimp only [Function.comp_apply, D, e] at hsp hfin₁ hi₁ hi₂ ⊢
          rw [hsp, hfin₁, giryInt_eq_integral hg (hi₁.add_measure hi₂),
            giryInt_eq_integral hg hi₂, integral_add_measure hi₁ hi₂, hset, ← Complex.exp_add]
          congr 1; push_cast; ring :
          (fun p : Measure L × Measure L ↦ e (D (p.1 + p.2))) =ᵐ[ℓ₁.poissonLaw.prod
            ℓ₂.poissonLaw] fun p ↦ e (∫ x in (A n)ᶜ ∩ {y | |g y| ≤ 1}, g x ∂ℓ) *
              e (poissonIntegral ℓ₂ g p.2 - giryInt g p.2)),
        integral_const_mul, MeasureTheory.integral_prod
          (f := fun p : Measure L × Measure L ↦ e (poissonIntegral ℓ₂ g p.2 - giryInt g p.2))
          ((integrable_cexp_I_mul ((measurable_poissonIntegral ℓ₂ g).sub (measurable_giryInt hg))
            u (P := ℓ₂.poissonLaw)).comp_snd (μ := ℓ₁.poissonLaw))]
      simp only [integral_const, probReal_univ, one_smul]; rfl
    have h_pi_tend : Tendsto (fun n ↦ ∫ θ₂, e (poissonIntegral (ℓc n) g θ₂) ∂(ℓc n).poissonLaw)
        atTop (𝓝 1) := by
      have hH_le (x : L) : ‖e (g x) - 1 - Complex.I * (u : ℂ) *
          (({y | |g y| ≤ 1}.indicator g x : ℝ) : ℂ)‖ ≤ |u| * 2 * |g x| := by
        have hI : ‖Complex.I * (u : ℂ) * (({y | |g y| ≤ 1}.indicator g x : ℝ) : ℂ)‖ ≤
            |u| * |g x| := by
          by_cases hx : |g x| ≤ 1
          · simp [hx]
          · simp [hx, mul_nonneg (abs_nonneg u) (abs_nonneg (g x))]
        exact (norm_sub_le _ _).trans (by linarith [norm_exp_I_mul_sub_one_le_mul u (g x)])
      have h_int_tend : Tendsto (fun n : ℕ ↦ ∫ x in (A n)ᶜ, (e (g x) - 1 - Complex.I * (u : ℂ) *
          (({y | |g y| ≤ 1}.indicator g x : ℝ) : ℂ)) ∂ℓ) atTop (𝓝 0) :=
        tendsto_of_norm_sub_le (by simpa using htend_tail.const_mul (|u| * 2)) fun n ↦ by
          rw [sub_zero]; exact (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
            (ae_of_all _ fun _ ↦ norm_nonneg _) (hg1.norm.const_mul _).integrableOn
            (ae_of_all _ hH_le)).trans_eq (integral_const_mul _ _))
      simpa only [Function.comp_def, Complex.exp_zero] using
        (Complex.continuous_exp.continuousAt.tendsto.comp h_int_tend).congr fun n ↦ by
          dsimp only [e]; exact (integral_exp_I_mul_poissonIntegral (ℓc n)
            (hg_pi.restrict (A n)ᶜ) u).symm
    have h_diff_tend : Tendsto (fun n ↦ (∫ θ₂, e (poissonIntegral (ℓc n) g θ₂ - giryInt g θ₂)
          ∂(ℓc n).poissonLaw) - ∫ θ₂, e (poissonIntegral (ℓc n) g θ₂) ∂(ℓc n).poissonLaw)
        atTop (𝓝 0) :=
      tendsto_of_norm_sub_le (by simpa using htend_tail.const_mul |u|) fun n ↦ by
        have hc := integrable_and_integral_poissonLaw (ℓc n) (continuous_abs.measurable.comp hg)
          hg1.norm.restrict
        rw [sub_zero, ← integral_sub (integrable_cexp_I_mul (Y := fun θ₂ ↦
            poissonIntegral (ℓc n) g θ₂ - giryInt g θ₂)
            ((measurable_poissonIntegral (ℓc n) g).sub (measurable_giryInt hg)) u)
          (integrable_cexp_I_mul (measurable_poissonIntegral (ℓc n) g) u)]
        refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
          (ae_of_all _ fun _ ↦ norm_nonneg _) (hc.1.const_mul |u|) ?_).trans_eq
          (by rw [integral_const_mul, hc.2]; rfl))
        filter_upwards [ae_integrable_poissonLaw (ℓc n) hg hg1.restrict] with θ₂ hθ₂
        rw [show e (poissonIntegral (ℓc n) g θ₂ - giryInt g θ₂) -
            e (poissonIntegral (ℓc n) g θ₂) =
            e (poissonIntegral (ℓc n) g θ₂) * (e (-giryInt g θ₂) - 1) by
            dsimp only [e]; rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring,
          norm_mul, norm_exp_I_mul_real, one_mul, giryInt_eq_integral hg hθ₂]
        exact (norm_exp_I_mul_sub_one_le_mul u _).trans (by
          simpa [abs_neg] using mul_le_mul_of_nonneg_left abs_integral_le_integral_abs
            (abs_nonneg _))
    have h_drift_tend :
        Tendsto (fun n ↦ e (∫ x in (A n)ᶜ ∩ {y | |g y| ≤ 1}, g x ∂ℓ)) atTop (𝓝 1) := by
      simpa only [Function.comp_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero, e] using
        (Continuous.tendsto (by fun_prop : Continuous e) 0).comp
          (tendsto_of_norm_sub_le htend_tail fun n ↦ by
            rw [sub_zero, Real.norm_eq_abs]; exact abs_integral_le_integral_abs.trans
              (setIntegral_mono_set hg1.norm.integrableOn (ae_of_all _ fun _ ↦ abs_nonneg _)
                Set.inter_subset_left.eventuallySubset))
    exact tendsto_const_nhds_iff.mp (by simpa only [one_mul] using (h_drift_tend.mul
      (by simpa using h_diff_tend.add h_pi_tend)).congr fun n ↦ (hchar_eq n).symm)
  have hmap : ℓ.poissonLaw.map D = Measure.dirac 0 := by
    refine Measure.ext_of_charFun (funext fun u ↦ ?_)
    rw [charFun_apply_real, integral_map hDm.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop)), charFun_dirac]
    simpa [mul_comm Complex.I, mul_assoc] using hchar_one u
  have hD0 : ∀ᵐ θ ∂ℓ.poissonLaw, D θ = 0 := ae_iff.mpr <| by
    change ℓ.poissonLaw (D ⁻¹' {0}ᶜ) = 0
    rw [← Measure.map_apply hDm (measurableSet_singleton (0 : ℝ)).compl, hmap]; simp
  filter_upwards [hD0, ae_integrable_poissonLaw ℓ hg hg1] with θ hθ hintθ
  dsimp only [D] at hθ; rw [giryInt_eq_integral hg hintθ] at hθ; exact sub_eq_zero.mp hθ

/-- Generic integrability of `(s, y) ↦ y * f (t - s)` under `μE.prod ν`. -/
theorem shiftKernel_integrable_gen {E : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableAdd E] [MeasurableNeg E] {μE : Measure E}
    [μE.IsAddLeftInvariant] [μE.IsNegInvariant] {ν : Measure ℝ} {f : E → ℝ}
    (hf1 : Integrable f μE) (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (t : E) :
    Integrable (fun p : E × ℝ ↦ p.2 * f (t - p.1)) (μE.prod ν) :=
  (((Measure.measurePreserving_sub_left μE t).integrable_comp_of_integrable hf1).mul_prod
    (hν1.mono' measurable_id.aestronglyMeasurable (ae_of_all _ fun _ ↦ by simp))).congr
    (ae_of_all _ fun _ ↦ by simp [mul_comm])

/-- Generic square integrability of `(s, y) ↦ (y * f (t - s))^2` under `μE.prod ν`. -/
theorem shiftKernel_sq_integrable_gen {E : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableAdd E] [MeasurableNeg E] {μE : Measure E}
    [μE.IsAddLeftInvariant] [μE.IsNegInvariant] {ν : Measure ℝ} {f : E → ℝ}
    (hf2 : MemLp f 2 μE) (hν2 : Integrable (fun y : ℝ ↦ y ^ 2) ν) (t : E) :
    Integrable (fun p : E × ℝ ↦ (p.2 * f (t - p.1)) ^ 2) (μE.prod ν) :=
  (((Measure.measurePreserving_sub_left μE t).integrable_comp_of_integrable
    ((memLp_two_iff_integrable_sq hf2.aestronglyMeasurable).mp hf2)).mul_prod hν2).congr
    (ae_of_all _ fun p ↦ by dsimp only [Function.comp_apply]; ring)

/-- Integrability of `shiftKernel f t` under `levyControlMeasure d ν`. -/
theorem shiftKernel_integrable {d : ℕ} {ν : Measure ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf1 : Integrable f volume) (hν1 : Integrable (fun y : ℝ ↦ |y|) ν)
    (t : EuclideanSpace ℝ (Fin d)) : Integrable (shiftKernel f t) (levyControlMeasure d ν) := by
  rw [levyControlMeasure_def]
  simpa only [funext (shiftKernel_apply f t)] using shiftKernel_integrable_gen hf1 hν1 t

/-- Integrability of `shiftKernelReal f t` under `levyControlMeasureReal ν`. -/
theorem shiftKernelReal_integrable {ν : Measure ℝ} {f : ℝ → ℝ} (hf1 : Integrable f volume)
    (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (t : ℝ) :
    Integrable (shiftKernelReal f t) (levyControlMeasureReal ν) := by
  rw [levyControlMeasureReal_def]
  simpa only [funext (shiftKernelReal_apply f t)] using shiftKernel_integrable_gen hf1 hν1 t

/-- Square integrability of `shiftKernel f t` under `levyControlMeasure d ν`. -/
theorem shiftKernel_sq_integrable {d : ℕ} {ν : Measure ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf2 : MemLp f 2 volume) (hν2 : Integrable (fun y : ℝ ↦ y ^ 2) ν)
    (t : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun p ↦ shiftKernel f t p ^ 2) (levyControlMeasure d ν) := by
  rw [levyControlMeasure_def]
  simpa only [shiftKernel_apply] using shiftKernel_sq_integrable_gen hf2 hν2 t

/-- Square integrability of `shiftKernelReal f t` under `levyControlMeasureReal ν`. -/
theorem shiftKernelReal_sq_integrable {ν : Measure ℝ} {f : ℝ → ℝ} (hf2 : MemLp f 2 volume)
    (hν2 : Integrable (fun y : ℝ ↦ y ^ 2) ν) (t : ℝ) :
    Integrable (fun p ↦ shiftKernelReal f t p ^ 2) (levyControlMeasureReal ν) := by
  rw [levyControlMeasureReal_def]
  simpa only [shiftKernelReal_apply] using shiftKernel_sq_integrable_gen hf2 hν2 t

/-- Identity `b + a = ∫_{|y f(t - s)| ≤ 1} y f(t - s) ds ν(dy)` for drift and centering. -/
theorem drift_add_shotNoise_gen {E : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableAdd E] [MeasurableNeg E] {μE : Measure E} [SigmaFinite μE]
    [μE.IsAddLeftInvariant] [μE.IsNegInvariant] {ν : Measure ℝ} [SigmaFinite ν] {f : E → ℝ}
    (hf : Measurable f) (hf1 : Integrable f μE) (hν1 : Integrable (fun y : ℝ ↦ |y|) ν) (t : E) :
    (∫ p : E × ℝ, p.2 * f p.1 * (({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) (p.2 * f p.1)) -
      ({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) p.2)) ∂(μE.prod ν)) +
      (∫ s : E, f s ∂μE) * (∫ y in Set.Icc (-1 : ℝ) 1, y ∂ν) =
      ∫ p : E × ℝ, ({q : E × ℝ | |q.2 * f (t - q.1)| ≤ 1}.indicator
        (fun q ↦ q.2 * f (t - q.1)) p) ∂(μE.prod ν) := by
  let μ := μE.prod ν
  have hmp := (Measure.measurePreserving_neg μE).prod (MeasurePreserving.id ν)
  have h0 : Integrable (fun p : E × ℝ ↦ p.2 * f p.1) μ := (hmp.integrable_comp_of_integrable
    (by simpa using shiftKernel_integrable_gen hf1 hν1 (0 : E))).congr
    (ae_of_all _ fun _ ↦ by simp)
  have hm1 : MeasurableSet {q : E × ℝ | |q.2 * f q.1| ≤ 1} := measurableSet_le
    (continuous_abs.measurable.comp (measurable_snd.mul (hf.comp measurable_fst)))
    measurable_const
  have hm2 : MeasurableSet {q : E × ℝ | |q.2| ≤ 1} :=
    measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const
  have hb : (∫ p : E × ℝ, p.2 * f p.1 * (({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) (p.2 * f p.1))
      - ({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) p.2)) ∂μ) =
      (∫ p, ({q | |q.2 * f q.1| ≤ 1}.indicator (fun p ↦ p.2 * f p.1)) p ∂μ) -
        (∫ p, ({q | |q.2| ≤ 1}.indicator (fun p ↦ p.2 * f p.1)) p ∂μ) := by
    rw [← integral_sub (h0.indicator hm1) (h0.indicator hm2)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by
      simp [Set.indicator_apply]; split_ifs <;> ring)
  rw [hb, show (∫ p, ({q | |q.2 * f q.1| ≤ 1}.indicator (fun p ↦ p.2 * f p.1)) p ∂μ) =
      ∫ p, ({q | |q.2 * f (t - q.1)| ≤ 1}.indicator (fun q ↦ q.2 * f (t - q.1)) p) ∂μ from
    (((Measure.measurePreserving_sub_left μE t).prod (MeasurePreserving.id ν)).integral_comp
      ((MeasurableEquiv.subLeft t).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding
      _).symm.trans (integral_congr_ae (ae_of_all _ fun _ ↦ by simp [Set.indicator_apply])),
    show (∫ p, ({q | |q.2| ≤ 1}.indicator (fun p ↦ p.2 * f p.1)) p ∂μ) =
      (∫ s : E, f s ∂μE) * ∫ y in Set.Icc (-1 : ℝ) 1, y ∂ν by
      rw [show (fun p : E × ℝ ↦ ({q | |q.2| ≤ 1}.indicator (fun p ↦ p.2 * f p.1)) p) =
          fun p ↦ f p.1 * (Set.Icc (-1 : ℝ) 1).indicator (fun y : ℝ ↦ y) p.2 from
        funext fun ⟨s, y⟩ ↦ by simp [Set.indicator_apply, Set.mem_Icc, abs_le, mul_comm],
        integral_prod_mul, integral_indicator measurableSet_Icc]]; ring

end Utilities

/-! ### Characteristic function of `Λ(B)` (`\eqref{eqCharFLambda}`) -/

section LevyCharacteristic

private lemma charFun_levyMeasure_indicator_gen {E : Type*} [MeasurableSpace E]
    {μE : Measure E} [SigmaFinite μE] {ν : Measure ℝ} [SigmaFinite ν]
    (μ : Measure (E × ℝ)) [SigmaFinite μ] (hμ : μ = μE.prod ν)
    (hν : IsLevyMeasureReal ν) {B : Set E} (hB : MeasurableSet B) (hBvol : μE B < ⊤) (z : ℝ) :
    ∫ θ, Complex.exp (Complex.I * (z : ℂ) *
        (poissonIntegral μ (fun p ↦ B.indicator 1 p.1 * p.2) θ : ℂ)) ∂μ.poissonLaw =
      Complex.exp ((μE.real B : ℂ) * ∫ y : ℝ, (Complex.exp (Complex.I * (z : ℂ) * (y : ℂ)) - 1 -
          Complex.I * (z : ℂ) * (y : ℂ) *
            (({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) y : ℝ) : ℂ)) ∂ν) := by
  let g : E × ℝ → ℝ := fun p ↦ B.indicator 1 p.1 * p.2
  have hg_pi : IsPoissonIntegrable g μ := hμ ▸ isPoissonIntegrable_iff_integrable.mpr
    ⟨((measurable_const.indicator hB).comp measurable_fst).mul measurable_snd, by
      rw [show (fun p : E × ℝ ↦ min (|g p| ^ 2) 1) = fun p ↦ B.indicator 1 p.1 * min (p.2 ^ 2) 1
      from funext fun ⟨s, y⟩ ↦ by by_cases hs : s ∈ B <;> simp [g, hs, sq_abs]]
      exact ((integrableOn_const hBvol.ne).integrable_indicator hB).mul_prod
        (isLevyMeasureReal_iff.mp hν)⟩
  let ψ : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (z : ℂ) * (y : ℂ)) - 1 -
    Complex.I * (z : ℂ) * (y : ℂ) * (({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) y : ℝ) : ℂ)
  rw [integral_exp_I_mul_poissonIntegral μ hg_pi z, hμ]; congr 1
  rw [show (fun p : E × ℝ ↦ Complex.exp (Complex.I * (z : ℂ) * (g p : ℂ)) - 1 - Complex.I *
        (z : ℂ) * (({u | |g u| ≤ 1}.indicator g p : ℝ) : ℂ)) =
      fun p ↦ B.indicator (fun _ : E ↦ (1 : ℂ)) p.1 * ψ p.2 from funext fun ⟨s, y⟩ ↦ by
        by_cases hs : s ∈ B <;> [by_cases hy : |y| ≤ 1 <;> simp [g, ψ, hs, hy]; simp [g, ψ, hs]],
    integral_prod_mul, integral_indicator hB, setIntegral_const, Complex.real_smul, mul_one]

/-- **Lévy–Khintchine characteristic function of `Λ(B)`** (`\eqref{eqCharFLambda}`). -/
theorem charFun_levyMeasure_indicator {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    (hν : IsLevyMeasureReal ν) {B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : MeasurableSet B) (hBvol : volume B < ⊤) (z : ℝ) :
    ∫ θ, Complex.exp (Complex.I * (z : ℂ) * (poissonIntegral (levyControlMeasure d ν)
        (fun p ↦ B.indicator 1 p.1 * p.2) θ : ℂ)) ∂(levyControlMeasure d ν).poissonLaw =
      Complex.exp ((volume.real B : ℂ) * ∫ y : ℝ, (Complex.exp (Complex.I * (z : ℂ) * (y : ℂ)) -
          1 - Complex.I * (z : ℂ) * (y : ℂ) *
            (({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) y : ℝ) : ℂ)) ∂ν) :=
  charFun_levyMeasure_indicator_gen _ (levyControlMeasure_def d ν) hν hB hBvol z

/-- One-dimensional **Lévy–Khintchine characteristic function of `Λ(B)`** (`d = 1`). -/
theorem charFun_levyMeasureReal_indicator {ν : Measure ℝ} [SigmaFinite ν]
    (hν : IsLevyMeasureReal ν) {B : Set ℝ} (hB : MeasurableSet B) (hBvol : volume B < ⊤) (z : ℝ) :
    ∫ θ, Complex.exp (Complex.I * (z : ℂ) * (poissonIntegral (levyControlMeasureReal ν)
        (fun p ↦ B.indicator 1 p.1 * p.2) θ : ℂ)) ∂(levyControlMeasureReal ν).poissonLaw =
      Complex.exp ((volume.real B : ℂ) * ∫ y : ℝ, (Complex.exp (Complex.I * (z : ℂ) * (y : ℂ)) -
          1 - Complex.I * (z : ℂ) * (y : ℂ) *
            (({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) y : ℝ) : ℂ)) ∂ν) :=
  charFun_levyMeasure_indicator_gen _ (levyControlMeasureReal_def ν) hν hB hBvol z

end LevyCharacteristic

/-! ### Rajput–Rosiński (ii)–(iii) equivalence and general characteristic function -/

section RajputRosinskiEquiv

private lemma lintegral_min_shiftKernel_eq {E : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableAdd E] [MeasurableNeg E] {μE : Measure E} [SigmaFinite μE]
    [μE.IsAddLeftInvariant] [μE.IsNegInvariant] {ν : Measure ℝ} [SigmaFinite ν] {f : E → ℝ}
    (hf : Measurable f) (t : E) :
    ∫⁻ p : E × ℝ, ENNReal.ofReal (min (|p.2 * f (t - p.1)| ^ 2) 1) ∂(μE.prod ν) =
      (∫⁻ s : E, ν {x : ℝ | 1 ≤ |f s| * |x|} ∂μE) +
        ∫⁻ s : E, (if f s = 0 then 0 else ENNReal.ofReal (|f s| ^ 2) *
          ∫⁻ x in {x : ℝ | |x| * |f s| < 1}, ENNReal.ofReal (x ^ 2) ∂ν) ∂μE := by
  have hm : Measurable (fun p : E × ℝ ↦ ENNReal.ofReal (min (|p.2 * f p.1| ^ 2) 1)) :=
    (((continuous_abs.measurable.comp (measurable_snd.mul (hf.comp measurable_fst))).pow_const
      2).min measurable_const).ennreal_ofReal
  have hshift := ((Measure.measurePreserving_sub_left μE t).prod
    (MeasurePreserving.id ν)).lintegral_comp hm
  simp only [Prod.map_fst, Prod.map_snd, id_eq] at hshift
  rw [hshift, MeasureTheory.lintegral_prod _ hm.aemeasurable]
  have hpt (s : E) : ∫⁻ y : ℝ, ENNReal.ofReal (min (|y * f s| ^ 2) 1) ∂ν =
      ν {x : ℝ | 1 ≤ |f s| * |x|} + (if f s = 0 then 0 else ENNReal.ofReal (|f s| ^ 2) *
        ∫⁻ x in {x : ℝ | |x| * |f s| < 1}, ENNReal.ofReal (x ^ 2) ∂ν) := by
    by_cases hfs : f s = 0; · simp [hfs, show {x : ℝ | (1 : ℝ) ≤ 0} = ∅ by ext; norm_num]
    let A : Set ℝ := {x : ℝ | 1 ≤ |f s| * |x|}; let B : Set ℝ := {x : ℝ | |x| * |f s| < 1}
    have hAm : MeasurableSet A :=
      measurableSet_le measurable_const (measurable_const.mul continuous_abs.measurable)
    have hBm : MeasurableSet B :=
      measurableSet_lt (continuous_abs.measurable.mul measurable_const) measurable_const
    rw [show (fun y : ℝ ↦ ENNReal.ofReal (min (|y * f s| ^ 2) 1)) = fun y ↦
        A.indicator (1 : ℝ → ℝ≥0∞) y + ENNReal.ofReal (|f s| ^ 2) *
          B.indicator (fun x ↦ ENNReal.ofReal (x ^ 2)) y from funext fun y ↦ by
        by_cases hy : 1 ≤ |f s| * |y|
        · rw [min_eq_right (by
              rw [abs_mul, mul_comm |y|, mul_pow]; nlinarith [abs_nonneg (f s), abs_nonneg y])]
          simp [A, B, hy, not_lt.mpr hy, mul_comm |y|]
        · have hyB : |y| * |f s| < 1 := mul_comm |f s| |y| ▸ not_le.mp hy
          rw [min_eq_left (by nlinarith [(abs_mul y (f s)).symm ▸ hyB, abs_nonneg (y * f s)]),
            Set.indicator_of_notMem (show y ∉ A from hy), Set.indicator_of_mem (hyB : y ∈ B),
            zero_add, ← ENNReal.ofReal_mul (sq_nonneg _), abs_mul, mul_pow, sq_abs, sq_abs,
            mul_comm (f s ^ 2)],
      lintegral_add_left (f := A.indicator (1 : ℝ → ℝ≥0∞)) (measurable_const.indicator hAm),
      lintegral_indicator_one hAm, ite_eq_right_iff.mpr fun h ↦ absurd h hfs,
      lintegral_const_mul _ ((continuous_pow 2).measurable.ennreal_ofReal.indicator hBm),
      lintegral_indicator hBm]
  simp_rw [hpt]; refine lintegral_add_left ?_ _
  simp_rw [show ∀ s : E, ν {x : ℝ | 1 ≤ |f s| * |x|} = ∫⁻ x : ℝ,
      ({p : E × ℝ | 1 ≤ |f p.1| * |p.2|}).indicator (1 : E × ℝ → ℝ≥0∞) (s, x) ∂ν from fun s ↦
    (lintegral_indicator_one (measurableSet_le measurable_const
      (measurable_const.mul continuous_abs.measurable))).symm.trans
      (lintegral_congr fun x ↦ by by_cases hx : 1 ≤ |f s| * |x| <;> simp [hx])]
  have hm1 : MeasurableSet {p : E × ℝ | 1 ≤ |f p.1| * |p.2|} := measurableSet_le measurable_const
    ((continuous_abs.measurable.comp (hf.comp measurable_fst)).mul
      (continuous_abs.measurable.comp measurable_snd))
  exact Measurable.lintegral_prod_right (measurable_const.indicator hm1)

private lemma isPoissonIntegrable_shiftKernel_iff_cond_gen {E : Type*} [AddGroup E]
    [MeasurableSpace E] [MeasurableAdd E] [MeasurableNeg E] {μE : Measure E}
    [SigmaFinite μE] [μE.IsAddLeftInvariant] [μE.IsNegInvariant] {ν : Measure ℝ}
    [SigmaFinite ν] {f : E → ℝ} (hf : Measurable f) :
    (∀ t : E, IsPoissonIntegrable (fun p : E × ℝ ↦ p.2 * f (t - p.1)) (μE.prod ν)) ↔
      ((∫⁻ s : E, ν {x : ℝ | 1 ≤ |f s| * |x|} ∂μE) < ⊤) ∧
      ((∫⁻ s : E, if f s = 0 then 0 else ENNReal.ofReal (|f s| ^ 2) *
          ∫⁻ x in {x : ℝ | |x| * |f s| < 1}, ENNReal.ofReal (x ^ 2) ∂ν ∂μE) < ⊤) := by
  refine ⟨fun h ↦ ?_, fun ⟨hII, hIII⟩ t ↦ isPoissonIntegrable_iff.mpr
    ⟨measurable_snd.mul (hf.comp (measurable_fst.const_sub t)),
      by rw [lintegral_min_shiftKernel_eq hf t]; exact ENNReal.add_lt_top.mpr ⟨hII, hIII⟩⟩⟩
  have h0 := (h 0).lintegral_lt_top
  rwa [lintegral_min_shiftKernel_eq hf 0, ENNReal.add_lt_top] at h0

/-- Equivalence of `IsPoissonIntegrable (shiftKernel f t)` and `(ii)`–`(iii)`. -/
theorem isPoissonIntegrable_shiftKernel_iff_cond {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    (∀ t : EuclideanSpace ℝ (Fin d), IsPoissonIntegrable (shiftKernel f t)
      (levyControlMeasure d ν)) ↔ rajputRosinskiCondII d ν f ∧ rajputRosinskiCondIII d ν f := by
  rw [rajputRosinskiCondII_def, rajputRosinskiCondIII_def, levyControlMeasure_def]
  simp only [funext (shiftKernel_apply f _)]
  exact isPoissonIntegrable_shiftKernel_iff_cond_gen hf

/-- Rajput–Rosiński `(ii)` and `(iii)` imply `IsPoissonIntegrable` for `shiftKernel f t`. -/
theorem isPoissonIntegrable_shiftKernel_of_cond {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hII : rajputRosinskiCondII d ν f)
    (hIII : rajputRosinskiCondIII d ν f) (t : EuclideanSpace ℝ (Fin d)) :
    IsPoissonIntegrable (shiftKernel f t) (levyControlMeasure d ν) :=
  (isPoissonIntegrable_shiftKernel_iff_cond hf).mpr ⟨hII, hIII⟩ t

/-- Equivalence of `IsPoissonIntegrable (shiftKernelReal f t)` and 1D `(ii)`–`(iii)`. -/
theorem isPoissonIntegrable_shiftKernelReal_iff_cond {ν : Measure ℝ} [SigmaFinite ν]
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∀ t : ℝ, IsPoissonIntegrable (shiftKernelReal f t) (levyControlMeasureReal ν)) ↔
      rajputRosinskiCondIIReal ν f ∧ rajputRosinskiCondIIIReal ν f := by
  rw [rajputRosinskiCondIIReal_def, rajputRosinskiCondIIIReal_def, levyControlMeasureReal_def]
  simp only [funext (shiftKernelReal_apply f _)]
  exact isPoissonIntegrable_shiftKernel_iff_cond_gen hf

/-- One-dimensional Rajput–Rosiński `(ii)` and `(iii)` imply `IsPoissonIntegrable`. -/
theorem isPoissonIntegrable_shiftKernelReal_of_cond {ν : Measure ℝ} [SigmaFinite ν]
    {f : ℝ → ℝ} (hf : Measurable f) (hII : rajputRosinskiCondIIReal ν f)
    (hIII : rajputRosinskiCondIIIReal ν f) (t : ℝ) :
    IsPoissonIntegrable (shiftKernelReal f t) (levyControlMeasureReal ν) :=
  (isPoissonIntegrable_shiftKernelReal_iff_cond hf).mpr ⟨hII, hIII⟩ t

private lemma rosinskiShiftDrift_eq_shift_gen {E : Type*} [AddGroup E] [MeasurableSpace E]
    [MeasurableAdd E] [MeasurableNeg E] {μE : Measure E} [SFinite μE]
    [μE.IsAddLeftInvariant] [μE.IsNegInvariant] (ν : Measure ℝ) [SFinite ν] (f : E → ℝ) (t : E) :
    (∫ p : E × ℝ, p.2 * f p.1 * (({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) (p.2 * f p.1)) -
        ({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) p.2)) ∂(μE.prod ν)) =
      ∫ p : E × ℝ, p.2 * f (t - p.1) *
        (({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) (p.2 * f (t - p.1))) -
          ({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) p.2)) ∂(μE.prod ν) := by
  let e : E × ℝ ≃ᵐ E × ℝ := (MeasurableEquiv.subLeft t).prodCongr (MeasurableEquiv.refl ℝ)
  have hmp : MeasurePreserving e (μE.prod ν) (μE.prod ν) :=
    (Measure.measurePreserving_sub_left μE t).prod (MeasurePreserving.id ν)
  exact (hmp.integral_comp' (fun p : E × ℝ ↦ p.2 * f p.1 * (({u : ℝ | |u| ≤ 1}.indicator
    (1 : ℝ → ℝ) (p.2 * f p.1)) - ({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) p.2)))).symm

/-- Translation invariance of `rosinskiShiftDrift` under `s ↦ t - s`. -/
theorem rosinskiShiftDrift_eq_shift (d : ℕ) (ν : Measure ℝ) [SigmaFinite ν]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : EuclideanSpace ℝ (Fin d)) :
    rosinskiShiftDrift d ν f = ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, p.2 * f (t - p.1) *
        (({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) (p.2 * f (t - p.1))) -
          ({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) p.2)) ∂(levyControlMeasure d ν) := by
  rw [rosinskiShiftDrift_def, levyControlMeasure_def]; exact rosinskiShiftDrift_eq_shift_gen ν f t

/-- Translation invariance of `rosinskiShiftDriftReal` under `s ↦ t - s`. -/
theorem rosinskiShiftDriftReal_eq_shift (ν : Measure ℝ) [SigmaFinite ν] (f : ℝ → ℝ) (t : ℝ) :
    rosinskiShiftDriftReal ν f = ∫ p : ℝ × ℝ, p.2 * f (t - p.1) *
        (({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) (p.2 * f (t - p.1))) -
          ({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) p.2)) ∂(levyControlMeasureReal ν) := by
  rw [rosinskiShiftDriftReal_def, levyControlMeasureReal_def]
  exact rosinskiShiftDrift_eq_shift_gen ν f t

private lemma charFun_idMovingAverage_of_cond_gen {L : Type*} [MeasurableSpace L]
    (ℓ : Measure L) [SigmaFinite ℓ] {k : L → ℝ} (hk : IsPoissonIntegrable k ℓ) (b z : ℝ) :
    ∫ θ, Complex.exp (Complex.I * (z : ℂ) * ((poissonIntegral ℓ k θ + b : ℝ) : ℂ))
        ∂ℓ.poissonLaw = Complex.exp (Complex.I * (z : ℂ) * (b : ℂ) +
        ∫ p : L, (Complex.exp (Complex.I * (z : ℂ) * (k p : ℂ)) - 1 - Complex.I * (z : ℂ) *
          (k p : ℂ) * (({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) (k p) : ℝ) : ℂ)) ∂ℓ) := by
  rw [show (fun θ ↦ Complex.exp (Complex.I * (z : ℂ) * ((poissonIntegral ℓ k θ + b : ℝ) : ℂ))) =
      fun θ ↦ Complex.exp (Complex.I * (z : ℂ) * (b : ℂ)) * Complex.exp (Complex.I * (z : ℂ) *
        (poissonIntegral ℓ k θ : ℂ)) from funext fun θ ↦ by
          simp only [Complex.ofReal_add, mul_add, ← Complex.exp_add]; congr 1; ring,
    integral_const_mul, integral_exp_I_mul_poissonIntegral ℓ hk z, ← Complex.exp_add]
  congr 2; exact integral_congr_ae (ae_of_all _ fun p ↦ by
    simp only [Set.indicator_apply, mem_ofPred_eq, Pi.one_apply]; split_ifs <;> simp [mul_assoc])

/-- General Rosiński characteristic function of `idMovingAverage d ν f t`. -/
theorem charFun_idMovingAverage_of_cond {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (hII : rajputRosinskiCondII d ν f)
    (hIII : rajputRosinskiCondIII d ν f) (t : EuclideanSpace ℝ (Fin d)) (z : ℝ) :
    ∫ θ, Complex.exp (Complex.I * (z : ℂ) * (idMovingAverage d ν f t θ : ℂ))
        ∂(levyControlMeasure d ν).poissonLaw =
      Complex.exp (Complex.I * (z : ℂ) * (rosinskiShiftDrift d ν f : ℂ) +
        ∫ p : EuclideanSpace ℝ (Fin d) × ℝ, (Complex.exp (Complex.I * (z : ℂ) *
          ((p.2 * f (t - p.1) : ℝ) : ℂ)) - 1 - Complex.I * (z : ℂ) * ((p.2 * f (t - p.1) : ℝ) : ℂ)
          * (({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) (p.2 * f (t - p.1)) : ℝ) : ℂ))
          ∂(levyControlMeasure d ν)) := by
  simpa only [idMovingAverage_apply, shiftKernel_apply] using
    charFun_idMovingAverage_of_cond_gen (levyControlMeasure d ν)
      (isPoissonIntegrable_shiftKernel_of_cond hf hII hIII t) (rosinskiShiftDrift d ν f) z

/-- One-dimensional general Rosiński characteristic function of `idMovingAverageReal ν f t`. -/
theorem charFun_idMovingAverageReal_of_cond {ν : Measure ℝ} [SigmaFinite ν]
    {f : ℝ → ℝ} (hf : Measurable f) (hII : rajputRosinskiCondIIReal ν f)
    (hIII : rajputRosinskiCondIIIReal ν f) (t z : ℝ) :
    ∫ θ, Complex.exp (Complex.I * (z : ℂ) * (idMovingAverageReal ν f t θ : ℂ))
        ∂(levyControlMeasureReal ν).poissonLaw =
      Complex.exp (Complex.I * (z : ℂ) * (rosinskiShiftDriftReal ν f : ℂ) +
        ∫ p : ℝ × ℝ, (Complex.exp (Complex.I * (z : ℂ) * ((p.2 * f (t - p.1) : ℝ) : ℂ)) - 1 -
          Complex.I * (z : ℂ) * ((p.2 * f (t - p.1) : ℝ) : ℂ) *
            (({u : ℝ | |u| ≤ 1}.indicator (1 : ℝ → ℝ) (p.2 * f (t - p.1)) : ℝ) : ℂ))
          ∂(levyControlMeasureReal ν)) := by
  simpa only [idMovingAverageReal_apply, shiftKernelReal_apply] using
    charFun_idMovingAverage_of_cond_gen (levyControlMeasureReal ν)
      (isPoissonIntegrable_shiftKernelReal_of_cond hf hII hIII t) (rosinskiShiftDriftReal ν f) z

end RajputRosinskiEquiv

/-! ### Jointly measurable modification via `s`-finite Giry kernel -/

section JointModification

private def massSlice {L : Type*} [MeasurableSpace L] (ℓ : Measure L) [SigmaFinite ℓ]
    (n k : ℕ) : Set (Measure L) := {θ | (k : ℝ≥0∞) ≤ θ (disjointed (spanningSets ℓ) n) ∧
  θ (disjointed (spanningSets ℓ) n) < (k + 1 : ℝ≥0∞)}

private def pieceKernel {L : Type*} [MeasurableSpace L] (ℓ : Measure L) [SigmaFinite ℓ]
    (n k : ℕ) : Kernel (Measure L) L where
  toFun θ := by
    classical exact if θ ∈ massSlice ℓ n k then θ.restrict (disjointed (spanningSets ℓ) n) else 0
  measurable' := by
    classical have hD := MeasurableSet.disjointed (measurableSet_spanningSets ℓ) n
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    simp_rw [apply_ite (fun m : Measure L ↦ m s), Measure.restrict_apply hs, FunLike.coe_zero]
    exact Measurable.ite ((measurableSet_le measurable_const (Measure.measurable_coe hD)).inter
      (measurableSet_lt (Measure.measurable_coe hD) measurable_const))
      (Measure.measurable_coe (hs.inter hD)) measurable_const

/-- `s`-finite reconstruction kernel equal to `θ` when `θ` is finite on spanning sets. -/
def totalMeasureKernel {L : Type*} [MeasurableSpace L] (ℓ : Measure L) [SigmaFinite ℓ] :
    Kernel (Measure L) L := Kernel.sum (fun p : ℕ × ℕ ↦ pieceKernel ℓ p.1 p.2)

/-- `totalMeasureKernel ℓ` is an `s`-finite kernel. -/
instance instIsSFiniteKernelTotalMeasureKernel {L : Type*} [MeasurableSpace L] (ℓ : Measure L)
    [SigmaFinite ℓ] : IsSFiniteKernel (totalMeasureKernel ℓ) := by
  have (p : ℕ × ℕ) : IsSFiniteKernel (pieceKernel ℓ p.1 p.2) :=
    @Kernel.IsFiniteKernel.isSFiniteKernel _ _ _ _ _ ⟨⟨(p.2 + 1 : ℝ≥0∞), by simp, fun θ ↦ by
      classical change (if θ ∈ massSlice ℓ p.1 p.2 then
        θ.restrict (disjointed (spanningSets ℓ) p.1) else 0) Set.univ ≤ _
      split_ifs with hθ <;> [simpa using hθ.2.le; simp]⟩⟩
  exact Kernel.isSFiniteKernel_sum

/-- `totalMeasureKernel ℓ θ = θ` whenever `θ (disjointed (spanningSets ℓ) n) < ⊤` for all `n`. -/
theorem totalMeasureKernel_apply_eq_self {L : Type*} [MeasurableSpace L] (ℓ : Measure L)
    [SigmaFinite ℓ] {θ : Measure L} (hθ : ∀ n, θ (disjointed (spanningSets ℓ) n) < ⊤) :
    totalMeasureKernel ℓ θ = θ := by
  classical
  ext s hs; rw [totalMeasureKernel, Kernel.sum_apply' _ _ hs, tsum_prod']
  have hinner (n : ℕ) : (∑' k : ℕ, pieceKernel ℓ n k θ s) =
      θ (s ∩ disjointed (spanningSets ℓ) n) := by
    set D := disjointed (spanningSets ℓ) n
    have huniq (k : ℕ) : θ ∈ massSlice ℓ n k ↔ k = Nat.floor (θ D).toReal := by
      rw [massSlice, mem_ofPred_eq, show (k : ℝ≥0∞) + 1 = ENNReal.ofReal ((k : ℝ) + 1) by
          exact_mod_cast (ENNReal.ofReal_natCast (k + 1)).symm,
        show (k : ℝ≥0∞) = ENNReal.ofReal (k : ℝ) by simp]
      conv_lhs => rw [← ENNReal.ofReal_toReal (hθ n).ne]
      rw [ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg,
        ENNReal.ofReal_lt_ofReal_iff (by positivity)]
      exact (Nat.floor_eq_iff ENNReal.toReal_nonneg).symm.trans eq_comm
    rw [show (fun k : ℕ ↦ pieceKernel ℓ n k θ s) = fun k ↦ if k = Nat.floor (θ D).toReal then
        θ (s ∩ D) else 0 from funext fun k ↦ by
          change (if θ ∈ massSlice ℓ n k then θ.restrict D else 0) s = _
          rw [huniq k]; split_ifs <;> simp [Measure.restrict_apply hs], tsum_ite_eq]
  simp_rw [hinner]; rw [← measure_iUnion (fun i j hij ↦ (disjoint_disjointed (spanningSets ℓ)
      hij).mono Set.inter_subset_right Set.inter_subset_right) fun n ↦ hs.inter
      (MeasurableSet.disjointed (measurableSet_spanningSets ℓ) n), ← Set.inter_iUnion,
    iUnion_disjointed.trans (iUnion_spanningSets ℓ), Set.inter_univ]

/-- `totalMeasureKernel ℓ θ = θ` for `ℓ.poissonLaw`-a.e. `θ`. -/
theorem ae_totalMeasureKernel_eq {L : Type*} [MeasurableSpace L] (ℓ : Measure L)
    [SigmaFinite ℓ] : ∀ᵐ θ ∂ℓ.poissonLaw, totalMeasureKernel ℓ θ = θ :=
  ((ae_all_iff.mpr fun n ↦ (isPoissonRandomMeasure_poissonLaw_local ℓ).ae_lt_top
      (MeasurableSet.disjointed (measurableSet_spanningSets ℓ) n)
      ((measure_mono (disjointed_subset _ _)).trans_lt (measure_spanningSets_lt_top ℓ n)))).mono
    fun _ ↦ totalMeasureKernel_apply_eq_self ℓ

/-- Giry-kernel real integral of `h (a, ·)` against `totalMeasureKernel ℓ θ`. -/
def giryKernelInt {A L : Type*} [MeasurableSpace L]
    (ℓ : Measure L) [SigmaFinite ℓ] (h : A × L → ℝ) (a : A) (θ : Measure L) : ℝ :=
  (∫⁻ x, ENNReal.ofReal (max (h (a, x)) 0) ∂(totalMeasureKernel ℓ θ)).toReal -
    (∫⁻ x, ENNReal.ofReal (max (-h (a, x)) 0) ∂(totalMeasureKernel ℓ θ)).toReal

/-- Definitional expansion of `giryKernelInt`. -/
theorem giryKernelInt_def {A L : Type*} [MeasurableSpace L]
    (ℓ : Measure L) [SigmaFinite ℓ] (h : A × L → ℝ) (a : A) (θ : Measure L) :
    giryKernelInt ℓ h a θ =
      (∫⁻ x, ENNReal.ofReal (max (h (a, x)) 0) ∂(totalMeasureKernel ℓ θ)).toReal -
        (∫⁻ x, ENNReal.ofReal (max (-h (a, x)) 0) ∂(totalMeasureKernel ℓ θ)).toReal := (rfl)

/-- Joint measurability of `Function.uncurry (giryKernelInt ℓ h)` for measurable `h`. -/
theorem measurable_giryKernelInt {A L : Type*} [MeasurableSpace A] [MeasurableSpace L]
    (ℓ : Measure L) [SigmaFinite ℓ] {h : A × L → ℝ} (hh : Measurable h) :
    Measurable (Function.uncurry (giryKernelInt ℓ h)) := by
  let κ : Kernel (A × Measure L) L := (totalMeasureKernel ℓ).comap Prod.snd measurable_snd
  have hm : Measurable (fun p : (A × Measure L) × L ↦ h (p.1.1, p.2)) :=
    hh.comp (measurable_fst.fst.prodMk measurable_snd)
  exact (Measurable.lintegral_kernel_prod_right' (κ := κ)
      ((hm.max measurable_const).ennreal_ofReal)).ennreal_toReal.sub
    (Measurable.lintegral_kernel_prod_right' (κ := κ)
      ((hm.neg.max measurable_const).ennreal_ofReal)).ennreal_toReal

/-- When `totalMeasureKernel ℓ θ = θ`, `giryKernelInt ℓ h a θ` equals `∫ x, h (a, x) ∂θ`. -/
theorem giryKernelInt_eq_integral {A L : Type*} [MeasurableSpace L]
    (ℓ : Measure L) [SigmaFinite ℓ] {h : A × L → ℝ} {a : A} {θ : Measure L}
    (hk : totalMeasureKernel ℓ θ = θ) (hm : Measurable (fun x ↦ h (a, x)))
    (hint : Integrable (fun x ↦ h (a, x)) θ) : giryKernelInt ℓ h a θ = ∫ x, h (a, x) ∂θ := by
  rw [giryKernelInt_def, hk]; exact giryInt_eq_integral hm hint

/-- For fixed `a`, `giryKernelInt ℓ h a =ᵐ[ℓ.poissonLaw] fun θ ↦ ∫ x, h (a, x) ∂θ`. -/
theorem giryKernelInt_ae_eq_integral {A L : Type*} [MeasurableSpace L]
    (ℓ : Measure L) [SigmaFinite ℓ] {h : A × L → ℝ} {a : A}
    (hm : Measurable (fun x ↦ h (a, x))) (hint : Integrable (fun x ↦ h (a, x)) ℓ) :
    giryKernelInt ℓ h a =ᵐ[ℓ.poissonLaw] fun θ ↦ ∫ x, h (a, x) ∂θ :=
  (ae_totalMeasureKernel_eq ℓ).mp ((ae_integrable_poissonLaw ℓ hm hint).mono fun _ hθ hk ↦
    giryKernelInt_eq_integral ℓ hk hm hθ)

/-- Jointly measurable version of `idMovingAverage d ν f` on `ℝ^d × Measure (ℝ^d × ℝ)`. -/
def idMovingAverageJoint (d : ℕ) (ν : Measure ℝ) [SigmaFinite ν]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : EuclideanSpace ℝ (Fin d))
    (θ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) : ℝ :=
  giryKernelInt (levyControlMeasure d ν) (fun p ↦ p.2.2 * f (p.1 - p.2.1)) t θ -
    shotNoiseDrift d ν f

/-- Pointwise evaluation of `idMovingAverageJoint`. -/
@[simp, grind =] theorem idMovingAverageJoint_apply (d : ℕ) (ν : Measure ℝ) [SigmaFinite ν]
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (t : EuclideanSpace ℝ (Fin d))
    (θ : Measure (EuclideanSpace ℝ (Fin d) × ℝ)) :
    idMovingAverageJoint d ν f t θ = giryKernelInt (levyControlMeasure d ν)
      (fun p ↦ p.2.2 * f (p.1 - p.2.1)) t θ - shotNoiseDrift d ν f := (rfl)

/-- Joint measurability of `Function.uncurry (idMovingAverageJoint d ν f)` for measurable `f`. -/
theorem measurable_idMovingAverageJoint {d : ℕ} {ν : Measure ℝ} [SigmaFinite ν]
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) :
    Measurable (Function.uncurry (idMovingAverageJoint d ν f)) :=
  (measurable_giryKernelInt (levyControlMeasure d ν) (measurable_snd.snd.mul
    (hf.comp (measurable_fst.sub measurable_snd.fst)))).sub measurable_const

/-- Jointly measurable version of `idMovingAverageReal ν f` on `ℝ × Measure (ℝ × ℝ)`. -/
def idMovingAverageRealJoint (ν : Measure ℝ) [SigmaFinite ν]
    (f : ℝ → ℝ) (t : ℝ) (θ : Measure (ℝ × ℝ)) : ℝ :=
  giryKernelInt (levyControlMeasureReal ν) (fun p ↦ p.2.2 * f (p.1 - p.2.1)) t θ -
    shotNoiseDriftReal ν f

/-- Pointwise evaluation of `idMovingAverageRealJoint`. -/
@[simp, grind =] theorem idMovingAverageRealJoint_apply (ν : Measure ℝ) [SigmaFinite ν]
    (f : ℝ → ℝ) (t : ℝ) (θ : Measure (ℝ × ℝ)) :
    idMovingAverageRealJoint ν f t θ = giryKernelInt (levyControlMeasureReal ν)
      (fun p ↦ p.2.2 * f (p.1 - p.2.1)) t θ - shotNoiseDriftReal ν f := (rfl)

/-- Joint measurability of `Function.uncurry (idMovingAverageRealJoint ν f)`. -/
theorem measurable_idMovingAverageRealJoint {ν : Measure ℝ} [SigmaFinite ν]
    {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (Function.uncurry (idMovingAverageRealJoint ν f)) :=
  (measurable_giryKernelInt (levyControlMeasureReal ν) (measurable_snd.snd.mul
    (hf.comp (measurable_fst.sub measurable_snd.fst)))).sub measurable_const

end JointModification

end Papers.arxiv_2407_06806
