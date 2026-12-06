module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan D. Sokal, James Walrad,
   "Continued-fraction characterization of Stieltjes moment sequences with support in $[\xi,
   \infty)$", arXiv:2404.12131, https://arxiv.org/abs/2404.12131. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.WallContinuedFraction
public import Papers.arxiv_2404_12131.MainTheorem
public import TauCeti.Probability.Distributions.Semicircle.Moments
public import Mathlib.RingTheory.PowerSeries.Catalan

import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Necessary Condition and Catalan Counterexample (Post-Theorem 2 and Remark 1)

This module formalizes the necessary S-fraction lower bound following Theorem 2 and Remark 1
of Sokal–Walrad (`arXiv:2404.12131`) under standard Lean axioms.

Specifically, for any `ξ`-Stieltjes moment sequence (`ξ ≥ 0`), the standard S-fraction
coefficients `α (2 * k)` at even 0-based indices (odd 1-based indices) satisfy `ξ ≤ α (2 * k)`.
However, even `ξ ≤ α k` for all `k` is not sufficient: the Catalan numbers `C_n` have constant
S-fraction coefficients `α k = 1`, unique representing measure
`(2 * π)⁻¹ * x ^ (-1/2) * (4 - x) ^ (1/2) dx` supported on `[0, 4]` (with positive mass on
`(0, ξ)` for every `ξ > 0`), and therefore are not `ξ`-Stieltjes for any `ξ > 0` — proved both
measure-theoretically via the semicircle pushforward `x = y ^ 2` and algebraically via Theorem 2.

## Main declarations

- `Papers.arxiv_2404_12131.sokalWalradAlphaCoeff_even_ge`,
  `Papers.arxiv_2404_12131.exists_sFraction_even_ge_of_isXiStieltjesMomentSeq`,
  `Papers.arxiv_2404_12131.standard_sFraction_even_ge_of_ne_zero`,
  `Papers.arxiv_2404_12131.standard_sFraction_even_ge_of_pos`: necessity of `ξ ≤ α (2 * k)`.
- `Papers.arxiv_2404_12131.catalanSeq`, `Papers.arxiv_2404_12131.catalanSeq_eq_choose`,
  `Papers.arxiv_2404_12131.mk_catalanSeq_eq_sFraction_one`: Catalan sequence and S-fraction.
- `Papers.arxiv_2404_12131.catalanPDFReal`, `Papers.arxiv_2404_12131.catalanMeasure`,
  `Papers.arxiv_2404_12131.catalanMeasure_eq_map_semicircle`,
  `Papers.arxiv_2404_12131.representsStieltjesMoment_catalanMeasure`,
  `Papers.arxiv_2404_12131.unique_representing_measure_catalan`,
  `Papers.arxiv_2404_12131.catalanMeasure_Iio_pos`,
  `Papers.arxiv_2404_12131.not_isXiStieltjesMomentSeq_catalan`: measure-theoretic Remark 1.
- `Papers.arxiv_2404_12131.catalan_g_even_ge_nat`,
  `Papers.arxiv_2404_12131.not_exists_sokalWalradAlphaCoeff_catalan`,
  `Papers.arxiv_2404_12131.not_isXiStieltjesMomentSeq_catalan_algebraic`,
  `Papers.arxiv_2404_12131.odd_alpha_ge_not_sufficient`: algebraic Remark 1 and
  non-sufficiency of `ξ ≤ α k`.

## Source correspondence

- `main.tex` (`arXiv:2404.12131`):
  - Post-Theorem 2 necessity (`main.tex:671-674`): `sokalWalradAlphaCoeff_even_ge`,
    `exists_sFraction_even_ge_of_isXiStieltjesMomentSeq`,
    `standard_sFraction_even_ge_of_ne_zero`, `standard_sFraction_even_ge_of_pos`.
  - Remark 1 (`main.tex:1025-1052`): `catalanSeq`, `catalanSeq_eq_choose`,
    `mk_catalanSeq_eq_sFraction_one`, `catalanPDFReal`, `catalanMeasure`,
    `catalanMeasure_eq_map_semicircle`, `representsStieltjesMoment_catalanMeasure`,
    `catalanMeasure_Ioi_four_eq_zero`, `catalanMeasure_support_subset`,
    `unique_representing_measure_catalan`, `catalanMeasure_Iio_pos`,
    `not_isXiStieltjesMomentSeq_catalan`, `catalan_g_even_ge_nat`,
    `not_exists_sokalWalradAlphaCoeff_catalan`,
    `not_isXiStieltjesMomentSeq_catalan_algebraic`, `odd_alpha_ge_not_sufficient`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_12131

open MeasureTheory PaperLib
open scoped PowerSeries NNReal ENNReal

/-! ### 1. Necessity of `ξ ≤ α (2 * k)` -/

/-- Every even-indexed (0-based) coefficient `sokalWalradAlphaCoeff ξ g (2 * k)` is at least `ξ`
when `0 ≤ ξ` and `0 ≤ g j` for all `j`. -/
theorem sokalWalradAlphaCoeff_even_ge {ξ : ℝ} (hξ : 0 ≤ ξ) {g : ℕ → ℝ}
    (hg : ∀ j, 0 ≤ g j) (k : ℕ) :
    ξ ≤ sokalWalradAlphaCoeff ξ g (2 * k) := by
  rw [sokalWalradAlphaCoeff_two_mul]
  have hg2k := hg (2 * k)
  have hg2k1 := hg (2 * k + 1)
  nlinarith

/-- Any `ξ`-Stieltjes moment sequence (`ξ ≥ 0`) admits a nonnegative S-fraction representation
whose even-indexed (0-based) coefficients are all at least `ξ`. -/
theorem exists_sFraction_even_ge_of_isXiStieltjesMomentSeq {ξ : ℝ} (hξ : 0 ≤ ξ) {a : ℕ → ℝ}
    (ha : IsXiStieltjesMomentSeq ξ a) :
    ∃ (c : ℝ) (α : ℕ → ℝ), 0 ≤ c ∧ (∀ k, 0 ≤ α k) ∧ (∀ k, ξ ≤ α (2 * k)) ∧
      PowerSeries.mk a = PowerSeries.C c * PowerSeries.sFraction α := by
  obtain ⟨c, g, hc, _, hg, has⟩ := (main_theorem_a_iff_b hξ).mp ha
  exact ⟨c, sokalWalradAlphaCoeff ξ g, hc, sokalWalradAlphaCoeff_nonneg hξ hg,
    sokalWalradAlphaCoeff_even_ge hξ hg, has⟩

/-- In the unique standard S-fraction representation (`c ≠ 0`) of a `ξ`-Stieltjes moment sequence
(`ξ ≥ 0`), any nonzero even-indexed coefficient `α (2 * k)` satisfies `ξ ≤ α (2 * k)`. -/
theorem standard_sFraction_even_ge_of_ne_zero {ξ : ℝ} (hξ : 0 ≤ ξ) {a : ℕ → ℝ}
    (ha : IsXiStieltjesMomentSeq ξ a) {c : ℝ} (hc : c ≠ 0) {α : ℕ → ℝ}
    (hstd : PowerSeries.IsStandardSFrac α)
    (hs : PowerSeries.mk a = PowerSeries.C c * PowerSeries.sFraction α)
    {k : ℕ} (hαk : α (2 * k) ≠ 0) :
    ξ ≤ α (2 * k) := by
  obtain ⟨c', α', _, _, hα'_even, ha'⟩ := exists_sFraction_even_ge_of_isXiStieltjesMomentSeq hξ ha
  have heq : PowerSeries.C c * PowerSeries.sFraction α =
      PowerSeries.C c' * PowerSeries.sFraction (PowerSeries.toStandardSFrac α') := by
    rw [PowerSeries.sFraction_toStandardSFrac, ← ha', hs]
  obtain ⟨_, hα_eq⟩ := PowerSeries.eq_of_sFraction_repr_eq hc hstd
    (PowerSeries.isStandardSFrac_toStandardSFrac α') heq
  have hne : ∀ j ≤ 2 * k, α' j ≠ 0 := fun j hjk hj ↦ by
    have htz : PowerSeries.toStandardSFrac α' (2 * k) = 0 :=
      PowerSeries.toStandardSFrac_eq_zero_of_le hjk hj
    rw [← hα_eq] at htz
    exact hαk htz
  have hk_eq : α (2 * k) = α' (2 * k) := by
    rw [hα_eq, PowerSeries.toStandardSFrac_eq_self_of_ne_zero hne]
  rw [hk_eq]
  exact hα'_even k

/-- In a strictly positive S-fraction representation (`c ≠ 0`) of a `ξ`-Stieltjes moment sequence
(`ξ ≥ 0`), every even-indexed coefficient `α (2 * k)` satisfies `ξ ≤ α (2 * k)`. -/
theorem standard_sFraction_even_ge_of_pos {ξ : ℝ} (hξ : 0 ≤ ξ) {a : ℕ → ℝ}
    (ha : IsXiStieltjesMomentSeq ξ a) {c : ℝ} (hc : c ≠ 0) {α : ℕ → ℝ}
    (hpos : ∀ j, 0 < α j)
    (hs : PowerSeries.mk a = PowerSeries.C c * PowerSeries.sFraction α) (k : ℕ) :
    ξ ≤ α (2 * k) :=
  standard_sFraction_even_ge_of_ne_zero hξ ha hc
    (PowerSeries.isStandardSFrac_iff.mpr fun i _ _ hi ↦ absurd hi (hpos i).ne')
    hs (hpos (2 * k)).ne'

/-! ### 2. Remark 1: Catalan numbers and non-sufficiency -/

/-- The sequence of Catalan numbers `C_n = (catalan n : ℝ)`. -/
@[nolint defsWithUnderscore]
noncomputable def catalanSeq (n : ℕ) : ℝ :=
  (catalan n : ℝ)

/-- Definitional unfolding of `catalanSeq`. -/
theorem catalanSeq_def : catalanSeq = fun n : ℕ ↦ (catalan n : ℝ) := by
  rfl

/-- Pointwise evaluation of `catalanSeq`. -/
@[simp, grind =]
theorem catalanSeq_apply (n : ℕ) : catalanSeq n = (catalan n : ℝ) := by
  rfl

/-- Binomial formula `C_n = (n + 1)⁻¹ * choose (2 * n) n` for the Catalan sequence. -/
theorem catalanSeq_eq_choose (n : ℕ) :
    catalanSeq n = ((n : ℝ) + 1)⁻¹ * (Nat.choose (2 * n) n : ℝ) := by
  rw [catalanSeq_apply]
  have hnat : (n + 1) * catalan n = (2 * n).choose n := by
    rw [succ_mul_catalan_eq_centralBinom, Nat.centralBinom_eq_two_mul_choose]
  have hreal : ((n : ℝ) + 1) * (catalan n : ℝ) = ((Nat.choose (2 * n) n : ℕ) : ℝ) := by
    exact_mod_cast hnat
  exact (eq_inv_mul_iff_mul_eq₀ (by positivity)).mpr hreal

/-- Ordinary generating series of the Catalan numbers as the all-ones S-fraction. -/
theorem mk_catalanSeq_eq_sFraction_one :
    PowerSeries.mk catalanSeq = PowerSeries.sFraction (fun _ ↦ (1 : ℝ)) := by
  let F : PowerSeries ℝ := PowerSeries.catalanSeries.map (Nat.castRingHom ℝ)
  have hF_mk : F = PowerSeries.mk catalanSeq := by
    ext n
    simp [F, PowerSeries.catalanSeries_coeff]
  have hquad_nat := congrArg (PowerSeries.map (Nat.castRingHom ℝ))
    PowerSeries.catalanSeries_sq_mul_X_add_one
  have hquad : F ^ 2 * PowerSeries.X + 1 = F := by
    simpa [F, map_add, map_mul, map_pow, map_one] using hquad_nat
  have hshift : ∀ k : ℕ, F * (1 - PowerSeries.C (1 : ℝ) * PowerSeries.X * F) = 1 := fun _ ↦ by
    rw [map_one, one_mul]
    linear_combination -hquad
  rw [← hF_mk]
  exact PowerSeries.eq_sFraction_of_shift (g := fun _ ↦ F) hshift

/-- Lebesgue density `(2 * π)⁻¹ * x ^ (-1/2) * (4 - x) ^ (1/2)` on `(0, 4)` of the
representing measure for the Catalan numbers. -/
@[nolint defsWithUnderscore]
noncomputable def catalanPDFReal (x : ℝ) : ℝ :=
  if x ∈ Set.Ioo (0 : ℝ) 4 then
    (2 * Real.pi)⁻¹ * x ^ (-(1 / 2 : ℝ)) * (4 - x) ^ (1 / 2 : ℝ)
  else 0

/-- Definitional unfolding of `catalanPDFReal`. -/
theorem catalanPDFReal_def :
    catalanPDFReal = fun x : ℝ ↦
      if x ∈ Set.Ioo (0 : ℝ) 4 then
        (2 * Real.pi)⁻¹ * x ^ (-(1 / 2 : ℝ)) * (4 - x) ^ (1 / 2 : ℝ)
      else 0 := by
  rfl

/-- Pointwise evaluation of `catalanPDFReal`. -/
@[simp, grind =]
theorem catalanPDFReal_apply (x : ℝ) :
    catalanPDFReal x =
      if x ∈ Set.Ioo (0 : ℝ) 4 then
        (2 * Real.pi)⁻¹ * x ^ (-(1 / 2 : ℝ)) * (4 - x) ^ (1 / 2 : ℝ)
      else 0 := by
  rfl

/-- Nonnegativity of `catalanPDFReal`. -/
theorem catalanPDFReal_nonneg (x : ℝ) : 0 ≤ catalanPDFReal x := by
  rw [catalanPDFReal_apply]
  split_ifs with hx
  · have hx0 : 0 < x := hx.1
    have hx4 : 0 < 4 - x := sub_pos.mpr hx.2
    have hpi : 0 < 2 * Real.pi := by positivity
    have h1 : 0 ≤ x ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hx0.le _
    have h2 : 0 ≤ (4 - x) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hx4.le _
    positivity
  · exact le_rfl

/-- Strict positivity of `catalanPDFReal` on `(0, 4)`. -/
theorem catalanPDFReal_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 4) :
    0 < catalanPDFReal x := by
  rw [catalanPDFReal_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  have hx0 : 0 < x := hx.1
  have hx4 : 0 < 4 - x := sub_pos.mpr hx.2
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 : 0 < x ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hx0 _
  have h2 : 0 < (4 - x) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx4 _
  positivity

private lemma measurable_catalanPDFReal : Measurable catalanPDFReal := by
  rw [catalanPDFReal_def]
  refine Measurable.ite measurableSet_Ioo ?_ measurable_const
  exact ((measurable_const.mul (measurable_id.pow_const _)).mul
    ((measurable_const.sub measurable_id).pow_const _))

/-- The Marchenko–Pastur-type Borel measure `(2 * π)⁻¹ * x ^ (-1/2) * (4 - x) ^ (1/2) dx` on
`(0, 4)` representing the Catalan numbers. -/
@[nolint defsWithUnderscore]
noncomputable def catalanMeasure : Measure ℝ :=
  volume.withDensity fun x ↦ ENNReal.ofReal (catalanPDFReal x)

/-- Definitional unfolding of `catalanMeasure`. -/
theorem catalanMeasure_def :
    catalanMeasure = volume.withDensity fun x ↦ ENNReal.ofReal (catalanPDFReal x) := by
  rfl

/-- `catalanMeasure` is the pushforward of the standard semicircle law `semicircleReal 0 1`
under `y ↦ y ^ 2`. -/
theorem catalanMeasure_eq_map_semicircle :
    catalanMeasure = (TauCeti.Probability.semicircleReal 0 1).map (fun y : ℝ ↦ y ^ 2) := by
  let w : ℝ → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((2 * Real.pi)⁻¹ * Real.sqrt (4 - x ^ 2))
  have hsemi : TauCeti.Probability.semicircleReal 0 1 = volume.withDensity w := by
    simpa [w] using TauCeti.Probability.semicircleReal_eq_withDensity 0 one_pos
  have hw_meas : Measurable w :=
    (((continuous_const.sub (continuous_id.pow 2)).sqrt.const_mul _).measurable).ennreal_ofReal
  have hcomp : (fun y : ℝ ↦ y ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ (|·|) := by
    ext y
    simp [sq_abs]
  let f : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (catalanPDFReal x)
  have hwt : (fun t : ℝ ↦ ENNReal.ofReal (2 * t) * f (t ^ 2)) =ᵐ[volume.restrict (Set.Ioi 0)]
      fun t ↦ w t + w (-t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    have hwn : w (-t) = w t := by simp [w]
    have hw_nn : 0 ≤ (2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ 2) := by positivity
    have hadd : w t + w (-t) =
        ENNReal.ofReal (2 * ((2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ 2))) := by
      rw [hwn, ← ENNReal.ofReal_add hw_nn hw_nn]
      congr 1
      ring
    rw [hadd, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    by_cases h4 : t ^ 2 < 4
    · have ht2 : t ^ 2 ∈ Set.Ioo (0 : ℝ) 4 := ⟨sq_pos_of_pos ht_pos, h4⟩
      have hrpow : (t ^ 2) ^ (-(1 / 2 : ℝ)) = t⁻¹ := by
        calc
          (t ^ 2) ^ (-(1 / 2 : ℝ))
            = (t ^ (2 : ℝ)) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_two]
          _ = t ^ ((2 : ℝ) * (-(1 / 2 : ℝ))) := (Real.rpow_mul ht_pos.le _ _).symm
          _ = t ^ (-1 : ℝ) := by norm_num
          _ = t⁻¹ := Real.rpow_neg_one t
      have hsqrt : (4 - t ^ 2) ^ (1 / 2 : ℝ) = Real.sqrt (4 - t ^ 2) :=
        (Real.sqrt_eq_rpow (4 - t ^ 2)).symm
      rw [catalanPDFReal_apply, ite_eq_left_iff.mpr fun h ↦ absurd ht2 h, hrpow, hsqrt]
      field_simp [ht_pos.ne']
    · have ht2 : t ^ 2 ∉ Set.Ioo (0 : ℝ) 4 := fun h ↦ h4 h.2
      have hsq : Real.sqrt (4 - t ^ 2) = 0 :=
        Real.sqrt_eq_zero_of_nonpos (by linarith)
      simp [catalanPDFReal_apply, ht2, hsq]
  have hind : (Set.Ioi (0 : ℝ)).indicator f = f := by
    ext x
    by_cases hx : x ∈ Set.Ioi (0 : ℝ)
    · simp [hx]
    · have hx' : x ∉ Set.Ioo (0 : ℝ) 4 := fun h ↦ hx h.1
      simp only [Set.indicator_of_notMem hx, f, catalanPDFReal_apply,
        ite_eq_right_iff.mpr fun h ↦ absurd h hx', ENNReal.ofReal_zero]
  symm
  calc
    (TauCeti.Probability.semicircleReal 0 1).map (fun y : ℝ ↦ y ^ 2)
      = (volume.withDensity w).map ((fun x : ℝ ↦ x ^ 2) ∘ (|·|)) := by
        conv_lhs => rw [hsemi, hcomp]
    _ = ((volume.withDensity w).map (|·|)).map (fun x : ℝ ↦ x ^ 2) :=
        (Measure.map_map (by fun_prop) continuous_abs.measurable).symm
    _ = ((volume.restrict (Set.Ioi 0)).withDensity fun t ↦ w t + w (-t)).map
          (fun x : ℝ ↦ x ^ 2) := by
        rw [TauCeti.Probability.map_abs_withDensity hw_meas,
          withDensity_indicator measurableSet_Ioi]
    _ = ((volume.restrict (Set.Ioi 0)).withDensity
          fun t ↦ ENNReal.ofReal (2 * t) * f (t ^ 2)).map (fun x : ℝ ↦ x ^ 2) := by
        rw [withDensity_congr_ae hwt]
    _ = (volume.restrict (Set.Ioi 0)).withDensity f :=
        TauCeti.MeasureTheory.map_sq_withDensity_restrict_Ioi f
    _ = catalanMeasure := by
        rw [← withDensity_indicator measurableSet_Ioi, hind, catalanMeasure_def]

/-- `catalanMeasure` is a Stieltjes representing measure for the Catalan sequence. -/
theorem representsStieltjesMoment_catalanMeasure :
    RepresentsStieltjesMoment catalanMeasure catalanSeq := by
  rw [catalanMeasure_eq_map_semicircle, representsStieltjesMoment_iff]
  have hmeas : Measurable (fun y : ℝ ↦ y ^ 2) := measurable_id.pow_const 2
  refine ⟨inferInstance, ?_, fun m ↦ ?_⟩
  · rw [Measure.map_apply hmeas measurableSet_Iio]
    have hpre : (fun y : ℝ ↦ y ^ 2) ⁻¹' Set.Iio 0 = ∅ := by
      ext y
      simp [sq_nonneg y]
    rw [hpre, measure_empty]
  · have hint_pre :
        Integrable (fun y : ℝ ↦ (y ^ 2) ^ m) (TauCeti.Probability.semicircleReal 0 1) := by
      simpa only [← pow_mul] using
        TauCeti.Probability.integrable_pow_semicircleReal 0 1 (2 * m)
    refine ⟨(integrable_map_measure (by fun_prop) hmeas.aemeasurable).mpr hint_pre, ?_⟩
    rw [integral_map hmeas.aemeasurable (by fun_prop)]
    have hpow : (fun y : ℝ ↦ (y ^ 2) ^ m) = fun y : ℝ ↦ y ^ (2 * m) := by
      ext y
      rw [← pow_mul]
    rw [hpow, TauCeti.Probability.integral_pow_two_mul_semicircleReal_zero 1 m]
    simp [catalanSeq_apply]

/-- `catalanMeasure` assigns measure zero to `(4, ∞)`. -/
theorem catalanMeasure_Ioi_four_eq_zero : catalanMeasure (Set.Ioi 4) = 0 := by
  have hae : (fun x ↦ ENNReal.ofReal (catalanPDFReal x)) =ᵐ[volume.restrict (Set.Ioi 4)]
      fun _ ↦ (0 : ℝ≥0∞) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx' : x ∉ Set.Ioo (0 : ℝ) 4 := fun h ↦ not_lt.mpr (le_of_lt hx) h.2
    simp only [catalanPDFReal_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx',
      ENNReal.ofReal_zero]
  rw [catalanMeasure_def, withDensity_apply _ measurableSet_Ioi, lintegral_congr_ae hae,
    lintegral_zero]

/-- The topological support of `catalanMeasure` is contained in `[0, 4]`. -/
theorem catalanMeasure_support_subset : catalanMeasure.support ⊆ Set.Icc 0 4 := by
  refine Measure.support_subset_of_isClosed isClosed_Icc ?_
  rw [mem_ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_)
    (measure_union_null representsStieltjesMoment_catalanMeasure.measure_Iio_zero
      catalanMeasure_Ioi_four_eq_zero)
  rcases lt_or_ge x 0 with h | h
  · exact Or.inl h
  · right
    by_contra hle
    exact hx ⟨h, not_lt.mp hle⟩

/-- `catalanMeasure` is the unique Stieltjes representing measure for `catalanSeq`. -/
theorem unique_representing_measure_catalan {μ : Measure ℝ}
    (hμ : RepresentsStieltjesMoment μ catalanSeq) :
    μ = catalanMeasure :=
  (MeasureTheory.unique_representsStieltjesMoment_Icc representsStieltjesMoment_catalanMeasure
    catalanMeasure_Ioi_four_eq_zero hμ).symm

/-- For every `ξ > 0`, `catalanMeasure` assigns strictly positive measure to `(-∞, ξ)`. -/
theorem catalanMeasure_Iio_pos {ξ : ℝ} (hξ : 0 < ξ) : 0 < catalanMeasure (Set.Iio ξ) := by
  let b : ℝ := min ξ 4
  have hb_pos : 0 < b := lt_min hξ (by norm_num)
  have hsub : Set.Ioo (0 : ℝ) b ⊆ Set.Iio ξ := fun x hx ↦ hx.2.trans_le (min_le_left _ _)
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [catalanMeasure_def, withDensity_apply _ measurableSet_Ioo,
    setLIntegral_pos_iff measurable_catalanPDFReal.ennreal_ofReal]
  have hsub_supp : Set.Ioo (0 : ℝ) b ⊆
      (Function.support fun x ↦ ENNReal.ofReal (catalanPDFReal x)) ∩ Set.Ioo 0 b := by
    intro x hx
    refine ⟨?_, hx⟩
    have hx4 : x ∈ Set.Ioo (0 : ℝ) 4 := ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
    exact (ENNReal.ofReal_pos.mpr (catalanPDFReal_pos_of_mem_Ioo hx4)).ne'
  exact lt_of_lt_of_le (isOpen_Ioo.measure_pos volume ⟨b / 2, by linarith, by linarith⟩)
    (measure_mono hsub_supp)

/-- Measure-theoretic proof of Remark 1: for every `ξ > 0`, the Catalan sequence is not a
`ξ`-Stieltjes moment sequence. -/
theorem not_isXiStieltjesMomentSeq_catalan {ξ : ℝ} (hξ : 0 < ξ) :
    ¬ IsXiStieltjesMomentSeq ξ catalanSeq := by
  intro h
  obtain ⟨μ, hμ⟩ := isXiStieltjesMomentSeq_iff.mp h
  have hst : RepresentsStieltjesMoment μ catalanSeq := hμ.representsStieltjesMoment hξ.le
  have hμ_eq : μ = catalanMeasure := unique_representing_measure_catalan hst
  have hzero : catalanMeasure (Set.Iio ξ) = 0 := hμ_eq ▸ hμ.measure_Iio_eq_zero
  exact (catalanMeasure_Iio_pos hξ).ne' hzero

/-- Algebraic step of Remark 1: if `ξ > 0`, `∀ j, 0 ≤ g j`, and
`sokalWalradAlphaCoeff ξ g k = 1` for all `k`, then `(k : ℝ) ≤ g (2 * k)` for all `k`. -/
theorem catalan_g_even_ge_nat {ξ : ℝ} (hξ : 0 < ξ) {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j)
    (hα : ∀ k, sokalWalradAlphaCoeff ξ g k = 1) (k : ℕ) :
    (k : ℝ) ≤ g (2 * k) := by
  induction k with
  | zero => simpa using hg 0
  | succ k ih =>
    have h2k : ξ * (1 + g (2 * k)) + g (2 * k + 1) = 1 := by
      simpa [sokalWalradAlphaCoeff_two_mul] using hα (2 * k)
    have h2k1 : g (2 * k + 1) * g (2 * k + 2) / (1 + g (2 * k)) = 1 := by
      simpa [sokalWalradAlphaCoeff_two_mul_add_one] using hα (2 * k + 1)
    have h1g_pos : 0 < 1 + g (2 * k) := by linarith [hg (2 * k)]
    have hprod : g (2 * k + 1) * g (2 * k + 2) = 1 + g (2 * k) :=
      (div_eq_one_iff_eq h1g_pos.ne').mp h2k1
    have hξ_pos : 0 ≤ ξ * (1 + g (2 * k)) := mul_nonneg hξ.le h1g_pos.le
    have hg_le1 : g (2 * k + 1) ≤ 1 := by linarith
    have hstep : 1 + g (2 * k) ≤ g (2 * k + 2) := by
      calc
        1 + g (2 * k) = g (2 * k + 1) * g (2 * k + 2) := hprod.symm
        _ ≤ 1 * g (2 * k + 2) := mul_le_mul_of_nonneg_right hg_le1 (hg (2 * k + 2))
        _ = g (2 * k + 2) := one_mul _
    have h2 : 2 * (k + 1) = 2 * k + 2 := by omega
    push_cast
    rw [h2]
    linarith

/-- For any `ξ > 0`, the Catalan generating series cannot be represented in the Theorem 2(c)
form `C c * sFraction (sokalWalradAlphaCoeff ξ g)` with `c ≥ 0` and `∀ k, 0 ≤ g k`. -/
theorem not_exists_sokalWalradAlphaCoeff_catalan {ξ : ℝ} (hξ : 0 < ξ) :
    ¬ ∃ (c : ℝ) (g : ℕ → ℝ), 0 ≤ c ∧ (∀ k, 0 ≤ g k) ∧
      PowerSeries.mk catalanSeq =
        PowerSeries.C c * PowerSeries.sFraction (sokalWalradAlphaCoeff ξ g) := by
  rintro ⟨c, g, _, hg, hs⟩
  let α₁ : ℕ → ℝ := fun _ ↦ 1
  have hstd1 : PowerSeries.IsStandardSFrac α₁ :=
    PowerSeries.isStandardSFrac_iff.mpr fun _ _ _ hi ↦ absurd hi one_ne_zero
  have heq : PowerSeries.C (1 : ℝ) * PowerSeries.sFraction α₁ =
      PowerSeries.C c * PowerSeries.sFraction (PowerSeries.toStandardSFrac
        (sokalWalradAlphaCoeff ξ g)) := by
    rw [map_one, one_mul, PowerSeries.sFraction_toStandardSFrac, ← hs,
      mk_catalanSeq_eq_sFraction_one]
  obtain ⟨_, hα_eq⟩ := PowerSeries.eq_of_sFraction_repr_eq one_ne_zero hstd1
    (PowerSeries.isStandardSFrac_toStandardSFrac _) heq
  have hne : ∀ j, sokalWalradAlphaCoeff ξ g j ≠ 0 := fun j hj ↦ by
    have htz : PowerSeries.toStandardSFrac (sokalWalradAlphaCoeff ξ g) j = 0 :=
      PowerSeries.toStandardSFrac_eq_zero_of_le (le_refl j) hj
    rw [← hα_eq] at htz
    exact one_ne_zero htz
  have hα : ∀ k, sokalWalradAlphaCoeff ξ g k = 1 := fun k ↦ by
    have ht : PowerSeries.toStandardSFrac (sokalWalradAlphaCoeff ξ g) k =
        sokalWalradAlphaCoeff ξ g k :=
      PowerSeries.toStandardSFrac_eq_self_of_ne_zero fun j _ ↦ hne j
    rw [← ht, ← hα_eq]
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ξ)
  have hgk : (k : ℝ) ≤ g (2 * k) := catalan_g_even_ge_nat hξ hg hα k
  have h2k : ξ * (1 + g (2 * k)) + g (2 * k + 1) = 1 := by
    simpa [sokalWalradAlphaCoeff_two_mul] using hα (2 * k)
  have hξk : 1 < ξ * (k : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hξ).mp hk
  have hbound : ξ * (1 + g (2 * k)) ≤ 1 := by linarith [hg (2 * k + 1)]
  have hlt : ξ * (k : ℝ) < ξ * (1 + g (2 * k)) :=
    mul_lt_mul_of_pos_left (by linarith) hξ
  linarith

/-- Algebraic proof of Remark 1 via Theorem 2: for every `ξ > 0`, the Catalan sequence is not a
`ξ`-Stieltjes moment sequence. -/
theorem not_isXiStieltjesMomentSeq_catalan_algebraic {ξ : ℝ} (hξ : 0 < ξ) :
    ¬ IsXiStieltjesMomentSeq ξ catalanSeq := by
  intro ha
  obtain ⟨c, g, hc, hg, hs⟩ := (main_theorem_a_iff_c hξ.le).mp ha
  exact not_exists_sokalWalradAlphaCoeff_catalan hξ ⟨c, g, hc, hg, hs⟩

/-- Non-sufficiency (Remark 1): for any `0 < ξ ≤ 1`, having a standard nonnegative S-fraction
with `ξ ≤ α k` for all `k` does not imply `ξ`-Stieltjes momenticity. -/
theorem odd_alpha_ge_not_sufficient {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1) :
    ∃ a : ℕ → ℝ,
      (∃ c ≥ (0 : ℝ), ∃ α : ℕ → ℝ,
        (∀ k, 0 ≤ α k) ∧ PowerSeries.IsStandardSFrac α ∧ (∀ k, ξ ≤ α k) ∧
          PowerSeries.mk a = PowerSeries.C c * PowerSeries.sFraction α) ∧
      ¬ IsXiStieltjesMomentSeq ξ a := by
  refine ⟨catalanSeq, ⟨1, zero_le_one, fun _ ↦ 1, fun _ ↦ zero_le_one, ?_, fun _ ↦ hξ1, ?_⟩,
    not_isXiStieltjesMomentSeq_catalan hξ0⟩
  · exact PowerSeries.isStandardSFrac_iff.mpr fun _ _ _ hi ↦ absurd hi one_ne_zero
  · rw [map_one, one_mul, mk_catalanSeq_eq_sFraction_one]

end Papers.arxiv_2404_12131
