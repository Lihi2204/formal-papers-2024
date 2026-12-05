module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Galligo, Joseph Najnudel, Truong Vu,
   "Anti-concentration applied to roots of randomized derivatives of polynomials",
   arXiv:2404.12472, https://arxiv.org/abs/2404.12472, DOI: https://doi.org/10.1214/24-ejp1180.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_12472.CircularConvergence
public import Papers.arxiv_2404_12472.UsualConvergence

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Intended-Domain Non-Vacuity Witnesses

This module constructs a concrete, non-degenerate probability space and complex root law jointly
satisfying all hypotheses of the main i.i.d. iterated convergence theorems for both the usual
(`UsualConvergence.usual_iterated_iid_tendsto_ae`) and circular
(`CircularConvergence.circular_iterated_iid_tendsto_ae`) randomized derivative models of
Galligo--Najnudel--Vu (`arXiv:2404.12472`):

* `Papers.arxiv_2404_12472.twoDimGammaComplexMeasure`: pushforward of
  `gammaMeasure 1 1 ⊗ gammaMeasure 1 1` under `(x, y) ↦ (x : ℂ) + (y : ℂ) * Complex.I`, a
  genuinely two-dimensional, non-compactly-supported Borel probability measure on `ℂ` satisfying
  `MeasureTheory.HasPolyTail _ 1`.
* `Papers.arxiv_2404_12472.WitnessSpace`, `Papers.arxiv_2404_12472.witnessProb`,
  `Papers.arxiv_2404_12472.witnessZ₀`, `Papers.arxiv_2404_12472.witnessUsualγ`,
  `Papers.arxiv_2404_12472.witnessCircularγ`, `Papers.arxiv_2404_12472.witnessStepCount`:
  canonical infinite-product realization of rowwise i.i.d. initial roots with law
  `twoDimGammaComplexMeasure`, independent i.i.d. `Gamma(1, 1)` weights (`β = 2`), and step
  schedule `m(n) = ⌊log₂ n⌋ = o(n / log n)`.
* `Papers.arxiv_2404_12472.witness_usual_iterated_iid_tendsto_ae` and
  `Papers.arxiv_2404_12472.witness_circular_iterated_iid_tendsto_ae`: concrete joint
  non-vacuity witnesses showing the hypotheses of `thm:a.e.converg_n_logn_derivative_prop5` and
  `thm:a.e.converg_n_logn_derivative_prop9` hold simultaneously on this non-degenerate model.

## Main declarations

* `Papers.arxiv_2404_12472.twoDimGammaRealMap`
* `Papers.arxiv_2404_12472.twoDimGammaComplexMeasure`
* `Papers.arxiv_2404_12472.hasPolyTail_twoDimGammaComplexMeasure`
* `Papers.arxiv_2404_12472.twoDimGammaComplexMeasure_im_eq_zero`
* `Papers.arxiv_2404_12472.twoDimGammaComplexMeasure_norm_gt_pos`
* `Papers.arxiv_2404_12472.WitnessSpace`
* `Papers.arxiv_2404_12472.witnessProb`
* `Papers.arxiv_2404_12472.witnessStepCount`
* `Papers.arxiv_2404_12472.witnessStepCount_lt`
* `Papers.arxiv_2404_12472.witnessZ₀`
* `Papers.arxiv_2404_12472.witnessUsualγ`
* `Papers.arxiv_2404_12472.witnessCircularγ`
* `Papers.arxiv_2404_12472.witness_usual_iterated_iid_tendsto_ae`
* `Papers.arxiv_2404_12472.witness_circular_iterated_iid_tendsto_ae`

## Source correspondence

Joint intended-domain non-vacuity check for `thm:a.e.converg_n_logn_derivative_prop5` and
`thm:a.e.converg_n_logn_derivative_prop9` in
`anti-concentration_randomized_derivative_4.tex`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace Papers.arxiv_2404_12472

section TwoDimGammaLaw

/-- Coordinate map `(x, y) ↦ (x : ℂ) + (y : ℂ) * I` embedding `ℝ × ℝ` into `ℂ`. -/
def twoDimGammaRealMap (p : ℝ × ℝ) : ℂ :=
  (p.1 : ℂ) + (p.2 : ℂ) * Complex.I

private lemma continuous_twoDimGammaRealMap : Continuous twoDimGammaRealMap := by
  change Continuous fun p : ℝ × ℝ ↦ (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  exact (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)

private lemma twoDimGammaRealMap_eq (p : ℝ × ℝ) :
    twoDimGammaRealMap p = (p.1 : ℂ) + (p.2 : ℂ) * Complex.I := rfl

/-- Two-dimensional non-compactly-supported probability measure on `ℂ` obtained as the pushforward
of `gammaMeasure 1 1 ⊗ gammaMeasure 1 1` along `twoDimGammaRealMap`. -/
noncomputable def twoDimGammaComplexMeasure : ProbabilityMeasure ℂ :=
  ⟨((gammaMeasure 1 1).prod (gammaMeasure 1 1)).map twoDimGammaRealMap, by
    let _ : IsProbabilityMeasure (gammaMeasure 1 1) :=
      isProbabilityMeasure_gammaMeasure one_pos one_pos
    exact (Measure.isProbabilityMeasure_map_iff
      continuous_twoDimGammaRealMap.measurable.aemeasurable).2 inferInstance⟩

/-- Definitional unfolding of `twoDimGammaComplexMeasure` as a `Measure ℂ`. -/
theorem twoDimGammaComplexMeasure_coe :
    (twoDimGammaComplexMeasure : Measure ℂ) =
      ((gammaMeasure 1 1).prod (gammaMeasure 1 1)).map twoDimGammaRealMap := by
  rfl

/-- `twoDimGammaComplexMeasure` assigns zero mass to the real axis `{z : ℂ | z.im = 0}`, showing
its support is genuinely two-dimensional. -/
theorem twoDimGammaComplexMeasure_im_eq_zero :
    (twoDimGammaComplexMeasure : Measure ℂ) {z : ℂ | z.im = 0} = 0 := by
  let _ : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  have hset : MeasurableSet {z : ℂ | z.im = 0} :=
    Complex.continuous_im.measurable (measurableSet_singleton 0)
  rw [twoDimGammaComplexMeasure_coe,
    Measure.map_apply continuous_twoDimGammaRealMap.measurable hset]
  have hpre : twoDimGammaRealMap ⁻¹' {z : ℂ | z.im = 0} ⊆ Set.univ ×ˢ {0} := by
    rintro ⟨x, y⟩ hy
    refine ⟨Set.mem_univ x, ?_⟩
    simpa [twoDimGammaRealMap_eq] using hy
  have hzero : (gammaMeasure 1 1) {0} = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_)
      (ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure 1 1))
    simp only [Set.mem_singleton_iff] at hy
    simp [hy]
  refine measure_mono_null hpre ?_
  rw [Measure.prod_prod, hzero, mul_zero]

/-- `twoDimGammaComplexMeasure` assigns strictly positive measure to `{z : ℂ | R < ‖z‖}` for
every radius `R : ℝ`, showing its support is unbounded. -/
theorem twoDimGammaComplexMeasure_norm_gt_pos (R : ℝ) :
    0 < (twoDimGammaComplexMeasure : Measure ℂ) {z : ℂ | R < ‖z‖} := by
  let _ : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  have hset : MeasurableSet {z : ℂ | R < ‖z‖} :=
    measurableSet_lt measurable_const measurable_norm
  rw [twoDimGammaComplexMeasure_coe,
    Measure.map_apply continuous_twoDimGammaRealMap.measurable hset]
  let a : ℝ := max R 0
  have ha0 : 0 ≤ a := le_max_right R 0
  have hRa : R ≤ a := le_max_left R 0
  have hsub : Set.Ioo a (a + 1) ×ˢ Set.Ioi (0 : ℝ) ⊆
      twoDimGammaRealMap ⁻¹' {z : ℂ | R < ‖z‖} := by
    rintro ⟨x, y⟩ ⟨hx, _hy⟩
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hre : x = (twoDimGammaRealMap (x, y)).re := by simp [twoDimGammaRealMap_eq]
    calc R ≤ a := hRa
      _ < x := hx.1
      _ ≤ |x| := le_abs_self x
      _ = |(twoDimGammaRealMap (x, y)).re| := by rw [← hre]
      _ ≤ ‖twoDimGammaRealMap (x, y)‖ := Complex.abs_re_le_norm _
  have hIoi_pos : (0 : ℝ≥0∞) < gammaMeasure 1 1 (Set.Ioi (0 : ℝ)) := by
    have hcompl : gammaMeasure 1 1 (Set.Ioi (0 : ℝ))ᶜ = 0 :=
      ae_iff.mp (TauCeti.Probability.ae_pos_gammaMeasure 1 1)
    have h1 : gammaMeasure 1 1 (Set.Ioi (0 : ℝ)) = 1 := by
      have h := measure_compl measurableSet_Ioi (measure_ne_top (gammaMeasure 1 1) (Set.Ioi 0))
      rw [hcompl, measure_univ] at h
      have hle : gammaMeasure 1 1 (Set.Ioi (0 : ℝ)) ≤ 1 := by
        rw [← measure_univ (μ := gammaMeasure 1 1)]
        exact measure_mono (Set.subset_univ _)
      have hsum : 0 + gammaMeasure 1 1 (Set.Ioi (0 : ℝ)) = 1 := by
        calc (0 : ℝ≥0∞) + gammaMeasure 1 1 (Set.Ioi (0 : ℝ))
            = (1 - gammaMeasure 1 1 (Set.Ioi (0 : ℝ))) + gammaMeasure 1 1 (Set.Ioi (0 : ℝ)) := by
                rw [← h]
          _ = 1 := tsub_add_cancel_of_le hle
      simpa using hsum
    rw [h1]
    exact zero_lt_one
  have hIoo_pos : (0 : ℝ≥0∞) < gammaMeasure 1 1 (Set.Ioo a (a + 1)) := by
    rw [TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal,
      withDensity_apply _ measurableSet_Ioo]
    have hlow : ENNReal.ofReal (Real.exp (-(a + 1))) ≤
        ∫⁻ x in Set.Ioo a (a + 1), ENNReal.ofReal (gammaPDFReal 1 1 x) := by
      have hpt : ∀ x ∈ Set.Ioo a (a + 1),
          ENNReal.ofReal (Real.exp (-(a + 1))) ≤ ENNReal.ofReal (gammaPDFReal 1 1 x) := by
        intro x hx
        have hx0 : 0 ≤ x := ha0.trans hx.1.le
        rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx0]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one, Real.one_rpow,
          one_mul]
        exact Real.exp_le_exp.mpr (by linarith [hx.2])
      calc ENNReal.ofReal (Real.exp (-(a + 1)))
          = ENNReal.ofReal (Real.exp (-(a + 1))) * volume (Set.Ioo a (a + 1)) := by
              rw [Real.volume_Ioo, show a + 1 - a = 1 by ring, ENNReal.ofReal_one, mul_one]
        _ = ∫⁻ _x in Set.Ioo a (a + 1), ENNReal.ofReal (Real.exp (-(a + 1))) := by
              rw [setLIntegral_const]
        _ ≤ ∫⁻ x in Set.Ioo a (a + 1), ENNReal.ofReal (gammaPDFReal 1 1 x) :=
              setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hpt)
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) hlow
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos hIoo_pos.ne' hIoi_pos.ne'

/-- `twoDimGammaComplexMeasure` has polynomial upper-tail decay of order `1`. -/
theorem hasPolyTail_twoDimGammaComplexMeasure :
    HasPolyTail (twoDimGammaComplexMeasure : Measure ℂ) 1 := by
  let _ : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  refine ⟨one_pos, 16, by norm_num, fun R hR ↦ ?_⟩
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hset : MeasurableSet {z : ℂ | R < ‖z‖} :=
    measurableSet_lt measurable_const measurable_norm
  rw [twoDimGammaComplexMeasure_coe,
    Measure.map_apply continuous_twoDimGammaRealMap.measurable hset]
  have hae : ∀ᵐ p : ℝ × ℝ ∂((gammaMeasure 1 1).prod (gammaMeasure 1 1)),
      0 < p.1 ∧ 0 < p.2 :=
    TauCeti.Probability.ae_mem_prod_Ioi_gammaMeasure
  have hle_union :
      ((gammaMeasure 1 1).prod (gammaMeasure 1 1))
          (twoDimGammaRealMap ⁻¹' {z : ℂ | R < ‖z‖}) ≤
        ((gammaMeasure 1 1).prod (gammaMeasure 1 1)) {p : ℝ × ℝ | R / 2 ≤ p.1} +
          ((gammaMeasure 1 1).prod (gammaMeasure 1 1)) {p : ℝ × ℝ | R / 2 ≤ p.2} := by
    have hmono : ((gammaMeasure 1 1).prod (gammaMeasure 1 1))
          (twoDimGammaRealMap ⁻¹' {z : ℂ | R < ‖z‖}) ≤
        ((gammaMeasure 1 1).prod (gammaMeasure 1 1))
          ({p : ℝ × ℝ | R / 2 ≤ p.1} ∪ {p : ℝ × ℝ | R / 2 ≤ p.2}) := by
      refine measure_mono_ae ?_
      filter_upwards [hae] with p ⟨hp1, hp2⟩ hnorm
      simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, twoDimGammaRealMap_eq]
        at hnorm ⊢
      have htri : ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ ≤ p.1 + p.2 := by
        calc ‖(p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖
            ≤ ‖(p.1 : ℂ)‖ + ‖(p.2 : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |p.1| + |p.2| := by
              rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
          _ = p.1 + p.2 := by rw [abs_of_pos hp1, abs_of_pos hp2]
      rcases le_or_gt (R / 2) p.1 with h1 | h1
      · exact Or.inl h1
      · exact Or.inr (by linarith)
    exact hmono.trans (measure_union_le _ _)
  have htail_one : gammaMeasure 1 1 {x : ℝ | R / 2 ≤ x} ≤ ENNReal.ofReal (8 * R ^ (-1 : ℝ)) := by
    have hbd := measureReal_Ici_gammaMeasure_le (a := 1) (r := 1) one_pos one_pos (u := R / 2)
    have hexp : Real.exp (-(1 * (R / 2) / 2)) ≤ 4 * R⁻¹ := by
      have hadd : R / 4 ≤ Real.exp (R / 4) := by linarith [Real.add_one_le_exp (R / 4)]
      have hinv : (Real.exp (R / 4))⁻¹ ≤ (R / 4)⁻¹ := inv_anti₀ (by positivity) hadd
      simpa only [one_mul, div_div, show (2 : ℝ) * 2 = 4 by norm_num, Real.exp_neg,
        inv_div, show 4 / R = 4 * R⁻¹ by ring] using hinv
    have hreal : (gammaMeasure 1 1).real {x : ℝ | R / 2 ≤ x} ≤ 8 * R ^ (-1 : ℝ) := by
      rw [Real.rpow_neg_one]
      calc (gammaMeasure 1 1).real {x : ℝ | R / 2 ≤ x}
          ≤ (2 : ℝ) ^ (1 : ℝ) * Real.exp (-(1 * (R / 2) / 2)) := hbd
        _ ≤ 2 * (4 * R⁻¹) := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_left hexp (by norm_num)
        _ = 8 * R⁻¹ := by ring
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).mpr hreal
  have h1 : ((gammaMeasure 1 1).prod (gammaMeasure 1 1)) {p : ℝ × ℝ | R / 2 ≤ p.1} =
      gammaMeasure 1 1 {x : ℝ | R / 2 ≤ x} := by
    have hset1 : {p : ℝ × ℝ | R / 2 ≤ p.1} = {x : ℝ | R / 2 ≤ x} ×ˢ Set.univ := by
      ext p; simp
    rw [hset1, Measure.prod_prod, measure_univ, mul_one]
  have h2 : ((gammaMeasure 1 1).prod (gammaMeasure 1 1)) {p : ℝ × ℝ | R / 2 ≤ p.2} =
      gammaMeasure 1 1 {x : ℝ | R / 2 ≤ x} := by
    have hset2 : {p : ℝ × ℝ | R / 2 ≤ p.2} = Set.univ ×ˢ {x : ℝ | R / 2 ≤ x} := by
      ext p; simp
    rw [hset2, Measure.prod_prod, measure_univ, one_mul]
  calc ((gammaMeasure 1 1).prod (gammaMeasure 1 1)) (twoDimGammaRealMap ⁻¹' {z : ℂ | R < ‖z‖})
      ≤ ENNReal.ofReal (8 * R ^ (-1 : ℝ)) + ENNReal.ofReal (8 * R ^ (-1 : ℝ)) :=
        hle_union.trans (add_le_add (h1 ▸ htail_one) (h2 ▸ htail_one))
    _ = ENNReal.ofReal (16 * R ^ (-1 : ℝ)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

end TwoDimGammaLaw

section WitnessProductSpace

/-- Canonical infinite-product probability space hosting independent arrays of complex initial
roots and real Gamma weights. -/
abbrev WitnessSpace : Type := ((Σ n : ℕ, Fin n) → ℂ) × ((ℕ × ℕ × ℕ) → ℝ)

/-- Canonical product probability measure on `WitnessSpace` with `twoDimGammaComplexMeasure` root
coordinates and `gammaMeasure 1 1` (`β = 2`) weight coordinates. -/
noncomputable def witnessProb : Measure WitnessSpace :=
  let _ : IsProbabilityMeasure (twoDimGammaComplexMeasure : Measure ℂ) :=
    twoDimGammaComplexMeasure.prop
  let _ : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  (Measure.infinitePi fun _ : Σ n : ℕ, Fin n ↦ (twoDimGammaComplexMeasure : Measure ℂ)).prod
    (Measure.infinitePi fun _ : ℕ × ℕ × ℕ ↦ gammaMeasure 1 1)

/-- `witnessProb` is a Borel probability measure on `WitnessSpace`. -/
instance instIsProbabilityMeasure_witnessProb : IsProbabilityMeasure witnessProb := by
  let _ : IsProbabilityMeasure (twoDimGammaComplexMeasure : Measure ℂ) :=
    twoDimGammaComplexMeasure.prop
  let _ : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  rw [witnessProb]
  infer_instance

/-- Step schedule `m(n) = ⌊log₂ n⌋`. -/
def witnessStepCount (n : ℕ) : ℕ := Nat.log 2 n

/-- Strict bound `witnessStepCount n < n` for all `n ≥ 2`. -/
theorem witnessStepCount_lt (n : ℕ) (hn : 2 ≤ n) : witnessStepCount n < n := by
  exact Nat.log_lt_self 2 (by omega)

/-- Initial root configuration `Z₀ n k ω = ω.1 ⟨n, k⟩` on `WitnessSpace`. -/
def witnessZ₀ (n : ℕ) (k : Fin n) (ω : WitnessSpace) : ℂ := ω.1 ⟨n, k⟩

/-- Usual iterated derivative weights `γ n j k ω = ω.2 (n, j, k)` on `WitnessSpace`. -/
def witnessUsualγ (n j : ℕ) (k : Fin (n - j)) (ω : WitnessSpace) : ℝ := ω.2 (n, j, k.1)

/-- Circular iterated derivative weights `γ n j k ω = ω.2 (n, j, k)` on `WitnessSpace`. -/
def witnessCircularγ (n j : ℕ) (k : Fin n) (ω : WitnessSpace) : ℝ := ω.2 (n, j, k.1)

private lemma witnessProb_eq :
    witnessProb =
      let _ : IsProbabilityMeasure (twoDimGammaComplexMeasure : Measure ℂ) :=
        twoDimGammaComplexMeasure.prop
      let _ : IsProbabilityMeasure (gammaMeasure 1 1) :=
        isProbabilityMeasure_gammaMeasure one_pos one_pos
      (Measure.infinitePi fun _ : Σ n : ℕ, Fin n ↦ (twoDimGammaComplexMeasure : Measure ℂ)).prod
        (Measure.infinitePi fun _ : ℕ × ℕ × ℕ ↦ gammaMeasure 1 1) := rfl

private lemma witnessZ₀_eq (n : ℕ) (k : Fin n) (ω : WitnessSpace) :
    witnessZ₀ n k ω = ω.1 ⟨n, k⟩ := rfl

private lemma witnessUsualγ_eq (n j : ℕ) (k : Fin (n - j)) (ω : WitnessSpace) :
    witnessUsualγ n j k ω = ω.2 (n, j, k.1) := rfl

private lemma witnessCircularγ_eq (n j : ℕ) (k : Fin n) (ω : WitnessSpace) :
    witnessCircularγ n j k ω = ω.2 (n, j, k.1) := rfl

private lemma witnessStepCount_rate :
    Tendsto (fun n : ℕ ↦ (witnessStepCount n : ℝ) / ((n : ℝ) / Real.log n)) atTop (𝓝 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlittle : Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
  have hnat : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ (1 / 2 : ℝ)) atTop (𝓝 0) :=
    hlittle.comp tendsto_natCast_atTop_atTop
  have hsq : Tendsto (fun n : ℕ ↦
      (Real.log 2)⁻¹ * ((Real.log n / (n : ℝ) ^ (1 / 2 : ℝ)) *
        (Real.log n / (n : ℝ) ^ (1 / 2 : ℝ)))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ((hnat.mul hnat).const_mul (Real.log 2)⁻¹)
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ hsq
  filter_upwards [eventually_ge_atTop 2] with n hn2
  have hn_pos : (0 : ℝ) < n := by positivity
  have hpow_nat : 2 ^ witnessStepCount n ≤ n := by
    change 2 ^ Nat.log 2 n ≤ n
    exact Nat.pow_log_le_self 2 (by omega)
  have hpow_real : (2 : ℝ) ^ (witnessStepCount n : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hpow_nat
  have hlog_le : (witnessStepCount n : ℝ) * Real.log 2 ≤ Real.log n := by
    have h1 := Real.log_le_log (by positivity) hpow_real
    rwa [Real.log_rpow (by norm_num)] at h1
  have hm_le : (witnessStepCount n : ℝ) ≤ Real.log n / Real.log 2 :=
    (le_div_iff₀ hlog2).mpr hlog_le
  have hlogn_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hhalf_sq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  calc (witnessStepCount n : ℝ) / ((n : ℝ) / Real.log n)
      = (witnessStepCount n : ℝ) * Real.log n / (n : ℝ) := div_div_eq_mul_div _ _ _
    _ ≤ (Real.log n / Real.log 2) * Real.log n / (n : ℝ) := by gcongr
    _ = (Real.log 2)⁻¹ * ((Real.log n / (n : ℝ) ^ (1 / 2 : ℝ)) *
          (Real.log n / (n : ℝ) ^ (1 / 2 : ℝ))) := by
        rw [div_mul_div_comm, hhalf_sq]
        ring

private lemma iIndepFun_comp_fst {Ω₁ Ω₂ ι E : Type*} [Finite ι]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace E]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {X : ι → Ω₁ → E} (hX_meas : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X P₁) :
    iIndepFun (fun i (ω : Ω₁ × Ω₂) ↦ X i ω.1) (P₁.prod P₂) := by
  have _ : Fintype ι := Fintype.ofFinite ι
  have hm : ∀ i, AEMeasurable (fun ω : Ω₁ × Ω₂ ↦ X i ω.1) (P₁.prod P₂) := fun i ↦
    ((hX_meas i).comp measurable_fst).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hm]
  have hL : (P₁.prod P₂).map (fun (ω : Ω₁ × Ω₂) (i : ι) ↦ X i ω.1) =
      P₁.map (fun ω₁ i ↦ X i ω₁) := by
    change (P₁.prod P₂).map ((fun ω₁ i ↦ X i ω₁) ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_pi_iff.mpr hX_meas) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
  have hR (i : ι) : (P₁.prod P₂).map (fun ω : Ω₁ × Ω₂ ↦ X i ω.1) = P₁.map (X i) := by
    change (P₁.prod P₂).map (X i ∘ Prod.fst) = _
    rw [← Measure.map_map (hX_meas i) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  simp_rw [hL, hR]
  exact hX_ind.map_fun_eq_pi_map fun i ↦ (hX_meas i).aemeasurable

private lemma iIndepFun_comp_snd {Ω₁ Ω₂ ι E : Type*} [Finite ι]
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace E]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂]
    {Y : ι → Ω₂ → E} (hY_meas : ∀ i, Measurable (Y i)) (hY_ind : iIndepFun Y P₂) :
    iIndepFun (fun i (ω : Ω₁ × Ω₂) ↦ Y i ω.2) (P₁.prod P₂) := by
  have _ : Fintype ι := Fintype.ofFinite ι
  have hm : ∀ i, AEMeasurable (fun ω : Ω₁ × Ω₂ ↦ Y i ω.2) (P₁.prod P₂) := fun i ↦
    ((hY_meas i).comp measurable_snd).aemeasurable
  rw [iIndepFun_iff_map_fun_eq_pi_map hm]
  have hL : (P₁.prod P₂).map (fun (ω : Ω₁ × Ω₂) (i : ι) ↦ Y i ω.2) =
      P₂.map (fun ω₂ i ↦ Y i ω₂) := by
    change (P₁.prod P₂).map ((fun ω₂ i ↦ Y i ω₂) ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_pi_iff.mpr hY_meas) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul]
  have hR (i : ι) : (P₁.prod P₂).map (fun ω : Ω₁ × Ω₂ ↦ Y i ω.2) = P₂.map (Y i) := by
    change (P₁.prod P₂).map (Y i ∘ Prod.snd) = _
    rw [← Measure.map_map (hY_meas i) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
  simp_rw [hL, hR]
  exact hY_ind.map_fun_eq_pi_map fun i ↦ (hY_meas i).aemeasurable

private lemma hasLaw_eval_infinitePi_comp_fst {Ω₂ ι E : Type*}
    [MeasurableSpace Ω₂] [MeasurableSpace E]
    {μ : Measure E} {P₂ : Measure Ω₂} [IsProbabilityMeasure μ] [IsProbabilityMeasure P₂]
    (i : ι) :
    HasLaw (fun ω : (ι → E) × Ω₂ ↦ ω.1 i) μ ((Measure.infinitePi fun _ : ι ↦ μ).prod P₂) where
  aemeasurable := ((measurable_pi_apply i).comp measurable_fst).aemeasurable
  map_eq := by
    change ((Measure.infinitePi fun _ : ι ↦ μ).prod P₂).map ((fun f : ι → E ↦ f i) ∘ Prod.fst) = _
    rw [← Measure.map_map (measurable_pi_apply i) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul, Measure.infinitePi_map_eval]

private lemma hasLaw_eval_infinitePi_comp_snd {Ω₁ ι E : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace E]
    {P₁ : Measure Ω₁} {ν : Measure E} [IsProbabilityMeasure P₁] [IsProbabilityMeasure ν]
    (i : ι) :
    HasLaw (fun ω : Ω₁ × (ι → E) ↦ ω.2 i) ν (P₁.prod (Measure.infinitePi fun _ : ι ↦ ν)) where
  aemeasurable := ((measurable_pi_apply i).comp measurable_snd).aemeasurable
  map_eq := by
    change (P₁.prod (Measure.infinitePi fun _ : ι ↦ ν)).map ((fun f : ι → E ↦ f i) ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_pi_apply i) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.infinitePi_map_eval]

private lemma measurable_witnessZ₀ (n : ℕ) (k : Fin n) : Measurable (witnessZ₀ n k) := by
  change Measurable ((fun f : (Σ m : ℕ, Fin m) → ℂ ↦ f ⟨n, k⟩) ∘ Prod.fst)
  exact (measurable_pi_apply (⟨n, k⟩ : Σ m : ℕ, Fin m)).comp measurable_fst

private lemma iIndepFun_witnessZ₀ (n : ℕ) : iIndepFun (witnessZ₀ n) witnessProb := by
  let _ : IsProbabilityMeasure (twoDimGammaComplexMeasure : Measure ℂ) :=
    twoDimGammaComplexMeasure.prop
  let _ : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  let P₁ : Measure ((Σ m : ℕ, Fin m) → ℂ) :=
    Measure.infinitePi fun _ ↦ (twoDimGammaComplexMeasure : Measure ℂ)
  have hpi : iIndepFun (fun i (ω₁ : (Σ m : ℕ, Fin m) → ℂ) ↦ ω₁ i) P₁ :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hinj : Function.Injective (fun k : Fin n ↦ (⟨n, k⟩ : Σ m : ℕ, Fin m)) :=
    fun _ _ h ↦ by simpa using h
  have hrow : iIndepFun (fun k (ω₁ : (Σ m : ℕ, Fin m) → ℂ) ↦ ω₁ ⟨n, k⟩) P₁ :=
    hpi.precomp hinj
  rw [witnessProb_eq]
  change iIndepFun (fun k (ω : WitnessSpace) ↦ ω.1 ⟨n, k⟩)
    ((Measure.infinitePi fun _ : Σ m : ℕ, Fin m ↦ (twoDimGammaComplexMeasure : Measure ℂ)).prod
      (Measure.infinitePi fun _ : ℕ × ℕ × ℕ ↦ gammaMeasure 1 1))
  exact iIndepFun_comp_fst (fun k : Fin n ↦ measurable_pi_apply (⟨n, k⟩ : Σ m : ℕ, Fin m)) hrow

private lemma hasLaw_witnessZ₀ (n : ℕ) (k : Fin n) :
    HasLaw (witnessZ₀ n k) (twoDimGammaComplexMeasure : Measure ℂ) witnessProb := by
  let _ : IsProbabilityMeasure (twoDimGammaComplexMeasure : Measure ℂ) :=
    twoDimGammaComplexMeasure.prop
  let _ : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  rw [witnessProb_eq]
  change HasLaw (fun ω : WitnessSpace ↦ ω.1 ⟨n, k⟩) (twoDimGammaComplexMeasure : Measure ℂ)
    ((Measure.infinitePi fun _ : Σ m : ℕ, Fin m ↦ (twoDimGammaComplexMeasure : Measure ℂ)).prod
      (Measure.infinitePi fun _ : ℕ × ℕ × ℕ ↦ gammaMeasure 1 1))
  exact hasLaw_eval_infinitePi_comp_fst (⟨n, k⟩ : Σ m : ℕ, Fin m)

end WitnessProductSpace

section MainTheoremWitnesses

/-- **Concrete intended-domain joint non-vacuity witness for `usual_iterated_iid_tendsto_ae`**:
on `(WitnessSpace, witnessProb)` with `β = 2`, genuinely two-dimensional unbounded complex law
`twoDimGammaComplexMeasure`, and `witnessStepCount n = ⌊log₂ n⌋`, all joint hypotheses of
`usual_iterated_iid_tendsto_ae` hold simultaneously, yielding almost-sure weak convergence of
`usualIterMeasure` to `twoDimGammaComplexMeasure`. -/
theorem witness_usual_iterated_iid_tendsto_ae :
    ∀ᵐ ω ∂witnessProb, Tendsto (fun n : ℕ ↦
      usualIterMeasure (fun k ↦ witnessZ₀ (n + 2) k ω) (fun j k ↦ witnessUsualγ (n + 2) j k ω)
        (witnessStepCount (n + 2)) (witnessStepCount_lt (n + 2) (by omega)))
      atTop (𝓝 twoDimGammaComplexMeasure) := by
  let _ : IsProbabilityMeasure (twoDimGammaComplexMeasure : Measure ℂ) :=
    twoDimGammaComplexMeasure.prop
  let _ : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  let P₂ : Measure ((ℕ × ℕ × ℕ) → ℝ) := Measure.infinitePi fun _ ↦ gammaMeasure 1 1
  have hγ_meas : ∀ n (j : Fin (witnessStepCount n)) k, Measurable (witnessUsualγ n j.1 k) :=
    fun n j k ↦ by
      change Measurable ((fun f : (ℕ × ℕ × ℕ) → ℝ ↦ f (n, j.1, k.1)) ∘ Prod.snd)
      exact (measurable_pi_apply (n, j.1, k.1)).comp measurable_snd
  have h_indep : ∀ n, 2 ≤ n → IndepFun (fun ω k ↦ witnessZ₀ n k ω)
      (fun ω (jk : Σ j : Fin (witnessStepCount n), Fin (n - j.1)) ↦
        witnessUsualγ n jk.1.1 jk.2 ω)
      witnessProb := fun n _ ↦ by
    rw [witnessProb_eq]
    simpa only [witnessZ₀_eq, witnessUsualγ_eq] using indepFun_prod
      (measurable_pi_iff.mpr fun k : Fin n ↦ measurable_pi_apply (⟨n, k⟩ : Σ m : ℕ, Fin m))
      (measurable_pi_iff.mpr fun jk : Σ j : Fin (witnessStepCount n), Fin (n - j.1) ↦
        measurable_pi_apply (n, jk.1.1, jk.2.1))
  have hγ_ind : ∀ n, 2 ≤ n →
      iIndepFun (fun (jk : Σ j : Fin (witnessStepCount n), Fin (n - j.1)) ω ↦
        witnessUsualγ n jk.1.1 jk.2 ω) witnessProb := fun n _ ↦ by
    have hpi : iIndepFun (fun i (ω₂ : (ℕ × ℕ × ℕ) → ℝ) ↦ ω₂ i) P₂ :=
      iIndepFun_infinitePi fun _ ↦ measurable_id
    have hinj : Function.Injective
        (fun jk : Σ j : Fin (witnessStepCount n), Fin (n - j.1) ↦ (n, jk.1.1, jk.2.1)) := by
      rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h
      simp only [Prod.mk.injEq, true_and] at h
      have hj : j₁ = j₂ := Fin.ext h.1
      subst hj
      exact congrArg (Sigma.mk j₁) (Fin.ext h.2)
    have hrow : iIndepFun (fun (jk : Σ j : Fin (witnessStepCount n), Fin (n - j.1))
        (ω₂ : (ℕ × ℕ × ℕ) → ℝ) ↦ ω₂ (n, jk.1.1, jk.2.1)) P₂ := hpi.precomp hinj
    rw [witnessProb_eq]
    simpa only [witnessUsualγ_eq] using iIndepFun_comp_snd
      (fun jk : Σ j : Fin (witnessStepCount n), Fin (n - j.1) ↦
        measurable_pi_apply (n, jk.1.1, jk.2.1)) hrow
  have hγ_law : ∀ n, 2 ≤ n → ∀ (j : Fin (witnessStepCount n)) k,
      HasLaw (witnessUsualγ n j.1 k) (gammaMeasure ((2 : ℝ) / 2) 1) witnessProb := by
    intro n _ j k
    rw [show (2 : ℝ) / 2 = 1 by norm_num, witnessProb_eq]
    change HasLaw (fun ω : WitnessSpace ↦ ω.2 (n, j.1, k.1)) (gammaMeasure 1 1)
      ((Measure.infinitePi fun _ : Σ m : ℕ, Fin m ↦ (twoDimGammaComplexMeasure : Measure ℂ)).prod
        (Measure.infinitePi fun _ : ℕ × ℕ × ℕ ↦ gammaMeasure 1 1))
    exact hasLaw_eval_infinitePi_comp_snd (n, j.1, k.1)
  exact usual_iterated_iid_tendsto_ae (by norm_num : (0 : ℝ) < 2) twoDimGammaComplexMeasure
    hasPolyTail_twoDimGammaComplexMeasure witnessStepCount witnessStepCount_lt
    witnessStepCount_rate witnessZ₀ measurable_witnessZ₀ (fun n _ ↦ iIndepFun_witnessZ₀ n)
    (fun n _ ↦ hasLaw_witnessZ₀ n) witnessUsualγ hγ_meas h_indep hγ_ind hγ_law

/-- **Concrete intended-domain joint non-vacuity witness for
`circular_iterated_iid_tendsto_ae`**: on `(WitnessSpace, witnessProb)` with `β = 2`,
`twoDimGammaComplexMeasure`, and `witnessStepCount n = ⌊log₂ n⌋`, all joint hypotheses of
`circular_iterated_iid_tendsto_ae` hold simultaneously, yielding almost-sure weak convergence of
`circularIterMeasure` to `twoDimGammaComplexMeasure`. -/
theorem witness_circular_iterated_iid_tendsto_ae :
    ∀ᵐ ω ∂witnessProb, Tendsto (fun n : ℕ ↦
      circularIterMeasure (fun k ↦ witnessZ₀ (n + 2) k ω)
        (fun j k ↦ witnessCircularγ (n + 2) j k ω) (witnessStepCount (n + 2)))
      atTop (𝓝 twoDimGammaComplexMeasure) := by
  let _ : IsProbabilityMeasure (twoDimGammaComplexMeasure : Measure ℂ) :=
    twoDimGammaComplexMeasure.prop
  let _ : IsProbabilityMeasure (gammaMeasure 1 1) :=
    isProbabilityMeasure_gammaMeasure one_pos one_pos
  let P₂ : Measure ((ℕ × ℕ × ℕ) → ℝ) := Measure.infinitePi fun _ ↦ gammaMeasure 1 1
  have hγ_meas : ∀ n (j : Fin (witnessStepCount n)) k, Measurable (witnessCircularγ n j.1 k) :=
    fun n j k ↦ by
      change Measurable ((fun f : (ℕ × ℕ × ℕ) → ℝ ↦ f (n, j.1, k.1)) ∘ Prod.snd)
      exact (measurable_pi_apply (n, j.1, k.1)).comp measurable_snd
  have h_indep : ∀ n, 2 ≤ n → IndepFun (fun ω k ↦ witnessZ₀ n k ω)
      (fun ω (jk : Fin (witnessStepCount n) × Fin n) ↦ witnessCircularγ n jk.1.1 jk.2 ω)
      witnessProb := fun n _ ↦ by
    rw [witnessProb_eq]
    simpa only [witnessZ₀_eq, witnessCircularγ_eq] using indepFun_prod
      (measurable_pi_iff.mpr fun k : Fin n ↦ measurable_pi_apply (⟨n, k⟩ : Σ m : ℕ, Fin m))
      (measurable_pi_iff.mpr fun jk : Fin (witnessStepCount n) × Fin n ↦
        measurable_pi_apply (n, jk.1.1, jk.2.1))
  have hγ_ind : ∀ n, 2 ≤ n →
      iIndepFun (fun (jk : Fin (witnessStepCount n) × Fin n) ω ↦
        witnessCircularγ n jk.1.1 jk.2 ω) witnessProb := fun n _ ↦ by
    have hpi : iIndepFun (fun i (ω₂ : (ℕ × ℕ × ℕ) → ℝ) ↦ ω₂ i) P₂ :=
      iIndepFun_infinitePi fun _ ↦ measurable_id
    have hinj : Function.Injective
        (fun jk : Fin (witnessStepCount n) × Fin n ↦ (n, jk.1.1, jk.2.1)) := by
      rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h
      simp only [Prod.mk.injEq, true_and] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
    have hrow : iIndepFun (fun (jk : Fin (witnessStepCount n) × Fin n)
        (ω₂ : (ℕ × ℕ × ℕ) → ℝ) ↦ ω₂ (n, jk.1.1, jk.2.1)) P₂ := hpi.precomp hinj
    rw [witnessProb_eq]
    simpa only [witnessCircularγ_eq] using iIndepFun_comp_snd
      (fun jk : Fin (witnessStepCount n) × Fin n ↦ measurable_pi_apply (n, jk.1.1, jk.2.1)) hrow
  have hγ_law : ∀ n, 2 ≤ n → ∀ (j : Fin (witnessStepCount n)) k,
      HasLaw (witnessCircularγ n j.1 k) (gammaMeasure ((2 : ℝ) / 2) 1) witnessProb := by
    intro n _ j k
    rw [show (2 : ℝ) / 2 = 1 by norm_num, witnessProb_eq]
    change HasLaw (fun ω : WitnessSpace ↦ ω.2 (n, j.1, k.1)) (gammaMeasure 1 1)
      ((Measure.infinitePi fun _ : Σ m : ℕ, Fin m ↦ (twoDimGammaComplexMeasure : Measure ℂ)).prod
        (Measure.infinitePi fun _ : ℕ × ℕ × ℕ ↦ gammaMeasure 1 1))
    exact hasLaw_eval_infinitePi_comp_snd (n, j.1, k.1)
  exact circular_iterated_iid_tendsto_ae (by norm_num : (0 : ℝ) < 2) twoDimGammaComplexMeasure
    hasPolyTail_twoDimGammaComplexMeasure witnessStepCount witnessStepCount_rate witnessZ₀
    measurable_witnessZ₀ (fun n _ ↦ iIndepFun_witnessZ₀ n) (fun n _ ↦ hasLaw_witnessZ₀ n)
    witnessCircularγ hγ_meas h_indep hγ_ind hγ_law

end MainTheoremWitnesses

end Papers.arxiv_2404_12472
