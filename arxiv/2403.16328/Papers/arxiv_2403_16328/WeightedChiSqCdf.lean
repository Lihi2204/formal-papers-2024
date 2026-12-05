module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Chowdhury, Subhajit Dutta, Marc G.
   Genton, "Uniform-over-dimension convergence with application to location tests for
   high-dimensional data", arXiv:2403.16328, https://arxiv.org/abs/2403.16328. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Probability.CDF
public import Papers.arxiv_2403_16328.Basic
public import Papers.arxiv_2403_16328.EigenWeights
public import Papers.arxiv_2403_16328.Tightness
public import TauCeti.Probability.Distributions.ChiSquared.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Anti-Concentration, Critical Values, and Uniform Tail Convergence for Weighted Chi-Squared Laws

This module establishes interval anti-concentration, cumulative distribution function continuity,
exact level-`α` upper critical values, uniform critical-value bounds, and uniform-over-dimension
tail probability convergence for weighted `χ²₁` laws under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_16328.chiSquaredMeasure_Icc_le`,
  `Papers.arxiv_2403_16328.chiSquaredMeasure_Ioo_le`,
  `Papers.arxiv_2403_16328.weightedChiSqLaw_Icc_le`,
  `Papers.arxiv_2403_16328.exists_pos_weightedChiSqLaw_Icc_lt`: interval anti-concentration for
  `χ²₁` and `weightedChiSqLaw`, plus uniform anti-concentration under `IsUniformEigenvalueTail`.
* `Papers.arxiv_2403_16328.continuous_cdf_weightedChiSqLaw`: continuity of the cumulative
  distribution function of `weightedChiSqLaw w` whenever at least one weight is strictly positive.
* `Papers.arxiv_2403_16328.weightedChiSqCriticalValue`,
  `Papers.arxiv_2403_16328.weightedChiSqLaw_Ioi_criticalValue`,
  `Papers.arxiv_2403_16328.exists_weightedChiSqCriticalValue_le`: exact level-`α` upper quantile
  of `weightedChiSqLaw w`, exact tail-probability attainment, nonnegativity, and uniform upper
  bounds under `IsUniformEigenvalueTail`.
* `Papers.arxiv_2403_16328.tendsto_sup_abs_tail_sub_of_tendstoUniformlyInDistribution`,
  `Papers.arxiv_2403_16328.tendsto_sup_abs_tail_criticalValue_eq_alpha`: uniform-over-`ι`
  convergence of upper tail probabilities along any bounded threshold family, and exact asymptotic
  size `α` at `weightedChiSqCriticalValue`.

## Source correspondence

Supports Theorem (`\label{thm:2}`(a) and `\label{thm:2}`(b)) of `arXiv:2403.16328` under standard
Lean axioms.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set BoundedContinuousFunction Metric
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2403_16328

/-! ### 1. Anti-Concentration and CDF Continuity for Weighted Chi-Squared Laws -/

section AntiConcentration

private instance isProbabilityMeasure_chiSquaredOne :
    IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) :=
  TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one

private lemma sqrt_max_zero_sub_le {a b : ℝ} (hab : a ≤ b) :
    √(max b 0) - √(max a 0) ≤ √(b - a) := by
  let u := max a 0
  let v := max b 0
  have hu0 : 0 ≤ u := le_max_right a 0
  have huv : u ≤ v := max_le_max_right 0 hab
  have hsub_nn : 0 ≤ √v - √u := sub_nonneg.mpr (Real.sqrt_le_sqrt huv)
  have hv_sub_u : v - u ≤ b - a := by
    rcases le_total b 0 with hb | hb <;> rcases le_total a 0 with ha | ha
    · simp [u, v, max_eq_right hb, max_eq_right ha]; linarith
    · simp [u, v, max_eq_right hb, max_eq_left ha]; linarith
    · simp [u, v, max_eq_left hb, max_eq_right ha]; linarith
    · simp [u, v, max_eq_left hb, max_eq_left ha]
  have hsq : (√v - √u) ^ 2 ≤ b - a := calc
    (√v - √u) ^ 2 ≤ (√v - √u) * (√v + √u) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg u]) hsub_nn
    _ = √v ^ 2 - √u ^ 2 := by ring
    _ = v - u := by rw [Real.sq_sqrt (hu0.trans huv), Real.sq_sqrt hu0]
    _ ≤ b - a := hv_sub_u
  calc √v - √u = √((√v - √u) ^ 2) := (Real.sqrt_sq hsub_nn).symm
    _ ≤ √(b - a) := Real.sqrt_le_sqrt hsq

private lemma gaussianPDF_zero_one_le_one (x : ℝ) : gaussianPDF 0 1 x ≤ 1 := by
  rw [gaussianPDF_def, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [gaussianPDFReal_def]
  dsimp only
  rw [NNReal.coe_one, mul_one, mul_one]
  have hsqrt : 1 ≤ √(2 * Real.pi) :=
    Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
  have hinv : (√(2 * Real.pi))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hsqrt
  have hexp : Real.exp (-(x - 0) ^ 2 / 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      zero_le_two)
  exact (mul_le_mul hinv hexp (Real.exp_nonneg _) zero_le_one).trans_eq (one_mul 1)

private lemma gaussianReal_zero_one_Icc_le (r s : ℝ) :
    (gaussianReal 0 1) (Icc r s) ≤ ENNReal.ofReal (s - r) := by
  rw [gaussianReal_apply 0 one_ne_zero (Icc r s)]
  calc ∫⁻ x in Icc r s, gaussianPDF 0 1 x
    _ ≤ ∫⁻ _x in Icc r s, (1 : ℝ≥0∞) := lintegral_mono fun x ↦ gaussianPDF_zero_one_le_one x
    _ = volume (Icc r s) := setLIntegral_one (Icc r s)
    _ = ENNReal.ofReal (s - r) := Real.volume_Icc

private lemma chiSquaredMeasure_one_Icc_le_ennreal {a b : ℝ} (hab : a ≤ b) :
    TauCeti.Probability.chiSquaredMeasure 1 (Icc a b) ≤ ENNReal.ofReal (2 * √(b - a)) := by
  rw [← TauCeti.Probability.gaussianReal_map_sq,
    Measure.map_apply (by fun_prop) measurableSet_Icc]
  let u := √(max a 0)
  let v := √(max b 0)
  have hsub : (fun x : ℝ ↦ x ^ 2) ⁻¹' Icc a b ⊆ Icc (-v) (-u) ∪ Icc u v := fun x hx ↦ by
    simp only [mem_preimage, mem_Icc] at hx
    have hlow : u ≤ |x| := by
      simpa only [u, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (max_le hx.1 (sq_nonneg x))
    have hhigh : |x| ≤ v := by
      simpa only [v, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt (hx.2.trans (le_max_left b 0))
    rcases le_or_gt 0 x with hx0 | hx0
    · rw [abs_of_nonneg hx0] at hlow hhigh
      exact Or.inr ⟨hlow, hhigh⟩
    · rw [abs_of_neg hx0] at hlow hhigh
      exact Or.inl ⟨by linarith, by linarith⟩
  have hlen : v - u ≤ √(b - a) := sqrt_max_zero_sub_le hab
  calc (gaussianReal 0 1) ((fun x : ℝ ↦ x ^ 2) ⁻¹' Icc a b)
    _ ≤ (gaussianReal 0 1) (Icc (-v) (-u) ∪ Icc u v) := measure_mono hsub
    _ ≤ (gaussianReal 0 1) (Icc (-v) (-u)) + (gaussianReal 0 1) (Icc u v) :=
      measure_union_le _ _
    _ ≤ ENNReal.ofReal (-u - -v) + ENNReal.ofReal (v - u) :=
      add_le_add (gaussianReal_zero_one_Icc_le (-v) (-u)) (gaussianReal_zero_one_Icc_le u v)
    _ ≤ ENNReal.ofReal (√(b - a)) + ENNReal.ofReal (√(b - a)) := by
      rw [show -u - -v = v - u by ring]
      exact add_le_add (ENNReal.ofReal_le_ofReal hlen) (ENNReal.ofReal_le_ofReal hlen)
    _ = ENNReal.ofReal (2 * √(b - a)) := by
      rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), two_mul]

/-- Anti-concentration of `chiSquaredMeasure 1` on any closed interval `[a, b]`. -/
theorem chiSquaredMeasure_Icc_le (a b : ℝ) (hab : a ≤ b) :
    (TauCeti.Probability.chiSquaredMeasure 1).real (Icc a b) ≤ 2 * √(b - a) := by
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (chiSquaredMeasure_one_Icc_le_ennreal hab)
  rwa [ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at h

/-- Anti-concentration of `chiSquaredMeasure 1` on any open interval `(a, b)`. -/
theorem chiSquaredMeasure_Ioo_le (a b : ℝ) (hab : a ≤ b) :
    (TauCeti.Probability.chiSquaredMeasure 1).real (Ioo a b) ≤ 2 * √(b - a) :=
  (measureReal_mono Ioo_subset_Icc_self).trans (chiSquaredMeasure_Icc_le a b hab)

/-- Conditioning anti-concentration bound for `weightedChiSqLaw w` whenever some coordinate
weight satisfies `0 < c ≤ w k₀`. -/
theorem weightedChiSqLaw_Icc_le {m : ℕ} {w : Fin m → ℝ} {c : ℝ} (hc : 0 < c)
    {k₀ : Fin m} (hk₀ : c ≤ w k₀) (a b : ℝ) (hab : a ≤ b) :
    (weightedChiSqLaw w).real (Icc a b) ≤ 2 * √((b - a) / c) := by
  classical
  let S : (Fin m → ℝ) → ℝ := fun W ↦ ∑ k : Fin m, w k * W k
  have hS_meas : Measurable S := by fun_prop
  let g : (Fin m → ℝ) → ℝ≥0∞ := fun W ↦ (Icc a b).indicator 1 (S W)
  have hg_meas : Measurable g := (measurable_const.indicator measurableSet_Icc).comp hS_meas
  have hwk_pos : 0 < w k₀ := hc.trans_le hk₀
  have hmap_eq : weightedChiSqLaw w (Icc a b) =
      ∫⁻ W, g W ∂Measure.pi (fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1) := by
    rw [weightedChiSqLaw_def, Measure.map_apply hS_meas measurableSet_Icc,
      ← lintegral_indicator_one (measurableSet_Icc.preimage hS_meas)]
    exact lintegral_congr fun W ↦ by simp [g, S, Set.indicator_apply]
  have hcond := (TauCeti.lintegral_pi_update
    (fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1) hg_meas k₀).symm
  have hinner_le : ∀ W : Fin m → ℝ,
      (∫⁻ y, g (Function.update W k₀ y) ∂TauCeti.Probability.chiSquaredMeasure 1) ≤
        ENNReal.ofReal (2 * √((b - a) / c)) := by
    intro W
    let R : ℝ := ∑ k ∈ Finset.univ.erase k₀, w k * W k
    have hupd : ∀ y : ℝ, S (Function.update W k₀ y) = w k₀ * y + R := fun y ↦ by
      dsimp only [S, R]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    have hg_eq : (fun y : ℝ ↦ g (Function.update W k₀ y)) =
        (Icc ((a - R) / w k₀) ((b - R) / w k₀)).indicator 1 := by
      ext y
      have hiff : w k₀ * y + R ∈ Icc a b ↔ y ∈ Icc ((a - R) / w k₀) ((b - R) / w k₀) :=
        ⟨fun h ↦ ⟨(div_le_iff₀ hwk_pos).mpr (by linarith [h.1]),
            (le_div_iff₀ hwk_pos).mpr (by linarith [h.2])⟩,
          fun h ↦ ⟨by linarith [(div_le_iff₀ hwk_pos).mp h.1],
            by linarith [(le_div_iff₀ hwk_pos).mp h.2]⟩⟩
      simp only [g, hupd y, Set.indicator_apply, Pi.one_apply, hiff]
    have hab_div : (a - R) / w k₀ ≤ (b - R) / w k₀ :=
      div_le_div_of_nonneg_right (by linarith) hwk_pos.le
    have hdiff_eq : (b - R) / w k₀ - (a - R) / w k₀ = (b - a) / w k₀ := by ring
    have hdiv_le : (b - a) / w k₀ ≤ (b - a) / c :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hab) hc hk₀
    rw [hg_eq, lintegral_indicator_one measurableSet_Icc]
    exact (chiSquaredMeasure_one_Icc_le_ennreal hab_div).trans
      (ENNReal.ofReal_le_ofReal (by rw [hdiff_eq]; gcongr))
  have hbound : weightedChiSqLaw w (Icc a b) ≤ ENNReal.ofReal (2 * √((b - a) / c)) := by
    rw [hmap_eq, hcond]
    calc ∫⁻ W, ∫⁻ y, g (Function.update W k₀ y) ∂TauCeti.Probability.chiSquaredMeasure 1
          ∂Measure.pi (fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1)
      _ ≤ ∫⁻ _W, ENNReal.ofReal (2 * √((b - a) / c))
          ∂Measure.pi (fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1) :=
        lintegral_mono hinner_le
      _ = ENNReal.ofReal (2 * √((b - a) / c)) := by simp
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  rwa [ENNReal.toReal_ofReal (mul_nonneg zero_le_two (Real.sqrt_nonneg _)),
    ← measureReal_def] at hreal

/-- Symmetric window anti-concentration bound `[x - η, x + η]` for `weightedChiSqLaw w`. -/
theorem weightedChiSqLaw_Icc_sub_add_le {m : ℕ} {w : Fin m → ℝ} {c : ℝ} (hc : 0 < c)
    {k₀ : Fin m} (hk₀ : c ≤ w k₀) (x : ℝ) {η : ℝ} (hη : 0 ≤ η) :
    (weightedChiSqLaw w).real (Icc (x - η) (x + η)) ≤ 2 * √(2 * η / c) := by
  simpa [show (x + η) - (x - η) = 2 * η by ring] using
    weightedChiSqLaw_Icc_le hc hk₀ (x - η) (x + η) (by linarith)

/-- Continuity of the cumulative distribution function `ProbabilityTheory.cdf (weightedChiSqLaw w)`
whenever at least one coordinate weight is strictly positive. -/
theorem continuous_cdf_weightedChiSqLaw {m : ℕ} {w : Fin m → ℝ} (hw_pos : ∃ k, 0 < w k) :
    Continuous (ProbabilityTheory.cdf (weightedChiSqLaw w)) := by
  obtain ⟨k₀, hk₀⟩ := hw_pos
  refine UniformContinuous.continuous (Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_)
  let η : ℝ := w k₀ * (ε / 4) ^ 2 / 2
  have hη_pos : 0 < η := by positivity
  refine ⟨η, hη_pos, fun x y hxy ↦ ?_⟩
  rw [Real.dist_eq] at hxy ⊢
  let F := ProbabilityTheory.cdf (weightedChiSqLaw w)
  have hmono : Monotone F := ProbabilityTheory.monotone_cdf (weightedChiSqLaw w)
  let δ := |x - y|
  have hδ_nn : 0 ≤ δ := abs_nonneg _
  have hδ_lt : δ < η := hxy
  have hFx : F (y - δ) ≤ F x ∧ F x ≤ F (y + δ) :=
    ⟨hmono (by linarith [neg_abs_le (x - y)]), hmono (by linarith [le_abs_self (x - y)])⟩
  have hFy : F (y - δ) ≤ F y ∧ F y ≤ F (y + δ) :=
    ⟨hmono (by linarith), hmono (by linarith)⟩
  have habs_le : |F x - F y| ≤ F (y + δ) - F (y - δ) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hdiff_le : F (y + δ) - F (y - δ) ≤ (weightedChiSqLaw w).real (Icc (y - δ) (y + δ)) := by
    simp only [F, ProbabilityTheory.cdf_eq_real]
    rw [← measureReal_sdiff (Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic]
    exact measureReal_mono fun z hz ↦ ⟨le_of_not_ge hz.2, hz.1⟩
  have h2δ : 2 * δ / w k₀ ≤ (ε / 4) ^ 2 := by
    have hmul : 2 * δ ≤ 2 * η := by linarith
    calc 2 * δ / w k₀ ≤ 2 * η / w k₀ := div_le_div_of_nonneg_right hmul hk₀.le
      _ = (ε / 4) ^ 2 := by dsimp only [η]; field_simp [hk₀.ne']
  have hsqrt_le : 2 * √(2 * δ / w k₀) ≤ ε / 2 := by
    calc 2 * √(2 * δ / w k₀) ≤ 2 * √((ε / 4) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2δ) zero_le_two
      _ = ε / 2 := by rw [Real.sqrt_sq (by positivity)]; ring
  exact ((habs_le.trans hdiff_le).trans
    (weightedChiSqLaw_Icc_sub_add_le hk₀ le_rfl y hδ_nn)).trans_lt
    (hsqrt_le.trans_lt (half_lt_self hε))

/-- Uniform interval anti-concentration for `weightedChiSqLaw (normalizedWeights (δ p))` across all
`p : ι` under `IsUniformEigenvalueTail`. -/
theorem exists_pos_weightedChiSqLaw_Icc_lt {ι : Type*} {d : ι → ℕ}
    {δ : (p : ι) → Fin (d p) → ℝ} (hδ : ∀ p k, 0 ≤ δ p k)
    (hpos : ∀ p, 0 < ∑ j : Fin (d p), (δ p j) ^ 2) (htail : IsUniformEigenvalueTail d δ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (p : ι) (x : ℝ),
      (weightedChiSqLaw (normalizedWeights (δ p))).real (Icc (x - η) (x + η)) < ε := by
  obtain ⟨c, hc_pos, hcoord⟩ := htail.exists_pos_le_normalizedWeights hδ hpos
  let η : ℝ := c * (ε / 4) ^ 2 / 2
  refine ⟨η, by positivity, fun p x ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := hcoord p
  have hbound := weightedChiSqLaw_Icc_sub_add_le hc_pos hk₀ x (by positivity : 0 ≤ η)
  have heq : 2 * √(2 * η / c) = ε / 2 := by
    have hdiv : 2 * η / c = (ε / 4) ^ 2 := by dsimp only [η]; field_simp [hc_pos.ne']
    rw [hdiv, Real.sqrt_sq (by positivity)]; ring
  exact hbound.trans_lt (heq.trans_lt (half_lt_self hε))

end AntiConcentration

/-! ### 2. Exact Level-`α` Critical Values and Uniform Upper Bounds -/

section CriticalValues

/-- Upper level-`α` critical value `inf {q : ℝ | P(W > q) ≤ α}` of `weightedChiSqLaw w`. -/
def weightedChiSqCriticalValue {m : ℕ} (w : Fin m → ℝ) (α : ℝ) : ℝ :=
  sInf {q : ℝ | (weightedChiSqLaw w).real (Ioi q) ≤ α}

/-- Definitional unfolding of `weightedChiSqCriticalValue`. -/
theorem weightedChiSqCriticalValue_def {m : ℕ} (w : Fin m → ℝ) (α : ℝ) :
    weightedChiSqCriticalValue w α = sInf {q : ℝ | (weightedChiSqLaw w).real (Ioi q) ≤ α} := by
  rfl

private lemma measureReal_Ioi_eq_one_sub_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (q : ℝ) :
    μ.real (Ioi q) = 1 - ProbabilityTheory.cdf μ q := by
  rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic, ProbabilityTheory.cdf_eq_real]

private lemma nonempty_tail_le {m : ℕ} (w : Fin m → ℝ) {α : ℝ} (hα0 : 0 < α) :
    {q : ℝ | (weightedChiSqLaw w).real (Ioi q) ≤ α}.Nonempty := by
  have htend : Tendsto (fun q : ℝ ↦ 1 - ProbabilityTheory.cdf (weightedChiSqLaw w) q) atTop
      (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (ProbabilityTheory.tendsto_cdf_atTop (weightedChiSqLaw w))
  obtain ⟨q, hq⟩ := (htend.eventually (Iio_mem_nhds hα0)).exists
  exact ⟨q, by rw [mem_ofPred_eq, measureReal_Ioi_eq_one_sub_cdf]; exact hq.le⟩

private lemma bddBelow_tail_le {m : ℕ} (w : Fin m → ℝ) {α : ℝ} (hα1 : α < 1) :
    BddBelow {q : ℝ | (weightedChiSqLaw w).real (Ioi q) ≤ α} := by
  have htend : Tendsto (fun q : ℝ ↦ 1 - ProbabilityTheory.cdf (weightedChiSqLaw w) q) atBot
      (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (ProbabilityTheory.tendsto_cdf_atBot (weightedChiSqLaw w))
  obtain ⟨q₀, hq₀⟩ := eventually_atBot.mp (htend.eventually (Ioi_mem_nhds hα1))
  refine ⟨q₀, fun q hq ↦ ?_⟩
  by_contra hlt
  have hgt : α < 1 - ProbabilityTheory.cdf (weightedChiSqLaw w) q := hq₀ q (le_of_not_ge hlt)
  rw [mem_ofPred_eq, measureReal_Ioi_eq_one_sub_cdf] at hq
  linarith

/-- For nonnegative weights `w`, `weightedChiSqLaw w` assigns full probability `1` to `(q, ∞)`
whenever `q < 0`. -/
theorem weightedChiSqLaw_real_Ioi_of_neg {m : ℕ} {w : Fin m → ℝ} (hw_nn : ∀ k, 0 ≤ w k)
    {q : ℝ} (hq : q < 0) : (weightedChiSqLaw w).real (Ioi q) = 1 := by
  let Pμ := Measure.pi fun _ : Fin m ↦ TauCeti.Probability.chiSquaredMeasure 1
  let S : (Fin m → ℝ) → ℝ := fun W ↦ ∑ k : Fin m, w k * W k
  have hS_meas : Measurable S := by fun_prop
  have hae : ∀ᵐ W ∂Pμ, ∀ k : Fin m, 0 ≤ W k :=
    ae_all_iff.mpr fun k ↦ (measurePreserving_eval _ k).quasiMeasurePreserving.ae
      (TauCeti.Probability.ae_nonneg_chiSquaredMeasure 1)
  have hae_sum : ∀ᵐ W ∂Pμ, W ∈ S ⁻¹' Ioi q := by
    filter_upwards [hae] with W hW
    simp only [S, mem_preimage, mem_Ioi]
    exact hq.trans_le (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hw_nn k) (hW k))
  have hmeas_univ : Pμ (S ⁻¹' Ioi q) = 1 := by
    rw [← prob_compl_eq_zero_iff (measurableSet_Ioi.preimage hS_meas)]
    exact measure_mono_null (fun _ h ↦ h) (ae_iff.mp hae_sum)
  rw [weightedChiSqLaw_def, measureReal_def, Measure.map_apply hS_meas measurableSet_Ioi,
    hmeas_univ, ENNReal.toReal_one]

/-- Nonnegativity of `weightedChiSqCriticalValue w α` for nonnegative weights and `0 < α < 1`. -/
theorem weightedChiSqCriticalValue_nonneg {m : ℕ} {w : Fin m → ℝ} (hw_nn : ∀ k, 0 ≤ w k)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) : 0 ≤ weightedChiSqCriticalValue w α := by
  rw [weightedChiSqCriticalValue_def]
  refine le_csInf (nonempty_tail_le w hα0) fun q hq ↦ ?_
  by_contra hneg
  rw [not_le] at hneg
  have h1 := weightedChiSqLaw_real_Ioi_of_neg hw_nn hneg
  rw [mem_ofPred_eq, h1] at hq
  linarith

/-- Exact level-`α` attainment
`(weightedChiSqLaw w).real (Ioi (weightedChiSqCriticalValue w α)) = α` whenever `0 < α < 1` and at
least one weight is strictly positive. -/
theorem weightedChiSqLaw_Ioi_criticalValue {m : ℕ} {w : Fin m → ℝ}
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hw_pos : ∃ k, 0 < w k) :
    (weightedChiSqLaw w).real (Ioi (weightedChiSqCriticalValue w α)) = α := by
  let g : ℝ → ℝ := fun q ↦ (weightedChiSqLaw w).real (Ioi q)
  have hg_cont : Continuous g := by
    rw [show g = fun q ↦ 1 - ProbabilityTheory.cdf (weightedChiSqLaw w) q from
      funext (measureReal_Ioi_eq_one_sub_cdf _)]
    exact continuous_const.sub (continuous_cdf_weightedChiSqLaw hw_pos)
  let S : Set ℝ := {q : ℝ | g q ≤ α}
  have hSne : S.Nonempty := nonempty_tail_le w hα0
  have hSbdd : BddBelow S := bddBelow_tail_le w hα1
  change g (sInf S) = α
  have hle : g (sInf S) ≤ α := by
    by_contra hgt
    rw [not_le] at hgt
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_lt continuous_const hg_cont).mem_nhds hgt)
    obtain ⟨q, hqS, hq_lt⟩ := exists_lt_of_csInf_lt hSne (by linarith : sInf S < sInf S + δ)
    have hq_ge : sInf S ≤ q := csInf_le hSbdd hqS
    have hdist : dist q (sInf S) < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hq_ge)]; linarith
    exact not_lt_of_ge hqS (hball hdist)
  have hge : α ≤ g (sInf S) := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_lt hg_cont continuous_const).mem_nhds hlt)
    have hmem : sInf S - δ / 2 ∈ S := by
      refine (hball ?_).le
      rw [mem_ball, Real.dist_eq, show (sInf S - δ / 2) - sInf S = -(δ / 2) by ring, abs_neg,
        abs_of_pos (half_pos hδ_pos)]
      exact half_lt_self hδ_pos
    have hcs := csInf_le hSbdd hmem
    linarith
  exact le_antisymm hle hge

/-- Uniform nonnegativity and upper bound on
`weightedChiSqCriticalValue (normalizedWeights (δ p)) α` across all `p : ι` under
`IsUniformEigenvalueTail`. -/
theorem exists_weightedChiSqCriticalValue_le {ι : Type*} {d : ι → ℕ}
    {δ : (p : ι) → Fin (d p) → ℝ} (hδ : ∀ p k, 0 ≤ δ p k)
    (hpos : ∀ p, 0 < ∑ j : Fin (d p), (δ p j) ^ 2) (htail : IsUniformEigenvalueTail d δ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ B_q : ℝ, 0 ≤ B_q ∧ ∀ p : ι,
      0 ≤ weightedChiSqCriticalValue (normalizedWeights (δ p)) α ∧
        weightedChiSqCriticalValue (normalizedWeights (δ p)) α ≤ B_q := by
  have htight := isTightFamilyMeasures_weightedChiSqLaw_of_isUniformEigenvalueTail hδ hpos htail
  rw [isTightFamilyMeasures_def] at htight
  obtain ⟨K, hK_comp, hK_prob⟩ := htight α hα0
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hK_comp.isBounded
  let B_q : ℝ := max R 0
  have hBq_nn : 0 ≤ B_q := le_max_right R 0
  refine ⟨B_q, hBq_nn, fun p ↦ ⟨weightedChiSqCriticalValue_nonneg
    (normalizedWeights_nonneg (hδ p)) hα0 hα1, ?_⟩⟩
  rw [weightedChiSqCriticalValue_def]
  refine csInf_le (bddBelow_tail_le _ hα1) ?_
  rw [mem_ofPred_eq]
  have hsub : Ioi B_q ⊆ Kᶜ := fun x hx hxK ↦ by
    have hxR : |x| ≤ R := by simpa [Real.norm_eq_abs] using hR x hxK
    have hxB : x ≤ B_q := (le_abs_self x).trans (hxR.trans (le_max_left R 0))
    exact not_lt_of_ge hxB hx
  have hcompl : (weightedChiSqLaw (normalizedWeights (δ p))).real Kᶜ < α := by
    rw [probReal_compl_eq_one_sub hK_comp.isClosed.measurableSet]
    linarith [hK_prob p]
  exact (measureReal_mono hsub).trans hcompl.le

end CriticalValues

/-! ### 3. Uniform-over-Dimension Tail Probability Convergence -/

section UniformTailConvergence

private def rampIoiBCF (a η : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x ↦ max 0 (min 1 ((x - a) / η)), by fun_prop⟩ 1 fun x y ↦ by
      change dist (max 0 (min 1 ((x - a) / η))) (max 0 (min 1 ((y - a) / η))) ≤ 1
      rw [Real.dist_eq]
      have hx0 : 0 ≤ max 0 (min 1 ((x - a) / η)) := le_max_left _ _
      have hx1 : max 0 (min 1 ((x - a) / η)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have hy0 : 0 ≤ max 0 (min 1 ((y - a) / η)) := le_max_left _ _
      have hy1 : max 0 (min 1 ((y - a) / η)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma rampIoiBCF_apply (a η x : ℝ) :
    rampIoiBCF a η x = max 0 (min 1 ((x - a) / η)) := rfl

private lemma rampIoiBCF_le_indicator {a η t : ℝ} (hη : 0 < η) (hta : t ≤ a) (x : ℝ) :
    rampIoiBCF a η x ≤ (Ioi t).indicator (1 : ℝ → ℝ) x := by
  rw [rampIoiBCF_apply]
  by_cases hx : x ∈ Ioi t
  · rw [indicator_of_mem hx, Pi.one_apply]
    exact max_le zero_le_one (min_le_left _ _)
  · rw [indicator_of_notMem hx]
    have hxa : x - a ≤ 0 := by simp only [mem_Ioi, not_lt] at hx; linarith
    have hdiv : (x - a) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg hxa hη.le
    exact max_le le_rfl ((min_le_right _ _).trans hdiv)

private lemma indicator_le_rampIoiBCF {b η t : ℝ} (hη : 0 < η) (hbt : b + η ≤ t) (x : ℝ) :
    (Ioi t).indicator (1 : ℝ → ℝ) x ≤ rampIoiBCF b η x := by
  rw [rampIoiBCF_apply]
  by_cases hx : x ∈ Ioi t
  · rw [indicator_of_mem hx, Pi.one_apply]
    have hge1 : 1 ≤ (x - b) / η := (le_div_iff₀ hη).mpr (by simp only [mem_Ioi] at hx; linarith)
    exact (le_min le_rfl hge1).trans (le_max_right _ _)
  · rw [indicator_of_notMem hx]
    exact le_max_left _ _

private lemma rampIoiBCF_sub_le_indicator {b a η : ℝ} (hη : 0 < η) (x : ℝ) :
    rampIoiBCF b η x - rampIoiBCF a η x ≤
      (Icc b (a + η)).indicator (1 : ℝ → ℝ) x := by
  rw [rampIoiBCF_apply, rampIoiBCF_apply]
  by_cases hx : x ∈ Icc b (a + η)
  · rw [indicator_of_mem hx, Pi.one_apply]
    have hb1 : max 0 (min 1 ((x - b) / η)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have ha0 : 0 ≤ max 0 (min 1 ((x - a) / η)) := le_max_left _ _
    linarith
  · rw [indicator_of_notMem hx]
    simp only [mem_Icc, not_and_or, not_le] at hx
    rcases hx with hlt | hgt
    · have hxb : (x - b) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
      have hb0 : max 0 (min 1 ((x - b) / η)) = 0 :=
        le_antisymm (max_le le_rfl ((min_le_right _ _).trans hxb)) (le_max_left _ _)
      linarith [le_max_left 0 (min 1 ((x - a) / η))]
    · have ha1 : 1 ≤ (x - a) / η := (le_div_iff₀ hη).mpr (by linarith)
      have ha_eq1 : max 0 (min 1 ((x - a) / η)) = 1 := by
        rw [min_eq_left ha1, max_eq_right zero_le_one]
      have hb_le1 : max 0 (min 1 ((x - b) / η)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
      linarith

/-- **Uniform-over-dimension tail probability convergence**: if `X_law n p` converges uniformly in
distribution over `p : ι` to `weightedChiSqLaw (normalizedWeights (δ p))` under
`IsUniformEigenvalueTail d δ`, then for any uniformly bounded family of thresholds `q : ι → ℝ`,
`⨆ p, |(X_law n p).real (Ioi (q p)) - (weightedChiSqLaw ...).real (Ioi (q p))| → 0`. -/
theorem tendsto_sup_abs_tail_sub_of_tendstoUniformlyInDistribution {ι : Type*} {d : ι → ℕ}
    {X_law : ℕ → ι → Measure ℝ} [∀ n p, IsProbabilityMeasure (X_law n p)]
    {δ : (p : ι) → Fin (d p) → ℝ} (hδ : ∀ p k, 0 ≤ δ p k)
    (hpos : ∀ p, 0 < ∑ j : Fin (d p), (δ p j) ^ 2) (htail : IsUniformEigenvalueTail d δ)
    (htend : TendstoUniformlyInDistribution X_law
      (fun p ↦ weightedChiSqLaw (normalizedWeights (δ p))))
    {q : ι → ℝ} (hq_bdd : ∃ M_q : ℝ, ∀ p : ι, |q p| ≤ M_q) :
    Tendsto (fun n : ℕ ↦ ⨆ p : ι,
      |(X_law n p).real (Ioi (q p)) -
        (weightedChiSqLaw (normalizedWeights (δ p))).real (Ioi (q p))|) atTop (𝓝 0) := by
  let ν : ι → Measure ℝ := fun p ↦ weightedChiSqLaw (normalizedWeights (δ p))
  rw [Metric.tendsto_atTop]
  intro ε₀ hε₀
  by_cases hι : IsEmpty ι
  · refine ⟨0, fun n _ ↦ ?_⟩
    simp [hε₀]
  rw [not_isEmpty_iff] at hι
  let ε : ℝ := ε₀ / 2
  have hε : 0 < ε := half_pos hε₀
  obtain ⟨η₀, hη₀_pos, hanti⟩ := exists_pos_weightedChiSqLaw_Icc_lt hδ hpos htail
    (show 0 < ε / 3 by positivity)
  let η : ℝ := η₀ / 2
  have hη_pos : 0 < η := half_pos hη₀_pos
  obtain ⟨M₀, hM₀⟩ := hq_bdd
  let M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hqM : ∀ p : ι, -M ≤ q p ∧ q p ≤ M := fun p ↦ by
    have hp := abs_le.mp (hM₀ p)
    exact ⟨by linarith [le_max_left M₀ 0], by linarith [le_max_left M₀ 0]⟩
  let L : ℕ := Nat.ceil (2 * M / η) + 1
  let g : Fin (L + 1) → ℝ := fun j ↦ -M + (j.1 : ℝ) * η
  let fLow : Fin (L + 1) → ℝ →ᵇ ℝ := fun j ↦ rampIoiBCF (g j + η) η
  let fHigh : Fin (L + 1) → ℝ →ᵇ ℝ := fun j ↦ rampIoiBCF (g j - η) η
  have hdist_eps := tendstoUniformlyInDistribution_iff_forall_eps.mp htend
  choose N₁ hN₁ using fun j : Fin (L + 1) ↦ hdist_eps (fLow j) (ε / 3) (by positivity)
  choose N₂ hN₂ using fun j : Fin (L + 1) ↦ hdist_eps (fHigh j) (ε / 3) (by positivity)
  let N : ℕ := Finset.univ.sup fun j : Fin (L + 1) ↦ max (N₁ j) (N₂ j)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hpt : ∀ p : ι, |(X_law n p).real (Ioi (q p)) - (ν p).real (Ioi (q p))| ≤ ε := by
    intro p
    let u : ℝ := (q p + M) / η
    have hu_nn : 0 ≤ u := div_nonneg (by linarith [(hqM p).1]) hη_pos.le
    have hu_le : u ≤ 2 * M / η := div_le_div_of_nonneg_right (by linarith [(hqM p).2]) hη_pos.le
    have hfloor_lt : Nat.floor u < L + 1 := by
      have h1 : (Nat.floor u : ℝ) ≤ (Nat.ceil (2 * M / η) : ℝ) :=
        (Nat.floor_le hu_nn).trans (hu_le.trans (Nat.le_ceil _))
      exact Nat.lt_succ_of_le ((Nat.cast_le.mp h1).trans (Nat.le_succ _))
    let j : Fin (L + 1) := ⟨Nat.floor u, hfloor_lt⟩
    have hgj_le : g j ≤ q p := by
      have hfl : (j.1 : ℝ) * η ≤ q p + M := (le_div_iff₀ hη_pos).mp (Nat.floor_le hu_nn)
      dsimp only [g]; linarith
    have hqp_le : q p ≤ g j + η := by
      have hfl : q p + M < ((j.1 : ℝ) + 1) * η := (div_lt_iff₀ hη_pos).mp (Nat.lt_floor_add_one u)
      dsimp only [g]; linarith
    have hsup_j : max (N₁ j) (N₂ j) ≤ N :=
      Finset.le_sup (f := fun i : Fin (L + 1) ↦ max (N₁ i) (N₂ i)) (Finset.mem_univ j)
    have hn1 : N₁ j ≤ n := ((le_max_left (N₁ j) (N₂ j)).trans hsup_j).trans hn
    have hn2 : N₂ j ≤ n := ((le_max_right (N₁ j) (N₂ j)).trans hsup_j).trans hn
    have hlow_close := abs_lt.mp (hN₁ j n hn1 p)
    have hhigh_close := abs_lt.mp (hN₂ j n hn2 p)
    have hmeas_between : ∀ (ρ : Measure ℝ) [IsProbabilityMeasure ρ],
        ∫ x, fLow j x ∂ρ ≤ ρ.real (Ioi (q p)) ∧ ρ.real (Ioi (q p)) ≤ ∫ x, fHigh j x ∂ρ := by
      intro ρ _
      rw [← integral_indicator_one measurableSet_Ioi]
      exact ⟨integral_mono ((fLow j).integrable ρ)
          ((integrable_const 1).indicator measurableSet_Ioi)
          (rampIoiBCF_le_indicator hη_pos hqp_le),
        integral_mono ((integrable_const 1).indicator measurableSet_Ioi) ((fHigh j).integrable ρ)
          (indicator_le_rampIoiBCF hη_pos (by linarith))⟩
    obtain ⟨hX_low, hX_high⟩ := hmeas_between (X_law n p)
    obtain ⟨hν_low, hν_high⟩ := hmeas_between (ν p)
    have hgap_lt : ∫ x, fHigh j x ∂(ν p) - ∫ x, fLow j x ∂(ν p) < ε / 3 := by
      rw [← integral_sub ((fHigh j).integrable (ν p)) ((fLow j).integrable (ν p))]
      have hle_ind : ∫ x, (fHigh j x - fLow j x) ∂(ν p) ≤
          (ν p).real (Icc (g j - η) ((g j + η) + η)) := by
        simpa [integral_indicator_one measurableSet_Icc] using
          integral_mono (((fHigh j).integrable (ν p)).sub ((fLow j).integrable (ν p)))
            ((integrable_const (1 : ℝ)).indicator measurableSet_Icc)
            (rampIoiBCF_sub_le_indicator hη_pos)
      let c_j : ℝ := g j + η / 2
      have hsub_Icc : Icc (g j - η) ((g j + η) + η) ⊆ Icc (c_j - η₀) (c_j + η₀) := fun x hx ↦
        ⟨by dsimp only [c_j, η] at hx ⊢; linarith [hx.1],
         by dsimp only [c_j, η] at hx ⊢; linarith [hx.2]⟩
      exact (hle_ind.trans (measureReal_mono hsub_Icc)).trans_lt (hanti p c_j)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hbdd : BddAbove (range fun p : ι ↦ |(X_law n p).real (Ioi (q p)) -
      (ν p).real (Ioi (q p))|) := ⟨2, by
    rintro _ ⟨p, rfl⟩
    exact (abs_sub _ _).trans (by
      rw [abs_of_nonneg measureReal_nonneg, abs_of_nonneg measureReal_nonneg]
      linarith [measureReal_le_one (μ := X_law n p) (s := Ioi (q p)),
        measureReal_le_one (μ := ν p) (s := Ioi (q p))])⟩
  have hsup_nn : 0 ≤ ⨆ p : ι, |(X_law n p).real (Ioi (q p)) - (ν p).real (Ioi (q p))| :=
    (abs_nonneg _).trans (le_ciSup hbdd hι.some)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nn]
  exact (ciSup_le hpt).trans_lt (half_lt_self hε₀)

/-- Uniform-over-`ι` convergence of the rejection probability at `weightedChiSqCriticalValue` to
the nominal level `α ∈ (0, 1)` under uniform convergence in distribution to `weightedChiSqLaw`. -/
theorem tendsto_sup_abs_tail_criticalValue_eq_alpha {ι : Type*} {d : ι → ℕ}
    {X_law : ℕ → ι → Measure ℝ} [∀ n p, IsProbabilityMeasure (X_law n p)]
    {δ : (p : ι) → Fin (d p) → ℝ} (hδ : ∀ p k, 0 ≤ δ p k)
    (hpos : ∀ p, 0 < ∑ j : Fin (d p), (δ p j) ^ 2) (htail : IsUniformEigenvalueTail d δ)
    (htend : TendstoUniformlyInDistribution X_law
      (fun p ↦ weightedChiSqLaw (normalizedWeights (δ p))))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun n : ℕ ↦ ⨆ p : ι,
      |(X_law n p).real (Ioi (weightedChiSqCriticalValue (normalizedWeights (δ p)) α)) - α|)
      atTop (𝓝 0) := by
  let q : ι → ℝ := fun p ↦ weightedChiSqCriticalValue (normalizedWeights (δ p)) α
  obtain ⟨B_q, -, hBq⟩ := exists_weightedChiSqCriticalValue_le hδ hpos htail hα0 hα1
  have hq_bdd : ∃ M_q : ℝ, ∀ p : ι, |q p| ≤ M_q :=
    ⟨B_q, fun p ↦ by rw [abs_of_nonneg (hBq p).1]; exact (hBq p).2⟩
  have hcrit_eq : ∀ p : ι,
      (weightedChiSqLaw (normalizedWeights (δ p))).real (Ioi (q p)) = α := by
    intro p
    obtain ⟨c, hc_pos, hcoord⟩ := htail.exists_pos_le_normalizedWeights hδ hpos
    obtain ⟨k₀, hk₀⟩ := hcoord p
    exact weightedChiSqLaw_Ioi_criticalValue hα0 hα1 ⟨k₀, hc_pos.trans_le hk₀⟩
  simpa only [q, hcrit_eq] using
    tendsto_sup_abs_tail_sub_of_tendstoUniformlyInDistribution hδ hpos htail htend hq_bdd

end UniformTailConvergence

/-! ### 4. Non-Vacuity Witness -/

section NonVacuity

private example :
    let d : ℕ → ℕ := fun p ↦ p + 1
    let δ : (p : ℕ) → Fin (d p) → ℝ := fun _ k ↦ (2 : ℝ)⁻¹ ^ k.1
    let ν : ℕ → Measure ℝ := fun p ↦ weightedChiSqLaw (normalizedWeights (δ p))
    (∀ p, (ν p).real (Ioi (weightedChiSqCriticalValue (normalizedWeights (δ p)) (1 / 20))) =
      1 / 20) ∧
    Tendsto (fun _n : ℕ ↦ ⨆ p : ℕ,
      |(ν p).real (Ioi (weightedChiSqCriticalValue (normalizedWeights (δ p)) (1 / 20))) -
        1 / 20|) atTop (𝓝 0) := by
  intro d δ ν
  have hδ : ∀ p k, 0 ≤ δ p k := fun _ _ ↦ by positivity
  have hsum1 : ∀ p, 1 ≤ ∑ j : Fin (d p), (δ p j) ^ 2 := fun p ↦ by
    simpa [δ] using Finset.single_le_sum (f := fun j : Fin (d p) ↦ (δ p j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin (d p)))
  have hpos : ∀ p, 0 < ∑ j : Fin (d p), (δ p j) ^ 2 := fun p ↦ by linarith [hsum1 p]
  have htail : IsUniformEigenvalueTail d δ :=
    isUniformEigenvalueTail_of_le_summable (ρ := fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k)
      (by simpa only [one_div] using summable_geometric_two) fun p k ↦
      div_le_self (hδ p k) (Real.one_le_sqrt.mpr (hsum1 p))
  have htend : TendstoUniformlyInDistribution (fun _n : ℕ ↦ ν) ν := by
    rw [tendstoUniformlyInDistribution_def]; intro f; simp
  have hw0 : ∀ p, 0 < normalizedWeights (δ p) 0 := fun p ↦ by
    rw [normalizedWeights_def]
    exact div_pos (by dsimp only [δ]; positivity) (Real.sqrt_pos.mpr (by linarith [hpos p]))
  refine ⟨fun p ↦ weightedChiSqLaw_Ioi_criticalValue (by norm_num) (by norm_num) ⟨0, hw0 p⟩,
    tendsto_sup_abs_tail_criticalValue_eq_alpha hδ hpos htail htend (by norm_num) (by norm_num)⟩

end NonVacuity

end Papers.arxiv_2403_16328
