module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Absolutely Continuous
   Representing Measures of Moment Sequences with an Emphasis on the Regularity of the
   Densities", arXiv:2411.03145v1, https://arxiv.org/abs/2411.03145. Original paper copyright (c)
   2024 Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Papers.arxiv_2411_03145.FourierDensityL1

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 4 Characteristic-Series Examples, Counterexamples, and Singular/L² Edge Cases

Formalizes all four worked examples from Section 4 (`\label{sec:fullR}`, ll. 893–924 and
964–999) of Philipp J. di Dio, *"Absolutely Continuous Representing Measures of Moment Sequences
with an Emphasis on the Regularity of the Densities"* (`arXiv:2411.03145v1`), under standard
Lean axioms:

* Example 4.2 (`altEvenOneSeq`, `gaussianVarTwoSeq`): `(1, 0, 1, 0, ...)` sums to `cos z ∉ L¹`
  (represented by `(δ₁ + δ₋₁) / 2`); `s_{2k} = (2k)! / k!` yields `exp(-z²)` and
  `(2√π)⁻¹ exp(-x²/4)`.
* Example 4.3 (`altFourOneSeq`, `quarticDecaySeq`): `(1, 0, 0, 0, -1, 0, ...)` sums to
  `cos(z/√2) cosh(z/√2) ∉ L¹`; `s_{4k} = (-1)^k (4k)! / k!` yields `exp(-z⁴) ∈ 𝓢` and a Schwartz
  signed density (`s₄ = -24 < 0`).
* Example 4.6 (`allOneSeq`): `s_k = 1` gives `exp(iz) ∉ L¹ ∪ L²`, determinate `δ₁`, no density.
* Example 4.7 (`unitIntervalMomentSeq`): `s_k = (k+1)⁻¹` gives `(exp(iz)-1)/(iz) ∈ L² \ L¹` and
  determinate indicator density `χ_{[0,1]}`.
-/

public section

namespace Papers.arxiv_2411_03145

open MeasureTheory Filter Function Metric Set Topology
open scoped ENNReal NNReal ContDiff FourierTransform Real

/-! ### Common Helpers -/

private lemma not_integrable_of_Ico_norm_ge {f : ℝ → ℂ} (a b c : ℕ → ℝ)
    (hab : ∀ k, a k ≤ b k) (hstep : ∀ k, b k ≤ a (k + 1)) (hc0 : ∀ k, 0 ≤ c k)
    (hle : ∀ k, ∀ t ∈ Set.Ico (a k) (b k), c k ≤ ‖f t‖)
    (hc_nsum : ¬ Summable fun k ↦ c k * (b k - a k)) : ¬ Integrable f volume := by
  intro hf
  have ha_mono : Monotone a := monotone_nat_of_le_succ fun k ↦ (hab k).trans (hstep k)
  have hdisj_lt (p q : ℕ) (hpq : p < q) :
      Disjoint (Set.Ico (a p) (b p)) (Set.Ico (a q) (b q)) :=
    Set.disjoint_left.mpr fun t hp hq ↦ by
      linarith [hp.2, hq.1, (hstep p).trans (ha_mono (Nat.succ_le_of_lt hpq))]
  have hdisj : Pairwise (Disjoint on fun k : ℕ ↦ Set.Ico (a k) (b k)) := fun i j hij ↦
    (Nat.lt_or_gt_of_ne hij).elim (hdisj_lt i j) fun h ↦ (hdisj_lt j i h).symm
  let d : ℕ → ℝ := fun k ↦ c k * (b k - a k)
  have hd0 (k : ℕ) : 0 ≤ d k := mul_nonneg (hc0 k) (sub_nonneg.mpr (hab k))
  have htop : (∑' k : ℕ, ENNReal.ofReal (d k)) = ⊤ := by
    by_contra hne
    exact hc_nsum (NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp
      ((funext fun k ↦ ENNReal.ofReal_eq_coe_nnreal (hd0 k)) ▸ hne)))
  have hc_le (k : ℕ) : ENNReal.ofReal (d k) ≤ ∫⁻ t in Set.Ico (a k) (b k), ‖f t‖ₑ := by
    rw [show ENNReal.ofReal (d k) = ENNReal.ofReal (c k) * volume (Set.Ico (a k) (b k)) by
      rw [ENNReal.ofReal_mul (hc0 k), Real.volume_Ico], ← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_Ico fun t ht ↦ by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hle k t ht)
  have hle_tot : (∑' k : ℕ, ENNReal.ofReal (d k)) ≤ ∫⁻ t : ℝ, ‖f t‖ₑ :=
    (tsum_le_tsum hc_le).trans <|
      (lintegral_iUnion (fun _ ↦ measurableSet_Ico) hdisj _).symm.le.trans
        (setLIntegral_le_lintegral _ _)
  exact not_top_lt (htop ▸ hle_tot.trans_lt hf.2)

private lemma integrable_fin_one_of_real {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg : Integrable g volume) :
    Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ g (z 0)) volume :=
  ((euclideanFinOneEquiv.measurePreserving.integrable_comp_emb
    euclideanFinOneEquiv.toHomeomorph.measurableEmbedding).mpr hg).congr
    (.of_forall fun z ↦ by simp [euclideanFinOneEquiv_apply])

private lemma not_integrable_fin_one_of_not_integrable_real {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin 1) → E} (g : ℝ → E)
    (hfg : ∀ z : EuclideanSpace ℝ (Fin 1), f z = g (z 0))
    (hg : ¬ Integrable g volume) : ¬ Integrable f volume := fun hf ↦ hg <|
  (euclideanFinOneEquiv.measurePreserving.integrable_comp_emb
    euclideanFinOneEquiv.toHomeomorph.measurableEmbedding).mp <| hf.congr (.of_forall fun z ↦ by
      dsimp [Function.comp_def]; rw [euclideanFinOneEquiv_apply, hfg])

private lemma hasSum_mul_step_of_hasSum {p : ℕ} (hp : 0 < p) {F : ℕ → ℂ} {a : ℂ}
    (h0 : ∀ m : ℕ, m % p ≠ 0 → F m = 0) (hF : HasSum F a) :
    HasSum (fun k : ℕ ↦ F (p * k)) a := by
  let eqv : ℕ ≃ ({m : ℕ | m % p = 0} : Set ℕ) :=
    { toFun := fun k ↦ ⟨p * k, Nat.mul_mod_right p k⟩, invFun := fun m ↦ m.1 / p
      left_inv := fun k ↦ Nat.mul_div_right k hp
      right_inv := fun m ↦ Subtype.ext (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero m.2)) }
  exact eqv.hasSum_iff.mpr ((hasSum_subtype_iff_of_support_subset
    fun m hm ↦ by by_contra hnot; exact hm (h0 m hnot)).mpr hF)

private lemma not_integrable_const_one_real : ¬ Integrable (fun _ : ℝ ↦ (1 : ℝ)) volume := by
  intro h1
  rcases integrable_const_iff.mp h1 with hc | hfin
  · norm_num at hc
  · have htop : (volume (Set.univ : Set ℝ)) = ⊤ :=
      top_le_iff.mp (Real.volume_Ioi (a := (0 : ℝ)) ▸ measure_mono (Set.subset_univ _))
    exact (htop ▸ measure_lt_top (volume : Measure ℝ) Set.univ).false

private lemma norm_euclidean_fin_one (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  simpa [euclideanFinOneEquiv_apply, Real.norm_eq_abs] using (euclideanFinOneEquiv.norm_map x).symm

/-! ### 1. Alternating Even Sequence (`cos z`) and Repaired Gaussian Density -/

/-- Alternating even-index unit sequence `(1, 0, 1, 0, ...)` on `Fin 1 → ℕ`. -/
def altEvenOneSeq (α : Fin 1 → ℕ) : ℝ := if α 0 % 2 = 0 then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2411_03145.altEvenOneSeq`. -/
theorem altEvenOneSeq_def : altEvenOneSeq = fun α ↦ if α 0 % 2 = 0 then 1 else 0 := by rfl

@[simp, grind =]
theorem altEvenOneSeq_apply (α : Fin 1 → ℕ) :
    altEvenOneSeq α = if α 0 % 2 = 0 then 1 else 0 := by rfl

/-- Example 4.2 counterexample: `(1, 0, 1, 0, ...)` has entire characteristic series
`cos z ∉ L¹(ℝ)`, differs from `exp(-z²)` at `z = 2`, and is determinately represented by
`(δ₁ + δ₋₁) / 2`. -/
theorem altEvenOneSeq_charSeries_counterexample :
    IsEntireMvCharSeries (ofRealSeq altEvenOneSeq) ∧
      (∀ z : EuclideanSpace ℝ (Fin 1),
        mvCharSeriesReal (ofRealSeq altEvenOneSeq) z = (Real.cos (z 0) : ℂ)) ∧
      mvCharSeriesReal (ofRealSeq altEvenOneSeq) (2 • EuclideanSpace.single 0 1) ≠
        (Real.exp (-(2 : ℝ) ^ 2) : ℂ) ∧
      ¬ Integrable (mvCharSeriesReal (ofRealSeq altEvenOneSeq)) volume ∧
      RepresentsMvMoments
        ((1 / 2 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 0 1) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 0 (-1)))
        altEvenOneSeq ∧
      IsDeterminateMvMomentSeq altEvenOneSeq := by
  obtain ⟨hs, hval_c⟩ := isEntire_and_mvCharSeriesReal_fin_one_of_mod (by norm_num : 0 < 2)
    (s := altEvenOneSeq) (φ := Complex.cos)
    (fun α hα ↦ by simp [altEvenOneSeq_apply, hα]) fun u ↦ by
      refine (Complex.hasSum_cos u).congr_fun fun k ↦ ?_
      rw [mvCharSeriesTerm_apply, ofRealSeq_apply, altEvenOneSeq_apply]
      simp only [Fin.sum_univ_one, Fin.prod_univ_one, Nat.mul_mod_right, ↓reduceIte,
        Complex.ofReal_one, mul_one, pow_mul, Complex.I_sq, div_mul_eq_mul_div]
  have hval (z : EuclideanSpace ℝ (Fin 1)) :
      mvCharSeriesReal (ofRealSeq altEvenOneSeq) z = (Real.cos (z 0) : ℂ) := by
    rw [hval_c z, Complex.ofReal_cos]
  have hne : mvCharSeriesReal (ofRealSeq altEvenOneSeq) (2 • EuclideanSpace.single 0 1) ≠
      (Real.exp (-(2 : ℝ) ^ 2) : ℂ) := by
    rw [hval]
    simp only [PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte,
      nsmul_eq_mul, Nat.cast_ofNat, mul_one, ne_eq, Complex.ofReal_inj]
    exact ne_of_lt (lt_trans (Real.cos_neg_of_pi_div_two_lt_of_lt
      (by linarith [Real.pi_lt_four]) (by linarith [Real.two_le_pi, Real.pi_pos]))
      (Real.exp_pos _))
  have hnot_int : ¬ Integrable (mvCharSeriesReal (ofRealSeq altEvenOneSeq)) volume := by
    refine not_integrable_fin_one_of_not_integrable_real (fun t ↦ (Real.cos t : ℂ)) hval <|
      not_integrable_of_Ico_norm_ge (fun k ↦ 2 * k * Real.pi)
        (fun k ↦ 2 * k * Real.pi + Real.pi / 3) (fun _ ↦ 1 / 2)
        (fun _ ↦ by linarith [Real.pi_pos]) (fun k ↦ by push_cast; linarith [Real.pi_pos])
        (fun _ ↦ by norm_num) (fun k t ht ↦ ?_) fun hsum ↦ by
          have := hsum.tendsto_cofinite_zero; simp [Real.pi_ne_zero] at this
    have hcos : 1 / 2 ≤ Real.cos t := by
      rw [show t = (t - k * (2 * Real.pi)) + k * (2 * Real.pi) by ring,
        Real.cos_add_nat_mul_two_pi, ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [Real.pi_pos])
        (by linarith [ht.2])
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; exact hcos
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 0 1) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (EuclideanSpace.single 0 (-1))
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, ENNReal.add_lt_top]⟩
  have hchar (z : EuclideanSpace ℝ (Fin 1)) :
      charFun μ z = mvCharSeriesReal (ofRealSeq altEvenOneSeq) z := by
    have hint (p : EuclideanSpace ℝ (Fin 1)) : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        Complex.exp ((inner ℝ x z : ℂ) * Complex.I)) ((1 / 2 : ℝ≥0∞) • Measure.dirac p) :=
      (integrable_dirac eNorm_lt_top).smul_measure (by norm_num)
    rw [charFun_apply, hval z, integral_add_measure (hint _) (hint _), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac,
      show ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) by norm_num,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    simp only [starRingEnd_apply, star_trivial, one_mul, neg_mul, Complex.ofReal_neg,
      Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.cos, Complex.ofReal_cos]; ring
  exact ⟨hs, hval, hne, hnot_int,
    representsMvMoments_and_isDeterminate_of_charFun_eq_entire hs hchar⟩

/-- Repaired Gaussian moment sequence with `s_{2k} = (2k)! / k!` and `0` on odd indices. -/
noncomputable def gaussianVarTwoSeq (α : Fin 1 → ℕ) : ℝ :=
  if α 0 % 2 = 0 then ((α 0).factorial : ℝ) / ((α 0 / 2).factorial : ℝ) else 0

/-- Definitional unfolding of `Papers.arxiv_2411_03145.gaussianVarTwoSeq`. -/
theorem gaussianVarTwoSeq_def : gaussianVarTwoSeq = fun α ↦
    if α 0 % 2 = 0 then ((α 0).factorial : ℝ) / ((α 0 / 2).factorial : ℝ) else 0 := by rfl

@[simp, grind =]
theorem gaussianVarTwoSeq_apply (α : Fin 1 → ℕ) : gaussianVarTwoSeq α =
    if α 0 % 2 = 0 then ((α 0).factorial : ℝ) / ((α 0 / 2).factorial : ℝ) else 0 := by rfl

/-- Repaired Example 4.2: `gaussianVarTwoSeq` has `f(z) = exp(-z²) ∈ L¹(ℝ)`, nonnegative density
`(2√π)⁻¹ exp(-x² / 4)`, and unique representing measure. -/
theorem gaussianVarTwoSeq_density_determinate :
    IsEntireMvCharSeries (ofRealSeq gaussianVarTwoSeq) ∧
      (∀ z : EuclideanSpace ℝ (Fin 1),
        mvCharSeriesReal (ofRealSeq gaussianVarTwoSeq) z = (Real.exp (-(z 0) ^ 2) : ℂ)) ∧
      Integrable (mvCharSeriesReal (ofRealSeq gaussianVarTwoSeq)) volume ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), fourierMomentDensityReal gaussianVarTwoSeq x =
        (2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-(x 0) ^ 2 / 4)) ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), 0 ≤ fourierMomentDensityReal gaussianVarTwoSeq x) ∧
      RepresentsMvMoments
        (volume.withDensity fun x ↦ ENNReal.ofReal (fourierMomentDensityReal gaussianVarTwoSeq x))
        gaussianVarTwoSeq ∧
      IsDeterminateMvMomentSeq gaussianVarTwoSeq := by
  obtain ⟨hs, hval_c⟩ := isEntire_and_mvCharSeriesReal_fin_one_of_mod (by norm_num : 0 < 2)
    (s := gaussianVarTwoSeq) (φ := fun u : ℂ ↦ Complex.exp (-(u ^ 2)))
    (fun α hα ↦ by simp [gaussianVarTwoSeq_apply, hα]) fun u ↦ by
      refine (Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp (-(u ^ 2))).congr_fun
        fun k ↦ ?_
      rw [mvCharSeriesTerm_apply, ofRealSeq_apply, gaussianVarTwoSeq_apply]
      have hfac_ne : ((2 * k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp only [Fin.sum_univ_one, Fin.prod_univ_one, Nat.mul_mod_right, ↓reduceIte,
        Nat.mul_div_right k (by norm_num : 0 < 2), pow_mul, Complex.I_sq]
      rw [show (-(u ^ 2)) ^ k = (-1 : ℂ) ^ k * (u ^ 2) ^ k by rw [neg_eq_neg_one_mul, mul_pow]]
      push_cast; field_simp [hfac_ne]
  have hval (z : EuclideanSpace ℝ (Fin 1)) :
      mvCharSeriesReal (ofRealSeq gaussianVarTwoSeq) z = (Real.exp (-(z 0) ^ 2) : ℂ) := by
    rw [hval_c z, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow]
  have hf_int : Integrable (mvCharSeriesReal (ofRealSeq gaussianVarTwoSeq)) volume :=
    (Complex.ofRealCLM.integrable_comp (integrable_fin_one_of_real (g := fun t ↦ Real.exp (-t ^ 2))
      (by simpa using integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)))).congr
      (.of_forall fun z ↦ (hval z).symm)
  have hdens (x : EuclideanSpace ℝ (Fin 1)) :
      fourierMomentDensityReal gaussianVarTwoSeq x =
        (2 * Real.sqrt Real.pi)⁻¹ * Real.exp (-(x 0) ^ 2 / 4) := by
    rw [fourierMomentDensityReal_apply, fourierMomentDensity_eq_fourier_comp_smul]
    have hnorm2 (v : EuclideanSpace ℝ (Fin 1)) : (‖v‖ : ℂ) ^ 2 = (v 0 : ℂ) ^ 2 := by
      rw [norm_euclidean_fin_one, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow]
    have hfn : (fun v : EuclideanSpace ℝ (Fin 1) ↦
        mvCharSeriesReal (ofRealSeq gaussianVarTwoSeq) ((2 * Real.pi) • v)) =
        fun v ↦ Complex.exp (-(((2 * Real.pi) ^ 2 : ℝ) : ℂ) * (‖v‖ : ℂ) ^ 2) := by
      ext v; rw [hval, hnorm2]; simp only [PiLp.smul_apply, smul_eq_mul]; push_cast; ring_nf
    rw [hfn, fourier_gaussian_innerProductSpace (b := (((2 * Real.pi) ^ 2 : ℝ) : ℂ))
      (by rw [Complex.ofReal_re]; positivity) x]
    have hc1 : (Real.pi / (((2 * Real.pi) ^ 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
        (((2 * Real.sqrt Real.pi)⁻¹ : ℝ) : ℂ) := by
      rw [show (Real.pi : ℂ) / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) = (((4 * Real.pi)⁻¹ : ℝ) : ℂ) by
            push_cast; field_simp [Real.pi_ne_zero]; ring,
        show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_inv,
        Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hc2 : Complex.exp (-(Real.pi : ℂ) ^ 2 * (‖x‖ : ℂ) ^ 2 / (((2 * Real.pi) ^ 2 : ℝ) : ℂ)) =
        ((Real.exp (-(x 0) ^ 2 / 4) : ℝ) : ℂ) := by
      rw [hnorm2, show -(Real.pi : ℂ) ^ 2 * (x 0 : ℂ) ^ 2 / (((2 * Real.pi) ^ 2 : ℝ) : ℂ) =
          ((-(x 0) ^ 2 / 4 : ℝ) : ℂ) by push_cast; field_simp [Real.pi_ne_zero]; ring,
        ← Complex.ofReal_exp]
    rw [show Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 by simp [finrank_euclideanSpace],
      Nat.cast_one, hc1, hc2, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hnonneg (x : EuclideanSpace ℝ (Fin 1)) :
      0 ≤ fourierMomentDensityReal gaussianVarTwoSeq x := by rw [hdens x]; positivity
  obtain ⟨_, hrep, hdet⟩ := fourierDensity_determinate_of_nonneg hs hf_int hnonneg
  exact ⟨hs, hval, hf_int, hdens, hnonneg, hrep, hdet⟩

/-! ### 2. Alternating Quartic Sequence (`cos(z/√2) cosh(z/√2)`) and Schwartz Signed Density -/

/-- Alternating quartic unit sequence `(1, 0, 0, 0, -1, 0, 0, 0, 1, ...)` on `Fin 1 → ℕ`. -/
def altFourOneSeq (α : Fin 1 → ℕ) : ℝ := if α 0 % 4 = 0 then (-1 : ℝ) ^ (α 0 / 4) else 0

/-- Definitional unfolding of `Papers.arxiv_2411_03145.altFourOneSeq`. -/
theorem altFourOneSeq_def :
    altFourOneSeq = fun α ↦ if α 0 % 4 = 0 then (-1 : ℝ) ^ (α 0 / 4) else 0 := by rfl

@[simp, grind =]
theorem altFourOneSeq_apply (α : Fin 1 → ℕ) :
    altFourOneSeq α = if α 0 % 4 = 0 then (-1 : ℝ) ^ (α 0 / 4) else 0 := by rfl

private lemma hasSum_altFourOne (u : ℂ) :
    HasSum (fun k : ℕ ↦ (-1 : ℂ) ^ k * u ^ (4 * k) / ((4 * k).factorial : ℂ))
      (Complex.cos (u / Real.sqrt 2) * Complex.cosh (u / Real.sqrt 2)) := by
  let s2 : ℂ := (Real.sqrt 2 : ℂ)
  have hs2_sq : s2 ^ 2 = 2 := by dsimp [s2]; norm_cast; norm_num
  let w₁ : ℂ := ((1 : ℂ) + Complex.I) / s2; let w₂ : ℂ := ((1 : ℂ) - Complex.I) / s2
  have hw₁_sq : w₁ ^ 2 = Complex.I := by
    dsimp [w₁]; rw [div_pow, hs2_sq, add_sq, Complex.I_sq]; ring
  have hw₂_sq : w₂ ^ 2 = -Complex.I := by
    dsimp [w₂]; rw [div_pow, hs2_sq, sub_sq, Complex.I_sq]; ring
  have hw₁_four : w₁ ^ 4 = -1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hw₁_sq, Complex.I_sq]
  have hw₂_four : w₂ ^ 4 = -1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hw₂_sq, neg_sq, Complex.I_sq]
  let F : ℕ → ℂ := fun m ↦
    ((w₁ ^ m + (-w₁) ^ m + w₂ ^ m + (-w₂) ^ m) / 4) * u ^ m / (m.factorial : ℂ)
  have hexp (ζ : ℂ) : HasSum (fun m : ℕ ↦ ζ ^ m * u ^ m / (m.factorial : ℂ))
      (Complex.exp (ζ * u)) :=
    (Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp (ζ * u)).congr_fun
      fun m ↦ by rw [mul_pow]
  have hsum_F : HasSum F ((Complex.exp (w₁ * u) + Complex.exp (-w₁ * u) +
      Complex.exp (w₂ * u) + Complex.exp (-w₂ * u)) / 4) := by
    have h4 := (((hexp w₁).add (hexp (-w₁))).add ((hexp w₂).add (hexp (-w₂)))).div_const 4
    simpa only [add_assoc] using h4.congr_fun fun m ↦ by dsimp [F]; ring
  have hsum_eq : (Complex.exp (w₁ * u) + Complex.exp (-w₁ * u) +
      Complex.exp (w₂ * u) + Complex.exp (-w₂ * u)) / 4 =
      Complex.cos (u / Real.sqrt 2) * Complex.cosh (u / Real.sqrt 2) := by
    have hs (a b : ℂ) : Complex.exp ((a + b * Complex.I) * (u / s2)) =
        Complex.exp (a * (u / s2)) * Complex.exp (b * (u / s2) * Complex.I) := by
      rw [← Complex.exp_add]; ring_nf
    rw [show w₁ * u = (1 + 1 * Complex.I) * (u / s2) by dsimp [w₁]; ring,
      show -w₁ * u = (-1 + (-1) * Complex.I) * (u / s2) by dsimp [w₁]; ring,
      show w₂ * u = (1 + (-1) * Complex.I) * (u / s2) by dsimp [w₂]; ring,
      show -w₂ * u = (-1 + 1 * Complex.I) * (u / s2) by dsimp [w₂]; ring,
      hs, hs, hs, hs, Complex.cos, Complex.cosh]
    change _ = (Complex.exp (u / s2 * Complex.I) + Complex.exp (-(u / s2) * Complex.I)) / 2 *
      ((Complex.exp (u / s2) + Complex.exp (-(u / s2))) / 2)
    simp only [one_mul, neg_mul]; ring
  have hneg4 (ζ : ℂ) (q : ℕ) : (-ζ) ^ (4 * q) = ζ ^ (4 * q) := by
    rw [pow_mul, (by decide : Even 4).neg_pow, ← pow_mul]
  have hmod (m : ℕ) (hm : m % 4 ≠ 0) : F m = 0 := by
    dsimp [F]
    have hzero : w₁ ^ m + (-w₁) ^ m + w₂ ^ m + (-w₂) ^ m = 0 := by
      rcases (show m % 4 = 2 ∨ m % 2 = 1 by omega) with h2 | hodd
      · rw [show m = 4 * (m / 4) + 2 by omega, pow_add, pow_add, pow_add, pow_add,
          hneg4 w₁, hneg4 w₂]
        simp only [neg_sq, pow_mul, hw₁_four, hw₂_four, hw₁_sq, hw₂_sq]; ring
      · have ho : Odd m := Nat.odd_iff.mpr hodd; rw [ho.neg_pow, ho.neg_pow]; ring
    rw [hzero, zero_div, zero_mul, zero_div]
  refine (hasSum_mul_step_of_hasSum (by norm_num : 0 < 4) hmod (hsum_eq ▸ hsum_F)).congr_fun
    fun k ↦ ?_
  simp only [F, hneg4, pow_mul, hw₁_four, hw₂_four]; ring

/-- Example 4.3 counterexample: `(1, 0, 0, 0, -1, 0, ...)` has entire characteristic series
`cos(z/√2) cosh(z/√2) ∉ L¹(ℝ)`, differing from `exp(-z⁴)` at `z = 2`. -/
theorem altFourOneSeq_charSeries_counterexample :
    IsEntireMvCharSeries (ofRealSeq altFourOneSeq) ∧
      (∀ z : EuclideanSpace ℝ (Fin 1),
        mvCharSeriesReal (ofRealSeq altFourOneSeq) z =
          ((Real.cos (z 0 / Real.sqrt 2) * Real.cosh (z 0 / Real.sqrt 2) : ℝ) : ℂ)) ∧
      mvCharSeriesReal (ofRealSeq altFourOneSeq) (2 • EuclideanSpace.single 0 1) ≠
        (Real.exp (-((2 : ℝ) ^ 4)) : ℂ) ∧
      ¬ Integrable (mvCharSeriesReal (ofRealSeq altFourOneSeq)) volume := by
  obtain ⟨hs, hval_c⟩ := isEntire_and_mvCharSeriesReal_fin_one_of_mod (by norm_num : 0 < 4)
    (s := altFourOneSeq)
    (φ := fun u : ℂ ↦ Complex.cos (u / Real.sqrt 2) * Complex.cosh (u / Real.sqrt 2))
    (fun α hα ↦ by simp [altFourOneSeq_apply, hα]) fun u ↦ by
      refine (hasSum_altFourOne u).congr_fun fun k ↦ ?_
      rw [mvCharSeriesTerm_apply, ofRealSeq_apply, altFourOneSeq_apply]
      have hI4 : Complex.I ^ (4 * k) = 1 := by rw [pow_mul, Complex.I_pow_four, one_pow]
      simp only [Fin.sum_univ_one, Fin.prod_univ_one, Nat.mul_mod_right, ↓reduceIte,
        Nat.mul_div_right k (by norm_num : 0 < 4), hI4, one_mul]
      push_cast; ring
  have hval (z : EuclideanSpace ℝ (Fin 1)) :
      mvCharSeriesReal (ofRealSeq altFourOneSeq) z =
        ((Real.cos (z 0 / Real.sqrt 2) * Real.cosh (z 0 / Real.sqrt 2) : ℝ) : ℂ) := by
    rw [hval_c z]; push_cast; rfl
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hcosh_ge (y : ℝ) : 1 ≤ Real.cosh y := by
    rw [Real.cosh_eq]; linarith [Real.add_one_le_exp y, Real.add_one_le_exp (-y)]
  have hne : mvCharSeriesReal (ofRealSeq altFourOneSeq) (2 • EuclideanSpace.single 0 1) ≠
      (Real.exp (-((2 : ℝ) ^ 4)) : ℂ) := by
    have hs2_lt : Real.sqrt 2 < 1.42 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have h2div : (2 : ℝ) / Real.sqrt 2 = Real.sqrt 2 :=
      (div_eq_iff hs2_pos.ne').mpr (Real.mul_self_sqrt (by norm_num)).symm
    have hpi : (1 / 2 : ℝ) ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
    have hsin := Real.mul_le_sin (x := Real.pi / 2 - Real.sqrt 2)
      (by linarith [Real.pi_gt_d2, hs2_lt]) (sub_le_self _ (Real.sqrt_nonneg _))
    rw [← Real.cos_pi_div_two_sub, sub_sub_cancel] at hsin
    have hcos : (0.075 : ℝ) ≤ Real.cos (Real.sqrt 2) :=
      (show (0.075 : ℝ) ≤ 2 / Real.pi * (Real.pi / 2 - Real.sqrt 2) by
        nlinarith [hpi, Real.pi_gt_d2, hs2_lt]).trans hsin
    have hexp : Real.exp (-((2 : ℝ) ^ 4)) < 0.075 := by
      have h17 : (17 : ℝ) < Real.exp 16 := by
        linarith [Real.add_one_lt_exp (show (16 : ℝ) ≠ 0 by norm_num)]
      rw [show -((2 : ℝ) ^ 4) = -(16 : ℝ) by norm_num, Real.exp_neg]
      exact ((inv_lt_inv₀ (Real.exp_pos 16) (by norm_num)).mpr h17).trans (by norm_num)
    rw [hval]; simp only [PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte,
      nsmul_eq_mul, Nat.cast_ofNat, mul_one, ne_eq, Complex.ofReal_inj, h2div]
    exact ne_of_gt (hexp.trans_le
      (le_trans hcos (le_mul_of_one_le_right (by linarith) (hcosh_ge _))))
  have hnot_int : ¬ Integrable (mvCharSeriesReal (ofRealSeq altFourOneSeq)) volume := by
    refine not_integrable_fin_one_of_not_integrable_real
      (fun t ↦ ((Real.cos (t / Real.sqrt 2) * Real.cosh (t / Real.sqrt 2) : ℝ) : ℂ)) hval <|
      not_integrable_of_Ico_norm_ge (fun k ↦ 2 * k * Real.pi * Real.sqrt 2)
        (fun k ↦ (2 * k * Real.pi + Real.pi / 3) * Real.sqrt 2) (fun _ ↦ 1 / 2)
        (fun k ↦ by nlinarith [Real.pi_pos, hs2_pos])
        (fun k ↦ by push_cast; nlinarith [Real.pi_pos, hs2_pos])
        (fun _ ↦ by norm_num) (fun k t ht ↦ ?_) fun hsum ↦ by
          rw [show (fun k : ℕ ↦ (1 / 2 : ℝ) * ((2 * (k : ℝ) * Real.pi + Real.pi / 3) *
              Real.sqrt 2 - 2 * (k : ℝ) * Real.pi * Real.sqrt 2)) =
            fun _ ↦ Real.pi * Real.sqrt 2 / 6 by ext k; ring] at hsum
          exact (div_pos (mul_pos Real.pi_pos hs2_pos) (by norm_num)).ne'
            (tendsto_const_nhds_iff.mp hsum.tendsto_cofinite_zero)
    have hcos : 1 / 2 ≤ Real.cos (t / Real.sqrt 2) := by
      rw [show t / Real.sqrt 2 = (t / Real.sqrt 2 - k * (2 * Real.pi)) + k * (2 * Real.pi)
        by ring, Real.cos_add_nat_mul_two_pi, ← Real.cos_pi_div_three]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [(le_div_iff₀ hs2_pos).mpr ht.1])
        (by linarith [Real.pi_pos]) (by linarith [(div_le_iff₀ hs2_pos).mpr ht.2.le])
    have hprod : 1 / 2 ≤ Real.cos (t / Real.sqrt 2) * Real.cosh (t / Real.sqrt 2) := by
      nlinarith [hcosh_ge (t / Real.sqrt 2)]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]; exact hprod
  exact ⟨hs, hval, hne, hnot_int⟩

private lemma pow_mul_exp_neg_quartic_le {c : ℝ} (hc : 0 < c) (m : ℕ) (t : ℝ) :
    |t| ^ m * Real.exp (-c * t ^ 4) ≤ max (1 : ℝ) ((m.factorial : ℝ) / c ^ m) := by
  by_cases ht : |t| ≤ 1
  · have h2 : Real.exp (-c * t ^ 4) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (by positivity))
    exact (mul_le_mul (pow_le_one₀ (abs_nonneg _) ht) h2 (Real.exp_pos _).le zero_le_one).trans
      (by simpa only [mul_one] using le_max_left (1 : ℝ) ((m.factorial : ℝ) / c ^ m))
  · push Not at ht
    have h4 : |t| ^ 4 = t ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
    have hpow : |t| ^ m ≤ (t ^ 4) ^ m :=
      (pow_le_pow_right₀ ht.le (Nat.le_mul_of_pos_left m (by norm_num) : m ≤ 4 * m)).trans_eq
        (by rw [pow_mul, h4])
    have hexp := Real.pow_div_factorial_le_exp (c * t ^ 4) (by positivity) m
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m))] at hexp
    have hbound : (t ^ 4) ^ m * Real.exp (-c * t ^ 4) ≤ (m.factorial : ℝ) / c ^ m := by
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (pow_pos hc m)]
      linarith
    exact ((mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans hbound).trans
      (le_max_right _ _)

private lemma iteratedDeriv_exp_neg_quartic (c : ℝ) (n : ℕ) :
    ∃ p : Polynomial ℝ, ∀ t : ℝ,
      iteratedDeriv n (fun y : ℝ ↦ Real.exp (-c * y ^ 4)) t =
        p.eval t * Real.exp (-c * t ^ 4) := by
  induction n with
  | zero => exact ⟨1, fun t ↦ by simp⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p.derivative - Polynomial.C (4 * c) * Polynomial.X ^ 3 * p, fun t ↦ ?_⟩
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun y : ℝ ↦ Real.exp (-c * y ^ 4)) =
        (fun y ↦ p.eval y) * (fun y ↦ Real.exp (-c * y ^ 4)) from funext hp]
    have h2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-c * y ^ 4))
        ((-4 * c * t ^ 3) * Real.exp (-c * t ^ 4)) t :=
      ((((by simpa using hasDerivAt_pow 4 t : HasDerivAt (fun y : ℝ ↦ y ^ 4)
        (4 * t ^ 3) t).const_mul (-c)).exp).congr_deriv (by ring))
    rw [((p.hasDerivAt t).mul h2).deriv]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]; ring

private lemma poly_mul_exp_neg_quartic_bdd {c : ℝ} (hc : 0 < c) (p : Polynomial ℝ) (k : ℕ) :
    ∃ C : ℝ, ∀ t : ℝ, |t| ^ k * |p.eval t| * Real.exp (-c * t ^ 4) ≤ C := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C₁, hC₁⟩ := hp; obtain ⟨C₂, hC₂⟩ := hq
    refine ⟨C₁ + C₂, fun t ↦ ?_⟩
    calc |t| ^ k * |(p + q).eval t| * Real.exp (-c * t ^ 4)
        ≤ |t| ^ k * (|p.eval t| + |q.eval t|) * Real.exp (-c * t ^ 4) := by
          gcongr; rw [Polynomial.eval_add]; exact abs_add_le _ _
      _ ≤ C₁ + C₂ := by linarith [hC₁ t, hC₂ t]
  | monomial d a =>
    refine ⟨|a| * max 1 (((k + d).factorial : ℝ) / c ^ (k + d)), fun t ↦ ?_⟩
    simp only [Polynomial.eval_monomial, abs_mul, abs_pow]
    calc |t| ^ k * (|a| * |t| ^ d) * Real.exp (-c * t ^ 4)
        = |a| * (|t| ^ (k + d) * Real.exp (-c * t ^ 4)) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_mul_exp_neg_quartic_le hc (k + d) t) (abs_nonneg _)

private noncomputable def quarticExpSchwartz (c : ℝ) (hc : 0 < c) : SchwartzMap ℝ ℝ where
  toFun t := Real.exp (-c * t ^ 4)
  smooth' := Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.pow 4))
  decay' k n := by
    obtain ⟨p, hp⟩ := iteratedDeriv_exp_neg_quartic c n
    obtain ⟨C, hC⟩ := poly_mul_exp_neg_quartic_bdd hc p k
    exact ⟨C, fun t ↦ by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hp t, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_mul, abs_of_pos (Real.exp_pos _), ← mul_assoc]; exact hC t⟩

private lemma quarticExpSchwartz_apply (c : ℝ) (hc : 0 < c) (t : ℝ) :
    quarticExpSchwartz c hc t = Real.exp (-c * t ^ 4) := rfl

/-- Repaired quartic moment sequence with `s_{4k} = (-1)^k (4k)! / k!` and `0` otherwise. -/
noncomputable def quarticDecaySeq (α : Fin 1 → ℕ) : ℝ :=
  if α 0 % 4 = 0 then (-1 : ℝ) ^ (α 0 / 4) * ((α 0).factorial : ℝ) / ((α 0 / 4).factorial : ℝ)
  else 0

/-- Definitional unfolding of `Papers.arxiv_2411_03145.quarticDecaySeq`. -/
theorem quarticDecaySeq_def : quarticDecaySeq = fun α ↦ if α 0 % 4 = 0 then
    (-1 : ℝ) ^ (α 0 / 4) * ((α 0).factorial : ℝ) / ((α 0 / 4).factorial : ℝ) else 0 := by rfl

@[simp, grind =]
theorem quarticDecaySeq_apply (α : Fin 1 → ℕ) : quarticDecaySeq α = if α 0 % 4 = 0 then
    (-1 : ℝ) ^ (α 0 / 4) * ((α 0).factorial : ℝ) / ((α 0 / 4).factorial : ℝ) else 0 := by rfl

/-- Repaired Example 4.3: `quarticDecaySeq` has `f(z) = exp(-z⁴) ∈ 𝓢(ℝ, ℂ) ⊆ L¹(ℝ)`, smooth
Schwartz signed density representing all moments, and fails nonnegativity (`s₄ = -24`). -/
theorem quarticDecaySeq_schwartz_signed_density :
    IsEntireMvCharSeries (ofRealSeq quarticDecaySeq) ∧
      (∀ z : EuclideanSpace ℝ (Fin 1),
        mvCharSeriesReal (ofRealSeq quarticDecaySeq) z = (Real.exp (-(z 0) ^ 4) : ℂ)) ∧
      Integrable (mvCharSeriesReal (ofRealSeq quarticDecaySeq)) volume ∧
      ContDiff ℝ (⊤ : ℕ∞) (fourierMomentDensityReal quarticDecaySeq) ∧
      (∃ φ : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℝ,
        ∀ x : EuclideanSpace ℝ (Fin 1), φ x = fourierMomentDensityReal quarticDecaySeq x) ∧
      (∀ α : Fin 1 → ℕ, Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (∏ j, x j ^ α j) * fourierMomentDensityReal quarticDecaySeq x) volume) ∧
      (∀ α : Fin 1 → ℕ, quarticDecaySeq α =
        ∫ x : EuclideanSpace ℝ (Fin 1),
          (∏ j, x j ^ α j) * fourierMomentDensityReal quarticDecaySeq x) ∧
      ¬ (∀ x : EuclideanSpace ℝ (Fin 1), 0 ≤ fourierMomentDensityReal quarticDecaySeq x) := by
  obtain ⟨hs, hval_c⟩ := isEntire_and_mvCharSeriesReal_fin_one_of_mod (by norm_num : 0 < 4)
    (s := quarticDecaySeq) (φ := fun u : ℂ ↦ Complex.exp (-(u ^ 4)))
    (fun α hα ↦ by simp [quarticDecaySeq_apply, hα]) fun u ↦ by
      refine (Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp (-(u ^ 4))).congr_fun
        fun k ↦ ?_
      rw [mvCharSeriesTerm_apply, ofRealSeq_apply, quarticDecaySeq_apply]
      have hI4 : Complex.I ^ (4 * k) = 1 := by rw [pow_mul, Complex.I_pow_four, one_pow]
      have hfac_ne : ((4 * k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp only [Fin.sum_univ_one, Fin.prod_univ_one, Nat.mul_mod_right, ↓reduceIte,
        Nat.mul_div_right k (by norm_num : 0 < 4), hI4, one_mul]
      rw [show (-(u ^ 4)) ^ k = (-1 : ℂ) ^ k * u ^ (4 * k) by
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]]
      push_cast; field_simp [hfac_ne]
  have hval (z : EuclideanSpace ℝ (Fin 1)) :
      mvCharSeriesReal (ofRealSeq quarticDecaySeq) z = (Real.exp (-(z 0) ^ 4) : ℂ) := by
    rw [hval_c z, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow]
  have hf_int : Integrable (mvCharSeriesReal (ofRealSeq quarticDecaySeq)) volume := by
    have h1 : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 4)) volume :=
      (quarticExpSchwartz 1 zero_lt_one).integrable.congr
        (.of_forall fun t ↦ by rw [quarticExpSchwartz_apply, neg_one_mul])
    exact (Complex.ofRealCLM.integrable_comp (integrable_fin_one_of_real h1)).congr
      (.of_forall fun z ↦ (hval z).symm)
  let φ : SchwartzMap ℝ ℂ :=
    (quarticExpSchwartz ((2 * Real.pi) ^ 4) (by positivity)).postcompCLM Complex.ofRealCLM
  let g_sch : SchwartzMap (EuclideanSpace ℝ (Fin 1)) ℝ :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ euclideanFinOneEquiv.toContinuousLinearEquiv
      ((𝓕 φ).postcompCLM Complex.reCLM)
  have hg_eq (x : EuclideanSpace ℝ (Fin 1)) :
      g_sch x = fourierMomentDensityReal quarticDecaySeq x := by
    have hgs : g_sch x = ((𝓕 φ) (x 0)).re := by
      change ((𝓕 φ) (euclideanFinOneEquiv x)).re = _; rw [euclideanFinOneEquiv_apply]
    rw [hgs, SchwartzMap.fourier_coe, fourierMomentDensityReal_apply,
      fourierMomentDensity_eq_fourier_comp_smul]
    congr 1; rw [Real.fourier_eq', Real.fourier_eq']
    refine (euclideanFinOneEquiv.measurePreserving.integral_comp
      euclideanFinOneEquiv.toHomeomorph.measurableEmbedding (fun u : ℝ ↦
        Complex.exp (↑(-2 * Real.pi * inner ℝ u (x 0)) * Complex.I) • φ u)).symm.trans ?_
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    have hφv : φ (euclideanFinOneEquiv v) =
        ((Real.exp (-((2 * Real.pi) ^ 4 * (v 0) ^ 4)) : ℝ) : ℂ) := by
      simp [φ, quarticExpSchwartz_apply, neg_mul]
    dsimp only; rw [hφv, hval]
    simp only [euclideanFinOneEquiv_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
      Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
    congr 3; ring
  have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) (fourierMomentDensityReal quarticDecaySeq) := by
    rw [show fourierMomentDensityReal quarticDecaySeq = g_sch from funext fun x ↦ (hg_eq x).symm]
    exact g_sch.smooth ⊤
  have hg_mom (α : Fin 1 → ℕ) : Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      (∏ j, x j ^ α j) * fourierMomentDensityReal quarticDecaySeq x) volume := by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦
        (∏ j, x j ^ α j) * fourierMomentDensityReal quarticDecaySeq x) := by
      have (j : Fin 1) := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) j
      exact (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin 1) ↦ ∏ j, x j ^ α j).mul
        hg_smooth.continuous
    refine (g_sch.integrable_pow_mul volume (α 0)).mono' hcont.aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Fin.prod_univ_one, abs_mul, abs_pow, ← norm_euclidean_fin_one x,
      hg_eq x, Real.norm_eq_abs]
  have hrep := fourierDensity_signed_represents hs hf_int hg_mom
  have hnot_nonneg : ¬ (∀ x : EuclideanSpace ℝ (Fin 1),
      0 ≤ fourierMomentDensityReal quarticDecaySeq x) := by
    intro hnn
    have hint_pos : 0 ≤ ∫ x : EuclideanSpace ℝ (Fin 1),
        x 0 ^ 4 * fourierMomentDensityReal quarticDecaySeq x :=
      integral_nonneg fun x ↦ mul_nonneg (Even.pow_nonneg ⟨2, rfl⟩ _) (hnn x)
    have h4 := hrep (fun _ ↦ 4)
    rw [quarticDecaySeq_apply] at h4; norm_num [Nat.factorial] at h4; linarith
  exact ⟨hs, hval, hf_int, hg_smooth, ⟨g_sch, hg_eq⟩, hg_mom, hrep, hnot_nonneg⟩

/-! ### 3. Pure Point Mass `δ₁` (`s_k = 1`, `e^{iz} ∉ L¹ ∪ L²`) -/

/-- Constant-one moment sequence `s_k = 1` on `Fin 1 → ℕ`. -/
def allOneSeq (_ : Fin 1 → ℕ) : ℝ := 1

/-- Definitional unfolding of `Papers.arxiv_2411_03145.allOneSeq`. -/
theorem allOneSeq_def : allOneSeq = fun _ ↦ 1 := by rfl

@[simp, grind =]
theorem allOneSeq_apply (α : Fin 1 → ℕ) : allOneSeq α = 1 := by rfl

/-- Example 4.6: `s = (1, 1, 1, ...)` has entire `exp(iz) ∉ L¹(ℝ) ∪ L²(ℝ)`, determinate `δ₁`,
and no absolutely continuous representing measure `volume.withDensity g`. -/
theorem allOneSeq_dirac_determinate :
    IsEntireMvCharSeries (ofRealSeq allOneSeq) ∧
      (∀ z : EuclideanSpace ℝ (Fin 1),
        mvCharSeriesReal (ofRealSeq allOneSeq) z = Complex.exp (Complex.I * (z 0 : ℂ))) ∧
      ¬ Integrable (mvCharSeriesReal (ofRealSeq allOneSeq)) volume ∧
      ¬ MemLp (mvCharSeriesReal (ofRealSeq allOneSeq)) 2 volume ∧
      RepresentsMvMoments (Measure.dirac (EuclideanSpace.single 0 1)) allOneSeq ∧
      IsDeterminateMvMomentSeq allOneSeq ∧
      ¬ ∃ g : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞,
        RepresentsMvMoments (volume.withDensity g) allOneSeq := by
  obtain ⟨hs, hval_c⟩ := isEntire_and_mvCharSeriesReal_fin_one_of_mod one_pos (s := allOneSeq)
    (φ := fun u : ℂ ↦ Complex.exp (Complex.I * u))
    (fun _ h ↦ False.elim (h (Nat.mod_one _))) fun u ↦ by
      refine (Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp (Complex.I * u)).congr_fun
        fun k ↦ ?_
      rw [mvCharSeriesTerm_apply, ofRealSeq_apply, allOneSeq_apply]
      simp only [one_mul, Fin.sum_univ_one, Fin.prod_univ_one, Complex.ofReal_one, mul_pow,
        div_eq_mul_inv]; ring
  have hval (z : EuclideanSpace ℝ (Fin 1)) :
      mvCharSeriesReal (ofRealSeq allOneSeq) z = Complex.exp (Complex.I * (z 0 : ℂ)) := hval_c z
  have hnot_int : ¬ Integrable (mvCharSeriesReal (ofRealSeq allOneSeq)) volume := fun h ↦
    not_integrable_fin_one_of_not_integrable_real (fun _ : ℝ ↦ (1 : ℝ)) (fun _ ↦ rfl)
      not_integrable_const_one_real (h.norm.congr (.of_forall fun z ↦ by
        dsimp; rw [hval z, mul_comm, Complex.norm_exp_ofReal_mul_I]))
  have hnot_l2 : ¬ MemLp (mvCharSeriesReal (ofRealSeq allOneSeq)) 2 volume := fun h2 ↦
    not_integrable_fin_one_of_not_integrable_real (fun _ : ℝ ↦ (1 : ℝ)) (fun _ ↦ rfl)
      not_integrable_const_one_real (((memLp_two_iff_integrable_sq_norm
        (continuous_mvCharSeriesReal hs).aestronglyMeasurable).mp h2).congr
        (.of_forall fun z ↦ by
          dsimp; rw [hval z, mul_comm, Complex.norm_exp_ofReal_mul_I, one_pow]))
  have hchar (z : EuclideanSpace ℝ (Fin 1)) :
      charFun (Measure.dirac (EuclideanSpace.single 0 1)) z =
        mvCharSeriesReal (ofRealSeq allOneSeq) z := by
    rw [charFun_apply, integral_dirac, hval z, EuclideanSpace.inner_single_left]; simp [mul_comm]
  obtain ⟨hrep, hdet⟩ := representsMvMoments_and_isDeterminate_of_charFun_eq_entire hs hchar
  have hno_ac : ¬ ∃ g : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞,
      RepresentsMvMoments (volume.withDensity g) allOneSeq := by
    rintro ⟨g, hg⟩
    have hsgl := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 1)) ↦
        μ {EuclideanSpace.single 0 1}) ((isDeterminateMvMomentSeq_iff.mp hdet).2
      (volume.withDensity g) (Measure.dirac (EuclideanSpace.single 0 1)) hg hrep)
    rw [withDensity_apply' g _, setLIntegral_measure_zero _ _ (measure_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply] at hsgl
    exact zero_ne_one hsgl
  exact ⟨hs, hval, hnot_int, hnot_l2, hrep, hdet, hno_ac⟩

/-! ### 4. Unit-Interval Indicator `χ_{[0,1]}` (`s_k = (k + 1)⁻¹`, `f ∈ L² \ L¹`) -/

/-- Moment sequence `s_k = (k + 1)⁻¹` of Lebesgue measure restricted to `[0, 1]`. -/
noncomputable def unitIntervalMomentSeq (α : Fin 1 → ℕ) : ℝ := ((α 0 + 1 : ℝ))⁻¹

/-- Definitional unfolding of `Papers.arxiv_2411_03145.unitIntervalMomentSeq`. -/
theorem unitIntervalMomentSeq_def :
    unitIntervalMomentSeq = fun α ↦ ((α 0 + 1 : ℝ))⁻¹ := by rfl

@[simp, grind =]
theorem unitIntervalMomentSeq_apply (α : Fin 1 → ℕ) :
    unitIntervalMomentSeq α = ((α 0 + 1 : ℝ))⁻¹ := by rfl

/-- Example 4.7: `s_k = (k + 1)⁻¹` has entire `(exp(iz) - 1) / (iz) ∈ L²(ℝ) \ L¹(ℝ)` and is
determinately represented by `volume.withDensity (Set.Icc 0 1 indicator)`. -/
theorem unitIntervalMomentSeq_indicator_l2 :
    IsEntireMvCharSeries (ofRealSeq unitIntervalMomentSeq) ∧
      (∀ z : EuclideanSpace ℝ (Fin 1),
        mvCharSeriesReal (ofRealSeq unitIntervalMomentSeq) z =
          if z 0 = 0 then 1
          else (Complex.exp (Complex.I * (z 0 : ℂ)) - 1) / (Complex.I * (z 0 : ℂ))) ∧
      ¬ Integrable (mvCharSeriesReal (ofRealSeq unitIntervalMomentSeq)) volume ∧
      MemLp (mvCharSeriesReal (ofRealSeq unitIntervalMomentSeq)) 2 volume ∧
      RepresentsMvMoments
        (volume.withDensity fun x ↦ if x 0 ∈ Set.Icc (0 : ℝ) 1 then 1 else 0)
        unitIntervalMomentSeq ∧
      IsDeterminateMvMomentSeq unitIntervalMomentSeq := by
  obtain ⟨hs, hval_c⟩ := isEntire_and_mvCharSeriesReal_fin_one_of_mod one_pos
    (s := unitIntervalMomentSeq)
    (φ := fun u : ℂ ↦ if u = 0 then 1 else (Complex.exp (Complex.I * u) - 1) / (Complex.I * u))
    (fun _ h ↦ False.elim (h (Nat.mod_one _))) fun u ↦ by
      by_cases hu : u = 0
      · subst hu; simp only [↓reduceIte]
        exact (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun k ↦ by
          by_cases hk0 : k = 0 <;> simp [mvCharSeriesTerm_apply, hk0]
      · simp only [hu, ↓reduceIte, div_eq_inv_mul]
        have hIu : Complex.I * u ≠ 0 := mul_ne_zero Complex.I_ne_zero hu
        have hshift : HasSum (fun k : ℕ ↦ (Complex.I * u) ^ (k + 1) / ((k + 1).factorial : ℂ))
            (Complex.exp (Complex.I * u) - 1) := by
          have h := (hasSum_nat_add_iff' 1).mpr
            (Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp (Complex.I * u))
          simpa only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one,
            div_one] using h
        refine (hshift.mul_left (Complex.I * u)⁻¹).congr_fun fun k ↦ ?_
        rw [mvCharSeriesTerm_apply, ofRealSeq_apply, unitIntervalMomentSeq_apply]
        have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hk1_ne : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        simp only [one_mul, Fin.sum_univ_one, Fin.prod_univ_one, Nat.factorial_succ]
        push_cast; rw [pow_succ, mul_pow]; field_simp [hIu, hk_ne, hk1_ne]
  have hval (z : EuclideanSpace ℝ (Fin 1)) :
      mvCharSeriesReal (ofRealSeq unitIntervalMomentSeq) z =
        if z 0 = 0 then 1
        else (Complex.exp (Complex.I * (z 0 : ℂ)) - 1) / (Complex.I * (z 0 : ℂ)) := by
    simpa [Complex.ofReal_eq_zero] using hval_c z
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
  have hS_meas : MeasurableSet S :=
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).measurable
  let ρ : EuclideanSpace ℝ (Fin 1) → ℝ≥0∞ := fun x ↦ if x 0 ∈ Set.Icc (0 : ℝ) 1 then 1 else 0
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.withDensity ρ
  have hρ_eq : ρ = S.indicator (fun _ ↦ 1) := by ext x; simp [ρ, S, Set.indicator]
  have hpre : S = euclideanFinOneEquiv ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x; simp [S, euclideanFinOneEquiv_apply]
  have hμ_univ : μ Set.univ = 1 := by
    dsimp [μ]; rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hρ_eq,
      lintegral_indicator hS_meas, setLIntegral_one, hpre,
      euclideanFinOneEquiv.measurePreserving.measure_preimage
        measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]; norm_num
  have hμ_fin : IsFiniteMeasure μ := ⟨hμ_univ ▸ ENNReal.one_lt_top⟩
  have hchar (z : EuclideanSpace ℝ (Fin 1)) :
      charFun μ z = mvCharSeriesReal (ofRealSeq unitIntervalMomentSeq) z := by
    rw [charFun_apply, hval z]; dsimp [μ]
    rw [hρ_eq, withDensity_indicator hS_meas,
      show (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ≥0∞)) = 1 from rfl, withDensity_one,
      ← setIntegral_univ, Measure.restrict_restrict MeasurableSet.univ, Set.univ_inter]
    have hset_eq : (∫ x in S, Complex.exp ((inner ℝ x z : ℂ) * Complex.I)) =
        ∫ t in Set.Icc (0 : ℝ) 1, Complex.exp ((t * z 0 : ℝ) * Complex.I) := by
      rw [hpre]
      refine (setIntegral_congr_fun (measurableSet_Icc.preimage
        euclideanFinOneEquiv.continuous.measurable) fun x _ ↦ ?_).trans
        (euclideanFinOneEquiv.measurePreserving.setIntegral_preimage_emb
          euclideanFinOneEquiv.toHomeomorph.measurableEmbedding
          (fun t : ℝ ↦ Complex.exp ((t * z 0 : ℝ) * Complex.I)) (Set.Icc (0 : ℝ) 1))
      simp [euclideanFinOneEquiv_apply, PiLp.inner_apply, mul_comm]
    rw [hset_eq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    by_cases hz : z 0 = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte]
      have hIz : Complex.I * (z 0 : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hz)
      have hderiv (t : ℝ) (_ : t ∈ Set.uIcc (0 : ℝ) 1) : HasDerivAt
          (fun s : ℝ ↦ Complex.exp (Complex.I * (z 0 : ℂ) * (s : ℂ)) / (Complex.I * (z 0 : ℂ)))
          (Complex.exp ((t * z 0 : ℝ) * Complex.I)) t := by
        have hlin : HasDerivAt (fun s : ℝ ↦ Complex.I * (z 0 : ℂ) * (s : ℂ))
            (Complex.I * (z 0 : ℂ)) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (z 0 : ℂ))
        refine (hlin.cexp.div_const (Complex.I * (z 0 : ℂ))).congr_deriv ?_
        simp only [mul_div_cancel_right₀ _ hIz]; congr 1; push_cast; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv ((by fun_prop : Continuous fun t ↦
        Complex.exp ((t * z 0 : ℝ) * Complex.I)).intervalIntegrable 0 1)]
      simp [sub_div]
  obtain ⟨hrep, hdet⟩ := representsMvMoments_and_isDeterminate_of_charFun_eq_entire hs hchar
  have hbound1 (z : EuclideanSpace ℝ (Fin 1)) :
      ‖mvCharSeriesReal (ofRealSeq unitIntervalMomentSeq) z‖ ≤ 1 := by
    rw [← hchar z]; refine (norm_charFun_le z).trans_eq ?_; simp [Measure.real, hμ_univ]
  have hl2 : MemLp (mvCharSeriesReal (ofRealSeq unitIntervalMomentSeq)) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (continuous_mvCharSeriesReal hs).aestronglyMeasurable]
    refine (integrable_inv_one_add_sq_fin_one.const_mul 8).mono'
      ((continuous_mvCharSeriesReal hs).norm.pow 2).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← div_eq_mul_inv]
    by_cases hz1 : |z 0| ≤ 1
    · have hsq : (z 0) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hz1
      exact (by simpa using pow_le_pow_left₀ (norm_nonneg _) (hbound1 z) 2 :
        ‖mvCharSeriesReal (ofRealSeq unitIntervalMomentSeq) z‖ ^ 2 ≤ 1).trans
        ((one_le_div (by positivity)).mpr (by linarith))
    · push Not at hz1
      have hz0 : z 0 ≠ 0 := fun h0 ↦ by simp [h0] at hz1; linarith
      have hsq : 1 < (z 0) ^ 2 := by rw [← sq_abs]; exact one_lt_pow₀ hz1 two_ne_zero
      have hnorm_le : ‖mvCharSeriesReal (ofRealSeq unitIntervalMomentSeq) z‖ ≤ 2 / |z 0| := by
        rw [hval z, ite_eq_right_iff.mpr fun h ↦ False.elim (hz0 h), norm_div, norm_mul,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans_eq ?_) (abs_nonneg _)
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
      refine (by simpa [div_pow, sq_abs, show (2 : ℝ) ^ 2 = 4 by norm_num] using
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2 :
        ‖mvCharSeriesReal (ofRealSeq unitIntervalMomentSeq) z‖ ^ 2 ≤ 4 / (z 0) ^ 2).trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hnot_int : ¬ Integrable (mvCharSeriesReal (ofRealSeq unitIntervalMomentSeq)) volume := by
    let g : ℝ → ℂ := fun t ↦ if t = 0 then 1 else
      (Complex.exp (Complex.I * (t : ℂ)) - 1) / (Complex.I * (t : ℂ))
    refine not_integrable_fin_one_of_not_integrable_real g hval <|
      not_integrable_of_Ico_norm_ge (fun k ↦ 2 * k * Real.pi + Real.pi / 2)
        (fun k ↦ 2 * k * Real.pi + 3 * Real.pi / 2) (fun k ↦ 1 / (2 * ((k : ℝ) + 1) * Real.pi))
        (fun k ↦ by linarith [Real.pi_pos]) (fun k ↦ by push_cast; linarith [Real.pi_pos])
        (fun _ ↦ by positivity) (fun k t ht ↦ ?_) fun hsum ↦
          Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp <| by
            simpa [Nat.cast_add, Nat.cast_one] using
              (hsum.mul_left 2).congr fun k ↦ by field_simp [Real.pi_ne_zero]; ring)
    have ht_pos : 0 < t := by
      have : (0 : ℝ) ≤ (k : ℝ) * Real.pi := by positivity
      linarith [ht.1, Real.pi_pos]
    have hcos : Real.cos t ≤ 0 := by
      rw [show t = (t - k * (2 * Real.pi)) + k * (2 * Real.pi) by ring, Real.cos_add_nat_mul_two_pi]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1]) (by linarith [ht.2])
    have hnum : 1 ≤ ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ := by
      have hre : (Complex.exp (Complex.I * (t : ℂ)) - 1).re = Real.cos t - 1 := by
        rw [Complex.sub_re, Complex.one_re, mul_comm, Complex.exp_ofReal_mul_I_re]
      calc (1 : ℝ) ≤ |Real.cos t - 1| := by rw [abs_of_nonpos (by linarith)]; linarith
        _ = |(Complex.exp (Complex.I * (t : ℂ)) - 1).re| := by rw [hre]
        _ ≤ ‖Complex.exp (Complex.I * (t : ℂ)) - 1‖ := Complex.abs_re_le_norm _
    dsimp [g]
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (ht_pos.ne' h), norm_div, norm_mul,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    exact (one_div_le_one_div_of_le ht_pos (by linarith [ht.2, Real.pi_pos])).trans
      (div_le_div_of_nonneg_right hnum ht_pos.le)
  exact ⟨hs, hval, hnot_int, hl2, hrep, hdet⟩

end Papers.arxiv_2411_03145
