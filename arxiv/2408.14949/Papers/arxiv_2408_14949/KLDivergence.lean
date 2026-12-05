module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin W Cripps, "The Asymptotic Cost of
   Complexity", arXiv:2408.14949 (v1), https://arxiv.org/abs/2408.14949. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14949.Model
public import PaperLib.InformationTheory.KullbackLeibler.MixtureCovering

import PaperLib.Statistics.Nonparametric.MinimaxLowerBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Kullback–Leibler Pseudodistance, Covering Numbers, and Mixture Bound

Formalizes the Kullback–Leibler divergence $K(p \Vert q)$ and pseudodistance
$d_K(p, q) = \sqrt{K(p \Vert q)}$ on bounded densities, the Hellinger–KL comparison inequalities
(Footnote 9), internal covering and packing numbers ($N_K, D_K, N_h, D_h$), and the finite-mixture
KL approximation bound (Lemma 1) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_14949.klDivDensity`, `Papers.arxiv_2408_14949.klDistDensity`,
  `Papers.arxiv_2408_14949.klDivDensity_eq_integral_log`: Kullback–Leibler divergence,
  pseudodistance $d_K(p, q) = \sqrt{K(p \Vert q)}$, and integral formula.
* `Papers.arxiv_2408_14949.hellingerDistDensity_le_klDistDensity`,
  `Papers.arxiv_2408_14949.klDistDensity_le_sqrt_two_mul_hellingerDistDensity_mul_bound`,
  `Papers.arxiv_2408_14949.footnote_9_kl_hellinger_bounds`: Hellinger–KL comparison inequalities.
* `Papers.arxiv_2408_14949.klCoveringNumber`, `Papers.arxiv_2408_14949.klPackingNumber`,
  `Papers.arxiv_2408_14949.klCoveringEntropy`, `Papers.arxiv_2408_14949.klPackingEntropy`,
  `Papers.arxiv_2408_14949.hellingerCoveringNumber`,
  `Papers.arxiv_2408_14949.hellingerPackingNumber`,
  `Papers.arxiv_2408_14949.hellingerCoveringEntropy`,
  `Papers.arxiv_2408_14949.hellingerPackingEntropy`,
  `Papers.arxiv_2408_14949.exists_finset_klCover`,
  `Papers.arxiv_2408_14949.exists_finset_hellingerPacking`,
  `Papers.arxiv_2408_14949.hellingerCoveringNumber_le_hellingerPackingNumber`,
  `Papers.arxiv_2408_14949.hellingerPackingNumber_le_hellingerCoveringNumber_of_two_mul_lt`,
  `Papers.arxiv_2408_14949.klCoveringNumber_sqrt_two_mul_le_hellingerCoveringNumber`,
  `Papers.arxiv_2408_14949.exists_hellingerPacking_of_lt_coveringNumber`: internal covering and
  packing numbers, metric entropies (Definitions 2–3), and comparison/extraction lemmas.
* `Papers.arxiv_2408_14949.lemma_1_mixture_kl_bound`,
  `Papers.arxiv_2408_14949.lemma_1_covering_kl_bound`: finite-mixture KL approximation bound.

## Source correspondence

From Martin W. Cripps, *"The Asymptotic Cost of Complexity"*, `arXiv:2408.14949v1`:

* Section 4.1, Definitions 2–3 (lines 391–427): `klDivDensity`, `klDistDensity`,
  `klCoveringNumber`, `klPackingNumber`, `klCoveringEntropy`, `klPackingEntropy`,
  `hellingerCoveringNumber`, `hellingerPackingNumber`, `hellingerCoveringEntropy`,
  `hellingerPackingEntropy`, `hellingerCoveringNumber_le_hellingerPackingNumber`,
  `hellingerPackingNumber_le_hellingerCoveringNumber_of_two_mul_lt`.
* Section 4.1, Footnote 9 (`\label{rf}`, lines 398–400):
  `hellingerDistDensity_le_klDistDensity`,
  `klDistDensity_le_sqrt_two_mul_hellingerDistDensity_mul_bound`,
  `footnote_9_kl_hellinger_bounds`.
* Section 4.1, Lemma 1 (`\label{sb}`, line 452, Appendix A.2 lines 943–958):
  `lemma_1_mixture_kl_bound`, `lemma_1_covering_kl_bound`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2408_14949

/-! ### 1. Kullback–Leibler Divergence, Pseudodistance, and Footnote 9 Comparison -/

section KLDivergenceAndComparison

/-- The Kullback–Leibler divergence $K(p \Vert q) = \int p \log(p / q) \, d\nu$ between two
bounded densities. -/
@[expose]
noncomputable def klDivDensity {a b M : ℝ} (p q : BoundedDensity a b M) : ℝ :=
  (InformationTheory.klDiv p.toMeasure q.toMeasure).toReal

/-- Definitional unfolding of `klDivDensity`. -/
theorem klDivDensity_def {a b M : ℝ} (p q : BoundedDensity a b M) :
    klDivDensity p q = (InformationTheory.klDiv p.toMeasure q.toMeasure).toReal := rfl

/-- The Kullback–Leibler pseudodistance $d_K(p, q) = \sqrt{K(p \Vert q)}$ between two bounded
densities. -/
@[expose]
noncomputable def klDistDensity {a b M : ℝ} (p q : BoundedDensity a b M) : ℝ :=
  Real.sqrt (klDivDensity p q)

/-- Definitional unfolding of `klDistDensity`. -/
theorem klDistDensity_def {a b M : ℝ} (p q : BoundedDensity a b M) :
    klDistDensity p q = Real.sqrt (klDivDensity p q) := rfl

/-- `klDivDensity` is always nonnegative. -/
theorem klDivDensity_nonneg {a b M : ℝ} (p q : BoundedDensity a b M) : 0 ≤ klDivDensity p q :=
  ENNReal.toReal_nonneg

/-- `klDivDensity` from any density to itself is zero. -/
@[simp, grind =]
theorem klDivDensity_self {a b M : ℝ} (p : BoundedDensity a b M) : klDivDensity p p = 0 := by
  simp [klDivDensity_def]

/-- `klDistDensity` is always nonnegative. -/
theorem klDistDensity_nonneg {a b M : ℝ} (p q : BoundedDensity a b M) : 0 ≤ klDistDensity p q :=
  Real.sqrt_nonneg _

/-- `klDistDensity` from any density to itself is zero. -/
@[simp, grind =]
theorem klDistDensity_self {a b M : ℝ} (p : BoundedDensity a b M) : klDistDensity p p = 0 := by
  simp [klDistDensity_def]

/-- Squaring `klDistDensity` recovers `klDivDensity`. -/
theorem klDistDensity_sq {a b M : ℝ} (p q : BoundedDensity a b M) :
    klDistDensity p q ^ 2 = klDivDensity p q :=
  Real.sq_sqrt (klDivDensity_nonneg p q)

/-- `ENNReal.ofReal (klDivDensity p q)` equals `InformationTheory.klDiv p.toMeasure q.toMeasure`
when `a < b`. -/
theorem ofReal_klDivDensity {a b M : ℝ} (hab : a < b) (p q : BoundedDensity a b M) :
    ENNReal.ofReal (klDivDensity p q) = InformationTheory.klDiv p.toMeasure q.toMeasure :=
  ENNReal.ofReal_toReal (klDiv_toMeasure_ne_top hab q p)

/-- Integral formula $K(p \Vert q) = \int p \log(p / q) \, d\nu$ for bounded densities on
`[a, b]`. -/
theorem klDivDensity_eq_integral_log {a b M : ℝ} (hab : a < b)
    (p q : BoundedDensity a b M) :
    klDivDensity p q =
      ∫ x : Set.Icc a b, p x * Real.log (p x / q x) ∂(intervalLebesgue a b) := by
  have : Fact (a < b) := ⟨hab⟩
  let ν₀ := intervalLebesgue a b
  have hpq : p.toMeasure ≪ q.toMeasure :=
    (InformationTheory.klDiv_ne_top_iff.mp (klDiv_toMeasure_ne_top hab q p)).1
  have hrn_pq := Measure.rnDeriv_withDensity_right p.toMeasure ν₀
    q.measurable_toFun.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (q.pos hab x)).ne')
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have hrn_p := Measure.rnDeriv_withDensity₀ ν₀ p.measurable_toFun.ennreal_ofReal.aemeasurable
  have hllr_ae : MeasureTheory.llr p.toMeasure q.toMeasure =ᵐ[p.toMeasure]
      fun x ↦ Real.log (p x / q x) := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [hrn_pq, hrn_p] with x hxpq hxp
    simp only [MeasureTheory.llr_def]
    congr 1
    change (p.toMeasure.rnDeriv (ν₀.withDensity fun y ↦ ENNReal.ofReal (q.toFun y)) x).toReal = _
    rw [hxpq]
    change ((ENNReal.ofReal (q.toFun x))⁻¹ *
      ((ν₀.withDensity fun y ↦ ENNReal.ofReal (p.toFun y)).rnDeriv ν₀ x)).toReal = _
    rw [hxp]; simp only [BoundedDensity.toFun_eq_coe]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (q.nonneg hab x),
      ENNReal.toReal_ofReal (p.nonneg hab x), inv_mul_eq_div]
  rw [klDivDensity_def, InformationTheory.toReal_klDiv_of_measure_eq hpq (by simp),
    integral_congr_ae hllr_ae, BoundedDensity.toMeasure_def]
  simp_rw [← BoundedDensity.toFun_eq_coe]
  rw [integral_withDensity_eq_integral_toReal_smul p.measurable_toFun.ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [BoundedDensity.toFun_eq_coe, ENNReal.toReal_ofReal (p.nonneg hab x), smul_eq_mul]

/-- Lower comparison in Footnote 9 (`\label{rf}`): $h(p, q) \le d_K(p, q)$. -/
theorem hellingerDistDensity_le_klDistDensity {a b M : ℝ} (hab : a < b)
    (p q : BoundedDensity a b M) :
    hellingerDistDensity p q ≤ klDistDensity p q := by
  have hsq : hellingerSqDensity p q ≤ klDivDensity p q := by
    rw [← hellingerSq_toMeasure_eq hab p q, klDivDensity_def]
    have hle := InformationTheory.ofReal_hellingerSq_le_klDiv p.toMeasure q.toMeasure
    have h1 := ENNReal.toReal_mono (klDiv_toMeasure_ne_top hab q p) hle
    rwa [ENNReal.toReal_ofReal (InformationTheory.hellingerSq_nonneg _ _)] at h1
  exact Real.sqrt_le_sqrt hsq

private lemma klFun_sq_le_two_of_le_one {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    InformationTheory.klFun (s ^ 2) ≤ 2 * (s - 1) ^ 2 := by
  rcases hs0.eq_or_lt with rfl | hs_pos
  · rw [InformationTheory.klFun_apply]; norm_num
  · let h : ℝ → ℝ := fun t ↦ 3 * t ^ 2 - 4 * t + 1 - 2 * t ^ 2 * Real.log t
    have hh_cont : ContinuousOn h (Set.Ioc 0 1) := by
      refine ContinuousOn.sub ?_ (ContinuousOn.mul (by fun_prop) (Real.continuousOn_log.mono ?_))
      · fun_prop
      · intro t ht; exact ht.1.ne'
    have hh_deriv : ∀ t ∈ interior (Set.Ioc (0 : ℝ) 1),
        HasDerivAt h (4 * t * (1 - t⁻¹ - Real.log t)) t := by
      intro t ht; rw [interior_Ioc] at ht
      have hd1 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2 - 4 * x + 1) (6 * t - 4) t := by
        refine ((((hasDerivAt_pow 2 t).const_mul 3).sub
          ((hasDerivAt_id' t).const_mul 4)).add_const 1).congr_deriv ?_
        ring
      have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2 * Real.log x)
          (4 * t * Real.log t + 2 * t) t := by
        refine (((hasDerivAt_pow 2 t).const_mul 2).mul
          (Real.hasDerivAt_log ht.1.ne')).congr_deriv ?_
        field_simp [ht.1.ne']; ring
      refine (hd1.sub hd2).congr_deriv ?_
      field_simp [ht.1.ne']; ring
    have hant : AntitoneOn h (Set.Ioc 0 1) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) hh_cont
        (fun t ht ↦ (hh_deriv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [(hh_deriv t ht).deriv]
      rw [interior_Ioc] at ht
      have ht0 : 0 < t := ht.1
      have hlog := Real.one_sub_inv_le_log_of_pos ht0
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    have hh_ge : 0 ≤ h s := by
      have h1 : h 1 = 0 := by dsimp [h]; simp; norm_num
      exact h1 ▸ hant ⟨hs_pos, hs1⟩ ⟨zero_lt_one, le_rfl⟩ hs1
    rw [InformationTheory.klFun_apply, Real.log_pow]; push_cast
    dsimp [h] at hh_ge; linarith

private lemma klFun_sq_le_two_mul_of_one_le {s : ℝ} (hs1 : 1 ≤ s) :
    InformationTheory.klFun (s ^ 2) ≤ 2 * s * (s - 1) ^ 2 := by
  let k : ℝ → ℝ := fun t ↦ 2 * t ^ 3 - 3 * t ^ 2 + 2 * t - 1 - 2 * t ^ 2 * Real.log t
  let k' : ℝ → ℝ := fun t ↦ 6 * t ^ 2 - 8 * t + 2 - 4 * t * Real.log t
  have hk'_cont : ContinuousOn k' (Set.Ici 1) := by
    refine ContinuousOn.sub (by fun_prop) (ContinuousOn.mul (by fun_prop)
      (Real.continuousOn_log.mono ?_))
    intro t ht; exact (zero_lt_one.trans_le ht).ne'
  have hk'_deriv : ∀ t ∈ interior (Set.Ici (1 : ℝ)),
      HasDerivAt k' (12 * (t - 1) - 4 * Real.log t) t := by
    intro t ht; rw [interior_Ici] at ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hd1 : HasDerivAt (fun x : ℝ ↦ 6 * x ^ 2 - 8 * x + 2) (12 * t - 8) t := by
      refine ((((hasDerivAt_pow 2 t).const_mul 6).sub
        ((hasDerivAt_id' t).const_mul 8)).add_const 2).congr_deriv ?_
      ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ 4 * x * Real.log x) (4 * Real.log t + 4) t := by
      refine (((hasDerivAt_id' t).const_mul 4).mul
        (Real.hasDerivAt_log ht0.ne')).congr_deriv ?_
      field_simp [ht0.ne']
    refine (hd1.sub hd2).congr_deriv ?_
    ring
  have hk'_mono : MonotoneOn k' (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hk'_cont
      (fun t ht ↦ (hk'_deriv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hk'_deriv t ht).deriv]
    rw [interior_Ici, Set.mem_Ioi] at ht
    linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans ht)]
  have hk'_nn : ∀ t ∈ Set.Ici (1 : ℝ), 0 ≤ k' t := fun t ht ↦ by
    have h1 : k' 1 = 0 := by dsimp [k']; simp; norm_num
    exact h1 ▸ hk'_mono le_rfl ht ht
  have hk_cont : ContinuousOn k (Set.Ici 1) := by
    refine ContinuousOn.sub (by fun_prop) (ContinuousOn.mul (by fun_prop)
      (Real.continuousOn_log.mono ?_))
    intro t ht; exact (zero_lt_one.trans_le ht).ne'
  have hk_deriv : ∀ t ∈ interior (Set.Ici (1 : ℝ)), HasDerivAt k (k' t) t := by
    intro t ht; rw [interior_Ici] at ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hd1 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 3 - 3 * x ^ 2 + 2 * x - 1)
        (6 * t ^ 2 - 6 * t + 2) t := by
      refine (((((hasDerivAt_pow 3 t).const_mul 2).sub
        ((hasDerivAt_pow 2 t).const_mul 3)).add
        ((hasDerivAt_id' t).const_mul 2)).sub_const 1).congr_deriv ?_
      ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ 2 * x ^ 2 * Real.log x)
        (4 * t * Real.log t + 2 * t) t := by
      refine (((hasDerivAt_pow 2 t).const_mul 2).mul
        (Real.hasDerivAt_log ht0.ne')).congr_deriv ?_
      field_simp [ht0.ne']; ring
    refine (hd1.sub hd2).congr_deriv ?_
    dsimp [k']; ring
  have hk_mono : MonotoneOn k (Set.Ici 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1) hk_cont
      (fun t ht ↦ (hk_deriv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hk_deriv t ht).deriv]
    exact hk'_nn t (interior_subset ht)
  have hk_ge : 0 ≤ k s := by
    have h1 : k 1 = 0 := by dsimp [k]; simp; norm_num
    exact h1 ▸ hk_mono le_rfl hs1 hs1
  rw [InformationTheory.klFun_apply, Real.log_pow]; push_cast
  dsimp [k] at hk_ge; linarith

/-- Upper comparison in Footnote 9 (`\label{rf}`): if `1 ≤ B` and `p(x) / q(x) ≤ B ^ 2` for all
`x`, then $d_K(p, q) \le \sqrt{2} \, h(p, q) \, B$. -/
theorem klDistDensity_le_sqrt_two_mul_hellingerDistDensity_mul_bound {a b M B : ℝ} (hab : a < b)
    (hB : 1 ≤ B) (p q : BoundedDensity a b M)
    (hratio : ∀ x : Set.Icc a b, p x / q x ≤ B ^ 2) :
    klDistDensity p q ≤ Real.sqrt 2 * hellingerDistDensity p q * B := by
  have : Fact (a < b) := ⟨hab⟩
  let ν₀ := intervalLebesgue a b
  have hM : 0 < M := p.pos_M hab
  have hB0 : 0 < B := zero_lt_one.trans_le hB
  have hpq : p.toMeasure ≪ q.toMeasure :=
    (InformationTheory.klDiv_ne_top_iff.mp (klDiv_toMeasure_ne_top hab q p)).1
  have hrn_pq := Measure.rnDeriv_withDensity_right p.toMeasure ν₀
    q.measurable_toFun.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x ↦ (ENNReal.ofReal_pos.mpr (q.pos hab x)).ne')
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have hrn_p := Measure.rnDeriv_withDensity₀ ν₀ p.measurable_toFun.ennreal_ofReal.aemeasurable
  have hrn_ae :
      (fun x ↦ ENNReal.ofReal (InformationTheory.klFun (p.toMeasure.rnDeriv q.toMeasure x).toReal))
        =ᵐ[q.toMeasure]
      fun x ↦ ENNReal.ofReal (InformationTheory.klFun (p x / q x)) := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [hrn_pq, hrn_p] with x hxpq hxp
    congr 2
    change (p.toMeasure.rnDeriv (ν₀.withDensity fun y ↦ ENNReal.ofReal (q.toFun y)) x).toReal = _
    rw [hxpq]
    change ((ENNReal.ofReal (q.toFun x))⁻¹ *
      ((ν₀.withDensity fun y ↦ ENNReal.ofReal (p.toFun y)).rnDeriv ν₀ x)).toReal = _
    rw [hxp]; simp only [BoundedDensity.toFun_eq_coe]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (q.nonneg hab x),
      ENNReal.toReal_ofReal (p.nonneg hab x), inv_mul_eq_div]
  have hint_kl :
      Integrable (fun x : Set.Icc a b ↦ q x * InformationTheory.klFun (p x / q x)) ν₀ := by
    refine (integrable_const (M * (M ^ 2 + 1) ^ 2)).mono'
      ((q.measurable_toFun.mul (InformationTheory.measurable_klFun.comp
        (p.measurable_toFun.div q.measurable_toFun)))).aestronglyMeasurable ?_
    filter_upwards with x
    have hu_nn : 0 ≤ p x / q x := div_nonneg (p.nonneg hab x) (q.nonneg hab x)
    have hkl_nn : 0 ≤ InformationTheory.klFun (p x / q x) := InformationTheory.klFun_nonneg hu_nn
    rw [Real.norm_of_nonneg (mul_nonneg (q.nonneg hab x) hkl_nn)]
    have hu_le : p x / q x ≤ M ^ 2 := by
      calc p x / q x ≤ M / M⁻¹ :=
            div_le_div₀ hM.le (p.upper_bound_coe x) (inv_pos.mpr hM) (q.lower_bound_coe x)
        _ = M ^ 2 := by field_simp [hM.ne']
    have hkl_le : InformationTheory.klFun (p x / q x) ≤ (p x / q x - 1) ^ 2 := by
      rw [InformationTheory.klFun_apply]
      rcases hu_nn.eq_or_lt with hu0 | hu_pos
      · rw [← hu0]; norm_num
      · nlinarith [Real.log_le_sub_one_of_pos hu_pos]
    exact mul_le_mul (q.upper_bound_coe x) (hkl_le.trans (by nlinarith)) hkl_nn hM.le
  have hkl_eq : klDivDensity p q =
      ∫ x : Set.Icc a b, q x * InformationTheory.klFun (p x / q x) ∂ν₀ := by
    rw [klDivDensity_def, InformationTheory.klDiv_eq_lintegral_klFun_of_ac hpq,
      lintegral_congr_ae hrn_ae, BoundedDensity.toMeasure_def]
    simp_rw [← BoundedDensity.toFun_eq_coe]
    have hg_meas : AEMeasurable
        (fun x : Set.Icc a b ↦ ENNReal.ofReal (InformationTheory.klFun (p.toFun x / q.toFun x)))
        ν₀ :=
      (InformationTheory.measurable_klFun.comp
        (p.measurable_toFun.div q.measurable_toFun)).ennreal_ofReal.aemeasurable
    rw [lintegral_withDensity_eq_lintegral_mul₀
      q.measurable_toFun.ennreal_ofReal.aemeasurable hg_meas]
    simp_rw [BoundedDensity.toFun_eq_coe]
    simp only [Pi.mul_apply]
    have hcongr : (fun x : Set.Icc a b ↦ ENNReal.ofReal (q x) *
          ENNReal.ofReal (InformationTheory.klFun (p x / q x))) =
        fun x ↦ ENNReal.ofReal (q x * InformationTheory.klFun (p x / q x)) := by
      ext x; rw [← ENNReal.ofReal_mul (q.nonneg hab x)]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hint_kl
      (ae_of_all _ fun x ↦ mul_nonneg (q.nonneg hab x)
        (InformationTheory.klFun_nonneg (div_nonneg (p.nonneg hab x) (q.nonneg hab x)))),
      ENNReal.toReal_ofReal (integral_nonneg fun x ↦ mul_nonneg (q.nonneg hab x)
        (InformationTheory.klFun_nonneg (div_nonneg (p.nonneg hab x) (q.nonneg hab x))))]
  have hint_hell :
      Integrable (fun x : Set.Icc a b ↦ (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2) ν₀ := by
    have heq : (fun x : Set.Icc a b ↦ (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2) =
        fun x ↦ p x + q x - 2 * Real.sqrt (p x * q x) := by
      ext x; rw [sub_sq, Real.sq_sqrt (p.nonneg hab x), Real.sq_sqrt (q.nonneg hab x),
        Real.sqrt_mul (p.nonneg hab x)]; ring
    rw [heq]
    exact (p.integrable.add q.integrable).sub ((integrable_sqrt_mul_density hab p q).const_mul 2)
  have hdiv_le : klDivDensity p q ≤ 2 * B ^ 2 * hellingerSqDensity p q := by
    rw [hkl_eq, hellingerSqDensity_def, ← integral_const_mul]
    refine integral_mono hint_kl (hint_hell.const_mul (2 * B ^ 2)) fun x ↦ ?_
    set s : ℝ := Real.sqrt (p x / q x)
    have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
    have hs_sq : s ^ 2 = p x / q x := Real.sq_sqrt (div_nonneg (p.nonneg hab x) (q.nonneg hab x))
    have hs_le_B : s ≤ B := by
      rw [← Real.sqrt_sq hB0.le]; exact Real.sqrt_le_sqrt (hratio x)
    have hkl_s : InformationTheory.klFun (p x / q x) ≤ 2 * B * (s - 1) ^ 2 := by
      rw [← hs_sq]
      rcases le_or_gt s 1 with hs1 | hs1
      · calc InformationTheory.klFun (s ^ 2)
            ≤ 2 * (s - 1) ^ 2 := klFun_sq_le_two_of_le_one hs_nn hs1
          _ = 2 * 1 * (s - 1) ^ 2 := by ring
          _ ≤ 2 * B * (s - 1) ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hB zero_le_two) (sq_nonneg _)
      · exact (klFun_sq_le_two_mul_of_one_le hs1.le).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le_B zero_le_two) (sq_nonneg _))
    have hqx : 0 < q x := q.pos hab x
    have hsq_id : q x * (s - 1) ^ 2 = (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 := by
      have hs_eq : s = Real.sqrt (p x) / Real.sqrt (q x) := Real.sqrt_div (p.nonneg hab x) (q x)
      rw [hs_eq, div_sub_one (Real.sqrt_pos.mpr hqx).ne', div_pow, Real.sq_sqrt hqx.le]
      field_simp [hqx.ne']
    calc q x * InformationTheory.klFun (p x / q x)
        ≤ q x * (2 * B * (s - 1) ^ 2) := mul_le_mul_of_nonneg_left hkl_s hqx.le
      _ = 2 * B * (q x * (s - 1) ^ 2) := by ring
      _ = 2 * B * (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 := by rw [hsq_id]
      _ ≤ 2 * B ^ 2 * (Real.sqrt (p x) - Real.sqrt (q x)) ^ 2 := by
          have hBB : B ≤ B ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBB zero_le_two) (sq_nonneg _)
  calc klDistDensity p q = Real.sqrt (klDivDensity p q) := rfl
    _ ≤ Real.sqrt (2 * B ^ 2 * hellingerSqDensity p q) := Real.sqrt_le_sqrt hdiv_le
    _ = Real.sqrt 2 * Real.sqrt (hellingerSqDensity p q) * Real.sqrt (B ^ 2) := by
        rw [show 2 * B ^ 2 * hellingerSqDensity p q = 2 * hellingerSqDensity p q * B ^ 2 by ring,
          Real.sqrt_mul (mul_nonneg zero_le_two (hellingerSqDensity_nonneg p q)),
          Real.sqrt_mul zero_le_two]
    _ = Real.sqrt 2 * hellingerDistDensity p q * B := by
        rw [Real.sqrt_sq hB0.le, hellingerDistDensity_def]

/-- Footnote 9 (`\label{rf}`) for `[M⁻¹, M]`-bounded densities:
$h(p, q) \le d_K(p, q) \le \sqrt{2} \, h(p, q) \, M$. -/
theorem footnote_9_kl_hellinger_bounds {a b M : ℝ} (hab : a < b) (p q : BoundedDensity a b M) :
    hellingerDistDensity p q ≤ klDistDensity p q ∧
      klDistDensity p q ≤ Real.sqrt 2 * hellingerDistDensity p q * M := by
  have hM : 0 < M := p.pos_M hab
  refine ⟨hellingerDistDensity_le_klDistDensity hab p q,
    klDistDensity_le_sqrt_two_mul_hellingerDistDensity_mul_bound hab (p.one_le_M hab) p q ?_⟩
  intro x
  calc p x / q x ≤ M / M⁻¹ :=
        div_le_div₀ hM.le (p.upper_bound_coe x) (inv_pos.mpr hM) (q.lower_bound_coe x)
    _ = M ^ 2 := by field_simp [hM.ne']

end KLDivergenceAndComparison

/-! ### 2. Internal Covering and Packing Numbers in $d_K$ and $h$ -/

section CoveringAndPacking

/-- Internal $\varepsilon$-covering number $N_K(\varepsilon)$ of `P` with respect to
`klDistDensity`. -/
@[expose]
noncomputable def klCoveringNumber {a b M : ℝ} (ε : ℝ) (P : Set (BoundedDensity a b M)) : ℕ∞ :=
  ⨅ (C : Set (BoundedDensity a b M)) (_ : C ⊆ P)
    (_ : ∀ p ∈ P, ∃ c ∈ C, klDistDensity p c ≤ ε), C.encard

/-- Definitional unfolding of `klCoveringNumber`. -/
theorem klCoveringNumber_def {a b M : ℝ} (ε : ℝ) (P : Set (BoundedDensity a b M)) :
    klCoveringNumber ε P =
      ⨅ (C : Set (BoundedDensity a b M)) (_ : C ⊆ P)
        (_ : ∀ p ∈ P, ∃ c ∈ C, klDistDensity p c ≤ ε), C.encard := rfl

/-- Internal $\varepsilon$-packing number $D_K(\varepsilon)$ of `P` with respect to
`klDistDensity`. -/
@[expose]
noncomputable def klPackingNumber {a b M : ℝ} (ε : ℝ) (P : Set (BoundedDensity a b M)) : ℕ∞ :=
  ⨆ (C : Set (BoundedDensity a b M)) (_ : C ⊆ P)
    (_ : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → ε ≤ klDistDensity c₁ c₂), C.encard

/-- Definitional unfolding of `klPackingNumber`. -/
theorem klPackingNumber_def {a b M : ℝ} (ε : ℝ) (P : Set (BoundedDensity a b M)) :
    klPackingNumber ε P =
      ⨆ (C : Set (BoundedDensity a b M)) (_ : C ⊆ P)
        (_ : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → ε ≤ klDistDensity c₁ c₂), C.encard := rfl

/-- Internal $\varepsilon$-covering number $N_h(\varepsilon)$ of `P` with respect to
`hellingerDistDensity`. -/
@[expose]
noncomputable def hellingerCoveringNumber {a b M : ℝ} (ε : ℝ)
    (P : Set (BoundedDensity a b M)) : ℕ∞ :=
  ⨅ (C : Set (BoundedDensity a b M)) (_ : C ⊆ P)
    (_ : ∀ p ∈ P, ∃ c ∈ C, hellingerDistDensity p c ≤ ε), C.encard

/-- Definitional unfolding of `hellingerCoveringNumber`. -/
theorem hellingerCoveringNumber_def {a b M : ℝ} (ε : ℝ) (P : Set (BoundedDensity a b M)) :
    hellingerCoveringNumber ε P =
      ⨅ (C : Set (BoundedDensity a b M)) (_ : C ⊆ P)
        (_ : ∀ p ∈ P, ∃ c ∈ C, hellingerDistDensity p c ≤ ε), C.encard := rfl

/-- Internal $\varepsilon$-packing number $D_h(\varepsilon)$ of `P` with respect to
`hellingerDistDensity`. -/
@[expose]
noncomputable def hellingerPackingNumber {a b M : ℝ} (ε : ℝ)
    (P : Set (BoundedDensity a b M)) : ℕ∞ :=
  ⨆ (C : Set (BoundedDensity a b M)) (_ : C ⊆ P)
    (_ : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → ε ≤ hellingerDistDensity c₁ c₂), C.encard

/-- Definitional unfolding of `hellingerPackingNumber`. -/
theorem hellingerPackingNumber_def {a b M : ℝ} (ε : ℝ) (P : Set (BoundedDensity a b M)) :
    hellingerPackingNumber ε P =
      ⨆ (C : Set (BoundedDensity a b M)) (_ : C ⊆ P)
        (_ : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → ε ≤ hellingerDistDensity c₁ c₂), C.encard := rfl

/-- When `klCoveringNumber ε P ≠ ⊤`, there exists a finite internal $\varepsilon$-cover `G` of `P`
with `G.card = (klCoveringNumber ε P).toNat`. -/
theorem exists_finset_klCover {a b M : ℝ} {ε : ℝ} {P : Set (BoundedDensity a b M)}
    (hfin : klCoveringNumber ε P ≠ ⊤) :
    ∃ G : Finset (BoundedDensity a b M),
      (↑G : Set (BoundedDensity a b M)) ⊆ P ∧
        G.card = (klCoveringNumber ε P).toNat ∧
        ∀ p ∈ P, ∃ q ∈ G, klDistDensity p q ≤ ε := by
  classical
  set k : ℕ := (klCoveringNumber ε P).toNat
  have hk_eq : (k : ℕ∞) = klCoveringNumber ε P := ENat.natCast_toNat hfin
  have hlt : klCoveringNumber ε P < ((k + 1 : ℕ) : ℕ∞) := by
    rw [← hk_eq]; exact Nat.cast_lt.mpr (Nat.lt_succ_self k)
  rw [klCoveringNumber_def] at hlt
  obtain ⟨C, hlt1⟩ := iInf_lt_iff.mp hlt
  obtain ⟨hCP, hlt2⟩ := iInf_lt_iff.mp hlt1
  obtain ⟨hcov, hC_lt⟩ := iInf_lt_iff.mp hlt2
  have hC_fin : C.Finite := Set.encard_lt_top_iff.mp (hC_lt.trans (ENat.natCast_lt_top _))
  refine ⟨hC_fin.toFinset, ?_, ?_, ?_⟩
  · simpa using hCP
  · have hle1 : (k : ℕ∞) ≤ C.encard := by
      rw [hk_eq, klCoveringNumber_def]
      exact iInf_le_of_le C (iInf_le_of_le hCP (iInf_le _ hcov))
    have hcard_eq : (hC_fin.toFinset.card : ℕ∞) = C.encard :=
      hC_fin.encard_eq_coe_toFinset_card.symm
    rw [← hcard_eq] at hle1 hC_lt
    exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hC_lt)) (Nat.cast_le.mp hle1)
  · intro p hp; obtain ⟨c, hcC, hdist⟩ := hcov p hp
    exact ⟨c, hC_fin.mem_toFinset.mpr hcC, hdist⟩

/-- Comparison between $K$-covering numbers and Hellinger covering numbers:
$N_K(\sqrt{2} M \xi) \le N_h(\xi)$. -/
theorem klCoveringNumber_sqrt_two_mul_le_hellingerCoveringNumber {a b M : ℝ} (hab : a < b)
    (ξ : ℝ) (P : Set (BoundedDensity a b M)) :
    klCoveringNumber (Real.sqrt 2 * M * ξ) P ≤ hellingerCoveringNumber ξ P := by
  rw [klCoveringNumber_def, hellingerCoveringNumber_def]
  refine le_iInf fun C ↦ le_iInf fun hCP ↦ le_iInf fun hcov ↦ ?_
  refine iInf_le_of_le C (iInf_le_of_le hCP (iInf_le _ fun p hp ↦ ?_))
  obtain ⟨c, hcC, hdist⟩ := hcov p hp
  refine ⟨c, hcC, (footnote_9_kl_hellinger_bounds hab p c).2.trans ?_⟩
  have hM : 0 ≤ M := (p.pos_M hab).le
  calc Real.sqrt 2 * hellingerDistDensity p c * M
      ≤ Real.sqrt 2 * ξ * M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdist (Real.sqrt_nonneg 2)) hM
    _ = Real.sqrt 2 * M * ξ := by ring

/-- Whenever `0 < ξ` and `(N : ℕ∞) < hellingerCoveringNumber ξ P`, `P` contains a finite
$\xi$-packing of cardinality `N + 1` in `hellingerDistDensity`. -/
theorem exists_hellingerPacking_of_lt_coveringNumber {a b M : ℝ} {ξ : ℝ} (hξ : 0 < ξ)
    {P : Set (BoundedDensity a b M)} {N : ℕ} (hlt : (N : ℕ∞) < hellingerCoveringNumber ξ P) :
    ∃ D : Finset (BoundedDensity a b M),
      (↑D : Set (BoundedDensity a b M)) ⊆ P ∧
        D.card = N + 1 ∧
        ∀ c₁ ∈ D, ∀ c₂ ∈ D, c₁ ≠ c₂ → ξ ≤ hellingerDistDensity c₁ c₂ := by
  classical
  have hstep : ∀ k ≤ N + 1, ∃ x : Fin k → BoundedDensity a b M,
      (∀ i, x i ∈ P) ∧ (∀ i j, i ≠ j → ξ < hellingerDistDensity (x i) (x j)) := by
    intro k; induction k with
    | zero => intro _; exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    | succ m ih =>
      intro hm
      obtain ⟨x, hxP, hx_sep⟩ := ih (by omega)
      let C : Set (BoundedDensity a b M) := ↑(Finset.univ.image x)
      have hCP : C ⊆ P := by
        intro c hc
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hc) with ⟨i, _, rfl⟩
        exact hxP i
      have hC_le : C.encard ≤ (N : ℕ∞) := by
        calc C.encard = ((Finset.univ.image x).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
          _ ≤ (m : ℕ∞) := Nat.cast_le.mpr (Finset.card_image_le.trans (by simp))
          _ ≤ (N : ℕ∞) := Nat.cast_le.mpr (by omega)
      have hnot_cov : ¬ ∀ p ∈ P, ∃ c ∈ C, hellingerDistDensity p c ≤ ξ := by
        intro hcov
        have hle : hellingerCoveringNumber ξ P ≤ C.encard := by
          rw [hellingerCoveringNumber_def]
          exact iInf_le_of_le C (iInf_le_of_le hCP (iInf_le _ hcov))
        exact not_lt_of_ge (hle.trans hC_le) hlt
      push Not at hnot_cov
      obtain ⟨p, hpP, hp_far⟩ := hnot_cov
      refine ⟨Fin.snoc x p, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa using hpP
        · simpa using hxP j
      · intro i j hij
        revert hij
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · refine Fin.lastCases (fun hij ↦ absurd rfl hij) (fun j' _ ↦ ?_) j
          simpa using hp_far (x j')
            (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j')))
        · refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij ↦ ?_) j
          · rw [Fin.snoc_castSucc, Fin.snoc_last, hellingerDistDensity_comm]
            exact hp_far (x i')
              (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ i')))
          · simp only [Fin.snoc_castSucc]
            exact hx_sep i' j' (fun h ↦ hij (congrArg Fin.castSucc h))
  obtain ⟨x, hxP, hx_sep⟩ := hstep (N + 1) le_rfl
  have hx_inj : Function.Injective x := fun i j hij ↦ by
    by_contra hne
    have hpos := hx_sep i j hne
    rw [hij, hellingerDistDensity_self] at hpos
    exact not_lt_of_ge hξ.le hpos
  refine ⟨Finset.univ.image x, ?_, ?_, ?_⟩
  · intro c hc
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hc) with ⟨i, _, rfl⟩
    exact hxP i
  · rw [Finset.card_image_of_injective _ hx_inj, Finset.card_univ, Fintype.card_fin]
  · intro c₁ hc₁ c₂ hc₂ hne
    rcases Finset.mem_image.mp hc₁ with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hc₂ with ⟨j, _, rfl⟩
    exact (hx_sep i j fun hij ↦ hne (congrArg x hij)).le

/-- Covering entropy $\log N_K(\varepsilon)$ of `P` with respect to `klDistDensity`
(Definition 3). -/
@[expose]
noncomputable def klCoveringEntropy {a b M : ℝ} (ε : ℝ) (P : Set (BoundedDensity a b M)) : ℝ :=
  Real.log ((klCoveringNumber ε P).toNat : ℝ)

/-- Definitional unfolding of `klCoveringEntropy`. -/
theorem klCoveringEntropy_def {a b M : ℝ} (ε : ℝ) (P : Set (BoundedDensity a b M)) :
    klCoveringEntropy ε P = Real.log ((klCoveringNumber ε P).toNat : ℝ) := rfl

/-- Packing entropy $\log D_K(\varepsilon)$ of `P` with respect to `klDistDensity`
(Definition 3). -/
@[expose]
noncomputable def klPackingEntropy {a b M : ℝ} (ε : ℝ) (P : Set (BoundedDensity a b M)) : ℝ :=
  Real.log ((klPackingNumber ε P).toNat : ℝ)

/-- Definitional unfolding of `klPackingEntropy`. -/
theorem klPackingEntropy_def {a b M : ℝ} (ε : ℝ) (P : Set (BoundedDensity a b M)) :
    klPackingEntropy ε P = Real.log ((klPackingNumber ε P).toNat : ℝ) := rfl

/-- Covering entropy $\log N_h(\varepsilon)$ of `P` with respect to `hellingerDistDensity`
(Definition 3). -/
@[expose]
noncomputable def hellingerCoveringEntropy {a b M : ℝ} (ε : ℝ)
    (P : Set (BoundedDensity a b M)) : ℝ :=
  Real.log ((hellingerCoveringNumber ε P).toNat : ℝ)

/-- Definitional unfolding of `hellingerCoveringEntropy`. -/
theorem hellingerCoveringEntropy_def {a b M : ℝ} (ε : ℝ) (P : Set (BoundedDensity a b M)) :
    hellingerCoveringEntropy ε P = Real.log ((hellingerCoveringNumber ε P).toNat : ℝ) := rfl

/-- Packing entropy $\log D_h(\varepsilon)$ of `P` with respect to `hellingerDistDensity`
(Definition 3). -/
@[expose]
noncomputable def hellingerPackingEntropy {a b M : ℝ} (ε : ℝ)
    (P : Set (BoundedDensity a b M)) : ℝ :=
  Real.log ((hellingerPackingNumber ε P).toNat : ℝ)

/-- Definitional unfolding of `hellingerPackingEntropy`. -/
theorem hellingerPackingEntropy_def {a b M : ℝ} (ε : ℝ) (P : Set (BoundedDensity a b M)) :
    hellingerPackingEntropy ε P = Real.log ((hellingerPackingNumber ε P).toNat : ℝ) := rfl

/-- Lower covering-packing comparison in Hellinger distance (`PreciseInformation.tex:426, 1147`):
for `0 < ξ`, $N_h(\xi) \le D_h(\xi)$. -/
theorem hellingerCoveringNumber_le_hellingerPackingNumber {a b M : ℝ} {ξ : ℝ} (hξ : 0 < ξ)
    (P : Set (BoundedDensity a b M)) :
    hellingerCoveringNumber ξ P ≤ hellingerPackingNumber ξ P := by
  by_cases htop : hellingerCoveringNumber ξ P = ⊤
  · rw [htop, top_le_iff]
    by_contra hne_top
    set N : ℕ := (hellingerPackingNumber ξ P).toNat
    have hN_eq : (N : ℕ∞) = hellingerPackingNumber ξ P := ENat.natCast_toNat hne_top
    have hlt : (N : ℕ∞) < hellingerCoveringNumber ξ P := by
      rw [htop]; exact ENat.natCast_lt_top N
    obtain ⟨D, hDP, hD_card, hD_sep⟩ := exists_hellingerPacking_of_lt_coveringNumber hξ hlt
    have hle : ((N + 1 : ℕ) : ℕ∞) ≤ hellingerPackingNumber ξ P := by
      rw [hellingerPackingNumber_def]
      refine le_trans ?_ (le_iSup_of_le (↑D : Set (BoundedDensity a b M))
        (le_iSup_of_le hDP (le_iSup_of_le (fun c₁ hc₁ c₂ hc₂ hne ↦
          hD_sep c₁ (Finset.mem_coe.mp hc₁) c₂ (Finset.mem_coe.mp hc₂) hne) le_rfl)))
      rw [Set.encard_coe_eq_coe_finsetCard, hD_card]
    rw [← hN_eq] at hle
    exact absurd (Nat.cast_le.mp hle) (by omega)
  · rcases eq_or_ne (hellingerCoveringNumber ξ P).toNat 0 with hk0 | hk_ne0
    · have h0 : hellingerCoveringNumber ξ P = 0 := by
        rw [← ENat.natCast_toNat htop, hk0, Nat.cast_zero]
      rw [h0]
      exact zero_le
    · set m : ℕ := (hellingerCoveringNumber ξ P).toNat - 1
      have hm_succ : m + 1 = (hellingerCoveringNumber ξ P).toNat := by omega
      have hlt : (m : ℕ∞) < hellingerCoveringNumber ξ P := by
        rw [← ENat.natCast_toNat htop, ← hm_succ]
        exact Nat.cast_lt.mpr (Nat.lt_succ_self m)
      obtain ⟨D, hDP, hD_card, hD_sep⟩ := exists_hellingerPacking_of_lt_coveringNumber hξ hlt
      rw [← ENat.natCast_toNat htop, ← hm_succ, hellingerPackingNumber_def]
      refine le_trans ?_ (le_iSup_of_le (↑D : Set (BoundedDensity a b M))
        (le_iSup_of_le hDP (le_iSup_of_le (fun c₁ hc₁ c₂ hc₂ hne ↦
          hD_sep c₁ (Finset.mem_coe.mp hc₁) c₂ (Finset.mem_coe.mp hc₂) hne) le_rfl)))
      rw [Set.encard_coe_eq_coe_finsetCard, hD_card]

/-- Upper covering-packing comparison in Hellinger distance (`PreciseInformation.tex:426`):
whenever `2 * ε < δ`, $D_h(\delta) \le N_h(\varepsilon)$. -/
theorem hellingerPackingNumber_le_hellingerCoveringNumber_of_two_mul_lt {a b M : ℝ}
    {ε δ : ℝ} (hδ : 2 * ε < δ) (P : Set (BoundedDensity a b M)) :
    hellingerPackingNumber δ P ≤ hellingerCoveringNumber ε P := by
  classical
  simp only [hellingerPackingNumber_def, hellingerCoveringNumber_def, le_iInf_iff, iSup_le_iff]
  intro C hCP hC_cov D hDP hD_sep
  let φ : BoundedDensity a b M → BoundedDensity a b M := fun p ↦
    if hp : p ∈ P then (hC_cov p hp).choose else p
  have hφ_maps : Set.MapsTo φ D C := fun p hp ↦ by
    dsimp [φ]; rw [dite_eq_left (hDP hp)]; exact (hC_cov p (hDP hp)).choose_spec.1
  have hφ_dist : ∀ p ∈ D, hellingerDistDensity p (φ p) ≤ ε := fun p hp ↦ by
    dsimp [φ]; rw [dite_eq_left (hDP hp)]; exact (hC_cov p (hDP hp)).choose_spec.2
  have hφ_inj : Set.InjOn φ D := by
    intro p₁ hp₁ p₂ hp₂ h_eq; by_contra hne
    have htri := hellingerDistDensity_triangle p₁ (φ p₁) p₂
    have h1 := hφ_dist p₁ hp₁; have h2 := hφ_dist p₂ hp₂
    have hsep := hD_sep p₁ hp₁ p₂ hp₂ hne
    rw [h_eq] at htri h1
    rw [hellingerDistDensity_comm (φ p₂) p₂] at htri
    linarith
  exact hφ_inj.encard_image.symm.trans_le (Set.encard_le_encard hφ_maps.image_subset)

/-- When `hellingerPackingNumber ξ P ≠ ⊤`, there exists a finite $\xi$-separated subset `D ⊆ P`
attaining `D.card = (hellingerPackingNumber ξ P).toNat`. -/
theorem exists_finset_hellingerPacking {a b M : ℝ} {ξ : ℝ} {P : Set (BoundedDensity a b M)}
    (hfin : hellingerPackingNumber ξ P ≠ ⊤) :
    ∃ D : Finset (BoundedDensity a b M),
      (↑D : Set (BoundedDensity a b M)) ⊆ P ∧
        D.card = (hellingerPackingNumber ξ P).toNat ∧
        ∀ c₁ ∈ D, ∀ c₂ ∈ D, c₁ ≠ c₂ → ξ ≤ hellingerDistDensity c₁ c₂ := by
  classical
  rcases eq_or_ne (hellingerPackingNumber ξ P).toNat 0 with hk0 | hk_ne0
  · refine ⟨∅, by simp, hk0.symm, fun _ hc ↦ False.elim (Finset.notMem_empty _ hc)⟩
  · set m : ℕ := (hellingerPackingNumber ξ P).toNat - 1
    have hm_succ : m + 1 = (hellingerPackingNumber ξ P).toNat := by omega
    have hlt : (m : ℕ∞) < hellingerPackingNumber ξ P := by
      rw [← ENat.natCast_toNat hfin, ← hm_succ]
      exact Nat.cast_lt.mpr (Nat.lt_succ_self m)
    rw [hellingerPackingNumber_def] at hlt
    obtain ⟨C, hlt1⟩ := lt_iSup_iff.mp hlt
    obtain ⟨hCP, hlt2⟩ := lt_iSup_iff.mp hlt1
    obtain ⟨hsep, hC_gt⟩ := lt_iSup_iff.mp hlt2
    have hC_le : C.encard ≤ ((m + 1 : ℕ) : ℕ∞) := by
      rw [hm_succ, ENat.natCast_toNat hfin, hellingerPackingNumber_def]
      exact le_iSup_of_le C (le_iSup_of_le hCP (le_iSup_of_le hsep le_rfl))
    have hC_fin : C.Finite := Set.encard_lt_top_iff.mp (hC_le.trans_lt (ENat.natCast_lt_top _))
    refine ⟨hC_fin.toFinset, by simpa using hCP, ?_, fun c₁ hc₁ c₂ hc₂ hne ↦
      hsep c₁ (hC_fin.mem_toFinset.mp hc₁) c₂ (hC_fin.mem_toFinset.mp hc₂) hne⟩
    have hcard_eq : (hC_fin.toFinset.card : ℕ∞) = C.encard :=
      hC_fin.encard_eq_coe_toFinset_card.symm
    rw [← hcard_eq] at hC_gt hC_le
    rw [← hm_succ]
    exact Nat.le_antisymm (Nat.cast_le.mp hC_le) (Nat.succ_le_of_lt (Nat.cast_lt.mp hC_gt))

end CoveringAndPacking

/-! ### 3. Finite-Mixture KL Approximation Bound (Lemma 1) -/

section Lemma1

/-- **Lemma 1 (`\label{sb}`, finite-mixture form)**: for any finite collection `G` of bounded
densities containing `q₀`, the KL divergence from `p.iidMeasure t` to the uniform mixture
`InformationTheory.uniformMixture G (fun q ↦ q.iidMeasure t)` is at most
`log |G| + t * klDivDensity p q₀ = log |G| + t * klDistDensity p q₀ ^ 2`. -/
theorem lemma_1_mixture_kl_bound {a b M : ℝ} (hab : a < b) (p : BoundedDensity a b M)
    (G : Finset (BoundedDensity a b M)) {q₀ : BoundedDensity a b M} (hq₀ : q₀ ∈ G) (t : ℕ) :
    (InformationTheory.klDiv (p.iidMeasure t)
        (InformationTheory.uniformMixture G (fun q ↦ q.iidMeasure t))).toReal ≤
      Real.log (G.card : ℝ) + (t : ℝ) * klDistDensity p q₀ ^ 2 := by
  have : Fact (a < b) := ⟨hab⟩
  have hfin : InformationTheory.klDiv (p.iidMeasure t) (q₀.iidMeasure t) ≠ ∞ := by
    rw [BoundedDensity.iidMeasure_def, BoundedDensity.iidMeasure_def]
    exact InformationTheory.klDiv_pi_const_ne_top (klDiv_toMeasure_ne_top hab q₀ p)
  have hmix := InformationTheory.toReal_klDiv_uniformMixture_le hq₀
    (Q := p.iidMeasure t) (P := fun q ↦ q.iidMeasure t) (fun _ _ ↦ inferInstance) hfin
  rw [BoundedDensity.iidMeasure_def, BoundedDensity.iidMeasure_def,
    InformationTheory.toReal_klDiv_pi_fin_const p.toMeasure q₀.toMeasure t,
    ← klDivDensity_def, ← klDistDensity_sq] at hmix
  exact hmix

/-- **Lemma 1 (`\label{sb}`, covering-number form)**: when `klCoveringNumber ε P ≠ ⊤`, there
exists a finite internal $\varepsilon$-cover `G` of `P` with
`G.card = (klCoveringNumber ε P).toNat` such that for every `p ∈ P` and `t : ℕ`, the KL
divergence from `p.iidMeasure t` to the uniform mixture over `G` is at most
`log N_K(ε) + t * ε^2`. -/
theorem lemma_1_covering_kl_bound {a b M ε : ℝ} (hab : a < b)
    {P : Set (BoundedDensity a b M)} (hcov : klCoveringNumber ε P ≠ ⊤) :
    ∃ G : Finset (BoundedDensity a b M),
      (↑G : Set (BoundedDensity a b M)) ⊆ P ∧
        G.card = (klCoveringNumber ε P).toNat ∧
        ∀ p ∈ P, ∀ t : ℕ,
          (InformationTheory.klDiv (p.iidMeasure t)
              (InformationTheory.uniformMixture G (fun q ↦ q.iidMeasure t))).toReal ≤
            Real.log ((klCoveringNumber ε P).toNat : ℝ) + (t : ℝ) * ε ^ 2 := by
  obtain ⟨G, hGP, hG_card, hG_cov⟩ := exists_finset_klCover hcov
  refine ⟨G, hGP, hG_card, fun p hp t ↦ ?_⟩
  obtain ⟨q₀, hq₀, hdist⟩ := hG_cov p hp
  have hsq : klDistDensity p q₀ ^ 2 ≤ ε ^ 2 :=
    pow_le_pow_left₀ (klDistDensity_nonneg p q₀) hdist 2
  calc
    (InformationTheory.klDiv (p.iidMeasure t)
        (InformationTheory.uniformMixture G (fun q ↦ q.iidMeasure t))).toReal
      ≤ Real.log (G.card : ℝ) + (t : ℝ) * klDistDensity p q₀ ^ 2 :=
        lemma_1_mixture_kl_bound hab p G hq₀ t
    _ ≤ Real.log ((klCoveringNumber ε P).toNat : ℝ) + (t : ℝ) * ε ^ 2 := by
        rw [hG_card]
        linarith [mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg t)]

end Lemma1

end Papers.arxiv_2408_14949
