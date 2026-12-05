module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. William Townes, "Exponential tilting of
   subweibull distributions", arXiv:2407.11386, https://arxiv.org/abs/2407.11386. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2407_11386.Subweibull

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Sub-Weibull Hierarchy and Distribution Witnesses

This module formalizes the asymptotic `limsup` characterizations, exponent-lowering and
boundedness corollaries, non-sub-Weibull propagation, and Poisson and exponential distribution
witnesses from Section 3 of F. William Townes, *"Exponential tilting of subweibull distributions"*
(`arXiv:2407.11386v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `Papers.arxiv_2407_11386.isSubweibull_iff_limsup_tail_lt_top`,
  `Papers.arxiv_2407_11386.isSubweibull_iff_limsup_moment_lt_top`,
  `Papers.arxiv_2407_11386.isSubweibull_iff_limsup_bochner_moment_lt_top`,
  `Papers.arxiv_2407_11386.cor_subweibull_tfae`:
  asymptotic `limsup` tail-decay and moment-growth characterizations of `q`-sub-Weibull random
  variables.
- `Papers.arxiv_2407_11386.isStrictlySubweibull_of_isSubweibull_of_lt`:
  strict `r`-sub-Weibullness at any smaller exponent `0 < r < q`.
- `Papers.arxiv_2407_11386.isStrictlySubweibull_of_ae_bdd` and
  `Papers.arxiv_2407_11386.isStrictlySubweibull_of_bdd`:
  strict `q`-sub-Weibullness of bounded random variables for all `q > 0`.
- `Papers.arxiv_2407_11386.not_isSubweibull_of_not_isStrictlySubweibull_pos` and
  `Papers.arxiv_2407_11386.not_isSubweibull_of_not_isStrictlySubweibull`:
  failure of `r`-sub-Weibullness at larger exponents `r > q` when strict `q`-sub-Weibullness
  fails.
- `Papers.arxiv_2407_11386.isStrictlySubweibull_map_cast_poissonMeasure`,
  `Papers.arxiv_2407_11386.not_isSubweibull_map_cast_poissonMeasure`,
  `Papers.arxiv_2407_11386.isBroadlySubweibull_expMeasure`, and
  `Papers.arxiv_2407_11386.not_isSubweibull_expMeasure`:
  complete sub-Weibull classification of Poisson and exponential distributions.

## Source correspondence

- `exp_tilt.tex` (`arXiv:2407.11386v1`), Section 3:
  - Corollary 1: `isSubweibull_iff_limsup_tail_lt_top`,
    `isSubweibull_iff_limsup_moment_lt_top`, `isSubweibull_iff_limsup_bochner_moment_lt_top`,
    `cor_subweibull_tfae`.
  - Corollary 2: `isStrictlySubweibull_of_isSubweibull_of_lt`.
  - Corollary 3: `isStrictlySubweibull_of_ae_bdd`,
    `isStrictlySubweibull_of_bdd`.
  - Corollary 4: `not_isSubweibull_of_not_isStrictlySubweibull_pos`,
    `not_isSubweibull_of_not_isStrictlySubweibull`, `limsup_tail_eq_top_of_not_isSubweibull`.
  - Proposition 3.2: `isStrictlySubweibull_map_cast_poissonMeasure`,
    `not_isSubweibull_map_cast_poissonMeasure`, `isSubweibull_map_cast_poissonMeasure_iff`,
    `isStrictlySubweibull_map_cast_poissonMeasure_iff`,
    `not_isBroadlySubweibull_map_cast_poissonMeasure`.
  - Broadly `1`-sub-Weibull exponential witness: `isBroadlySubweibull_expMeasure`,
    `not_isSubweibull_expMeasure`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2407_11386

variable {Ω : Type*} [MeasurableSpace Ω] {X : Ω → ℝ} {μ : Measure Ω}

/-! ### Asymptotic `limsup` characterizations -/

private lemma eventually_lt_ofReal_of_limsup_lt_top {β : Type*} {f : Filter β} {u : β → ℝ≥0∞}
    (hlim : Filter.limsup u f < ⊤) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in f, u x < ENNReal.ofReal C := by
  let L : ℝ≥0∞ := Filter.limsup u f
  let C : ℝ := L.toReal + 1
  have hC0 : 0 < C := add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one
  have hLC : L < ENNReal.ofReal C := by
    have hL_eq : L = ENNReal.ofReal L.toReal := (ENNReal.ofReal_toReal hlim.ne).symm
    rw [hL_eq, ENNReal.ofReal_lt_ofReal_iff hC0]
    exact lt_add_one _
  exact ⟨C, hC0, eventually_lt_of_limsup_lt hLC (by isBoundedDefault)⟩

/-- A random variable on a probability space is `q`-sub-Weibull (`q > 0`) if and only if there
exists `K > 0` such that `limsup_{t → ∞} P(|X| > t) * exp((t / K)^q) < ∞`. -/
theorem isSubweibull_iff_limsup_tail_lt_top [IsProbabilityMeasure μ] {q : ℝ}
    (hX : AEMeasurable X μ) (hq : 0 < q) :
    IsSubweibull q X μ ↔
      ∃ K > 0, Filter.limsup (fun t : ℝ ↦
        ENNReal.ofReal (μ.real {ω | t < |X ω|} * Real.exp ((t / K) ^ q))) Filter.atTop < ⊤ := by
  constructor
  · intro hsub
    obtain ⟨K, hK, htail⟩ := (isSubweibull_iff_tail_bound hX hq).mp hsub
    refine ⟨K, hK, ?_⟩
    have hle : Filter.limsup (fun t : ℝ ↦
        ENNReal.ofReal (μ.real {ω | t < |X ω|} * Real.exp ((t / K) ^ q))) Filter.atTop ≤
        ENNReal.ofReal 2 := by
      refine limsup_le_of_le (by isBoundedDefault) ?_
      refine eventually_atTop.mpr ⟨0, fun t ht ↦ ENNReal.ofReal_le_ofReal ?_⟩
      have hexp := mul_le_mul_of_nonneg_right (htail t ht) (Real.exp_pos ((t / K) ^ q)).le
      rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hexp
    exact hle.trans_lt ENNReal.ofReal_lt_top
  · rintro ⟨K, hK, hlim⟩
    obtain ⟨C, hC0, hev⟩ := eventually_lt_ofReal_of_limsup_lt_top hlim
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hev
    let T : ℝ := max T₀ 0
    have hT0 : 0 ≤ T := le_max_right T₀ 0
    let U : ℝ := max C (Real.exp ((T / K) ^ q))
    have hU_ge_exp : Real.exp ((T / K) ^ q) ≤ U := le_max_right _ _
    have hU_ge_C : C ≤ U := le_max_left _ _
    have hU_pos : 0 < U :=
      zero_lt_one.trans_le
        ((Real.one_le_exp (Real.rpow_nonneg (div_nonneg hT0 hK.le) q)).trans hU_ge_exp)
    have hbound : ∀ t ≥ 0, μ.real {ω | t < |X ω|} ≤ U * Real.exp (-((t / K) ^ q)) := by
      intro t ht
      have hprod_le : μ.real {ω | t < |X ω|} * Real.exp ((t / K) ^ q) ≤ U := by
        rcases le_or_gt t T with htT | htT
        · have h1 : μ.real {ω | t < |X ω|} ≤ 1 := measureReal_le_one
          have h2 : Real.exp ((t / K) ^ q) ≤ Real.exp ((T / K) ^ q) :=
            Real.exp_le_exp.mpr <| Real.rpow_le_rpow (div_nonneg ht hK.le)
              (div_le_div_of_nonneg_right htT hK.le) hq.le
          exact ((mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one).trans_eq
            (one_mul _)).trans hU_ge_exp
        · have hlt' : μ.real {ω | t < |X ω|} * Real.exp ((t / K) ^ q) < C :=
            (ENNReal.ofReal_lt_ofReal_iff hC0).mp (hT₀ t ((le_max_left T₀ 0).trans htT.le))
          exact hlt'.le.trans hU_ge_C
      have hdiv := (le_div_iff₀ (Real.exp_pos ((t / K) ^ q))).mpr hprod_le
      rwa [div_eq_mul_inv, ← Real.exp_neg] at hdiv
    refine (isSubweibull_iff_tail_bound hX hq).mpr ?_
    rcases le_or_gt U 2 with hU2 | hU2
    · exact ⟨K, hK, fun t ht ↦
        (hbound t ht).trans (mul_le_mul_of_nonneg_right hU2 (by positivity))⟩
    · let c : ℝ := Real.log U / Real.log 2
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlogU : 0 < Real.log U := Real.log_pos (by linarith)
      have hc1 : 1 < c := (one_lt_div hlog2).mpr (Real.log_lt_log (by norm_num) hU2)
      have hc0 : 0 < c := zero_lt_one.trans hc1
      let K₁ : ℝ := K * c ^ (1 / q)
      have hK₁ : 0 < K₁ := mul_pos hK (Real.rpow_pos_of_pos hc0 (1 / q))
      let T_star : ℝ := K * (Real.log U) ^ (1 / q)
      have hT_star : 0 ≤ T_star := mul_nonneg hK.le (Real.rpow_nonneg hlogU.le _)
      refine ⟨K₁, hK₁, fun t ht ↦ ?_⟩
      have hpow_eq : (t / K₁) ^ q = (t / K) ^ q / c := by
        have h1 : t / K₁ = (t / K) / c ^ (1 / q) := by
          dsimp [K₁]
          field_simp
        rw [h1, Real.div_rpow (div_nonneg ht hK.le) (Real.rpow_nonneg hc0.le _) q,
          ← Real.rpow_mul hc0.le, one_div_mul_cancel hq.ne', Real.rpow_one]
      have hT_star_q : (T_star / K) ^ q = Real.log U := by
        dsimp [T_star]
        rw [mul_div_cancel_left₀ _ hK.ne', ← Real.rpow_mul hlogU.le,
          one_div_mul_cancel hq.ne', Real.rpow_one]
      rw [hpow_eq]
      rcases le_or_gt t T_star with htS | htS
      · have htK_le : (t / K) ^ q ≤ Real.log U := by
          have h1 : (t / K) ^ q ≤ (T_star / K) ^ q :=
            Real.rpow_le_rpow (div_nonneg ht hK.le) (div_le_div_of_nonneg_right htS hK.le) hq.le
          exact h1.trans_eq hT_star_q
        have hexp_le : (t / K) ^ q / c ≤ Real.log 2 := by
          have h2 : Real.log U / c = Real.log 2 := by
            dsimp [c]
            field_simp [hlogU.ne']
          exact (div_le_div_of_nonneg_right htK_le hc0.le).trans_eq h2
        have htwo : (1 : ℝ) ≤ 2 * Real.exp (-((t / K) ^ q / c)) := by
          have h2eq : (1 : ℝ) = 2 * Real.exp (-Real.log 2) := by
            rw [Real.exp_neg, Real.exp_log (by norm_num)]
            norm_num
          rw [h2eq]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hexp_le)) (by norm_num)
        exact measureReal_le_one.trans htwo
      · have hlogU_le : Real.log U ≤ (t / K) ^ q :=
          hT_star_q.symm.trans_le <| Real.rpow_le_rpow (div_nonneg hT_star hK.le)
            (div_le_div_of_nonneg_right htS.le hK.le) hq.le
        have hU_eq : U * Real.exp (-((t / K) ^ q)) = Real.exp (Real.log U - (t / K) ^ q) := by
          rw [← Real.exp_log hU_pos, ← Real.exp_add, Real.exp_log hU_pos, sub_eq_add_neg]
        have h2_eq : 2 * Real.exp (-((t / K) ^ q / c)) =
            Real.exp (Real.log 2 - (t / K) ^ q / c) := by
          rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_add,
            Real.exp_log (by norm_num), sub_eq_add_neg]
        refine (hbound t ht).trans ?_
        rw [hU_eq, h2_eq, Real.exp_le_exp]
        have hlogU_eq : Real.log U = c * Real.log 2 := by
          dsimp [c]
          field_simp
        have hdiff : (Real.log 2 - (t / K) ^ q / c) - (Real.log U - (t / K) ^ q) =
            (1 - 1 / c) * ((t / K) ^ q - Real.log U) := by
          rw [hlogU_eq]
          field_simp
          ring
        have hpos : 0 ≤ (1 - 1 / c) * ((t / K) ^ q - Real.log U) :=
          mul_nonneg (sub_nonneg.mpr ((div_le_one hc0).mpr hc1.le)) (sub_nonneg.mpr hlogU_le)
        linarith

private lemma eLpNorm'_eq_lintegral_ofReal_rpow {p : ℝ} (hp : 0 ≤ p) :
    eLpNorm' X p μ = (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) ^ (1 / p) := by
  rw [eLpNorm'_eq_lintegral_eNorm]
  congr 1
  refine lintegral_congr fun ω ↦ ?_
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp]

private lemma integrable_abs_rpow_of_eLpNorm'_lt_top {p : ℝ} (hp : 0 < p)
    (hX : AEMeasurable X μ) (hlt : eLpNorm' X p μ < ⊤) :
    Integrable (fun ω ↦ |X ω| ^ p) μ := by
  have hasm : AEStronglyMeasurable (fun ω ↦ |X ω| ^ p) μ :=
    ((continuous_abs.measurable.pow_const p).comp_aemeasurable hX).aestronglyMeasurable
  refine ⟨hasm, ?_⟩
  have hlint_lt : ∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ < ⊤ := by
    rw [eLpNorm'_eq_lintegral_ofReal_rpow hp.le] at hlt
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hp)).mp hlt
  refine hlint_lt.trans_eq' (lintegral_congr fun ω ↦ ?_)
  rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]

/-- A random variable on a probability space is `q`-sub-Weibull (`q > 0`) if and only if
`p ↦ |X| ^ p` is eventually integrable as `p → ∞` and
`limsup_{p → ∞} (E[|X|^p])^(1/p) / p^(1/q) < ∞`. -/
theorem isSubweibull_iff_limsup_bochner_moment_lt_top [IsProbabilityMeasure μ] {q : ℝ}
    (hX : AEMeasurable X μ) (hq : 0 < q) :
    IsSubweibull q X μ ↔
      (∀ᶠ p : ℝ in Filter.atTop, Integrable (fun ω ↦ |X ω| ^ p) μ) ∧
        Filter.limsup (fun p : ℝ ↦
          ENNReal.ofReal ((∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) / p ^ (1 / q))) Filter.atTop < ⊤ := by
  constructor
  · intro hsub
    obtain ⟨K, hK, hmom⟩ := (isSubweibull_iff_moment_bound hX hq).mp hsub
    refine ⟨eventually_atTop.mpr ⟨1, fun p hp ↦ (hmom p hp).1⟩, ?_⟩
    have hle : Filter.limsup (fun p : ℝ ↦
        ENNReal.ofReal ((∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) / p ^ (1 / q))) Filter.atTop ≤
        ENNReal.ofReal K := by
      refine limsup_le_of_le (by isBoundedDefault) ?_
      refine eventually_atTop.mpr ⟨1, fun p hp ↦ ENNReal.ofReal_le_ofReal ?_⟩
      have hpq : 0 < p ^ (1 / q) := Real.rpow_pos_of_pos (zero_lt_one.trans_le hp) _
      exact (div_le_iff₀ hpq).mpr (hmom p hp).2
    exact hle.trans_lt ENNReal.ofReal_lt_top
  · rintro ⟨hInt_ev, hlim⟩
    obtain ⟨C, hC0, hlim_ev⟩ := eventually_lt_ofReal_of_limsup_lt_top hlim
    have hev := hlim_ev.and (hInt_ev.and (eventually_ge_atTop (1 : ℝ)))
    obtain ⟨p_star, hp_star⟩ := eventually_atTop.mp hev
    have hp_star_ge1 : 1 ≤ p_star := (hp_star p_star le_rfl).2.2
    have hInt_star : Integrable (fun ω ↦ |X ω| ^ p_star) μ := (hp_star p_star le_rfl).2.1
    let M_star : ℝ := (∫ ω, |X ω| ^ p_star ∂μ) ^ (1 / p_star)
    have hM_star_nn : 0 ≤ M_star :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
    have heLp_star : eLpNorm' X p_star μ = ENNReal.ofReal M_star := by
      rw [eLpNorm'_eq_lintegral_ofReal_rpow (zero_le_one.trans hp_star_ge1),
        ← ofReal_integral_eq_lintegral_ofReal hInt_star
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        ENNReal.ofReal_rpow_of_nonneg
          (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (by positivity)]
    let K₂ : ℝ := max M_star C
    have hK₂ : 0 < K₂ := lt_of_lt_of_le hC0 (le_max_right _ _)
    refine (isSubweibull_iff_moment_bound hX hq).mpr ⟨K₂, hK₂, fun p hp ↦ ?_⟩
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    rcases le_or_gt p p_star with hp_le | hp_gt
    · have heLp_le : eLpNorm' X p μ ≤ eLpNorm' X p_star μ :=
        eLpNorm'_le_eLpNorm'_of_exponent_le hp0 hp_le μ hX.aestronglyMeasurable
      have heLp_lt : eLpNorm' X p μ < ⊤ :=
        heLp_le.trans_lt (heLp_star ▸ ENNReal.ofReal_lt_top)
      have hInt_p := integrable_abs_rpow_of_eLpNorm'_lt_top hp0 hX heLp_lt
      refine ⟨hInt_p, ?_⟩
      have heLp_p : eLpNorm' X p μ = ENNReal.ofReal ((∫ ω, |X ω| ^ p ∂μ) ^ (1 / p)) := by
        rw [eLpNorm'_eq_lintegral_ofReal_rpow hp0.le,
          ← ofReal_integral_eq_lintegral_ofReal hInt_p
            (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          ENNReal.ofReal_rpow_of_nonneg
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (by positivity)]
      rw [heLp_p, heLp_star, ENNReal.ofReal_le_ofReal_iff hM_star_nn] at heLp_le
      have hpq1 : 1 ≤ p ^ (1 / q) := Real.one_le_rpow hp (by positivity)
      calc (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p)
        _ ≤ M_star := heLp_le
        _ ≤ K₂ := le_max_left _ _
        _ = K₂ * 1 := (mul_one K₂).symm
        _ ≤ K₂ * p ^ (1 / q) := mul_le_mul_of_nonneg_left hpq1 hK₂.le
    · refine ⟨(hp_star p hp_gt.le).2.1, ?_⟩
      have hlt : (∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) / p ^ (1 / q) < C :=
        (ENNReal.ofReal_lt_ofReal_iff hC0).mp (hp_star p hp_gt.le).1
      have hpq0 : 0 < p ^ (1 / q) := Real.rpow_pos_of_pos hp0 _
      exact ((div_le_iff₀ hpq0).mp hlt.le).trans
        (mul_le_mul_of_nonneg_right (le_max_right M_star C) hpq0.le)

/-- A random variable on a probability space is `q`-sub-Weibull (`q > 0`) if and only if the
extended `L^p`-moment ratio `limsup_{p → ∞} (∫⁻ |X|^p dμ)^(1/p) / p^(1/q)` is finite. -/
theorem isSubweibull_iff_limsup_moment_lt_top [IsProbabilityMeasure μ] {q : ℝ}
    (hX : AEMeasurable X μ) (hq : 0 < q) :
    IsSubweibull q X μ ↔
      Filter.limsup (fun p : ℝ ↦
        (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) ^ (1 / p) /
          ENNReal.ofReal (p ^ (1 / q))) Filter.atTop < ⊤ := by
  constructor
  · intro hsub
    obtain ⟨hInt_ev, hlim⟩ := (isSubweibull_iff_limsup_bochner_moment_lt_top hX hq).mp hsub
    have hcongr : Filter.limsup (fun p : ℝ ↦
        (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) ^ (1 / p) / ENNReal.ofReal (p ^ (1 / q)))
        Filter.atTop =
        Filter.limsup (fun p : ℝ ↦
          ENNReal.ofReal ((∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) / p ^ (1 / q))) Filter.atTop := by
      refine limsup_congr ?_
      filter_upwards [hInt_ev, eventually_ge_atTop (1 : ℝ)] with p hInt hp
      have hp0 : 0 < p := zero_lt_one.trans_le hp
      have hpq0 : 0 < p ^ (1 / q) := Real.rpow_pos_of_pos hp0 _
      have hint_nn : 0 ≤ ∫ ω, |X ω| ^ p ∂μ :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      rw [← ofReal_integral_eq_lintegral_ofReal hInt
            (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity),
        ← ENNReal.ofReal_div_of_pos hpq0]
    rwa [hcongr]
  · intro hlim
    let L : ℝ≥0∞ := Filter.limsup (fun p : ℝ ↦
      (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) ^ (1 / p) /
        ENNReal.ofReal (p ^ (1 / q))) Filter.atTop
    obtain ⟨C, hC0, hlim_ev⟩ := eventually_lt_ofReal_of_limsup_lt_top hlim
    have hev := hlim_ev.and (eventually_ge_atTop (1 : ℝ))
    have hInt_ev : ∀ᶠ p : ℝ in Filter.atTop, Integrable (fun ω ↦ |X ω| ^ p) μ := by
      filter_upwards [hev] with p ⟨hlt, hp⟩
      have hp0 : 0 < p := zero_lt_one.trans_le hp
      have hpq0 : 0 < p ^ (1 / q) := Real.rpow_pos_of_pos hp0 _
      have hden0 : ENNReal.ofReal (p ^ (1 / q)) ≠ 0 := (ENNReal.ofReal_pos.mpr hpq0).ne'
      have hden_top : ENNReal.ofReal (p ^ (1 / q)) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hmul : (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) ^ (1 / p) <
          ENNReal.ofReal C * ENNReal.ofReal (p ^ (1 / q)) :=
        (ENNReal.div_lt_iff (Or.inl hden0) (Or.inl hden_top)).mp hlt
      have heLp_lt : eLpNorm' X p μ < ⊤ := by
        rw [eLpNorm'_eq_lintegral_ofReal_rpow hp0.le]
        exact lt_trans hmul (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
      exact integrable_abs_rpow_of_eLpNorm'_lt_top hp0 hX heLp_lt
    have hcongr : Filter.limsup (fun p : ℝ ↦
        ENNReal.ofReal ((∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) / p ^ (1 / q))) Filter.atTop = L := by
      refine limsup_congr ?_
      filter_upwards [hInt_ev, eventually_ge_atTop (1 : ℝ)] with p hInt hp
      have hp0 : 0 < p := zero_lt_one.trans_le hp
      have hpq0 : 0 < p ^ (1 / q) := Real.rpow_pos_of_pos hp0 _
      have hint_nn : 0 ≤ ∫ ω, |X ω| ^ p ∂μ :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      rw [ENNReal.ofReal_div_of_pos hpq0,
        ← ENNReal.ofReal_rpow_of_nonneg hint_nn (by positivity),
        ofReal_integral_eq_lintegral_ofReal hInt
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    refine (isSubweibull_iff_limsup_bochner_moment_lt_top hX hq).mpr ⟨hInt_ev, ?_⟩
    rwa [hcongr]

/-- Equivalence of the `q`-sub-Weibull property with its asymptotic `limsup` tail and moment
growth characterizations. -/
theorem cor_subweibull_tfae [IsProbabilityMeasure μ] {q : ℝ}
    (hX : AEMeasurable X μ) (hq : 0 < q) :
    List.TFAE [
      IsSubweibull q X μ,
      ∃ K > 0, Filter.limsup (fun t : ℝ ↦
        ENNReal.ofReal (μ.real {ω | t < |X ω|} * Real.exp ((t / K) ^ q))) Filter.atTop < ⊤,
      Filter.limsup (fun p : ℝ ↦
        (∫⁻ ω, ENNReal.ofReal (|X ω| ^ p) ∂μ) ^ (1 / p) /
          ENNReal.ofReal (p ^ (1 / q))) Filter.atTop < ⊤,
      (∀ᶠ p : ℝ in Filter.atTop, Integrable (fun ω ↦ |X ω| ^ p) μ) ∧
        Filter.limsup (fun p : ℝ ↦
          ENNReal.ofReal ((∫ ω, |X ω| ^ p ∂μ) ^ (1 / p) / p ^ (1 / q))) Filter.atTop < ⊤
    ] := by
  tfae_have 1 ↔ 2 := isSubweibull_iff_limsup_tail_lt_top hX hq
  tfae_have 1 ↔ 3 := isSubweibull_iff_limsup_moment_lt_top hX hq
  tfae_have 1 ↔ 4 := isSubweibull_iff_limsup_bochner_moment_lt_top hX hq
  tfae_finish

/-! ### Exponent monotonicity, bounded variables, and non-sub-Weibull propagation -/

/-- Every `q`-sub-Weibull random variable on a finite measure space is strictly `r`-sub-Weibull
for all `0 < r < q`. -/
theorem isStrictlySubweibull_of_isSubweibull_of_lt [IsFiniteMeasure μ] {q r : ℝ}
    (hr : 0 < r) (hrq : r < q) (hX : IsSubweibull q X μ) : IsStrictlySubweibull r X μ := by
  have habs : AEMeasurable (fun ω ↦ |X ω|) μ := aemeasurable_abs_of_isSubweibull hX
  obtain ⟨hq, lam₀, hlam₀, hInt₀⟩ := isSubweibull_def.mp hX
  refine isStrictlySubweibull_def.mpr ⟨hr, fun lam hlam ↦ ?_⟩
  have hasm : AEStronglyMeasurable (fun ω ↦ Real.exp (lam ^ r * |X ω| ^ r)) μ :=
    (Real.continuous_exp.measurable.comp_aemeasurable
      ((habs.pow_const r).const_mul (lam ^ r))).aestronglyMeasurable
  let u_star : ℝ := (lam ^ r / lam₀ ^ q) ^ (1 / (q - r))
  have hdom : Integrable (fun ω ↦
      Real.exp (lam ^ r * u_star ^ r) + Real.exp (lam₀ ^ q * |X ω| ^ q)) μ :=
    (integrable_const _).add hInt₀
  refine hdom.mono hasm (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity)]
  rcases le_or_gt |X ω| u_star with hle | hlt
  · have hrpow : |X ω| ^ r ≤ u_star ^ r := Real.rpow_le_rpow (abs_nonneg _) hle hr.le
    have hexp : Real.exp (lam ^ r * |X ω| ^ r) ≤ Real.exp (lam ^ r * u_star ^ r) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg hlam.le r))
    exact hexp.trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · have hlam₀q : 0 < lam₀ ^ q := Real.rpow_pos_of_pos hlam₀ q
    have hu_star_nn : 0 ≤ u_star := Real.rpow_nonneg (by positivity) _
    have hu_pos : 0 < |X ω| := hu_star_nn.trans_lt hlt
    have hqr : 0 < q - r := sub_pos.mpr hrq
    have hcmp : lam ^ r / lam₀ ^ q ≤ |X ω| ^ (q - r) := by
      calc lam ^ r / lam₀ ^ q
        _ = u_star ^ (q - r) := by
          dsimp [u_star]
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hqr.ne', Real.rpow_one]
        _ ≤ |X ω| ^ (q - r) := Real.rpow_le_rpow hu_star_nn hlt.le hqr.le
    have hsub : |X ω| ^ (q - r) = |X ω| ^ q / |X ω| ^ r := Real.rpow_sub hu_pos q r
    have hur : 0 < |X ω| ^ r := Real.rpow_pos_of_pos hu_pos r
    rw [hsub] at hcmp
    have hmul : lam ^ r * |X ω| ^ r ≤ lam₀ ^ q * |X ω| ^ q := by
      have h1 : lam ^ r / lam₀ ^ q * |X ω| ^ r ≤ |X ω| ^ q := (le_div_iff₀ hur).mp hcmp
      have h2 := mul_le_mul_of_nonneg_left h1 hlam₀q.le
      have h3 : lam₀ ^ q * (lam ^ r / lam₀ ^ q * |X ω| ^ r) = lam ^ r * |X ω| ^ r := by
        field_simp [hlam₀q.ne']
      rwa [h3] at h2
    exact (Real.exp_le_exp.mpr hmul).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- Every almost everywhere bounded random variable on a finite measure space is strictly
`q`-sub-Weibull for all `q > 0`. -/
theorem isStrictlySubweibull_of_ae_bdd [IsFiniteMeasure μ] {q M : ℝ}
    (hq : 0 < q) (hX : AEMeasurable X μ) (hbdd : ∀ᵐ ω ∂μ, |X ω| ≤ M) :
    IsStrictlySubweibull q X μ := by
  refine isStrictlySubweibull_def.mpr ⟨hq, fun lam hlam ↦ ?_⟩
  have hasm : AEStronglyMeasurable (fun ω ↦ Real.exp (lam ^ q * |X ω| ^ q)) μ :=
    (Real.continuous_exp.measurable.comp_aemeasurable
      (((continuous_abs.measurable.comp_aemeasurable hX).pow_const q).const_mul
        (lam ^ q))).aestronglyMeasurable
  refine (integrable_const (Real.exp (lam ^ q * (max M 0) ^ q))).mono hasm ?_
  filter_upwards [hbdd] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr <| mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) (hω.trans (le_max_left M 0)) hq.le)
    (Real.rpow_nonneg hlam.le q)

/-- Every bounded random variable on a finite measure space is strictly `q`-sub-Weibull for all
`q > 0`. -/
theorem isStrictlySubweibull_of_bdd [IsFiniteMeasure μ] {q M : ℝ}
    (hq : 0 < q) (hX : AEMeasurable X μ) (hbdd : ∀ ω, |X ω| ≤ M) :
    IsStrictlySubweibull q X μ :=
  isStrictlySubweibull_of_ae_bdd hq hX (ae_of_all _ hbdd)

/-- If `X` is not strictly `q`-sub-Weibull (`0 < q`), then `X` is not `r`-sub-Weibull for any
`r > q`. -/
theorem not_isSubweibull_of_not_isStrictlySubweibull_pos [IsFiniteMeasure μ] {q r : ℝ}
    (hq : 0 < q) (hqr : q < r) (hnot : ¬ IsStrictlySubweibull q X μ) : ¬ IsSubweibull r X μ :=
  fun hr ↦ hnot (isStrictlySubweibull_of_isSubweibull_of_lt hq hqr hr)

/-- If `X` is not strictly `q`-sub-Weibull (`1 ≤ q`), then `X` is not `r`-sub-Weibull for any
`r > q`. -/
theorem not_isSubweibull_of_not_isStrictlySubweibull [IsFiniteMeasure μ] {q r : ℝ}
    (hq : 1 ≤ q) (hqr : q < r) (hnot : ¬ IsStrictlySubweibull q X μ) : ¬ IsSubweibull r X μ :=
  not_isSubweibull_of_not_isStrictlySubweibull_pos (zero_lt_one.trans_le hq) hqr hnot

/-- If `X` is not `q`-sub-Weibull (`q > 0`), then for every `lam > 0`,
`limsup_{t → ∞} P(|X| > t) * exp(lam * t^q) = ∞`. -/
theorem limsup_tail_eq_top_of_not_isSubweibull [IsProbabilityMeasure μ] {q : ℝ}
    (hX : AEMeasurable X μ) (hq : 0 < q) (hnot : ¬ IsSubweibull q X μ)
    {lam : ℝ} (hlam : 0 < lam) :
    Filter.limsup (fun t : ℝ ↦
      ENNReal.ofReal (μ.real {ω | t < |X ω|} * Real.exp (lam * t ^ q))) Filter.atTop = ⊤ := by
  by_contra hne
  have hlt : Filter.limsup (fun t : ℝ ↦
      ENNReal.ofReal (μ.real {ω | t < |X ω|} * Real.exp (lam * t ^ q))) Filter.atTop < ⊤ :=
    lt_top_iff_ne_top.mpr hne
  let K : ℝ := lam ^ (-(1 / q))
  have hK : 0 < K := Real.rpow_pos_of_pos hlam _
  have hcongr : Filter.limsup (fun t : ℝ ↦
      ENNReal.ofReal (μ.real {ω | t < |X ω|} * Real.exp ((t / K) ^ q))) Filter.atTop =
      Filter.limsup (fun t : ℝ ↦
        ENNReal.ofReal (μ.real {ω | t < |X ω|} * Real.exp (lam * t ^ q))) Filter.atTop := by
    refine limsup_congr ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hpow : (t / K) ^ q = lam * t ^ q := by
      have hKq : K ^ q = lam⁻¹ := by
        dsimp [K]
        rw [← Real.rpow_mul hlam.le, neg_mul, one_div_mul_cancel hq.ne', Real.rpow_neg_one]
      rw [Real.div_rpow ht hK.le q, hKq, div_inv_eq_mul, mul_comm]
    rw [hpow]
  have hsub : IsSubweibull q X μ :=
    (isSubweibull_iff_limsup_tail_lt_top hX hq).mpr ⟨K, hK, hcongr.symm ▸ hlt⟩
  exact hnot hsub

/-! ### Poisson and exponential distribution witnesses -/

/-- A Poisson distribution is strictly `q`-sub-Weibull for every `0 < q ≤ 1`. -/
theorem isStrictlySubweibull_map_cast_poissonMeasure {r : ℝ≥0} {q : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) :
    IsStrictlySubweibull q id ((poissonMeasure r).map Nat.cast : Measure ℝ) := by
  have h1 : IsStrictlySubweibull 1 id ((poissonMeasure r).map Nat.cast : Measure ℝ) := by
    refine isStrictlySubweibull_def.mpr ⟨zero_lt_one, fun lam _ ↦ ?_⟩
    have hasm : AEStronglyMeasurable
        (fun x : ℝ ↦ Real.exp (lam ^ (1 : ℝ) * |id x| ^ (1 : ℝ)))
        ((poissonMeasure r).map (Nat.cast : ℕ → ℝ)) :=
      (Real.continuous_exp.measurable.comp
        ((continuous_abs.measurable.pow_const (1 : ℝ)).const_mul
          (lam ^ (1 : ℝ)))).aestronglyMeasurable
    rw [integrable_map_measure hasm measurable_from_top.aemeasurable,
      integrable_poissonMeasure_iff]
    simp only [Function.comp_def, id_eq]
    have hfun : (fun n : ℕ ↦ Real.exp (-(r : ℝ)) * (r : ℝ) ^ n /
        (Nat.factorial n : ℝ) * ‖Real.exp (lam ^ (1 : ℝ) * |((n : ℕ) : ℝ)| ^ (1 : ℝ))‖) =
        fun n : ℕ ↦
          Real.exp (-(r : ℝ)) * (((r : ℝ) * Real.exp lam) ^ n / (Nat.factorial n : ℝ)) := by
      ext n
      rw [Real.rpow_one, Real.rpow_one, abs_of_nonneg (Nat.cast_nonneg n),
        Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul,
        mul_comm lam (n : ℝ)]
      ring
    rw [hfun]
    exact (Real.summable_pow_div_factorial ((r : ℝ) * Real.exp lam)).mul_left (Real.exp (-(r : ℝ)))
  rcases eq_or_lt_of_le hq1 with rfl | hlt
  · exact h1
  · exact isStrictlySubweibull_of_isSubweibull_of_lt hq0 hlt h1.isSubweibull

private lemma tendsto_poisson_tail_exp_atTop {r : ℝ≥0} (hr : 0 < r) {q lam : ℝ}
    (hq : 1 < q) (hlam : 0 < lam) :
    Tendsto (fun t : ℝ ↦
      ((poissonMeasure r).map Nat.cast).real {x : ℝ | t < |x|} * Real.exp (lam * t ^ q))
      atTop atTop := by
  let c₀ : ℝ := Real.exp (-(r : ℝ)) * min (r : ℝ) 1
  have hr_pos : (0 : ℝ) < r := hr
  have hc₀ : 0 < c₀ := mul_pos (Real.exp_pos _) (lt_min hr_pos zero_lt_one)
  let g : ℝ → ℝ := fun t ↦
    c₀ * Real.exp (t * Real.log (r : ℝ) - (t + 1) * Real.log (t + 1) + lam * t ^ q)
  have hlower : ∀ᶠ t : ℝ in atTop, g t ≤
      ((poissonMeasure r).map Nat.cast).real {x : ℝ | t < |x|} * Real.exp (lam * t ^ q) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    let n : ℕ := Nat.floor t + 1
    have htn : t < (n : ℝ) := by simpa [n] using Nat.lt_floor_add_one t
    have hn_le : (n : ℝ) ≤ t + 1 := by
      simpa [n] using add_le_add_left (Nat.floor_le (zero_le_one.trans ht)) 1
    have hset_sub : ({n} : Set ℕ) ⊆ Nat.cast ⁻¹' {x : ℝ | t < |x|} := by
      intro k hk
      simp only [Set.mem_singleton_iff] at hk
      subst hk
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
      exact htn
    have hmeas_lt : MeasurableSet {x : ℝ | t < |x|} :=
      measurableSet_lt measurable_const continuous_abs.measurable
    have htail_ge : (poissonMeasure r).real {n} ≤
        ((poissonMeasure r).map Nat.cast).real {x : ℝ | t < |x|} := by
      rw [measureReal_def, measureReal_def,
        Measure.map_apply (measurable_of_countable (Nat.cast : ℕ → ℝ)) hmeas_lt]
      exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hset_sub)
    rw [poissonMeasure_real_singleton] at htail_ge
    have hfac : ((Nat.factorial n : ℝ)) ≤ (t + 1) ^ (t + 1) := by
      have h1 : (Nat.factorial n : ℝ) ≤ (n : ℝ) ^ (n : ℝ) := by
        simpa [Real.rpow_natCast] using (Nat.cast_le (α := ℝ)).mpr (Nat.factorial_le_pow n)
      have h2 : (n : ℝ) ^ (n : ℝ) ≤ (t + 1) ^ (n : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) hn_le (Nat.cast_nonneg n)
      have h3 : (t + 1) ^ (n : ℝ) ≤ (t + 1) ^ (t + 1) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hn_le
      exact h1.trans (h2.trans h3)
    have hrpow_ge : min (r : ℝ) 1 * (r : ℝ) ^ t ≤ (r : ℝ) ^ n := by
      rw [← Real.rpow_natCast (r : ℝ) n]
      rcases le_or_gt (1 : ℝ) r with hr1 | hr1
      · calc min (r : ℝ) 1 * (r : ℝ) ^ t
          _ = 1 * (r : ℝ) ^ t := by rw [min_eq_right hr1]
          _ = (r : ℝ) ^ t := one_mul _
          _ ≤ (r : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 htn.le
      · calc min (r : ℝ) 1 * (r : ℝ) ^ t
          _ = (r : ℝ) * (r : ℝ) ^ t := by rw [min_eq_left hr1.le]
          _ = (r : ℝ) ^ (t + 1) := by rw [Real.rpow_add hr_pos, Real.rpow_one, mul_comm]
          _ ≤ (r : ℝ) ^ (n : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hr_pos hr1.le hn_le
    have hdiv_ge :
        min (r : ℝ) 1 * (r : ℝ) ^ t / (t + 1) ^ (t + 1) ≤ (r : ℝ) ^ n / (Nat.factorial n : ℝ) :=
      div_le_div₀ (by positivity) hrpow_ge (by positivity) hfac
    have hgt : g t ≤
        (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (Nat.factorial n : ℝ)) * Real.exp (lam * t ^ q) := by
      have ht_pos : 0 < t := zero_lt_one.trans_le ht
      have ht1_pos : 0 < t + 1 := by linarith
      have hg_eq : g t = (Real.exp (-(r : ℝ)) * (min (r : ℝ) 1 * (r : ℝ) ^ t /
          (t + 1) ^ (t + 1))) * Real.exp (lam * t ^ q) := by
        dsimp [g, c₀]
        rw [Real.exp_add, Real.exp_sub, Real.rpow_def_of_pos hr_pos,
          Real.rpow_def_of_pos ht1_pos, mul_comm (Real.log (r : ℝ)) t,
          mul_comm (Real.log (t + 1)) (t + 1)]
        ring
      rw [hg_eq]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [mul_div_assoc (Real.exp (-(r : ℝ)))]
      exact mul_le_mul_of_nonneg_left hdiv_ge (Real.exp_pos _).le
    exact hgt.trans (mul_le_mul_of_nonneg_right htail_ge (Real.exp_pos _).le)
  refine tendsto_atTop_mono' atTop hlower ?_
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hlog_littleO : Tendsto (fun t : ℝ ↦ Real.log (t + 1) / (t + 1) ^ (q - 1)) atTop (𝓝 0) :=
    (isLittleO_log_rpow_atTop hq1).tendsto_div_nhds_zero.comp
      (tendsto_id.atTop_add tendsto_const_nhds)
  have hratio_one : Tendsto (fun t : ℝ ↦ (t + 1) / t) atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 + t⁻¹) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_inv_atTop_zero
    rw [add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp [ht.ne']
  have hratio_pow : Tendsto (fun t : ℝ ↦ ((t + 1) / t) ^ (q - 1)) atTop (𝓝 1) := by
    simpa using (hratio_one.rpow tendsto_const_nhds (Or.inl one_ne_zero))
  have hlog_term : Tendsto (fun t : ℝ ↦
      ((t + 1) / t) * (Real.log (t + 1) / (t + 1) ^ (q - 1)) * ((t + 1) / t) ^ (q - 1))
      atTop (𝓝 0) := by
    simpa using (hratio_one.mul hlog_littleO).mul hratio_pow
  have hconst_term : Tendsto (fun t : ℝ ↦ Real.log (r : ℝ) / t ^ (q - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hq1)
  have hcoeff : Tendsto (fun t : ℝ ↦ lam + Real.log (r : ℝ) / t ^ (q - 1) -
      ((t + 1) / t) * (Real.log (t + 1) / (t + 1) ^ (q - 1)) * ((t + 1) / t) ^ (q - 1))
      atTop (𝓝 lam) := by
    simpa using (tendsto_const_nhds.add hconst_term).sub hlog_term
  have hexp_arg : Tendsto (fun t : ℝ ↦
      t * Real.log (r : ℝ) - (t + 1) * Real.log (t + 1) + lam * t ^ q) atTop atTop := by
    have hprod := (tendsto_rpow_atTop (zero_lt_one.trans hq)).atTop_mul_pos hlam hcoeff
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht1 : 0 < t + 1 := by linarith
    have hrpow_split : t ^ q = t * t ^ (q - 1) := by
      rw [← Real.rpow_one_add' ht.le]
      · congr 1
        ring
      · linarith
    have hrpow_q1 : (t + 1) ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos ht1 _).ne'
    have hpow_div : ((t + 1) / t) ^ (q - 1) = (t + 1) ^ (q - 1) / t ^ (q - 1) :=
      Real.div_rpow ht1.le ht.le (q - 1)
    have htq1 : t ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
    rw [hpow_div, hrpow_split]
    field_simp [ht.ne', hrpow_q1, htq1]
    ring
  exact (Real.tendsto_exp_comp_atTop.mpr hexp_arg).const_mul_atTop hc₀

/-- A Poisson distribution with positive rate `r > 0` is not `q`-sub-Weibull for any `q > 1`. -/
theorem not_isSubweibull_map_cast_poissonMeasure {r : ℝ≥0} (hr : 0 < r) {q : ℝ} (hq : 1 < q) :
    ¬ IsSubweibull q id ((poissonMeasure r).map Nat.cast : Measure ℝ) := by
  intro hsub
  have hq0 : 0 < q := zero_lt_one.trans hq
  obtain ⟨K, hK, hlim⟩ := (isSubweibull_iff_limsup_tail_lt_top aemeasurable_id hq0).mp hsub
  let lam : ℝ := (1 / K) ^ q
  have hlam : 0 < lam := Real.rpow_pos_of_pos (one_div_pos.mpr hK) q
  have htop : Filter.limsup (fun t : ℝ ↦ ENNReal.ofReal
      (((poissonMeasure r).map Nat.cast).real {x : ℝ | t < |x|} * Real.exp ((t / K) ^ q)))
      Filter.atTop = ⊤ := by
    rw [eq_top_iff]
    refine ENNReal.le_of_forall_nnreal_lt fun b _ ↦ ?_
    refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    have htend := tendsto_poisson_tail_exp_atTop hr hq hlam
    have hev := htend.eventually (eventually_ge_atTop (b : ℝ))
    have hgev : ∀ᶠ t : ℝ in atTop,
        (b : ℝ≥0∞) ≤ ENNReal.ofReal (((poissonMeasure r).map Nat.cast).real {x : ℝ | t < |x|} *
          Real.exp ((t / K) ^ q)) := by
      filter_upwards [hev, eventually_ge_atTop (0 : ℝ)] with t htb ht0
      have hpow : (t / K) ^ q = lam * t ^ q := by
        rw [Real.div_rpow ht0 hK.le q, mul_comm, div_eq_mul_inv]
        congr 1
        dsimp [lam]
        rw [Real.div_rpow zero_le_one hK.le q, Real.one_rpow, one_div]
      rw [hpow, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal htb
    exact hgev.frequently
  exact hlim.ne htop

/-- A Poisson distribution with positive rate `r > 0` is `q`-sub-Weibull (`q > 0`) if and only if
`q ≤ 1`. -/
theorem isSubweibull_map_cast_poissonMeasure_iff {r : ℝ≥0} (hr : 0 < r) {q : ℝ} (hq : 0 < q) :
    IsSubweibull q id ((poissonMeasure r).map Nat.cast : Measure ℝ) ↔ q ≤ 1 := by
  constructor
  · intro hsub
    by_contra! hgt
    exact not_isSubweibull_map_cast_poissonMeasure hr hgt hsub
  · intro hq1
    exact (isStrictlySubweibull_map_cast_poissonMeasure hq hq1).isSubweibull

/-- A Poisson distribution with positive rate `r > 0` is strictly `q`-sub-Weibull (`q > 0`) if
and only if `q ≤ 1`. -/
theorem isStrictlySubweibull_map_cast_poissonMeasure_iff {r : ℝ≥0} (hr : 0 < r) {q : ℝ}
    (hq : 0 < q) :
    IsStrictlySubweibull q id ((poissonMeasure r).map Nat.cast : Measure ℝ) ↔ q ≤ 1 :=
  ⟨fun h ↦ (isSubweibull_map_cast_poissonMeasure_iff hr hq).mp h.isSubweibull,
    fun hq1 ↦ isStrictlySubweibull_map_cast_poissonMeasure hq hq1⟩

/-- No Poisson distribution is broadly `q`-sub-Weibull for any `q : ℝ`. -/
theorem not_isBroadlySubweibull_map_cast_poissonMeasure (r : ℝ≥0) (q : ℝ) :
    ¬ IsBroadlySubweibull q id ((poissonMeasure r).map Nat.cast : Measure ℝ) := by
  rw [isBroadlySubweibull_def]
  rintro ⟨hsub, hnot⟩
  have hq : 0 < q := hsub.pos
  rcases eq_or_lt_of_le r.coe_nonneg with hr0 | hr
  · have hr0' : r = 0 := NNReal.coe_eq_zero.mp hr0.symm
    subst hr0'
    have hstrict : IsStrictlySubweibull q id ((poissonMeasure 0).map Nat.cast : Measure ℝ) := by
      refine isStrictlySubweibull_def.mpr ⟨hq, fun lam _ ↦ ?_⟩
      have hasm : AEStronglyMeasurable
          (fun x : ℝ ↦ Real.exp (lam ^ q * |id x| ^ q))
          ((poissonMeasure 0).map (Nat.cast : ℕ → ℝ)) :=
        (Real.continuous_exp.measurable.comp
          ((continuous_abs.measurable.pow_const q).const_mul (lam ^ q))).aestronglyMeasurable
      rw [integrable_map_measure hasm measurable_from_top.aemeasurable,
        integrable_poissonMeasure_iff, ← summable_nat_add_iff 1]
      simp [pow_succ, summable_zero]
    exact hnot hstrict
  · exact hnot (isStrictlySubweibull_map_cast_poissonMeasure hq
      ((isSubweibull_map_cast_poissonMeasure_iff (NNReal.coe_pos.mp hr) hq).mp hsub))

/-- An exponential distribution with positive rate `r > 0` is broadly `1`-sub-Weibull (broadly
sub-exponential). -/
theorem isBroadlySubweibull_expMeasure {r : ℝ} (hr : 0 < r) :
    IsBroadlySubweibull 1 id (expMeasure r) := by
  rw [isBroadlySubweibull_def, isSubweibull_def, isStrictlySubweibull_def]
  have h1 : Integrable (fun x : ℝ ↦ Real.exp ((r / 2) ^ (1 : ℝ) * |id x| ^ (1 : ℝ)))
      (expMeasure r) := by
    rw [expMeasure, gammaMeasure]
    change Integrable (fun x : ℝ ↦ Real.exp ((r / 2) ^ (1 : ℝ) * |x| ^ (1 : ℝ)))
      (volume.withDensity fun x ↦ ENNReal.ofReal (gammaPDFReal 1 r x))
    rw [integrable_withDensity_iff (measurable_gammaPDFReal 1 r).ennreal_ofReal
      (ae_of_all _ fun _ ↦ by simp)]
    have hint_Ioi : IntegrableOn (fun x : ℝ ↦ Real.exp ((r / 2) ^ (1 : ℝ) * |x| ^ (1 : ℝ)) *
        (ENNReal.ofReal (gammaPDFReal 1 r x)).toReal) (Set.Ioi 0) := by
      refine IntegrableOn.congr_fun
        ((exp_neg_integrableOn_Ioi 0 (sub_pos.mpr (half_lt_self hr))).const_mul r)
        (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
      rw [Real.rpow_one, Real.rpow_one, abs_of_pos hx,
        ENNReal.toReal_ofReal (gammaPDFReal_nonneg zero_lt_one hr x),
        show gammaPDFReal 1 r x = r * Real.exp (-(r * x)) by simp [gammaPDFReal, ite_eq_left hx.le],
        mul_comm (Real.exp ((r / 2) * x)), mul_assoc, ← Real.exp_add]
      congr 2
      ring
    refine ((integrable_indicator_iff measurableSet_Ioi).mpr hint_Ioi).congr ?_
    have hae0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := ae_iff.mpr (by simp)
    filter_upwards [hae0] with x hx0
    rcases lt_or_gt_of_ne hx0 with hx | hx
    · simp [Set.indicator_of_notMem (Set.notMem_Ioi.mpr hx.le), gammaPDFReal, hx.not_ge]
    · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr hx)]
  have h2 : ¬ Integrable (fun x : ℝ ↦ Real.exp (r ^ (1 : ℝ) * |id x| ^ (1 : ℝ)))
      (expMeasure r) := by
    intro hInt
    have htop : ∫⁻ x : ℝ, ‖Real.exp (r ^ (1 : ℝ) * |id x| ^ (1 : ℝ))‖ₑ ∂(expMeasure r) = ⊤ := by
      have heq : (fun x : ℝ ↦ ‖Real.exp (r ^ (1 : ℝ) * |id x| ^ (1 : ℝ))‖ₑ) =
          fun x : ℝ ↦ ENNReal.ofReal (Real.exp (r * |x|)) := by
        ext x
        rw [id_eq, Real.rpow_one, Real.rpow_one, Real.eNorm_eq_ofReal_abs,
          abs_of_pos (Real.exp_pos _)]
      rw [heq, expMeasure, gammaMeasure]
      change ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (r * |x|))
          ∂(volume.withDensity fun x ↦ ENNReal.ofReal (gammaPDFReal 1 r x)) = ⊤
      have hmeas : Measurable (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (r * |x|))) :=
        (Real.continuous_exp.measurable.comp
          (continuous_abs.measurable.const_mul r)).ennreal_ofReal
      rw [lintegral_withDensity_eq_lintegral_mul volume
        (measurable_gammaPDFReal 1 r).ennreal_ofReal hmeas]
      rw [eq_top_iff]
      calc
        (⊤ : ℝ≥0∞) = ENNReal.ofReal r * ⊤ :=
          (ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr).ne').symm
        _ = ENNReal.ofReal r * volume (Set.Ioi (0 : ℝ)) := by rw [Real.volume_Ioi]
        _ = ∫⁻ _ in Set.Ioi (0 : ℝ), ENNReal.ofReal r ∂volume := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in Set.Ioi (0 : ℝ),
              ENNReal.ofReal (gammaPDFReal 1 r x) *
                ENNReal.ofReal (Real.exp (r * |x|)) ∂volume := by
          refine setLIntegral_mono' measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
          have hpdf : gammaPDFReal 1 r x = r * Real.exp (-(r * x)) := by
            simp [gammaPDFReal, ite_eq_left hx.le]
          exact le_of_eq <| by
            rw [hpdf, abs_of_pos hx, ← ENNReal.ofReal_mul (mul_nonneg hr.le (Real.exp_pos _).le),
              mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
        _ ≤ ∫⁻ x : ℝ,
              ((fun x ↦ ENNReal.ofReal (gammaPDFReal 1 r x)) *
                fun x ↦ ENNReal.ofReal (Real.exp (r * |x|))) x ∂volume :=
          setLIntegral_le_lintegral _ _
    exact hInt.2.ne htop
  refine ⟨⟨zero_lt_one, r / 2, half_pos hr, h1⟩, ?_⟩
  rintro ⟨_, hall⟩
  exact h2 (hall r hr)

/-- An exponential distribution with positive rate `r > 0` is strictly `q`-sub-Weibull for every
`0 < q < 1`. -/
theorem isStrictlySubweibull_expMeasure_of_lt {r q : ℝ} (hr : 0 < r) (hq0 : 0 < q) (hq1 : q < 1) :
    IsStrictlySubweibull q id (expMeasure r) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  exact isStrictlySubweibull_of_isSubweibull_of_lt hq0 hq1
    (isBroadlySubweibull_def.mp (isBroadlySubweibull_expMeasure hr)).1

/-- An exponential distribution with positive rate `r > 0` is not `q`-sub-Weibull for any
`q > 1`. -/
theorem not_isSubweibull_expMeasure {r : ℝ} (hr : 0 < r) {q : ℝ} (hq : 1 < q) :
    ¬ IsSubweibull q id (expMeasure r) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  exact not_isSubweibull_of_not_isStrictlySubweibull le_rfl hq
    (isBroadlySubweibull_def.mp (isBroadlySubweibull_expMeasure hr)).2

end Papers.arxiv_2407_11386
