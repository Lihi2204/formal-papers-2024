module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michele Caprio, "Optimal Transport for
   $ε$-Contaminated Credal Sets: To the Memory of Sayan Mukherjee", arXiv:2410.03267 (v3),
   https://arxiv.org/abs/2410.03267. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03267.Monge
public import Papers.arxiv_2410_03267.Kantorovich

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Source Discrepancy Counterexamples (`arXiv:2410.03267v3`)

Kernel-checked shared-carrier counterexamples accompanying the boundary-condition and statement
notes in `Papers/arxiv_2410_03267/README.md` (`## Formalization Notes`):

1. `erratum_lemma15_counterexample`: tightness of `\Gamma(P, Q)` on `ℝ × ℝ` (`P = Q = \delta_0`)
   does not imply unnormalized tightness (`IsLowerProbSetTight`, Definition 14) of
   `\Gamma_R(\underline{P}, \underline{Q})` when `\epsilon = 1/2 \in (0, 1)`.
2. `erratum_corollary10_infinite_cost_counterexample` and
   `erratum_corollary10_nonunique_optimal_map`: finite `p`-th moments (`p = 1`) for atomless `P`
   and `Q` on `ℝ` do not imply finite transport cost or `P`-almost-everywhere uniqueness of
   `oneDimOTMap P Q` for arbitrary strictly convex `h` (`h(u) = u^2`).
3. `erratum_appendixA_nonzero_inf_counterexample`: for constant positive cost `f \equiv 1` on
   `Unit` at `\epsilon = 1/2`, `\int f \, \mathrm{d}\underline{P}' = 1 \neq 1/2 =
   (1 - \epsilon) \int f \, \mathrm{d}P`, demonstrating the `\epsilon \underline{c}` term in
   `choquetIntegral_epsContamLowerEnvelope_bounded` (Appendix A).
4. `erratum_line306_sInf_core_not_le_choquetIntegral`: for a coherent non-2-monotone lower
   probability on `Fin 4`, `\int f \, \mathrm{d}\underline{P} = 1/2 < 1 =
   \inf_{\mu \in \mathcal{M}(\underline{P})} \int f \, \mathrm{d}\mu`, showing that the Choquet
   integral is a lower bound (not an upper bound) for the lower expectation
   (`choquetIntegral_le_sInf_integral_core`, Section 3.1 line 306).
5. `erratum_eps_eq_one_monge_counterexample`: at the vacuous endpoint `\epsilon = 1`,
   `\underline{P} = \underline{Q} \equiv 0`, so `id` solves LPM between contaminated `\delta_0`
   and `\delta_1` on `Bool` without pushing `\delta_0` forward to `\delta_1` (sharpness of
   `\epsilon < 1` in Theorem 9).
6. `erratum_prop4_unbounded_measurable_not_choquetIntegralExists`: an unbounded signed Borel
   measurable function (`f = id`) under a symmetric heavy-tailed coherent lower probability on `ℝ`
   has both positive and negative improper level-set integrals equal to `\top` (`\infty - \infty`
   in Definition 3 / Proposition 4).
-/

namespace Papers.arxiv_2410_03267

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

public section

private lemma strictConvexOn_sq_real : StrictConvexOn ℝ Set.univ (fun u : ℝ ↦ u ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
    calc
      a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2
          = (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (x - y) ^ 2 := by ring
  have hpos : 0 < a * b * (x - y) ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.2 hxy))
  linarith

/-- **Discrepancy 1 counterexample (Lemma 15)**: for `\epsilon = 1/2 > 0`
and `P = Q = \delta_0` on `ℝ`, `\Gamma(P, Q)` is tight, yet `\Gamma_R(\underline{P},
\underline{Q})` is not tight under Definition 14 because every
`\underline{\alpha} \in \Gamma_R(\underline{P}, \underline{Q})` satisfies
`\underline{\alpha}(K) \le 1 - \epsilon = 1/2 < 3/4 = 1 - \delta` for `\delta = 1/4`. -/
theorem erratum_lemma15_counterexample :
    IsTightMeasureSet
      {G : Measure (ℝ × ℝ) | TauCeti.IsCoupling G (Measure.dirac 0) (Measure.dirac 0)} ∧
    ¬ IsLowerProbSetTight
      {α_low : Set (ℝ × ℝ) → ℝ |
        IsRestrictedEpsCoupling (Measure.dirac 0) (Measure.dirac 0) (1 / 2) α_low} :=
  ⟨TauCeti.isTightMeasureSet_setOfPred_isCoupling
      (isTightMeasureSet_singleton (μ := Measure.dirac 0))
      (isTightMeasureSet_singleton (μ := Measure.dirac 0)),
    not_isLowerProbSetTight_dirac_real (by norm_num) (by norm_num)⟩

/-- **Discrepancy 2 counterexample, infinite cost (Corollary 10)**: `h(u) = u^2`
is continuous, nonnegative, and strictly convex on `ℝ`, and `P = \mathrm{Uniform}((-1, 0))`
(atomless) and `Q = \sum_{n \ge 0} 2^{-(n+1)} \delta_{(3/2)^{n+1}}` both have finite `1`-st moment
(`p = 1`), yet every measurable transport map `S` pushing `P` to `Q` has infinite LPM cost (`\top`).
-/
theorem erratum_corollary10_infinite_cost_counterexample :
    ∃ (P Q : Measure ℝ) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q)
      (_ : NullSingletonClass P),
      Integrable (fun x : ℝ ↦ |x| ^ (1 : ℝ)) P ∧
      Integrable (fun y : ℝ ↦ |y| ^ (1 : ℝ)) Q ∧
      StrictConvexOn ℝ Set.univ (fun u : ℝ ↦ u ^ 2) ∧
      ∀ S : ℝ → ℝ, Measurable S → Measure.map S P = Q →
        lpmMapECost (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2)
          (epsContamScaledLowerProb P (1 / 2)) S = ⊤ := by
  let P : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 0)
  have hP_prob : IsProbabilityMeasure P := ⟨by simp [P]⟩
  have hP_noAtom : NullSingletonClass P := ⟨fun x ↦ by
    simp only [P, Measure.restrict_apply (MeasurableSet.singleton x)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton x)⟩
  let w : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1)
  let pts : ℕ → ℝ := fun n ↦ (3 / 2 : ℝ) ^ (n + 1)
  have hw_nonneg : ∀ n, 0 ≤ w n := fun n ↦ pow_nonneg (by norm_num) _
  have hw_sum : HasSum w 1 := by
    have hgeom := hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
    have hmul := hgeom.mul_left (2 : ℝ)⁻¹
    convert hmul using 1
    · ext n; simp [w, pow_succ']
    · norm_num
  let Q : Measure ℝ := Measure.sum fun n : ℕ ↦ ENNReal.ofReal (w n) • Measure.dirac (pts n)
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    simp only [Q, Measure.sum_apply _ MeasurableSet.univ, FunLike.coe_smul, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw_nonneg hw_sum.summable, hw_sum.tsum_eq,
      ENNReal.ofReal_one]⟩
  refine ⟨P, Q, hP_prob, hQ_prob, hP_noAtom, ?_, ?_, strictConvexOn_sq_real, ?_⟩
  · refine IntegrableOn.of_bound measure_Ioo_lt_top (by fun_prop) 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp only [Real.rpow_one, Real.norm_of_nonneg (abs_nonneg x)]
    rw [abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hmeas_norm : Measurable (fun x : ℝ ↦ ‖|x| ^ (1 : ℝ)‖ₑ) := by fun_prop
    simp only [Q, lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul]
    have hterm : ∀ n : ℕ, ENNReal.ofReal (w n) * ∫⁻ x, ‖|x| ^ (1 : ℝ)‖ₑ ∂Measure.dirac (pts n) =
        ENNReal.ofReal ((3 / 4 : ℝ) ^ (n + 1)) := by
      intro n
      rw [lintegral_dirac' _ hmeas_norm]
      have hpts_pos : 0 < pts n := pow_pos (by norm_num) _
      rw [Real.rpow_one, abs_of_pos hpts_pos, Real.eNorm_eq_ofReal hpts_pos.le,
        ← ENNReal.ofReal_mul (hw_nonneg n)]
      congr 1
      simp only [w, pts, ← mul_pow]
      norm_num
    rw [tsum_congr hterm]
    have hs34 : Summable (fun n : ℕ ↦ (3 / 4 : ℝ) ^ (n + 1)) :=
      ((summable_geometric_of_lt_one (r := (3 / 4 : ℝ))
        (by norm_num) (by norm_num)).mul_left (3 / 4)).congr fun n ↦ by ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg (by norm_num) _) hs34]
    exact ENNReal.ofReal_lt_top
  · intro S hS_meas hS_map
    have hc_meas : Measurable (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) :=
      ((continuous_fst.sub continuous_snd).pow 2).measurable
    rw [lpmMapECost_epsContam_eq P (by norm_num) hc_meas (fun _ ↦ sq_nonneg _) hS_meas,
      TauCeti.transportMapCost_def]
    suffices htop : (∫⁻ x, ENNReal.ofReal ((x - S x) ^ 2) ∂P) = ⊤ by
      rw [htop, ENNReal.mul_top (by norm_num)]
    have hcompl : Q (Ioi (0 : ℝ))ᶜ = 0 := by
      simp only [Q, Measure.sum_apply _ measurableSet_Ioi.compl, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul]
      rw [tsum_eq_zero_iff]
      intro n
      have hpt_pos : 0 < pts n := pow_pos (by norm_num) _
      have hdir : Measure.dirac (pts n) (Ioi (0 : ℝ))ᶜ = 0 := by
        rw [Measure.dirac_apply' _ measurableSet_Ioi.compl, Set.indicator_of_notMem]
        exact not_not.2 hpt_pos
      rw [hdir, mul_zero]
    have hae_S : ∀ᵐ x ∂P, 0 < S x := by
      rw [ae_iff]
      have hpre : (Measure.map S P) (Ioi (0 : ℝ))ᶜ = P (S ⁻¹' (Ioi (0 : ℝ))ᶜ) :=
        Measure.map_apply hS_meas measurableSet_Ioi.compl
      rw [hS_map] at hpre
      have hset : {a : ℝ | ¬ 0 < S a} = S ⁻¹' (Ioi (0 : ℝ))ᶜ := by ext x; simp
      rw [hset]
      exact hpre.symm.trans hcompl
    have hae_x : ∀ᵐ x ∂P, x < 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hx.2
    have hge : (∫⁻ y, ENNReal.ofReal (y ^ 2) ∂Q) ≤ ∫⁻ x, ENNReal.ofReal ((x - S x) ^ 2) ∂P := by
      rw [← hS_map, lintegral_map (f := fun y : ℝ ↦ ENNReal.ofReal (y ^ 2))
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)) hS_meas]
      refine lintegral_mono_ae ?_
      filter_upwards [hae_x, hae_S] with x hx0 hSx0
      apply ENNReal.ofReal_le_ofReal
      nlinarith
    have hQ_sq_top : (∫⁻ y, ENNReal.ofReal (y ^ 2) ∂Q) = ⊤ := by
      have hmeas_sq : Measurable (fun y : ℝ ↦ ENNReal.ofReal (y ^ 2)) := by fun_prop
      simp only [Q, lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul]
      have hterm : ∀ n : ℕ,
          ENNReal.ofReal (w n) * ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂Measure.dirac (pts n) =
            ENNReal.ofReal ((9 / 8 : ℝ) ^ (n + 1)) := by
        intro n
        rw [lintegral_dirac' _ hmeas_sq, ← ENNReal.ofReal_mul (hw_nonneg n)]
        congr 1
        simp only [w, pts]
        have hsq : ((3 / 2 : ℝ) ^ (n + 1)) ^ 2 = ((3 / 2 : ℝ) ^ 2) ^ (n + 1) := by
          rw [← pow_mul, mul_comm, pow_mul]
        rw [hsq, ← mul_pow]
        norm_num
      rw [tsum_congr hterm]
      by_contra hne
      have hsum := ENNReal.summable_toReal hne
      have hsum' : Summable (fun n : ℕ ↦ (9 / 8 : ℝ) ^ (n + 1)) :=
        hsum.congr fun n ↦ ENNReal.toReal_ofReal (pow_nonneg (by norm_num) _)
      have hlim := hsum'.tendsto_atTop_zero
      have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ (9 / 8 : ℝ) ^ (n + 1) := fun n ↦
        one_le_pow₀ (by norm_num)
      linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hge1)]
    exact eq_top_iff.2 (hQ_sq_top ▸ hge)

/-- **Discrepancy 2 counterexample, failure of uniqueness (Corollary 10)**: under
the exact hypotheses of Corollary 10 (`P = \mathrm{Uniform}((-1, 0))` atomless,
`Q = \sum_{n \ge 0} 2^{-(n+1)} \delta_{(3/2)^{n+1}}`, finite `1`-st moments, `h(u) = u^2` strictly
convex, `\epsilon = 1/2`), there exists a second LPM-optimal map `S : \mathbb{R} \to \mathbb{R}`
disagreeing with `oneDimOTMap P Q = F_Q^{-1} \circ F_P` on a set of positive `P`-measure
(`\neg (S =^m[P] \mathrm{oneDimOTMap}\, P\, Q)`). -/
theorem erratum_corollary10_nonunique_optimal_map :
    ∃ (P Q : Measure ℝ) (_ : IsProbabilityMeasure P) (_ : IsProbabilityMeasure Q)
      (_ : NullSingletonClass P) (S : ℝ → ℝ),
      Integrable (fun x : ℝ ↦ |x| ^ (1 : ℝ)) P ∧
      Integrable (fun y : ℝ ↦ |y| ^ (1 : ℝ)) Q ∧
      StrictConvexOn ℝ Set.univ (fun u : ℝ ↦ u ^ 2) ∧
      IsLPMOptimalMap (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2)
        (epsContamScaledLowerProb P (1 / 2)) (epsContamScaledLowerProb Q (1 / 2))
        (oneDimOTMap P Q) ∧
      IsLPMOptimalMap (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2)
        (epsContamScaledLowerProb P (1 / 2)) (epsContamScaledLowerProb Q (1 / 2)) S ∧
      ¬ (S =ᵐ[P] oneDimOTMap P Q) := by
  let P : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 0)
  have hP_prob : IsProbabilityMeasure P := ⟨by simp [P]⟩
  have hP_noAtom : NullSingletonClass P := ⟨fun x ↦ by
    simp only [P, Measure.restrict_apply (MeasurableSet.singleton x)]
    exact measure_mono_null Set.inter_subset_left (measure_singleton x)⟩
  let w : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ (n + 1)
  let pts : ℕ → ℝ := fun n ↦ (3 / 2 : ℝ) ^ (n + 1)
  have hw_nonneg : ∀ n, 0 ≤ w n := fun n ↦ pow_nonneg (by norm_num) _
  have hw_sum : HasSum w 1 := by
    have hgeom := hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
    have hmul := hgeom.mul_left (2 : ℝ)⁻¹
    convert hmul using 1
    · ext n; simp [w, pow_succ']
    · norm_num
  let Q : Measure ℝ := Measure.sum fun n : ℕ ↦ ENNReal.ofReal (w n) • Measure.dirac (pts n)
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    simp only [Q, Measure.sum_apply _ MeasurableSet.univ, FunLike.coe_smul, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hw_nonneg hw_sum.summable, hw_sum.tsum_eq,
      ENNReal.ofReal_one]⟩
  have hP_mom : Integrable (fun x : ℝ ↦ |x| ^ (1 : ℝ)) P := by
    refine IntegrableOn.of_bound measure_Ioo_lt_top (by fun_prop) 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    simp only [Real.rpow_one, Real.norm_of_nonneg (abs_nonneg x)]
    rw [abs_le]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hQ_mom : Integrable (fun y : ℝ ↦ |y| ^ (1 : ℝ)) Q := by
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hmeas_norm : Measurable (fun x : ℝ ↦ ‖|x| ^ (1 : ℝ)‖ₑ) := by fun_prop
    simp only [Q, lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul]
    have hterm : ∀ n : ℕ, ENNReal.ofReal (w n) * ∫⁻ x, ‖|x| ^ (1 : ℝ)‖ₑ ∂Measure.dirac (pts n) =
        ENNReal.ofReal ((3 / 4 : ℝ) ^ (n + 1)) := by
      intro n
      rw [lintegral_dirac' _ hmeas_norm]
      have hpts_pos : 0 < pts n := pow_pos (by norm_num) _
      rw [Real.rpow_one, abs_of_pos hpts_pos, Real.eNorm_eq_ofReal hpts_pos.le,
        ← ENNReal.ofReal_mul (hw_nonneg n)]
      congr 1
      simp only [w, pts, ← mul_pow]
      norm_num
    rw [tsum_congr hterm]
    have hs34 : Summable (fun n : ℕ ↦ (3 / 4 : ℝ) ^ (n + 1)) :=
      ((summable_geometric_of_lt_one (r := (3 / 4 : ℝ))
        (by norm_num) (by norm_num)).mul_left (3 / 4)).congr fun n ↦ by ring
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg (by norm_num) _) hs34]
    exact ENNReal.ofReal_lt_top
  have hall_top : ∀ R : ℝ → ℝ, Measurable R → Measure.map R P = Q →
      lpmMapECost (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) (epsContamScaledLowerProb P (1 / 2)) R = ⊤ := by
    intro R hR_meas hR_map
    have hc_meas : Measurable (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2) :=
      ((continuous_fst.sub continuous_snd).pow 2).measurable
    rw [lpmMapECost_epsContam_eq P (by norm_num) hc_meas (fun _ ↦ sq_nonneg _) hR_meas,
      TauCeti.transportMapCost_def]
    suffices htop : (∫⁻ x, ENNReal.ofReal ((x - R x) ^ 2) ∂P) = ⊤ by
      rw [htop, ENNReal.mul_top (by norm_num)]
    have hcompl : Q (Ioi (0 : ℝ))ᶜ = 0 := by
      simp only [Q, Measure.sum_apply _ measurableSet_Ioi.compl, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul]
      rw [tsum_eq_zero_iff]
      intro n
      have hpt_pos : 0 < pts n := pow_pos (by norm_num) _
      have hdir : Measure.dirac (pts n) (Ioi (0 : ℝ))ᶜ = 0 := by
        rw [Measure.dirac_apply' _ measurableSet_Ioi.compl, Set.indicator_of_notMem]
        exact not_not.2 hpt_pos
      rw [hdir, mul_zero]
    have hae_R : ∀ᵐ x ∂P, 0 < R x := by
      rw [ae_iff]
      have hpre : (Measure.map R P) (Ioi (0 : ℝ))ᶜ = P (R ⁻¹' (Ioi (0 : ℝ))ᶜ) :=
        Measure.map_apply hR_meas measurableSet_Ioi.compl
      rw [hR_map] at hpre
      have hset : {a : ℝ | ¬ 0 < R a} = R ⁻¹' (Ioi (0 : ℝ))ᶜ := by ext x; simp
      rw [hset]
      exact hpre.symm.trans hcompl
    have hae_x : ∀ᵐ x ∂P, x < 0 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      exact hx.2
    have hge : (∫⁻ y, ENNReal.ofReal (y ^ 2) ∂Q) ≤ ∫⁻ x, ENNReal.ofReal ((x - R x) ^ 2) ∂P := by
      rw [← hR_map, lintegral_map (f := fun y : ℝ ↦ ENNReal.ofReal (y ^ 2))
        (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)) hR_meas]
      refine lintegral_mono_ae ?_
      filter_upwards [hae_x, hae_R] with x hx0 hRx0
      apply ENNReal.ofReal_le_ofReal
      nlinarith
    have hQ_sq_top : (∫⁻ y, ENNReal.ofReal (y ^ 2) ∂Q) = ⊤ := by
      have hmeas_sq : Measurable (fun y : ℝ ↦ ENNReal.ofReal (y ^ 2)) := by fun_prop
      simp only [Q, lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul]
      have hterm : ∀ n : ℕ,
          ENNReal.ofReal (w n) * ∫⁻ y, ENNReal.ofReal (y ^ 2) ∂Measure.dirac (pts n) =
            ENNReal.ofReal ((9 / 8 : ℝ) ^ (n + 1)) := by
        intro n
        rw [lintegral_dirac' _ hmeas_sq, ← ENNReal.ofReal_mul (hw_nonneg n)]
        congr 1
        simp only [w, pts]
        have hsq : ((3 / 2 : ℝ) ^ (n + 1)) ^ 2 = ((3 / 2 : ℝ) ^ 2) ^ (n + 1) := by
          rw [← pow_mul, mul_comm, pow_mul]
        rw [hsq, ← mul_pow]
        norm_num
      rw [tsum_congr hterm]
      by_contra hne
      have hsum := ENNReal.summable_toReal hne
      have hsum' : Summable (fun n : ℕ ↦ (9 / 8 : ℝ) ^ (n + 1)) :=
        hsum.congr fun n ↦ ENNReal.toReal_ofReal (pow_nonneg (by norm_num) _)
      have hlim := hsum'.tendsto_atTop_zero
      have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ (9 / 8 : ℝ) ^ (n + 1) := fun n ↦
        one_le_pow₀ (by norm_num)
      linarith [le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall hge1)]
    exact eq_top_iff.2 (hQ_sq_top ▸ hge)
  let rev : ℝ → ℝ := fun x ↦ -1 - x
  have hrev_meas : Measurable rev := by fun_prop
  have hrev_pre : rev ⁻¹' Ioo (-1 : ℝ) 0 = Ioo (-1 : ℝ) 0 := by
    ext x
    simp only [rev, mem_preimage, mem_Ioo]
    constructor <;> intro hx <;> constructor <;> linarith
  have hrev_mp_vol : MeasurePreserving rev volume volume := by
    have hcomp : rev = (fun y : ℝ ↦ -1 + y) ∘ Neg.neg := by ext x; simp [rev, sub_eq_add_neg]
    rw [hcomp]
    exact (measurePreserving_add_left volume (-1)).comp (Measure.measurePreserving_neg volume)
  have hrev_map_P : Measure.map rev P = P := by
    ext A hA
    rw [Measure.map_apply hrev_meas hA]
    simp only [P, Measure.restrict_apply hA, Measure.restrict_apply (hrev_meas hA)]
    have hinter : rev ⁻¹' A ∩ Ioo (-1 : ℝ) 0 = rev ⁻¹' (A ∩ Ioo (-1 : ℝ) 0) := by
      rw [preimage_inter, hrev_pre]
    rw [hinter, hrev_mp_vol.measure_preimage (hA.inter measurableSet_Ioo).nullMeasurableSet]
  let S : ℝ → ℝ := fun x ↦ oneDimOTMap P Q (rev x)
  have hS_meas : Measurable S := (measurable_oneDimOTMap P Q).comp hrev_meas
  have hS_map : Measure.map S P = Q := by
    have hcomp : S = oneDimOTMap P Q ∘ rev := rfl
    rw [hcomp, ← Measure.map_map (measurable_oneDimOTMap P Q) hrev_meas, hrev_map_P]
    exact (hasLaw_oneDimOTMap P Q).map_eq
  have hT_tr :
      IsLowerProbTransportMap (epsContamScaledLowerProb P (1 / 2))
        (epsContamScaledLowerProb Q (1 / 2)) (oneDimOTMap P Q) :=
    (isLowerProbTransportMap_epsContam_iff P Q (by norm_num) _).2
      ⟨measurable_oneDimOTMap P Q, (hasLaw_oneDimOTMap P Q).map_eq⟩
  have hS_tr :
      IsLowerProbTransportMap (epsContamScaledLowerProb P (1 / 2))
        (epsContamScaledLowerProb Q (1 / 2)) S :=
    (isLowerProbTransportMap_epsContam_iff P Q (by norm_num) _).2 ⟨hS_meas, hS_map⟩
  have hT_opt :
      IsLPMOptimalMap (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2)
        (epsContamScaledLowerProb P (1 / 2)) (epsContamScaledLowerProb Q (1 / 2))
        (oneDimOTMap P Q) := by
    rw [isLPMOptimalMap_iff]
    refine ⟨hT_tr, fun R hR ↦ ?_⟩
    obtain ⟨hR_meas, hR_map⟩ := (isLowerProbTransportMap_epsContam_iff P Q (by norm_num) R).1 hR
    rw [hall_top R hR_meas hR_map]
    exact le_top
  have hS_opt :
      IsLPMOptimalMap (fun z : ℝ × ℝ ↦ (z.1 - z.2) ^ 2)
        (epsContamScaledLowerProb P (1 / 2)) (epsContamScaledLowerProb Q (1 / 2)) S := by
    rw [isLPMOptimalMap_iff]
    refine ⟨hS_tr, fun R hR ↦ ?_⟩
    obtain ⟨hR_meas, hR_map⟩ := (isLowerProbTransportMap_epsContam_iff P Q (by norm_num) R).1 hR
    rw [hall_top R hR_meas hR_map]
    exact le_top
  have hcdf_Q : cdf Q (3 / 2) = 1 / 2 := by
    rw [cdf_eq_real, Measure.real]
    simp only [Q, Measure.sum_apply _ measurableSet_Iic, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    have h0 : ENNReal.ofReal (w 0) * Measure.dirac (pts 0) (Iic (3 / 2 : ℝ)) =
        ENNReal.ofReal (1 / 2) := by
      rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_mem]
      · simp [w]
      · simp [pts]
    have hsucc : ∀ n : ℕ,
        ENNReal.ofReal (w (n + 1)) * Measure.dirac (pts (n + 1)) (Iic (3 / 2 : ℝ)) = 0 := by
      intro n
      rw [Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_notMem]
      · simp
      · simp only [mem_Iic, not_le, pts]
        calc (3 / 2 : ℝ) < (3 / 2) ^ 2 := by norm_num
          _ ≤ (3 / 2) ^ (n + 1 + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hg_eq : (fun i : ℕ ↦ ENNReal.ofReal (w i) * Measure.dirac (pts i) (Iic (3 / 2 : ℝ))) =
        fun i : ℕ ↦ if i = 0 then ENNReal.ofReal (1 / 2) else 0 := by
      ext i
      rcases i with _ | n
      · simpa using h0
      · simpa using hsucc n
    rw [hg_eq, tsum_ite_eq, ENNReal.toReal_ofReal (by norm_num)]
  have hcdf_P_sub : ∀ x ∈ Ioo (-1 : ℝ) 0, cdf P x = x + 1 := by
    intro x hx
    rw [cdf_eq_real, Measure.real]
    simp only [P, Measure.restrict_apply measurableSet_Iic]
    have hinter' : Iic x ∩ Ioo (-1 : ℝ) 0 = Ioc (-1 : ℝ) x := by
      ext u
      simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h2, h1⟩ ↦ ⟨h1, h2, lt_of_le_of_lt h1 hx.2⟩⟩
    rw [hinter', Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith [hx.1])]
    ring
  have hnot_ae : ¬ (S =ᵐ[P] oneDimOTMap P Q) := by
    intro hae
    have hdisj_sub : Ioo (-1 : ℝ) (-3 / 4) ⊆ {x : ℝ | S x ≠ oneDimOTMap P Q x} := by
      intro x hx
      have hxP : x ∈ Ioo (-1 : ℝ) 0 := ⟨hx.1, by linarith [hx.2]⟩
      have hrxP : rev x ∈ Ioo (-1 : ℝ) 0 := by
        simp only [rev, mem_Ioo]
        exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hcdf_x : cdf P x = x + 1 := hcdf_P_sub x hxP
      have hcdf_rx : cdf P (rev x) = -x := by
        rw [hcdf_P_sub (rev x) hrxP]
        dsimp [rev]
        ring
      have hT_le : oneDimOTMap P Q x ≤ 3 / 2 := by
        rw [oneDimOTMap_apply,
          Measure.quantile_le_iff Q (by linarith [hx.1, hcdf_x]) (by linarith [hx.2, hcdf_x]),
          hcdf_Q, hcdf_x]
        linarith [hx.2]
      have hS_gt : 3 / 2 < S x := by
        rw [show S x = oneDimOTMap P Q (rev x) from rfl, oneDimOTMap_apply]
        by_contra hnot
        have hle : Q.quantile (cdf P (rev x)) ≤ 3 / 2 := not_lt.1 hnot
        rw [Measure.quantile_le_iff Q (by linarith [hx.2, hcdf_rx]) (by linarith [hx.1, hcdf_rx]),
          hcdf_Q, hcdf_rx] at hle
        linarith [hx.2]
      exact (lt_of_le_of_lt hT_le hS_gt).ne'
    have hzero : P (Ioo (-1 : ℝ) (-3 / 4)) = 0 := measure_mono_null hdisj_sub (ae_iff.1 hae)
    have hpos : P (Ioo (-1 : ℝ) (-3 / 4)) ≠ 0 := by
      simp only [P, Measure.restrict_apply measurableSet_Ioo]
      have heq : Ioo (-1 : ℝ) (-3 / 4) ∩ Ioo (-1 : ℝ) 0 = Ioo (-1 : ℝ) (-3 / 4) :=
        inter_eq_left.2 (Ioo_subset_Ioo_right (by norm_num))
      rw [heq, Real.volume_Ioo]
      norm_num
    exact hpos hzero
  exact ⟨P, Q, hP_prob, hQ_prob, hP_noAtom, S, hP_mom, hQ_mom, strictConvexOn_sq_real,
    hT_opt, hS_opt, hnot_ae⟩

/-- **Discrepancy 3 counterexample (Appendix A)**: on `Unit` with
`P = \delta_{()}`, `\epsilon = 1/2`, and constant positive cost `f \equiv 1`, the Choquet integral
with respect to the coherent lower envelope `\underline{P}'` equals `1`, whereas
`(1 - \epsilon)\int f\,\mathrm{d}P = 1/2`. -/
theorem erratum_appendixA_nonzero_inf_counterexample :
    choquetIntegral (epsContamLowerEnvelope (Measure.dirac ()) (1 / 2)) (fun _ : Unit ↦ (1 : ℝ)) =
      1 ∧
    (1 - (1 / 2 : ℝ)) * ∫ _ : Unit, (1 : ℝ) ∂Measure.dirac () = 1 / 2 := by
  refine ⟨?_, by simp; norm_num⟩
  have h := choquetIntegral_epsContamLowerEnvelope_bounded
    (Measure.dirac ()) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    measurable_const (c_min := 1) (c_max := 1) zero_le_one (fun _ ↦ le_rfl)
    (by simp [range_const]) (fun _ ↦ le_rfl)
  rw [h]
  simp

/-- **Discrepancy 4 counterexample (Section 3.1 remark, line 306)**: for a coherent
(non-2-monotone) lower probability `\underline{P}` on `Fin 4` and a nonnegative bounded function
`f`, the Choquet integral `\int f \, \mathrm{d}\underline{P} = 1/2` is strictly smaller than the
lower expectation `\inf_{\mu \in \mathcal{M}(\underline{P})} \int f \, \mathrm{d}\mu = 1`,
refuting the reversed inequality `\inf_{P \in \mathcal{M}(\underline{P})} \int c \, \mathrm{d}P
\le \int c \, \mathrm{d}\underline{P}` printed on line 306. -/
theorem erratum_line306_sInf_core_not_le_choquetIntegral :
    ∃ (P_low : Set (Fin 4) → ℝ) (f : BoundedBorelMap (Fin 4) ℝ),
      IsCoherentLowerProb P_low ∧ (∀ x, 0 ≤ f x) ∧
        choquetIntegral P_low f <
          sInf ((fun μ : BoundedCharge (Fin 4) ↦ μ.integral f) '' core P_low) := by
  let μ₁ : BoundedCharge (Fin 4) :=
    (1 / 2 : ℝ) • BoundedCharge.dirac 0 + (1 / 2 : ℝ) • BoundedCharge.dirac 2
  let μ₂ : BoundedCharge (Fin 4) :=
    (1 / 2 : ℝ) • BoundedCharge.dirac 1 + (1 / 2 : ℝ) • BoundedCharge.dirac 3
  have hpair_fa (i j : Fin 4) :
      IsFinitelyAdditiveProbCharge
        ((1 / 2 : ℝ) • BoundedCharge.dirac i + (1 / 2 : ℝ) • BoundedCharge.dirac j) := by
    rw [isFinitelyAdditiveProbCharge_iff]
    refine ⟨add_nonneg (smul_nonneg (by norm_num) (BoundedCharge.dirac_nonneg i))
      (smul_nonneg (by norm_num) (BoundedCharge.dirac_nonneg j)), ?_⟩
    simp only [add_apply, smul_apply, smul_eq_mul,
      BoundedCharge.dirac_apply_of_mem _ MeasurableSet.univ (mem_univ _)]
    norm_num
  have hμ₁_fa : IsFinitelyAdditiveProbCharge μ₁ := hpair_fa 0 2
  have hμ₂_fa : IsFinitelyAdditiveProbCharge μ₂ := hpair_fa 1 3
  let P_low : Set (Fin 4) → ℝ := fun A ↦ min (μ₁ A) (μ₂ A)
  have hμ₁_core : μ₁ ∈ core P_low :=
    mem_core_iff.2 ⟨hμ₁_fa, fun A _ ↦ min_le_left _ _⟩
  have hμ₂_core : μ₂ ∈ core P_low :=
    mem_core_iff.2 ⟨hμ₂_fa, fun A _ ↦ min_le_right _ _⟩
  have hcoh : IsCoherentLowerProb P_low := by
    rw [isCoherentLowerProb_iff]
    refine ⟨⟨μ₁, hμ₁_core⟩, fun A hA ↦ ?_⟩
    rw [lowerEnvelopeCharges_apply]
    have hbdd : BddBelow ((fun μ : BoundedCharge (Fin 4) ↦ μ A) '' core P_low) := ⟨0, by
      rintro _ ⟨μ, hμ, rfl⟩
      exact (isFinitelyAdditiveProbCharge_iff.1 (mem_core_iff.1 hμ).1).1 A hA⟩
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨μ₁ A, μ₁, hμ₁_core, rfl⟩ ?_
      rintro _ ⟨μ, hμ, rfl⟩
      exact (mem_core_iff.1 hμ).2 A hA
    · exact le_min (csInf_le hbdd ⟨μ₁, hμ₁_core, rfl⟩) (csInf_le hbdd ⟨μ₂, hμ₂_core, rfl⟩)
  let A₁ : Set (Fin 4) := {0, 1}
  let A₂ : Set (Fin 4) := {0, 3}
  let f : BoundedBorelMap (Fin 4) ℝ :=
    BoundedBorelMap.indicator A₁ MeasurableSet.of_discrete +
      BoundedBorelMap.indicator A₂ MeasurableSet.of_discrete
  have hf_nn : ∀ x : Fin 4, 0 ≤ f x := by
    intro x
    change 0 ≤ BoundedBorelMap.indicator A₁ MeasurableSet.of_discrete x +
      BoundedBorelMap.indicator A₂ MeasurableSet.of_discrete x
    rw [BoundedBorelMap.indicator_apply, BoundedBorelMap.indicator_apply]
    exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
  have hcore_ge : ∀ μ ∈ core P_low, (1 : ℝ) ≤ μ.integral f := by
    intro μ hμ
    have hdom := (mem_core_iff.1 hμ).2
    have hint : μ.integral f = μ A₁ + μ A₂ := by
      dsimp only [f]
      rw [BoundedCharge.integral_add, BoundedCharge.integral_indicator,
        BoundedCharge.integral_indicator]
    have hP_A₁ : P_low A₁ = 1 / 2 := by
      have h1 : μ₁ A₁ = 1 / 2 := by
        simp only [μ₁, add_apply, smul_apply, smul_eq_mul,
          BoundedCharge.dirac_apply_of_mem 0 MeasurableSet.of_discrete
            (show (0 : Fin 4) ∈ A₁ from Or.inl rfl),
          BoundedCharge.dirac_apply_of_notMem 2 (show (2 : Fin 4) ∉ A₁ by decide)]
        norm_num
      have h2 : μ₂ A₁ = 1 / 2 := by
        simp only [μ₂, add_apply, smul_apply, smul_eq_mul,
          BoundedCharge.dirac_apply_of_mem 1 MeasurableSet.of_discrete
            (show (1 : Fin 4) ∈ A₁ from Or.inr rfl),
          BoundedCharge.dirac_apply_of_notMem 3 (show (3 : Fin 4) ∉ A₁ by decide)]
        norm_num
      simp [P_low, h1, h2]
    have hP_A₂ : P_low A₂ = 1 / 2 := by
      have h1 : μ₁ A₂ = 1 / 2 := by
        simp only [μ₁, add_apply, smul_apply, smul_eq_mul,
          BoundedCharge.dirac_apply_of_mem 0 MeasurableSet.of_discrete
            (show (0 : Fin 4) ∈ A₂ from Or.inl rfl),
          BoundedCharge.dirac_apply_of_notMem 2 (show (2 : Fin 4) ∉ A₂ by decide)]
        norm_num
      have h2 : μ₂ A₂ = 1 / 2 := by
        simp only [μ₂, add_apply, smul_apply, smul_eq_mul,
          BoundedCharge.dirac_apply_of_mem 3 MeasurableSet.of_discrete
            (show (3 : Fin 4) ∈ A₂ from Or.inr rfl),
          BoundedCharge.dirac_apply_of_notMem 1 (show (1 : Fin 4) ∉ A₂ by decide)]
        norm_num
      simp [P_low, h1, h2]
    have hle1 := hdom A₁ MeasurableSet.of_discrete
    have hle2 := hdom A₂ MeasurableSet.of_discrete
    linarith
  have hsInf_ge :
      (1 : ℝ) ≤ sInf ((fun μ : BoundedCharge (Fin 4) ↦ μ.integral f) '' core P_low) := by
    refine le_csInf ⟨μ₁.integral f, μ₁, hμ₁_core, rfl⟩ ?_
    rintro _ ⟨μ, hμ, rfl⟩
    exact hcore_ge μ hμ
  have hchoq_eq : choquetIntegral P_low f = 1 / 2 := by
    rw [choquetIntegral_eq_Ioi_nonneg (fun _ _ hE₁ hE₂ hsub ↦ hcoh.mono hE₁ hE₂ hsub)
      hf_nn f.measurable]
    have hf_vals : f 0 = 2 ∧ f 1 = 1 ∧ f 2 = 0 ∧ f 3 = 1 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        change BoundedBorelMap.indicator A₁ MeasurableSet.of_discrete _ +
          BoundedBorelMap.indicator A₂ MeasurableSet.of_discrete _ = _ <;>
        rw [BoundedBorelMap.indicator_apply, BoundedBorelMap.indicator_apply] <;>
        simp [A₁, A₂]
      norm_num
    have hcongr :
        EqOn (fun t : ℝ ↦ P_low {x : Fin 4 | t ≤ f x})
          ((Ioc (0 : ℝ) 1).indicator fun _ ↦ (1 / 2 : ℝ)) (Ioi (0 : ℝ)) := by
      intro t (ht0 : 0 < t)
      dsimp only
      by_cases ht1 : t ≤ 1
      · rw [indicator_of_mem (show t ∈ Ioc (0 : ℝ) 1 from ⟨ht0, ht1⟩)]
        have hset : {x : Fin 4 | t ≤ f x} = ({2}ᶜ : Set (Fin 4)) := by
          ext x
          fin_cases x <;> simp [hf_vals.1, hf_vals.2.1, hf_vals.2.2.1, hf_vals.2.2.2] <;> linarith
        rw [hset]
        have h1 : μ₁ ({2}ᶜ) = 1 / 2 := by
          simp only [μ₁, add_apply, smul_apply, smul_eq_mul,
            BoundedCharge.dirac_apply_of_mem 0 MeasurableSet.of_discrete
              (show (0 : Fin 4) ∈ ({2}ᶜ : Set (Fin 4)) by decide),
            BoundedCharge.dirac_apply_of_notMem 2
              (show (2 : Fin 4) ∉ ({2}ᶜ : Set (Fin 4)) by decide)]
          norm_num
        have h2 : μ₂ ({2}ᶜ) = 1 := by
          simp only [μ₂, add_apply, smul_apply, smul_eq_mul,
            BoundedCharge.dirac_apply_of_mem 1 MeasurableSet.of_discrete
              (show (1 : Fin 4) ∈ ({2}ᶜ : Set (Fin 4)) by decide),
            BoundedCharge.dirac_apply_of_mem 3 MeasurableSet.of_discrete
              (show (3 : Fin 4) ∈ ({2}ᶜ : Set (Fin 4)) by decide)]
          norm_num
        simp only [P_low, h1, h2]
        norm_num
      · rw [indicator_of_notMem (show t ∉ Ioc (0 : ℝ) 1 from fun h ↦ ht1 h.2)]
        have ht1' : 1 < t := not_le.1 ht1
        have hsub : {x : Fin 4 | t ≤ f x} ⊆ {0} := by
          intro x hx
          simp only [mem_ofPred_eq, mem_singleton_iff] at hx ⊢
          fin_cases x <;> simp [hf_vals.1, hf_vals.2.1, hf_vals.2.2.1, hf_vals.2.2.2] at hx ⊢ <;>
            linarith
        have hP0 : P_low {(0 : Fin 4)} = 0 := by
          have h2 : μ₂ {(0 : Fin 4)} = 0 := by
            simp only [μ₂, add_apply, smul_apply, smul_eq_mul,
              BoundedCharge.dirac_apply_of_notMem 1
                (show (1 : Fin 4) ∉ ({0} : Set (Fin 4)) by decide),
              BoundedCharge.dirac_apply_of_notMem 3
                (show (3 : Fin 4) ∉ ({0} : Set (Fin 4)) by decide)]
            norm_num
          have h1 : 0 ≤ μ₁ {(0 : Fin 4)} :=
            (isFinitelyAdditiveProbCharge_iff.1 hμ₁_fa).1 _ MeasurableSet.of_discrete
          simp [P_low, h2, min_eq_right h1]
        exact le_antisymm
          ((hcoh.mono MeasurableSet.of_discrete MeasurableSet.of_discrete hsub).trans_eq hP0)
          (hcoh.mem_Icc MeasurableSet.of_discrete).1
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
      setIntegral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
      Measure.real_def, inter_eq_right.2 Ioc_subset_Ioi_self, Real.volume_Ioc]
    norm_num
  refine ⟨P_low, f, hcoh, hf_nn, ?_⟩
  linarith

/-- **Discrepancy 5 counterexample (vacuous endpoint `\epsilon = 1` in Theorem 9)**: at
`\epsilon = 1`, `\underline{P} = (1 - 1) P \equiv 0` and
`\underline{Q} = (1 - 1) Q \equiv 0`, so on `Bool` with `P = \delta_{\mathrm{false}}` and
`Q = \delta_{\mathrm{true}}`, `id` solves LPM (`IsLPMOptimalMap`) even though `id` does not push
`P` forward to `Q` (`\neg \mathrm{IsMongeMinimizer}`), showing sharpness of `\epsilon < 1`. -/
theorem erratum_eps_eq_one_monge_counterexample :
    let P : Measure Bool := Measure.dirac false
    let Q : Measure Bool := Measure.dirac true
    let c : Bool × Bool → ℝ := fun _ ↦ 0
    IsLPMOptimalMap c (epsContamScaledLowerProb P 1) (epsContamScaledLowerProb Q 1) id ∧
      ¬ TauCeti.IsMongeMinimizer (fun z ↦ ENNReal.ofReal (c z)) P Q id := by
  intro P Q c
  refine ⟨?_, ?_⟩
  · rw [isLPMOptimalMap_iff, isLowerProbTransportMap_iff]
    refine ⟨⟨measurable_id, fun B _ ↦ by
        simp [pushforwardLowerProb_apply, epsContamScaledLowerProb_def]⟩,
      fun S _ ↦ ?_⟩
    have h0 : lpmMapECost c (epsContamScaledLowerProb P 1) id = 0 := by
      rw [lpmMapECost_epsContam_eq P le_rfl (measurable_of_finite c) (fun _ ↦ le_rfl)
        measurable_id]
      simp
    rw [h0]
    exact zero_le
  · intro hmin
    have hmap : Measure.map id P = Q := (TauCeti.isMongeMinimizer_iff.1 hmin).1.map_eq
    rw [Measure.map_id] at hmap
    have hval := congrArg (fun μ : Measure Bool ↦ μ {false}) hmap
    simp [P, Q] at hval

/-- **Discrepancy 6 counterexample (unbounded signed Borel measurable function in Proposition 4)**:
on `ℝ`, the symmetric heavy-tailed probability measure
`P = \sum_{n \ge 0} \frac{1}{2} 2^{-(n+1)} (\delta_{2^{n+1}} + \delta_{-2^{n+1}})` induces a
coherent lower probability `\underline{P} = P` (`\epsilon = 0`), yet for the Borel measurable
function `f = id`, both positive and negative improper level-set integrals in Definition 3 equal
`\top` (`\neg \mathrm{ChoquetIntegralExists}`). -/
theorem erratum_prop4_unbounded_measurable_not_choquetIntegralExists :
    ∃ (P_low : Set ℝ → ℝ),
      IsCoherentLowerProb P_low ∧ Measurable (id : ℝ → ℝ) ∧
        posChoquetLIntegral P_low id = ⊤ ∧
        negChoquetLIntegral P_low id = ⊤ ∧
        ¬ ChoquetIntegralExists P_low id := by
  let w : ℕ → ℝ := fun n ↦ (2 : ℝ)⁻¹ ^ (n + 2)
  have hw_nn : ∀ n, 0 ≤ w n := fun n ↦ pow_nonneg (by norm_num) _
  have hw_sum : HasSum (fun n ↦ 2 * w n) 1 := by
    have hgeom := hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)
    have hmul := hgeom.mul_left (2 : ℝ)⁻¹
    convert hmul using 1
    · ext n
      simp only [w, pow_succ]
      ring
    · norm_num
  let P : Measure ℝ := Measure.sum fun n : ℕ ↦
    ENNReal.ofReal (w n) • Measure.dirac ((2 : ℝ) ^ (n + 1)) +
      ENNReal.ofReal (w n) • Measure.dirac (-((2 : ℝ) ^ (n + 1)))
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, Measure.sum_apply _ MeasurableSet.univ, add_apply, smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    have h2 : ∀ n, ENNReal.ofReal (w n) + ENNReal.ofReal (w n) = ENNReal.ofReal (2 * w n) :=
      fun n ↦ by rw [← two_mul, ← ENNReal.ofReal_ofNat, ENNReal.ofReal_mul zero_le_two]
    simp_rw [h2]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg zero_le_two (hw_nn n))
      hw_sum.summable, hw_sum.tsum_eq, ENNReal.ofReal_one]⟩
  let P_low : Set ℝ → ℝ := epsContamScaledLowerProb P 0
  have hcoh : IsCoherentLowerProb P_low := by
    have h0 : P_low = epsContamLowerEnvelope P 0 := by
      ext A
      by_cases hAu : A = Set.univ
      · subst hAu; simp [P_low, epsContamScaledLowerProb_def]
      · rw [epsContamLowerEnvelope_of_ne_univ P 0 hAu]
        simp [P_low, epsContamScaledLowerProb_def]
    rw [h0]
    exact isCoherentLowerProb_epsContamLowerEnvelope P le_rfl zero_le_one
  have hpos_top : posChoquetLIntegral P_low id = ⊤ := by
    have heq : posChoquetLIntegral P_low id =
        lpmMapECost (fun z : ℝ × ℝ ↦ max 0 z.2) P_low id := by
      rw [posChoquetLIntegral_def, lpmMapECost_def]
    rw [heq, lpmMapECost_epsContam_eq P zero_le_one
      (measurable_const.max measurable_snd) (fun _ ↦ le_max_left _ _) measurable_id,
      sub_zero, ENNReal.ofReal_one, one_mul, TauCeti.transportMapCost_def]
    dsimp only [id]
    have hmeas_g : Measurable (fun x : ℝ ↦ ENNReal.ofReal (max 0 x)) := by fun_prop
    simp only [P, lintegral_sum_measure, lintegral_add_measure, lintegral_smul_measure,
      smul_eq_mul]
    have hterm : ∀ n : ℕ,
        ENNReal.ofReal (w n) *
            ∫⁻ x, ENNReal.ofReal (max 0 x) ∂Measure.dirac ((2 : ℝ) ^ (n + 1)) +
          ENNReal.ofReal (w n) *
            ∫⁻ x, ENNReal.ofReal (max 0 x) ∂Measure.dirac (-((2 : ℝ) ^ (n + 1))) =
        ENNReal.ofReal (1 / 2) := by
      intro n
      rw [lintegral_dirac' _ hmeas_g, lintegral_dirac' _ hmeas_g]
      have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := pow_nonneg zero_le_two _
      rw [max_eq_right hp, max_eq_left (neg_nonpos.2 hp), ENNReal.ofReal_zero, mul_zero,
        add_zero, ← ENNReal.ofReal_mul (hw_nn n)]
      congr 1
      calc w n * (2 : ℝ) ^ (n + 1)
          = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (n + 1) * (2 : ℝ) ^ (n + 1)) := by
              dsimp only [w]; rw [pow_succ', mul_assoc]
        _ = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * 2) ^ (n + 1) := by rw [← mul_pow]
        _ = 1 / 2 := by norm_num
    rw [tsum_congr hterm]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)
  have hneg_top : negChoquetLIntegral P_low id = ⊤ := by
    rw [negChoquetLIntegral_def]
    dsimp only [id]
    have hmono : ∀ A B, MeasurableSet A → MeasurableSet B → A ⊆ B → P_low A ≤ P_low B :=
      fun _ _ _ _ hAB ↦ epsContamScaledLowerProb_mono P zero_le_one hAB
    have hcongr :
        EqOn (fun t : ℝ ↦
          ENNReal.ofReal
            (innerLowerProb P_low Set.univ - innerLowerProb P_low ({z : ℝ | t ≤ max 0 (-z)}ᶜ)))
          (fun t : ℝ ↦ P {z : ℝ | t ≤ max 0 (-z)}) (Ioi (0 : ℝ)) := by
      intro t _
      dsimp only
      have hset_meas : MeasurableSet {z : ℝ | t ≤ max 0 (-z)} :=
        (measurable_const.max measurable_neg) measurableSet_Ici
      rw [innerLowerProb_eq_of_measurable hmono MeasurableSet.univ,
        innerLowerProb_eq_of_measurable hmono hset_meas.compl]
      simp only [P_low, epsContamScaledLowerProb_def, sub_zero, one_mul, probReal_univ,
        measureReal_compl hset_meas, sub_sub_cancel]
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr,
      ← lintegral_eq_lintegral_meas_le P (Eventually.of_forall fun z ↦ le_max_left 0 (-z))
        (measurable_const.max measurable_neg).aemeasurable]
    have hmeas_g : Measurable (fun x : ℝ ↦ ENNReal.ofReal (max 0 (-x))) := by fun_prop
    simp only [P, lintegral_sum_measure, lintegral_add_measure, lintegral_smul_measure,
      smul_eq_mul]
    have hterm : ∀ n : ℕ,
        ENNReal.ofReal (w n) *
            ∫⁻ x, ENNReal.ofReal (max 0 (-x)) ∂Measure.dirac ((2 : ℝ) ^ (n + 1)) +
          ENNReal.ofReal (w n) *
            ∫⁻ x, ENNReal.ofReal (max 0 (-x)) ∂Measure.dirac (-((2 : ℝ) ^ (n + 1))) =
        ENNReal.ofReal (1 / 2) := by
      intro n
      rw [lintegral_dirac' _ hmeas_g, lintegral_dirac' _ hmeas_g]
      have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (n + 1) := pow_nonneg zero_le_two _
      rw [neg_neg, max_eq_left (neg_nonpos.2 hp), max_eq_right hp, ENNReal.ofReal_zero, mul_zero,
        zero_add, ← ENNReal.ofReal_mul (hw_nn n)]
      congr 1
      calc w n * (2 : ℝ) ^ (n + 1)
          = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ (n + 1) * (2 : ℝ) ^ (n + 1)) := by
              dsimp only [w]; rw [pow_succ', mul_assoc]
        _ = (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ * 2) ^ (n + 1) := by rw [← mul_pow]
        _ = 1 / 2 := by norm_num
    rw [tsum_congr hterm]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num)
  refine ⟨P_low, hcoh, measurable_id, hpos_top, hneg_top, ?_⟩
  rw [choquetIntegralExists_iff]
  rintro (h | h)
  · exact h hpos_top
  · exact h hneg_top

end

end Papers.arxiv_2410_03267
