module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinran Liu, Yikun Bai, Rocío Díaz Martín,
   Kaiwen Shi, Ashkan Shahbazi, Bennett A. Landman, Catie Chang, Soheil Kolouri, "Linear
   Spherical Sliced Optimal Transport: A Fast Metric for Comparing Spherical Data",
   arXiv:2411.06055 (v1), https://arxiv.org/abs/2411.06055. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2411_06055.CircularCot
public import Papers.arxiv_2411_06055.CircularMetric
public import Papers.arxiv_2411_06055.RadonMeasures
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Monotone
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Metric and Pseudo-Metric Properties of LSSOT and SSW on the Sphere

This module formalizes Section 3.1 (`thm: metric LSSOT`, `L299–311`) and Appendix D
(`thm: pseudo metric`, `thm: SSW metric`, `L1331–1393`) of Xinran Liu, Yikun Bai, Rocío Díaz
Martín, Kaiwen Shi, Ashkan Shahbazi, Bennett A. Landman, Catie Chang, and Soheil Kolouri,
*"Linear Spherical Sliced Optimal Transport: A Fast Metric for Comparing Spherical Data"*
(`arXiv:2411.06055v1`), proved under standard Lean axioms:

1. **Joint Measurability and `L^p` Membership**: Borel measurability of the slice CDF,
   jointly measurable slice quantiles, circular mean, `lcot2`, and `cotDist p` along
   `U ↦ slicePushforward U ν`, together with the `1 / 2` diameter bound for `cotDist p` (`1 ≤ p`)
   and `L²` / `L^p` membership against `stiefelUniformMeasure d hd`.
2. **Pseudo-Metric Structure on `𝒫(𝕊^{d-1})`** (`Proposition D.1`): Nonnegativity, reflexivity,
   symmetry, `1 / 2` diameter bound, and Minkowski triangle inequalities in `L²(V₂(ℝᵈ), σ)` and
   `L^p(V₂(ℝᵈ), σ)` for `lssot2` and `ssw p`, packaged as `LSSOTPseudoSpace` and
   `SSWPseudoSpace`.
3. **Metric Structure on Continuous Spherical Probability Densities** (`Theorem 3.3`,
   `Theorem D.2`, `Theorem D.3`): Identity of indiscernibles for `lssot2` and `ssw p` (`1 ≤ p`)
   on probability measures admitting a continuous density wrt `volume.toSphere`, proved via
   disintegration of `radonMeasure` and injectivity of the coarea-weighted spherical Radon
   transform, packaged as `ContinuousSphereProbDensity`, `LSSOTMetricSpace`, and
   `SSWMetricSpace`, with explicit non-vacuity on `𝕊²`.

## Formalization notes

In Appendix D (`arXiv:2411.06055v1`, lines `1356–1358`), the displayed Minkowski derivation of
the triangle inequality for `LSSOT_2` omits the exponent `^ 2` on `LCOT_2(P^U_# ν_i, P^U_# ν_j)`
inside the integrals. For `d = 2` and Dirac masses at `(1, 0)` and `(0, 1)`, `LSSOT_2 = 1 / 4`
whereas `√(∫ LCOT_2 dσ) = 1 / 2 ≠ 1 / 4` (`exists_lssot2_ne_sqrt_integral_lcot2`).
-/

public section

namespace Papers.arxiv_2411_06055

open MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace ENNReal Topology

local notation "EFin " d:arg => EuclideanSpace ℝ (Fin d)
local notation "SFin " d:arg => Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1
local notation "σFin " d:arg => (Measure.toSphere (volume : Measure (EuclideanSpace ℝ (Fin d))))

/-! ## 1. Joint Measurability and `L^p` Membership of Slice Quantities -/

private lemma nonempty_lt_circularCdf_slice
    (ν : Measure (SFin 2)) (u : ℝ) : {x : ℝ | u < circularCdf ν x}.Nonempty := by
  refine ⟨((⌊u⌋ + 1 : ℤ) : ℝ), ?_⟩
  change u < circularCdf ν ((⌊u⌋ + 1 : ℤ) : ℝ)
  have hval : circularCdf ν ((⌊u⌋ + 1 : ℤ) : ℝ) = ((⌊u⌋ + 1 : ℤ) : ℝ) := by
    simpa using circularCdf_add_int ν 0 (⌊u⌋ + 1)
  rw [hval]; push_cast; exact Int.lt_floor_add_one u

private lemma bddBelow_lt_circularCdf_slice
    (ν : Measure (SFin 2)) [IsProbabilityMeasure ν] (u : ℝ) :
    BddBelow {x : ℝ | u < circularCdf ν x} := by
  refine ⟨(⌊u⌋ : ℝ), fun x hx ↦ ?_⟩
  change u < circularCdf ν x at hx
  by_contra hlt; push Not at hlt
  have hle : circularCdf ν x ≤ (⌊u⌋ : ℝ) :=
    (monotone_circularCdf ν hlt.le).trans_eq (by simpa using circularCdf_add_int ν 0 ⌊u⌋)
  linarith [Int.floor_le u]

/-- For every `r : ℝ`, the slice CDF `U ↦ circularCdf (slicePushforward U ν) r` is measurable on
`V₂(ℝᵈ)`. -/
theorem measurable_circularCdf_slicePushforward {d : ℕ}
    (ν : Measure (SFin d)) [IsFiniteMeasure ν] (r : ℝ) :
    Measurable fun U : TauCeti.stiefel (EFin d) 2 ↦ circularCdf (slicePushforward U ν) r := by
  have heq : (fun U : TauCeti.stiefel (EFin d) 2 ↦ circularCdf (slicePushforward U ν) r) =
      fun U ↦ (sliceKernel d ν U (angleParam ⁻¹' Set.Ico 0 (Int.fract r))).toReal +
        (⌊r⌋ : ℝ) := by
    funext U
    rw [circularCdf_apply, angleMeasure_def, Measure.real_def,
      Measure.map_apply measurable_angleParam measurableSet_Ico, sliceKernel_apply]
  rw [heq]
  have hm : Measurable fun U : TauCeti.stiefel (EFin d) 2 ↦
      sliceKernel d ν U (angleParam ⁻¹' Set.Ico 0 (Int.fract r)) :=
    (sliceKernel d ν).measurable_coe (measurableSet_Ico.preimage measurable_angleParam)
  exact hm.ennreal_toReal.add measurable_const

/-- Joint Borel measurability of `(U, u) ↦ circularQuantile (slicePushforward U ν) u` on
`V₂(ℝᵈ) × ℝ` for any probability measure `ν` on `𝕊^{d-1}`. -/
theorem measurable_uncurry_circularQuantile_slicePushforward {d : ℕ}
    (ν : Measure (SFin d)) [IsProbabilityMeasure ν] :
    Measurable fun p : TauCeti.stiefel (EFin d) 2 × ℝ ↦
      circularQuantile (slicePushforward p.1 ν) p.2 := by
  refine measurable_of_Iio fun y ↦ ?_
  have hset : (fun p : TauCeti.stiefel (EFin d) 2 × ℝ ↦
        circularQuantile (slicePushforward p.1 ν) p.2) ⁻¹' Set.Iio y =
      ⋃ (q : ℚ) (_ : (q : ℝ) < y),
        {p : TauCeti.stiefel (EFin d) 2 × ℝ |
          p.2 < circularCdf (slicePushforward p.1 ν) q} := by
    ext p
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · intro hlt
      rw [circularQuantile_apply] at hlt
      obtain ⟨x, hx, hxy⟩ := exists_lt_of_csInf_lt
        (nonempty_lt_circularCdf_slice (slicePushforward p.1 ν) p.2) hlt
      obtain ⟨q, hxq, hqy⟩ := exists_rat_btwn hxy
      refine ⟨q, hqy, lt_of_lt_of_le hx (monotone_circularCdf _ hxq.le)⟩
    · rintro ⟨q, hqy, hq⟩
      rw [circularQuantile_apply]
      have hle := csInf_le (bddBelow_lt_circularCdf_slice (slicePushforward p.1 ν) p.2) hq
      exact hle.trans_lt hqy
  rw [hset]
  refine MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ ?_
  exact measurableSet_lt measurable_snd
    ((measurable_circularCdf_slicePushforward ν q).comp measurable_fst)

/-- Borel measurability of `U ↦ circularMean (slicePushforward U ν)` on `V₂(ℝᵈ)`. -/
theorem measurable_circularMean_slicePushforward {d : ℕ}
    (ν : Measure (SFin d)) [IsFiniteMeasure ν] :
    Measurable fun U : TauCeti.stiefel (EFin d) 2 ↦ circularMean (slicePushforward U ν) := by
  have heq : (fun U : TauCeti.stiefel (EFin d) 2 ↦ circularMean (slicePushforward U ν)) =
      fun U ↦ ∫ s : SFin d, angleParam (sliceCoordProj U s) ∂ν := by
    funext U
    rw [circularMean_def, angleMeasure_def, slicePushforward_def,
      Measure.map_map measurable_angleParam (measurable_sliceCoordProj U)]
    exact integral_map (measurable_angleParam.comp (measurable_sliceCoordProj U)).aemeasurable
      measurable_id.aestronglyMeasurable
  rw [heq]
  have hm : StronglyMeasurable fun p : TauCeti.stiefel (EFin d) 2 × SFin d ↦
      angleParam (sliceCoordProj p.1 p.2) :=
    (measurable_angleParam.comp measurable_uncurry_sliceCoordProj).stronglyMeasurable
  exact hm.integral_prod_right.measurable

/-- Borel measurability of `U ↦ lcot2 (slicePushforward U ν₁) (slicePushforward U ν₂)` on
`V₂(ℝᵈ)`. -/
theorem measurable_lcot2_slicePushforward {d : ℕ}
    (ν₁ ν₂ : Measure (SFin d)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    Measurable fun U : TauCeti.stiefel (EFin d) 2 ↦
      lcot2 (slicePushforward U ν₁) (slicePushforward U ν₂) := by
  have hmk : Measurable ((↑) : ℝ → UnitAddCircle) :=
    (AddCircle.continuous_mk' (1 : ℝ)).measurable
  have hemb : ∀ ν : Measure (SFin d), [IsProbabilityMeasure ν] →
      Measurable fun p : TauCeti.stiefel (EFin d) 2 × ℝ ↦
        lcotEmbedding (slicePushforward p.1 ν) p.2 := fun ν _ ↦ by
    have heq : (fun p : TauCeti.stiefel (EFin d) 2 × ℝ ↦
          lcotEmbedding (slicePushforward p.1 ν) p.2) =
        fun p ↦ circularQuantile (slicePushforward p.1 ν)
          (p.2 - circularMean (slicePushforward p.1 ν) + 1 / 2) - p.2 := by
      funext p; rw [lcotEmbedding_apply]
    rw [heq]
    have harg : Measurable fun p : TauCeti.stiefel (EFin d) 2 × ℝ ↦
        p.2 - circularMean (slicePushforward p.1 ν) + 1 / 2 :=
      (measurable_snd.sub
        ((measurable_circularMean_slicePushforward ν).comp measurable_fst)).add measurable_const
    exact ((measurable_uncurry_circularQuantile_slicePushforward ν).comp
      (measurable_fst.prodMk harg)).sub measurable_snd
  have hm_joint : StronglyMeasurable fun p : TauCeti.stiefel (EFin d) 2 × ℝ ↦
      dist (lcotEmbedding (slicePushforward p.1 ν₁) p.2 : UnitAddCircle)
        (lcotEmbedding (slicePushforward p.1 ν₂) p.2 : UnitAddCircle) ^ 2 :=
    (((hmk.comp (hemb ν₁)).dist (hmk.comp (hemb ν₂))).pow_const 2).stronglyMeasurable
  have _ : SFinite (Measure.restrict (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1)) := by
    have _ : IsFiniteMeasure (Measure.restrict (volume : Measure ℝ) (Set.Ioo (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    infer_instance
  have hint_m : Measurable fun U : TauCeti.stiefel (EFin d) 2 ↦
      ∫ t in Set.Ioo (0 : ℝ) 1,
        dist (lcotEmbedding (slicePushforward U ν₁) t : UnitAddCircle)
          (lcotEmbedding (slicePushforward U ν₂) t : UnitAddCircle) ^ 2 :=
    hm_joint.integral_prod_right.measurable
  have heq_lcot : (fun U ↦ lcot2 (slicePushforward U ν₁) (slicePushforward U ν₂)) =
      fun U ↦ Real.sqrt (∫ t in Set.Ioo (0 : ℝ) 1,
        dist (lcotEmbedding (slicePushforward U ν₁) t : UnitAddCircle)
          (lcotEmbedding (slicePushforward U ν₂) t : UnitAddCircle) ^ 2) := by
    funext U; rw [lcot2_def]
  rw [heq_lcot]
  exact Real.continuous_sqrt.measurable.comp hint_m

/-- The slice `lcot2` discrepancy lies in `L²(V₂(ℝᵈ), σ)` (`2 ≤ d`). -/
theorem memLp_lcot2_slicePushforward {d : ℕ} (hd : 2 ≤ d)
    (ν₁ ν₂ : Measure (SFin d)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    MemLp (fun U ↦ lcot2 (slicePushforward U ν₁) (slicePushforward U ν₂))
      2 (stiefelUniformMeasure d hd) := by
  refine MemLp.of_bound (measurable_lcot2_slicePushforward ν₁ ν₂).aestronglyMeasurable
    (1 / 2) (Filter.Eventually.of_forall fun U ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (lcot2_nonneg _ _)]
  exact lcot2_le_half _ _

/-- The slice `lcot2` discrepancy is `stiefelUniformMeasure`-integrable (`2 ≤ d`). -/
theorem integrable_lcot2_slicePushforward {d : ℕ} (hd : 2 ≤ d)
    (ν₁ ν₂ : Measure (SFin d)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    Integrable (fun U ↦ lcot2 (slicePushforward U ν₁) (slicePushforward U ν₂))
      (stiefelUniformMeasure d hd) :=
  (memLp_lcot2_slicePushforward hd ν₁ ν₂).integrable (by norm_num)

private lemma dist_unitAddCircle_le_half' (x y : UnitAddCircle) : dist x y ≤ 1 / 2 := by
  rw [dist_eq_norm]
  simpa using AddCircle.norm_le_half_period (1 : ℝ) (x := x - y) one_ne_zero

/-- Diameter bound `cotDist p μ ν ≤ 1 / 2` for `1 ≤ p` and circular probability measures. -/
theorem cotDist_le_half {p : ℝ} (hp : 1 ≤ p)
    (μ ν : Measure (SFin 2)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    cotDist p μ ν ≤ 1 / 2 := by
  have hp0 : 0 < p := by linarith
  let f : SFin 2 × SFin 2 → ℝ := fun q ↦
    |dist (unitCircleHomeomorph.symm q.1) (unitCircleHomeomorph.symm q.2)| ^ p
  have hf_cont : Continuous f :=
    ((unitCircleHomeomorph.symm.continuous.comp continuous_fst).dist
      (unitCircleHomeomorph.symm.continuous.comp continuous_snd)).abs.rpow_const
        fun _ ↦ Or.inr hp0.le
  have hf_int : Integrable f (μ.prod ν) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hprod : ∫ q : SFin 2 × SFin 2, f q ∂(μ.prod ν) ≤ (1 / 2 : ℝ) ^ p := by
    calc ∫ q : SFin 2 × SFin 2, f q ∂(μ.prod ν)
      _ ≤ ∫ _ : SFin 2 × SFin 2, (1 / 2 : ℝ) ^ p ∂(μ.prod ν) := by
        refine integral_mono hf_int (integrable_const _) fun q ↦ ?_
        dsimp [f]
        refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp0.le
        rw [abs_of_nonneg dist_nonneg]
        exact dist_unitAddCircle_le_half' _ _
      _ = (1 / 2 : ℝ) ^ p := by rw [integral_const, probReal_univ, one_smul]
  have hbdd : BddBelow ((fun γ : Measure (SFin 2 × SFin 2) ↦
        ∫ q, |dist (unitCircleHomeomorph.symm q.1) (unitCircleHomeomorph.symm q.2)| ^ p ∂γ) ''
      {γ | TauCeti.IsCoupling γ μ ν}) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨γ, _, rfl⟩
    exact integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hrpow : cotDist p μ ν ^ p ≤ (1 / 2 : ℝ) ^ p := by
    rw [cotDist_rpow_eq_cotCouplingCost hp μ ν, cotCouplingCost_def]
    exact (csInf_le hbdd ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν, rfl⟩).trans hprod
  exact (Real.rpow_le_rpow_iff (cotDist_nonneg p μ ν) (by norm_num) hp0).mp hrpow

/-- Continuity of `α ↦ ∫ x ∈ (0, 1), |F_μ⁻¹(x) - F_ν⁻¹(x - α)| ^ p dx` for `1 ≤ p`. -/
theorem continuous_cotShiftCost_integrand {p : ℝ} (hp : 1 ≤ p)
    (μ ν : Measure (SFin 2)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Continuous fun α : ℝ ↦
      ∫ x in Set.Ioo (0 : ℝ) 1, |circularQuantile μ x - circularQuantile ν (x - α)| ^ p := by
  have hp0 : 0 < p := by linarith
  let μI : Measure ℝ := Measure.restrict volume (Set.Ioo (0 : ℝ) 1)
  have _ : IsFiniteMeasure μI := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
  let F : ℝ → ℝ → ℝ := fun α x ↦ |circularQuantile μ x - circularQuantile ν (x - α)| ^ p
  rw [continuous_iff_continuousAt]
  intro α₀
  have hF_meas : ∀ α : ℝ, AEStronglyMeasurable (F α) μI := fun α ↦
    ((continuous_abs.measurable.comp ((measurable_circularQuantile μ).sub
      ((measurable_circularQuantile ν).comp (measurable_id.sub measurable_const)))).pow_const
        p).aestronglyMeasurable
  have h_bound : ∀ᶠ α in 𝓝 α₀, ∀ᵐ x ∂μI, ‖F α x‖ ≤ (|α₀| + 4) ^ p := by
    filter_upwards [Metric.ball_mem_nhds α₀ zero_lt_one] with α hα
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    obtain ⟨hμ_lo, hμ_hi⟩ := floor_le_circularQuantile_and_le_floor_add_one μ x
    rw [Int.floor_eq_zero_iff.mpr ⟨hx.1.le, hx.2⟩] at hμ_lo hμ_hi
    norm_num at hμ_lo hμ_hi
    obtain ⟨hν_lo, hν_hi⟩ := floor_le_circularQuantile_and_le_floor_add_one ν (x - α)
    have hfl := Int.floor_le (x - α)
    have hfl1 := Int.lt_floor_add_one (x - α)
    have hα_abs : |α| ≤ |α₀| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hα
      linarith [abs_sub_abs_le_abs_sub α α₀]
    have hdiff : |circularQuantile μ x - circularQuantile ν (x - α)| ≤ |α₀| + 4 := by
      rw [abs_le] at hα_abs ⊢
      constructor <;> linarith [hx.1, hx.2, hμ_lo, hμ_hi, hν_lo, hν_hi, hfl, hfl1, hα_abs.1,
        hα_abs.2]
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) hdiff hp0.le
  have h_cont : ∀ᵐ x ∂μI, ContinuousAt (fun α ↦ F α x) α₀ := by
    let D : Set ℝ := {t : ℝ | ¬ ContinuousAt (circularQuantile ν) t}
    have hD_cnt : D.Countable := (monotone_circularQuantile ν).countable_not_continuousAt
    let D' : Set ℝ := (fun x : ℝ ↦ x - α₀) ⁻¹' D
    have hD'_cnt : D'.Countable := hD_cnt.preimage fun _ _ h ↦ by linarith
    have hD'_zero : μI D' = 0 :=
      nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq (hD'_cnt.measure_zero _))
    filter_upwards [compl_mem_ae_iff.mpr hD'_zero] with x hx
    have hcx : ContinuousAt (circularQuantile ν) (x - α₀) := by_contra fun h ↦ hx h
    have hsub : ContinuousAt (fun α : ℝ ↦ circularQuantile ν (x - α)) α₀ :=
      hcx.comp (continuousAt_const.sub continuousAt_id)
    exact ((continuousAt_const.sub hsub).abs).rpow_const (Or.inr hp0.le)
  exact continuousAt_of_dominated (Filter.Eventually.of_forall hF_meas) h_bound
    (integrable_const _) h_cont

/-- Rational-infimum representation of `ENNReal.ofReal (cotDist p μ ν ^ p)` for `1 ≤ p`. -/
theorem cotDist_rpow_eq_iInf_rat {p : ℝ} (hp : 1 ≤ p)
    (μ ν : Measure (SFin 2)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ENNReal.ofReal (cotDist p μ ν ^ p) =
      ⨅ q : ℚ, ENNReal.ofReal
        (∫ x in Set.Ioo (0 : ℝ) 1, |circularQuantile μ x - circularQuantile ν (x - q)| ^ p) := by
  let g : ℝ → ℝ := fun α ↦
    ∫ x in Set.Ioo (0 : ℝ) 1, |circularQuantile μ x - circularQuantile ν (x - α)| ^ p
  have hg_nn : ∀ α, 0 ≤ g α := fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hcot : cotDist p μ ν ^ p = sInf (Set.range g) := by
    rw [cotDist_rpow_eq_cotShiftCost hp μ ν, cotShiftCost_def]
    simp_rw [abs_abs]
    rfl
  rw [hcot]
  refine le_antisymm (le_iInf fun q ↦ ENNReal.ofReal_le_ofReal ?_) ?_
  · exact csInf_le ⟨0, by rintro _ ⟨α, rfl⟩; exact hg_nn α⟩ ⟨(q : ℝ), rfl⟩
  · set R : ℝ≥0∞ := ⨅ q : ℚ, ENNReal.ofReal (g q)
    have hR_ne_top : R ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf_le _ (0 : ℚ))
    have hR_le : ∀ α : ℝ, R.toReal ≤ g α := fun α ↦ by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
        ((continuous_cotShiftCost_integrand hp μ ν).continuousAt (x := α)) ε hε
      obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (sub_lt_self α hδ_pos)
      have hdist : dist (q : ℝ) α < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hq_hi)]; linarith
      have hgq : g q < g α + ε := by
        linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hδ hdist)).2]
      have hRq : R.toReal ≤ g q := by
        simpa [ENNReal.toReal_ofReal (hg_nn q)] using
          ENNReal.toReal_mono ENNReal.ofReal_ne_top (iInf_le (fun q : ℚ ↦ ENNReal.ofReal (g q)) q)
      exact hRq.trans hgq.le
    rw [← ENNReal.ofReal_toReal hR_ne_top]
    exact ENNReal.ofReal_le_ofReal (le_csInf (Set.range_nonempty g) fun _ ⟨α, hα⟩ ↦ hα ▸ hR_le α)

/-- Borel measurability of `U ↦ cotDist p (slicePushforward U μ) (slicePushforward U ν)` for
`1 ≤ p`. -/
theorem measurable_cotDist_slicePushforward {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    (μ ν : Measure (SFin d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Measurable fun U : TauCeti.stiefel (EFin d) 2 ↦
      cotDist p (slicePushforward U μ) (slicePushforward U ν) := by
  have hp0 : 0 < p := by linarith
  let μI : Measure ℝ := Measure.restrict volume (Set.Ioo (0 : ℝ) 1)
  have _ : SFinite μI := by
    have _ : IsFiniteMeasure μI := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    infer_instance
  have hrat_m : ∀ q : ℚ, Measurable fun U : TauCeti.stiefel (EFin d) 2 ↦
      ∫ x in Set.Ioo (0 : ℝ) 1,
        |circularQuantile (slicePushforward U μ) x -
          circularQuantile (slicePushforward U ν) (x - q)| ^ p := fun q ↦ by
    have hm1 := measurable_uncurry_circularQuantile_slicePushforward μ
    have hm2 := (measurable_uncurry_circularQuantile_slicePushforward ν).comp
      (measurable_fst.prodMk (measurable_snd.sub (measurable_const (a := (q : ℝ)))))
    have hm_joint : StronglyMeasurable fun r : TauCeti.stiefel (EFin d) 2 × ℝ ↦
        |circularQuantile (slicePushforward r.1 μ) r.2 -
          circularQuantile (slicePushforward r.1 ν) (r.2 - q)| ^ p :=
      ((continuous_abs.measurable.comp (hm1.sub hm2)).pow_const p).stronglyMeasurable
    exact hm_joint.integral_prod_right.measurable
  have hofReal_m : Measurable fun U : TauCeti.stiefel (EFin d) 2 ↦
      ENNReal.ofReal (cotDist p (slicePushforward U μ) (slicePushforward U ν) ^ p) := by
    have heq : (fun U : TauCeti.stiefel (EFin d) 2 ↦
          ENNReal.ofReal (cotDist p (slicePushforward U μ) (slicePushforward U ν) ^ p)) =
        fun U ↦ ⨅ q : ℚ, ENNReal.ofReal (∫ x in Set.Ioo (0 : ℝ) 1,
          |circularQuantile (slicePushforward U μ) x -
            circularQuantile (slicePushforward U ν) (x - q)| ^ p) := by
      funext U; exact cotDist_rpow_eq_iInf_rat hp _ _
    rw [heq]
    exact Measurable.iInf fun q ↦ ENNReal.measurable_ofReal.comp (hrat_m q)
  have hrpow_m : Measurable fun U : TauCeti.stiefel (EFin d) 2 ↦
      cotDist p (slicePushforward U μ) (slicePushforward U ν) ^ p := by
    have heq : (fun U : TauCeti.stiefel (EFin d) 2 ↦
          cotDist p (slicePushforward U μ) (slicePushforward U ν) ^ p) =
        fun U ↦ (ENNReal.ofReal
          (cotDist p (slicePushforward U μ) (slicePushforward U ν) ^ p)).toReal := by
      funext U
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (cotDist_nonneg _ _ _) _)]
    rw [heq]; exact hofReal_m.ennreal_toReal
  have heq : (fun U : TauCeti.stiefel (EFin d) 2 ↦
        cotDist p (slicePushforward U μ) (slicePushforward U ν)) =
      fun U ↦ (cotDist p (slicePushforward U μ) (slicePushforward U ν) ^ p) ^ (1 / p) := by
    funext U
    rw [← Real.rpow_mul (cotDist_nonneg _ _ _), mul_one_div_cancel hp0.ne', Real.rpow_one]
  rw [heq]
  exact hrpow_m.pow_const (1 / p)

/-- The slice `cotDist p` discrepancy lies in `L^p(V₂(ℝᵈ), σ)` (`2 ≤ d`, `1 ≤ p`). -/
theorem memLp_cotDist_slicePushforward {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p)
    (μ ν : Measure (SFin d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    MemLp (fun U ↦ cotDist p (slicePushforward U μ) (slicePushforward U ν))
      (ENNReal.ofReal p) (stiefelUniformMeasure d hd) := by
  refine MemLp.of_bound (measurable_cotDist_slicePushforward hp μ ν).aestronglyMeasurable
    (1 / 2) (Filter.Eventually.of_forall fun U ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (cotDist_nonneg _ _ _)]
  exact cotDist_le_half hp _ _

/-- The slice `cotDist p ^ p` integrand is `stiefelUniformMeasure`-integrable (`2 ≤ d`, `1 ≤ p`).
-/
theorem integrable_cotDist_rpow_slicePushforward {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p)
    (μ ν : Measure (SFin d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Integrable (fun U ↦ cotDist p (slicePushforward U μ) (slicePushforward U ν) ^ p)
      (stiefelUniformMeasure d hd) := by
  have hp0 : 0 ≤ p := by linarith
  refine Integrable.of_bound
    ((measurable_cotDist_slicePushforward hp μ ν).pow_const p).aestronglyMeasurable
    ((1 / 2 : ℝ) ^ p) (Filter.Eventually.of_forall fun U ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (cotDist_nonneg _ _ _) _)]
  exact Real.rpow_le_rpow (cotDist_nonneg _ _ _) (cotDist_le_half hp _ _) hp0

/-! ## 2. Pseudo-Metric Structure of `LSSOT₂` and `SSW_p` (`Proposition D.1`) -/

/-- Nonnegativity `0 ≤ lssot2 hd ν₁ ν₂`. -/
theorem lssot2_nonneg {d : ℕ} (hd : 2 ≤ d) (ν₁ ν₂ : Measure (SFin d)) :
    0 ≤ lssot2 hd ν₁ ν₂ := by
  rw [lssot2_def]; exact Real.sqrt_nonneg _

/-- Reflexivity `lssot2 hd ν ν = 0`. -/
@[simp, grind =]
theorem lssot2_self {d : ℕ} (hd : 2 ≤ d) (ν : Measure (SFin d)) :
    lssot2 hd ν ν = 0 := by
  rw [lssot2_def]; simp

/-- Symmetry `lssot2 hd ν₁ ν₂ = lssot2 hd ν₂ ν₁`. -/
theorem lssot2_comm {d : ℕ} (hd : 2 ≤ d) (ν₁ ν₂ : Measure (SFin d)) :
    lssot2 hd ν₁ ν₂ = lssot2 hd ν₂ ν₁ := by
  rw [lssot2_def, lssot2_def]; simp_rw [lcot2_comm]

/-- Diameter bound `lssot2 hd ν₁ ν₂ ≤ 1 / 2` for spherical probability measures (`2 ≤ d`). -/
theorem lssot2_le_half {d : ℕ} (hd : 2 ≤ d) (ν₁ ν₂ : Measure (SFin d))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    lssot2 hd ν₁ ν₂ ≤ 1 / 2 := by
  rw [lssot2_def]
  let f : TauCeti.stiefel (EFin d) 2 → ℝ := fun U ↦
    lcot2 (slicePushforward U ν₁) (slicePushforward U ν₂) ^ 2
  have hf : Integrable f (stiefelUniformMeasure d hd) := by
    simpa [f, Real.norm_eq_abs, abs_of_nonneg (lcot2_nonneg _ _)] using
      (memLp_lcot2_slicePushforward hd ν₁ ν₂).integrable_sq
  have hle : ∀ U, f U ≤ 1 / 4 := fun U ↦ by
    dsimp [f]
    have h1 := lcot2_le_half (slicePushforward U ν₁) (slicePushforward U ν₂)
    have h0 := lcot2_nonneg (slicePushforward U ν₁) (slicePushforward U ν₂)
    nlinarith
  have hint_le : ∫ U, f U ∂stiefelUniformMeasure d hd ≤ 1 / 4 := by
    calc ∫ U, f U ∂stiefelUniformMeasure d hd
      _ ≤ ∫ _ : TauCeti.stiefel (EFin d) 2, (1 / 4 : ℝ) ∂stiefelUniformMeasure d hd :=
        integral_mono hf (integrable_const _) hle
      _ = 1 / 4 := by rw [integral_const, probReal_univ, one_smul]
  calc Real.sqrt (∫ U, f U ∂stiefelUniformMeasure d hd)
    _ ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hint_le
    _ = 1 / 2 := by rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by ring, Real.sqrt_sq (by norm_num)]

private lemma eLpNorm_lcot2_slicePushforward_eq_ofReal {d : ℕ} (hd : 2 ≤ d)
    (ν₁ ν₂ : Measure (SFin d)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    eLpNorm (fun U ↦ lcot2 (slicePushforward U ν₁) (slicePushforward U ν₂))
        2 (stiefelUniformMeasure d hd) =
      ENNReal.ofReal (lssot2 hd ν₁ ν₂) := by
  rw [(memLp_lcot2_slicePushforward hd ν₁ ν₂).eLpNorm_eq_integral_rpow_norm
    two_ne_zero ENNReal.ofNat_ne_top]
  congr 1
  rw [ENNReal.toReal_ofNat, lssot2_def, Real.sqrt_eq_rpow, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (lcot2_nonneg _ _), Real.rpow_two]

/-- Triangle inequality `lssot2 hd ν₁ ν₃ ≤ lssot2 hd ν₁ ν₂ + lssot2 hd ν₂ ν₃` for Borel
probability measures on `𝕊^{d-1}` (`2 ≤ d`), proved via Minkowski's inequality in `L²(V₂(ℝᵈ), σ)`.
-/
theorem lssot2_triangle {d : ℕ} (hd : 2 ≤ d)
    (ν₁ ν₂ ν₃ : Measure (SFin d))
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] [IsProbabilityMeasure ν₃] :
    lssot2 hd ν₁ ν₃ ≤ lssot2 hd ν₁ ν₂ + lssot2 hd ν₂ ν₃ := by
  let σ := stiefelUniformMeasure d hd
  let d₁₂ : TauCeti.stiefel (EFin d) 2 → ℝ := fun U ↦
    lcot2 (slicePushforward U ν₁) (slicePushforward U ν₂)
  let d₂₃ : TauCeti.stiefel (EFin d) 2 → ℝ := fun U ↦
    lcot2 (slicePushforward U ν₂) (slicePushforward U ν₃)
  let d₁₃ : TauCeti.stiefel (EFin d) 2 → ℝ := fun U ↦
    lcot2 (slicePushforward U ν₁) (slicePushforward U ν₃)
  have hmono : eLpNorm d₁₃ 2 σ ≤ eLpNorm (d₁₂ + d₂₃) 2 σ :=
    eLpNorm_mono_real (measurable_lcot2_slicePushforward ν₁ ν₃).aestronglyMeasurable fun U ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (lcot2_nonneg _ _), Pi.add_apply]
      exact lcot2_triangle _ _ _
  have hle := hmono.trans (eLpNorm_add_le (by norm_num))
  rw [eLpNorm_lcot2_slicePushforward_eq_ofReal hd ν₁ ν₃,
    eLpNorm_lcot2_slicePushforward_eq_ofReal hd ν₁ ν₂,
    eLpNorm_lcot2_slicePushforward_eq_ofReal hd ν₂ ν₃,
    ← ENNReal.ofReal_add (lssot2_nonneg hd ν₁ ν₂) (lssot2_nonneg hd ν₂ ν₃),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (lssot2_nonneg hd ν₁ ν₂) (lssot2_nonneg hd ν₂ ν₃))]
    at hle
  exact hle

/-- Nonnegativity `0 ≤ ssw hd p μ ν`. -/
theorem ssw_nonneg {d : ℕ} (hd : 2 ≤ d) (p : ℝ) (μ ν : Measure (SFin d)) :
    0 ≤ ssw hd p μ ν := by
  rw [ssw_def]
  refine Real.rpow_nonneg (integral_nonneg fun U ↦ ?_) _
  rw [cotDist_def]
  exact Real.rpow_nonneg ENNReal.toReal_nonneg p

/-- Reflexivity `ssw hd p μ μ = 0` for `p ≠ 0`. -/
@[simp, grind =]
theorem ssw_self {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : p ≠ 0) (μ : Measure (SFin d)) :
    ssw hd p μ μ = 0 := by
  rw [ssw_def]
  simp_rw [cotDist_self, Real.zero_rpow hp, integral_zero]
  exact Real.zero_rpow (one_div_ne_zero hp)

/-- Symmetry `ssw hd p μ ν = ssw hd p ν μ`. -/
theorem ssw_comm {d : ℕ} (hd : 2 ≤ d) (p : ℝ) (μ ν : Measure (SFin d)) :
    ssw hd p μ ν = ssw hd p ν μ := by
  rw [ssw_def, ssw_def]; simp_rw [cotDist_comm]

/-- Diameter bound `ssw hd p μ ν ≤ 1 / 2` for `1 ≤ p` and spherical probability measures. -/
theorem ssw_le_half {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p)
    (μ ν : Measure (SFin d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    ssw hd p μ ν ≤ 1 / 2 := by
  have hp0 : 0 < p := by linarith
  have hint_le : ∫ U, cotDist p (slicePushforward U μ) (slicePushforward U ν) ^ p
      ∂stiefelUniformMeasure d hd ≤ (1 / 2 : ℝ) ^ p := by
    calc ∫ U, cotDist p (slicePushforward U μ) (slicePushforward U ν) ^ p
        ∂stiefelUniformMeasure d hd
      _ ≤ ∫ _ : TauCeti.stiefel (EFin d) 2, (1 / 2 : ℝ) ^ p ∂stiefelUniformMeasure d hd := by
        refine integral_mono (integrable_cotDist_rpow_slicePushforward hd hp μ ν)
          (integrable_const _) fun U ↦ ?_
        exact Real.rpow_le_rpow (cotDist_nonneg _ _ _) (cotDist_le_half hp _ _) hp0.le
      _ = (1 / 2 : ℝ) ^ p := by rw [integral_const, probReal_univ, one_smul]
  rw [ssw_def]
  calc (∫ U, cotDist p (slicePushforward U μ) (slicePushforward U ν) ^ p
        ∂stiefelUniformMeasure d hd) ^ (1 / p)
    _ ≤ ((1 / 2 : ℝ) ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (cotDist_nonneg _ _ _) _)
        hint_le (by positivity)
    _ = 1 / 2 := by
      rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hp0.ne', Real.rpow_one]

private lemma eLpNorm_cotDist_slicePushforward_eq_ofReal {d : ℕ} (hd : 2 ≤ d) {p : ℝ}
    (hp : 1 ≤ p) (μ ν : Measure (SFin d)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    eLpNorm (fun U ↦ cotDist p (slicePushforward U μ) (slicePushforward U ν))
        (ENNReal.ofReal p) (stiefelUniformMeasure d hd) =
      ENNReal.ofReal (ssw hd p μ ν) := by
  have hp0 : 0 < p := by linarith
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  rw [(memLp_cotDist_slicePushforward hd hp μ ν).eLpNorm_eq_integral_rpow_norm
    hq0 ENNReal.ofReal_ne_top]
  congr 1
  rw [ENNReal.toReal_ofReal hp0.le, ssw_def, one_div]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (cotDist_nonneg _ _ _)]

/-- Triangle inequality `ssw hd p μ η ≤ ssw hd p μ ν + ssw hd p ν η` for `1 ≤ p` and Borel
probability measures on `𝕊^{d-1}` (`2 ≤ d`), proved via Minkowski's inequality in `L^p(V₂(ℝᵈ), σ)`.
-/
theorem ssw_triangle {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p)
    (μ ν η : Measure (SFin d))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure η] :
    ssw hd p μ η ≤ ssw hd p μ ν + ssw hd p ν η := by
  let σ := stiefelUniformMeasure d hd
  let d₁₂ : TauCeti.stiefel (EFin d) 2 → ℝ := fun U ↦
    cotDist p (slicePushforward U μ) (slicePushforward U ν)
  let d₂₃ : TauCeti.stiefel (EFin d) 2 → ℝ := fun U ↦
    cotDist p (slicePushforward U ν) (slicePushforward U η)
  let d₁₃ : TauCeti.stiefel (EFin d) 2 → ℝ := fun U ↦
    cotDist p (slicePushforward U μ) (slicePushforward U η)
  have hmono : eLpNorm d₁₃ (ENNReal.ofReal p) σ ≤ eLpNorm (d₁₂ + d₂₃) (ENNReal.ofReal p) σ :=
    eLpNorm_mono_real (measurable_cotDist_slicePushforward hp μ η).aestronglyMeasurable fun U ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (cotDist_nonneg _ _ _), Pi.add_apply]
      exact cotDist_triangle hp _ _ _
  have hle := hmono.trans (eLpNorm_add_le (ENNReal.one_le_ofReal.mpr hp))
  rw [eLpNorm_cotDist_slicePushforward_eq_ofReal hd hp μ η,
    eLpNorm_cotDist_slicePushforward_eq_ofReal hd hp μ ν,
    eLpNorm_cotDist_slicePushforward_eq_ofReal hd hp ν η,
    ← ENNReal.ofReal_add (ssw_nonneg hd p μ ν) (ssw_nonneg hd p ν η),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg (ssw_nonneg hd p μ ν) (ssw_nonneg hd p ν η))]
    at hle
  exact hle

/-- Space of Borel probability measures on `𝕊^{d-1}` equipped with the `lssot2` pseudo-metric
(`2 ≤ d`). -/
@[ext]
structure LSSOTPseudoSpace (d : ℕ) (hd : 2 ≤ d) where
  /-- Underlying Borel probability measure on `𝕊^{d-1}`. -/
  toProbabilityMeasure : ProbabilityMeasure (SFin d)

/-- Inhabited instance on `LSSOTPseudoSpace` witnessed by `Unif(𝕊^{d-1})`. -/
noncomputable instance instInhabitedLSSOTPseudoSpace (d : ℕ) (hd : 2 ≤ d) :
    Inhabited (LSSOTPseudoSpace d hd) :=
  have _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  ⟨⟨⟨TauCeti.Probability.uniformSphereMeasure (EFin d), inferInstance⟩⟩⟩

/-- Genuine `PseudoMetricSpace` structure on `LSSOTPseudoSpace d hd` induced by `lssot2`. -/
noncomputable instance instPseudoMetricSpaceLSSOTPseudoSpace (d : ℕ) (hd : 2 ≤ d) :
    PseudoMetricSpace (LSSOTPseudoSpace d hd) where
  dist μ ν := lssot2 hd (μ.toProbabilityMeasure : Measure _) (ν.toProbabilityMeasure : Measure _)
  dist_self μ := lssot2_self hd _
  dist_comm μ ν := lssot2_comm hd _ _
  dist_triangle μ ν η := lssot2_triangle hd _ _ _

/-- Definitional formula for the pseudo-metric on `LSSOTPseudoSpace`. -/
@[simp, grind =]
theorem dist_lssotPseudoSpace_apply {d : ℕ} {hd : 2 ≤ d} (μ ν : LSSOTPseudoSpace d hd) :
    dist μ ν =
      lssot2 hd (μ.toProbabilityMeasure : Measure _) (ν.toProbabilityMeasure : Measure _) := rfl

/-- Space of Borel probability measures on `𝕊^{d-1}` equipped with the `ssw` pseudo-metric
(`2 ≤ d`, `1 ≤ p`). -/
@[ext]
structure SSWPseudoSpace (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp : 1 ≤ p) where
  /-- Underlying Borel probability measure on `𝕊^{d-1}`. -/
  toProbabilityMeasure : ProbabilityMeasure (SFin d)

/-- Inhabited instance on `SSWPseudoSpace` witnessed by `Unif(𝕊^{d-1})`. -/
noncomputable instance instInhabitedSSWPseudoSpace (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp : 1 ≤ p) :
    Inhabited (SSWPseudoSpace d hd p hp) :=
  have _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  ⟨⟨⟨TauCeti.Probability.uniformSphereMeasure (EFin d), inferInstance⟩⟩⟩

/-- Genuine `PseudoMetricSpace` structure on `SSWPseudoSpace d hd p hp` induced by `ssw p`. -/
noncomputable instance instPseudoMetricSpaceSSWPseudoSpace (d : ℕ) (hd : 2 ≤ d) (p : ℝ)
    (hp : 1 ≤ p) : PseudoMetricSpace (SSWPseudoSpace d hd p hp) where
  dist μ ν := ssw hd p (μ.toProbabilityMeasure : Measure _) (ν.toProbabilityMeasure : Measure _)
  dist_self μ := ssw_self hd (by linarith) _
  dist_comm μ ν := ssw_comm hd p _ _
  dist_triangle μ ν η := ssw_triangle hd hp _ _ _

/-- Definitional formula for the pseudo-metric on `SSWPseudoSpace`. -/
@[simp, grind =]
theorem dist_sswPseudoSpace_apply {d : ℕ} {hd : 2 ≤ d} {p : ℝ} {hp : 1 ≤ p}
    (μ ν : SSWPseudoSpace d hd p hp) :
    dist μ ν =
      ssw hd p (μ.toProbabilityMeasure : Measure _) (ν.toProbabilityMeasure : Measure _) := rfl

/-! ## 3. Disproof for Appendix D Missing Square Exponent (`L1356–1358`) -/

private lemma circularQuantile_dirac (p : SFin 2) (u : ℝ) :
    circularQuantile (Measure.dirac p) u = angleParam p + (⌊u⌋ : ℝ) := by
  have hset :
      {x : ℝ | u < circularCdf (Measure.dirac p) x} =
        Set.Ioi (angleParam p + (⌊u⌋ : ℝ)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ioi]
    have ha0 : 0 ≤ angleParam p := angleParam_nonneg p
    have ha1 : angleParam p < 1 := angleParam_lt_one p
    have hfl_u := Int.floor_le u
    have hfl1_u := Int.lt_floor_add_one u
    have hcdf_eq : circularCdf (Measure.dirac p) x =
        (if angleParam p < Int.fract x then (1 : ℝ) else 0) + (⌊x⌋ : ℝ) := by
      rw [circularCdf_apply, angleMeasure_def, Measure.map_dirac' measurable_angleParam,
        Measure.real_def, Measure.dirac_apply' _ measurableSet_Ico]
      by_cases hmem : angleParam p < Int.fract x
      · simp [hmem, ha0]
      · simp [hmem]
    rw [hcdf_eq]
    rcases lt_trichotomy ⌊x⌋ ⌊u⌋ with hlt | heq | hgt
    · have hle : (⌊x⌋ : ℝ) + 1 ≤ (⌊u⌋ : ℝ) := by exact_mod_cast hlt
      have hx_lt : x < (⌊u⌋ : ℝ) := (Int.lt_floor_add_one x).trans_le hle
      constructor
      · intro h
        exfalso
        split_ifs at h <;> linarith
      · intro h; exfalso; linarith
    · have hfr : Int.fract x = x - (⌊u⌋ : ℝ) := by simp [Int.fract, heq]
      rw [heq, hfr]
      split_ifs with hlt
      · exact ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩
      · constructor
        · intro h; exfalso; linarith
        · intro h; exfalso; exact hlt (by linarith)
    · have hge : (⌊u⌋ : ℝ) + 1 ≤ (⌊x⌋ : ℝ) := by exact_mod_cast hgt
      have hx_ge : (⌊u⌋ : ℝ) + 1 ≤ x := hge.trans (Int.floor_le x)
      constructor
      · intro _; linarith
      · intro _; split_ifs <;> linarith
  rw [circularQuantile_apply, hset, csInf_Ioi]

private lemma circularMean_dirac (p : SFin 2) :
    circularMean (Measure.dirac p) = angleParam p := by
  rw [circularMean_def, angleMeasure_def, Measure.map_dirac' measurable_angleParam, integral_dirac]

/-- Exact evaluation of `lcot2` between two Dirac measures on `𝕊¹`. -/
theorem lcot2_dirac_dirac (p q : SFin 2) :
    lcot2 (Measure.dirac p) (Measure.dirac q) =
      dist (unitCircleHomeomorph.symm p) (unitCircleHomeomorph.symm q) := by
  have hemb : ∀ z : SFin 2, ∀ t : ℝ,
      (lcotEmbedding (Measure.dirac z) t : UnitAddCircle) =
        unitCircleHomeomorph.symm z - (t : UnitAddCircle) := fun z t ↦ by
    rw [lcotEmbedding_apply, circularMean_dirac, circularQuantile_dirac,
      show angleParam z + (⌊t - angleParam z + 1 / 2⌋ : ℝ) - t =
        angleParam z + (((⌊t - angleParam z + 1 / 2⌋ : ℤ) : ℝ)) - t by simp,
      QuotientAddGroup.mk_sub, QuotientAddGroup.mk_add,
      show (((⌊t - angleParam z + 1 / 2⌋ : ℤ) : ℝ) : UnitAddCircle) = 0 by simp, add_zero]
    congr 1
    exact (unitCircleHomeomorph.symm_apply_eq.mpr (unitCircleHomeomorph_coe_angleParam z).symm).symm
  rw [lcot2_def]
  have hint : (∫ t in Set.Ioo (0 : ℝ) 1,
      dist (lcotEmbedding (Measure.dirac p) t : UnitAddCircle)
        (lcotEmbedding (Measure.dirac q) t : UnitAddCircle) ^ 2) =
      dist (unitCircleHomeomorph.symm p) (unitCircleHomeomorph.symm q) ^ 2 := by
    have hconst : ∀ t : ℝ,
        dist (lcotEmbedding (Measure.dirac p) t : UnitAddCircle)
          (lcotEmbedding (Measure.dirac q) t : UnitAddCircle) ^ 2 =
        dist (unitCircleHomeomorph.symm p) (unitCircleHomeomorph.symm q) ^ 2 := fun t ↦ by
      rw [hemb p t, hemb q t, dist_sub_right]
    simp_rw [hconst]
    rw [setIntegral_const, Measure.real_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by norm_num), sub_zero, one_smul]
  rw [hint, Real.sqrt_sq dist_nonneg]

/-- Explicit `d = 2` counterexample disproving the displayed identity in Appendix D (`L1356`,
`L1358`) where `^ 2` was omitted from `LCOT_2(P^U_# ν₁, P^U_# ν₂)` inside the integral: for Dirac
masses at `(1, 0)` and `(0, 1)`, `LSSOT_2(ν₁, ν₂) = 1 / 4` whereas `√(∫ LCOT_2 dσ) = 1 / 2`. -/
theorem exists_lssot2_ne_sqrt_integral_lcot2 :
    ∃ ν₁ ν₂ : Measure (SFin 2),
      IsProbabilityMeasure ν₁ ∧ IsProbabilityMeasure ν₂ ∧
      lssot2 (le_refl 2) ν₁ ν₂ = 1 / 4 ∧
      Real.sqrt (∫ U, lcot2 (slicePushforward U ν₁) (slicePushforward U ν₂)
        ∂stiefelUniformMeasure 2 (le_refl 2)) = 1 / 2 ∧
      lssot2 (le_refl 2) ν₁ ν₂ ≠
        Real.sqrt (∫ U, lcot2 (slicePushforward U ν₁) (slicePushforward U ν₂)
          ∂stiefelUniformMeasure 2 (le_refl 2)) := by
  let p : SFin 2 := defaultCirclePoint
  let q : SFin 2 := unitCircleHomeomorph ((1 / 4 : ℝ) : UnitAddCircle)
  let ν₁ : Measure (SFin 2) := Measure.dirac p
  let ν₂ : Measure (SFin 2) := Measure.dirac q
  have hp0 : unitCircleHomeomorph.symm p = ((0 : ℝ) : UnitAddCircle) := by
    refine unitCircleHomeomorph.symm_apply_eq.mpr ?_
    ext i
    rw [coe_defaultCirclePoint, unitCircleHomeomorph_coe_apply, mul_zero, Real.cos_zero,
      Real.sin_zero]
    fin_cases i <;> simp
  have hlcot : lcot2 ν₁ ν₂ = 1 / 4 := by
    rw [lcot2_dirac_dirac, hp0]
    change dist ((0 : ℝ) : UnitAddCircle)
      (unitCircleHomeomorph.symm (unitCircleHomeomorph ((1 / 4 : ℝ) : UnitAddCircle))) = 1 / 4
    rw [Homeomorph.symm_apply_apply,
      dist_coe_unitAddCircle_eq_circleDist ⟨le_rfl, zero_lt_one⟩ ⟨by norm_num, by norm_num⟩,
      circleDist_apply]
    norm_num
  have hlssot : lssot2 (le_refl 2) ν₁ ν₂ = 1 / 4 := by
    rw [lssot2_dim_two_eq_lcot2, hlcot]
  have hsqrt : Real.sqrt (∫ U, lcot2 (slicePushforward U ν₁) (slicePushforward U ν₂)
      ∂stiefelUniformMeasure 2 (le_refl 2)) = 1 / 2 := by
    simp_rw [lcot2_slicePushforward_dim_two _ ν₁ ν₂, hlcot, integral_const, probReal_univ,
      one_smul]
    rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  refine ⟨ν₁, ν₂, inferInstance, inferInstance, hlssot, hsqrt, ?_⟩
  rw [hlssot, hsqrt]; norm_num

/-! ## 4. Main Metric Theorems (`Theorem 3.3`, `Theorem D.2`, `Theorem D.3`) & Non-Vacuity -/

/-- Predicate asserting that a Borel measure on `𝕊^{d-1}` has a continuous nonnegative density
with respect to the spherical surface measure `volume.toSphere`. -/
def HasContinuousSphereDensity {d : ℕ} (μ : Measure (SFin d)) : Prop :=
  ∃ f : SFin d → ℝ, Continuous f ∧ (∀ s, 0 ≤ f s) ∧
    μ = (σFin d).withDensity (fun s ↦ ENNReal.ofReal (f s))

/-- Definitional expansion of `HasContinuousSphereDensity`. -/
theorem hasContinuousSphereDensity_def {d : ℕ} (μ : Measure (SFin d)) :
    HasContinuousSphereDensity μ =
      ∃ f : SFin d → ℝ, Continuous f ∧ (∀ s, 0 ≤ f s) ∧
        μ = (σFin d).withDensity (fun s ↦ ENNReal.ofReal (f s)) := by rfl

/-- Characterization of `HasContinuousSphereDensity`. -/
theorem hasContinuousSphereDensity_iff {d : ℕ} (μ : Measure (SFin d)) :
    HasContinuousSphereDensity μ ↔
      ∃ f : SFin d → ℝ, Continuous f ∧ (∀ s, 0 ≤ f s) ∧
        μ = (σFin d).withDensity (fun s ↦ ENNReal.ofReal (f s)) := Iff.rfl

/-- Continuous nonnegative spherical probability density wrt `volume.toSphere`. -/
@[ext]
structure ContinuousSphereProbDensity (d : ℕ) where
  /-- Continuous density function on `𝕊^{d-1}`. -/
  density : SFin d → ℝ
  /-- Continuity of `density`. -/
  continuous_density : Continuous density
  /-- Nonnegativity of `density`. -/
  nonneg_density : ∀ s, 0 ≤ density s
  /-- Normalization to unit integral against `volume.toSphere`. -/
  integral_eq_one : ∫ s, density s ∂σFin d = 1

namespace ContinuousSphereProbDensity

/-- Borel measure on `𝕊^{d-1}` determined by a continuous probability density wrt
`volume.toSphere`. -/
noncomputable def toMeasure {d : ℕ} (f : ContinuousSphereProbDensity d) : Measure (SFin d) :=
  (σFin d).withDensity (fun s ↦ ENNReal.ofReal (f.density s))

/-- Definitional expansion of `ContinuousSphereProbDensity.toMeasure`. -/
theorem toMeasure_def {d : ℕ} :
    (ContinuousSphereProbDensity.toMeasure (d := d)) =
      fun f ↦ (σFin d).withDensity (fun s ↦ ENNReal.ofReal (f.density s)) := by rfl

/-- Pointwise formula for `ContinuousSphereProbDensity.toMeasure`. -/
theorem toMeasure_apply {d : ℕ} (f : ContinuousSphereProbDensity d) :
    f.toMeasure = (σFin d).withDensity (fun s ↦ ENNReal.ofReal (f.density s)) := by rfl

/-- `f.toMeasure` is a probability measure on `𝕊^{d-1}`. -/
instance instIsProbabilityMeasureToMeasure {d : ℕ} (f : ContinuousSphereProbDensity d) :
    IsProbabilityMeasure f.toMeasure := ⟨by
  have hf_int : Integrable f.density (σFin d) :=
    f.continuous_density.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [toMeasure_apply, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall f.nonneg_density),
    f.integral_eq_one, ENNReal.ofReal_one]⟩

/-- Underlying `ProbabilityMeasure (𝕊^{d-1})` associated with `f`. -/
noncomputable def toProbabilityMeasure {d : ℕ} (f : ContinuousSphereProbDensity d) :
    ProbabilityMeasure (SFin d) :=
  ⟨f.toMeasure, inferInstance⟩

/-- Definitional expansion of `ContinuousSphereProbDensity.toProbabilityMeasure`. -/
theorem toProbabilityMeasure_def {d : ℕ} :
    (ContinuousSphereProbDensity.toProbabilityMeasure (d := d)) =
      fun f ↦ ⟨f.toMeasure, inferInstance⟩ := by rfl

/-- Coercion of `f.toProbabilityMeasure` to `Measure (SFin d)` equals `f.toMeasure`. -/
@[simp, grind =]
theorem coe_toProbabilityMeasure {d : ℕ} (f : ContinuousSphereProbDensity d) :
    (f.toProbabilityMeasure : Measure (SFin d)) = f.toMeasure := by rfl

/-- Every `f.toMeasure` admits a continuous spherical density. -/
theorem hasContinuousSphereDensity_toMeasure {d : ℕ} (f : ContinuousSphereProbDensity d) :
    HasContinuousSphereDensity f.toMeasure :=
  ⟨f.density, f.continuous_density, f.nonneg_density, rfl⟩

/-- Injectivity of `ContinuousSphereProbDensity.toMeasure` for `2 ≤ d`. -/
theorem toMeasure_injective {d : ℕ} (hd : 2 ≤ d) :
    Function.Injective (ContinuousSphereProbDensity.toMeasure (d := d)) := by
  intro f₁ f₂ h
  have _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have _ : (σFin d).IsOpenPosMeasure := ⟨fun U hU ⟨x, hx⟩ ↦ by
    have hmem : x ∈ (TauCeti.Probability.uniformSphereMeasure (EFin d)).support := by
      rw [TauCeti.Probability.support_uniformSphereMeasure]; trivial
    have hpos := (Measure.mem_support_iff_forall x).mp hmem U (hU.mem_nhds hx)
    rw [TauCeti.Probability.uniformSphereMeasure_def, smul_apply, smul_eq_mul] at hpos
    exact right_ne_zero_of_mul hpos.ne'⟩
  have hf := MeasureTheory.continuous_eq_of_withDensity_ofReal_eq
    f₁.continuous_density f₂.continuous_density f₁.nonneg_density f₂.nonneg_density h
  ext1; exact hf

/-- Constant uniform continuous spherical probability density on `𝕊^{d-1}` (`2 ≤ d`). -/
noncomputable def uniformDensity (d : ℕ) (hd : 2 ≤ d) : ContinuousSphereProbDensity d where
  density _ := ((σFin d) Set.univ).toReal⁻¹
  continuous_density := continuous_const
  nonneg_density _ := by positivity
  integral_eq_one := by
    have _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
    have hpos : 0 < ((σFin d) Set.univ).toReal :=
      ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
        (measure_ne_top _ _)
    rw [integral_const, smul_eq_mul, Measure.real_def, mul_inv_cancel₀ hpos.ne']

/-- Definitional expansion of `ContinuousSphereProbDensity.uniformDensity`. -/
theorem uniformDensity_def (d : ℕ) (hd : 2 ≤ d) :
    (uniformDensity d hd).density = fun _ ↦ ((σFin d) Set.univ).toReal⁻¹ := by rfl

/-- Pointwise evaluation of `ContinuousSphereProbDensity.uniformDensity`. -/
@[simp, grind =]
theorem uniformDensity_apply (d : ℕ) (hd : 2 ≤ d) (s : SFin d) :
    (uniformDensity d hd).density s = ((σFin d) Set.univ).toReal⁻¹ := by rfl

end ContinuousSphereProbDensity

private lemma radonMeasure_eq_of_ae_condKernel_eq {d : ℕ} (hd : 2 ≤ d)
    {ν₁ ν₂ : Measure (SFin d)} [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h : ∀ᵐ U ∂stiefelUniformMeasure d hd,
      (radonMeasure d hd ν₁).condKernel U = (radonMeasure d hd ν₂).condKernel U) :
    radonMeasure d hd ν₁ = radonMeasure d hd ν₂ := by
  have h1 := ((radonMeasure d hd ν₁).disintegrate (radonMeasure d hd ν₁).condKernel).symm
  have h2 := ((radonMeasure d hd ν₂).disintegrate (radonMeasure d hd ν₂).condKernel).symm
  rw [fst_radonMeasure_eq_stiefelUniformMeasure hd ν₁] at h1
  rw [fst_radonMeasure_eq_stiefelUniformMeasure hd ν₂] at h2
  rw [h1, h2]
  ext A hA
  rw [Measure.compProd_apply hA, Measure.compProd_apply hA]
  refine lintegral_congr_ae ?_
  filter_upwards [h] with U hU
  rw [hU]

/-- Identity of indiscernibles for `lssot2` on spherical probability measures with continuous
densities (`Theorem 3.3` / `Theorem D.2`, `2 ≤ d`). -/
theorem lssot2_eq_zero_iff_of_hasContinuousDensity {d : ℕ} (hd : 2 ≤ d)
    (ν₁ ν₂ : Measure (SFin d)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : HasContinuousSphereDensity ν₁) (h₂ : HasContinuousSphereDensity ν₂) :
    lssot2 hd ν₁ ν₂ = 0 ↔ ν₁ = ν₂ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact lssot2_self hd ν₁⟩
  rcases h₁ with ⟨f₁, hf₁_cont, hf₁_nn, rfl⟩
  rcases h₂ with ⟨f₂, hf₂_cont, hf₂_nn, rfl⟩
  let μ₁ : Measure (SFin d) := (σFin d).withDensity fun s ↦ ENNReal.ofReal (f₁ s)
  let μ₂ : Measure (SFin d) := (σFin d).withDensity fun s ↦ ENNReal.ofReal (f₂ s)
  have hint_eq0 : ∫ U, lcot2 ((radonMeasure d hd μ₁).condKernel U)
      ((radonMeasure d hd μ₂).condKernel U) ^ 2 ∂stiefelUniformMeasure d hd = 0 := by
    rw [← lssot2_sq_eq_integral_condKernel hd μ₁ μ₂, h0, sq, mul_zero]
  have hint_mem : Integrable (fun U ↦ lcot2 ((radonMeasure d hd μ₁).condKernel U)
      ((radonMeasure d hd μ₂).condKernel U) ^ 2) (stiefelUniformMeasure d hd) := by
    refine (memLp_lcot2_slicePushforward hd μ₁ μ₂).integrable_sq.congr ?_
    filter_upwards [condKernel_radonMeasure_ae_eq_slicePushforward hd μ₁,
      condKernel_radonMeasure_ae_eq_slicePushforward hd μ₂] with U ha hb
    rw [ha, hb]
  have hae_sq0 := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint_mem).mp hint_eq0
  have hae_cond : ∀ᵐ U ∂stiefelUniformMeasure d hd,
      (radonMeasure d hd μ₁).condKernel U = (radonMeasure d hd μ₂).condKernel U := by
    filter_upwards [hae_sq0] with U hU
    exact (lcot2_eq_zero_iff _ _).mp (sq_eq_zero_iff.mp hU)
  have hf_eq := eq_of_radonMeasure_withDensity_eq hd hf₁_cont hf₂_cont hf₁_nn hf₂_nn
    (radonMeasure_eq_of_ae_condKernel_eq hd hae_cond)
  rw [hf_eq]

/-- Identity of indiscernibles for `lssot2` on `ContinuousSphereProbDensity d` (`2 ≤ d`). -/
theorem lssot2_eq_zero_iff_of_continuous_density {d : ℕ} (hd : 2 ≤ d)
    (f₁ f₂ : ContinuousSphereProbDensity d) :
    lssot2 hd f₁.toMeasure f₂.toMeasure = 0 ↔ f₁ = f₂ :=
  (lssot2_eq_zero_iff_of_hasContinuousDensity hd f₁.toMeasure f₂.toMeasure
    f₁.hasContinuousSphereDensity_toMeasure f₂.hasContinuousSphereDensity_toMeasure).trans
    (ContinuousSphereProbDensity.toMeasure_injective hd).eq_iff

/-- Identity of indiscernibles for `ssw p` (`1 ≤ p`) on spherical probability measures with
continuous densities (`Theorem D.3`, `2 ≤ d`). -/
theorem ssw_eq_zero_iff_of_hasContinuousDensity {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p)
    (ν₁ ν₂ : Measure (SFin d)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (h₁ : HasContinuousSphereDensity ν₁) (h₂ : HasContinuousSphereDensity ν₂) :
    ssw hd p ν₁ ν₂ = 0 ↔ ν₁ = ν₂ := by
  have hp0 : 0 < p := by linarith
  refine ⟨fun h0 ↦ ?_, fun h ↦ by subst h; exact ssw_self hd hp0.ne' ν₁⟩
  rcases h₁ with ⟨f₁, hf₁_cont, hf₁_nn, rfl⟩
  rcases h₂ with ⟨f₂, hf₂_cont, hf₂_nn, rfl⟩
  let μ₁ : Measure (SFin d) := (σFin d).withDensity fun s ↦ ENNReal.ofReal (f₁ s)
  let μ₂ : Measure (SFin d) := (σFin d).withDensity fun s ↦ ENNReal.ofReal (f₂ s)
  have hint_eq0 : ∫ U, cotDist p ((radonMeasure d hd μ₁).condKernel U)
      ((radonMeasure d hd μ₂).condKernel U) ^ p ∂stiefelUniformMeasure d hd = 0 := by
    rw [← ssw_rpow_eq_integral_condKernel hd hp0.ne' μ₁ μ₂, h0, Real.zero_rpow hp0.ne']
  have hint_mem : Integrable (fun U ↦ cotDist p ((radonMeasure d hd μ₁).condKernel U)
      ((radonMeasure d hd μ₂).condKernel U) ^ p) (stiefelUniformMeasure d hd) := by
    refine (integrable_cotDist_rpow_slicePushforward hd hp μ₁ μ₂).congr ?_
    filter_upwards [condKernel_radonMeasure_ae_eq_slicePushforward hd μ₁,
      condKernel_radonMeasure_ae_eq_slicePushforward hd μ₂] with U ha hb
    rw [ha, hb]
  have hae_rpow0 := (integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (cotDist_nonneg _ _ _) _)
    hint_mem).mp hint_eq0
  have hae_cond : ∀ᵐ U ∂stiefelUniformMeasure d hd,
      (radonMeasure d hd μ₁).condKernel U = (radonMeasure d hd μ₂).condKernel U := by
    filter_upwards [hae_rpow0] with U hU
    exact (cotDist_eq_zero_iff hp _ _).mp
      ((Real.rpow_eq_zero (cotDist_nonneg _ _ _) hp0.ne').mp hU)
  have hf_eq := eq_of_radonMeasure_withDensity_eq hd hf₁_cont hf₂_cont hf₁_nn hf₂_nn
    (radonMeasure_eq_of_ae_condKernel_eq hd hae_cond)
  rw [hf_eq]

/-- Identity of indiscernibles for `ssw p` (`1 ≤ p`) on `ContinuousSphereProbDensity d` (`2 ≤ d`).
-/
theorem ssw_eq_zero_iff_of_continuous_density {d : ℕ} (hd : 2 ≤ d) {p : ℝ} (hp : 1 ≤ p)
    (f₁ f₂ : ContinuousSphereProbDensity d) :
    ssw hd p f₁.toMeasure f₂.toMeasure = 0 ↔ f₁ = f₂ :=
  (ssw_eq_zero_iff_of_hasContinuousDensity hd hp f₁.toMeasure f₂.toMeasure
    f₁.hasContinuousSphereDensity_toMeasure f₂.hasContinuousSphereDensity_toMeasure).trans
    (ContinuousSphereProbDensity.toMeasure_injective hd).eq_iff

/-- Metric space of continuous spherical probability densities on `𝕊^{d-1}` (`2 ≤ d`) under
`lssot2`. -/
@[ext]
structure LSSOTMetricSpace (d : ℕ) (hd : 2 ≤ d) where
  /-- Underlying continuous spherical probability density on `𝕊^{d-1}`. -/
  toDensity : ContinuousSphereProbDensity d

/-- Inhabited instance on `LSSOTMetricSpace` witnessed by the constant uniform density. -/
noncomputable instance instInhabitedLSSOTMetricSpace (d : ℕ) (hd : 2 ≤ d) :
    Inhabited (LSSOTMetricSpace d hd) :=
  ⟨⟨ContinuousSphereProbDensity.uniformDensity d hd⟩⟩

/-- Genuine `MetricSpace` structure on `LSSOTMetricSpace d hd` induced by `lssot2`. -/
noncomputable instance instMetricSpaceLSSOTMetricSpace (d : ℕ) (hd : 2 ≤ d) :
    MetricSpace (LSSOTMetricSpace d hd) where
  dist μ ν := lssot2 hd μ.toDensity.toMeasure ν.toDensity.toMeasure
  dist_self μ := lssot2_self hd _
  dist_comm μ ν := lssot2_comm hd _ _
  dist_triangle μ ν η := lssot2_triangle hd _ _ _
  eq_of_dist_eq_zero {μ ν} h := by
    ext1
    exact (lssot2_eq_zero_iff_of_continuous_density hd μ.toDensity ν.toDensity).mp h

/-- Definitional formula for the metric on `LSSOTMetricSpace`. -/
@[simp, grind =]
theorem dist_lssotMetricSpace_apply {d : ℕ} {hd : 2 ≤ d} (μ ν : LSSOTMetricSpace d hd) :
    dist μ ν = lssot2 hd μ.toDensity.toMeasure ν.toDensity.toMeasure := rfl

/-- Metric space of continuous spherical probability densities on `𝕊^{d-1}` (`2 ≤ d`) under
`ssw p` (`1 ≤ p`). -/
@[ext]
structure SSWMetricSpace (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp : 1 ≤ p) where
  /-- Underlying continuous spherical probability density on `𝕊^{d-1}`. -/
  toDensity : ContinuousSphereProbDensity d

/-- Inhabited instance on `SSWMetricSpace` witnessed by the constant uniform density. -/
noncomputable instance instInhabitedSSWMetricSpace (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp : 1 ≤ p) :
    Inhabited (SSWMetricSpace d hd p hp) :=
  ⟨⟨ContinuousSphereProbDensity.uniformDensity d hd⟩⟩

/-- Genuine `MetricSpace` structure on `SSWMetricSpace d hd p hp` induced by `ssw p`. -/
noncomputable instance instMetricSpaceSSWMetricSpace (d : ℕ) (hd : 2 ≤ d) (p : ℝ) (hp : 1 ≤ p) :
    MetricSpace (SSWMetricSpace d hd p hp) where
  dist μ ν := ssw hd p μ.toDensity.toMeasure ν.toDensity.toMeasure
  dist_self μ := ssw_self hd (by linarith) _
  dist_comm μ ν := ssw_comm hd p _ _
  dist_triangle μ ν η := ssw_triangle hd hp _ _ _
  eq_of_dist_eq_zero {μ ν} h := by
    ext1
    exact (ssw_eq_zero_iff_of_continuous_density hd hp μ.toDensity ν.toDensity).mp h

/-- Definitional formula for the metric on `SSWMetricSpace`. -/
@[simp, grind =]
theorem dist_sswMetricSpace_apply {d : ℕ} {hd : 2 ≤ d} {p : ℝ} {hp : 1 ≤ p}
    (μ ν : SSWMetricSpace d hd p hp) :
    dist μ ν = ssw hd p μ.toDensity.toMeasure ν.toDensity.toMeasure := rfl

/-- Non-vacuity of `LSSOTMetricSpace` and `SSWMetricSpace` on `𝕊²`: the uniform density `(4π)⁻¹`
and the perturbed continuous density `(4π)⁻¹ (1 + s₀ / 2)` are distinct continuous probability
densities separated by strictly positive `lssot2` and `ssw p` (`1 ≤ p`) distances. -/
theorem nonvacuity_lssot_ssw_fin_three :
    ∃ f₁ f₂ : ContinuousSphereProbDensity 3,
      f₁ ≠ f₂ ∧ f₁.toMeasure ≠ f₂.toMeasure ∧
      0 < lssot2 (by omega) f₁.toMeasure f₂.toMeasure ∧
      ∀ p : ℝ, 1 ≤ p → 0 < ssw (by omega) p f₁.toMeasure f₂.toMeasure := by
  have h1_int_eq : ∫ _ : SFin 3, (4 * Real.pi)⁻¹ ∂σFin 3 = 1 := by
    have _ := isProbabilityMeasure_withDensity_const_sphere_three
    have hc_int : Integrable (fun _ : SFin 3 ↦ (4 * Real.pi)⁻¹) (σFin 3) :=
      (continuous_const (y := (4 * Real.pi)⁻¹)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h1 : ENNReal.ofReal (∫ _ : SFin 3, (4 * Real.pi)⁻¹ ∂σFin 3) = ENNReal.ofReal 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hc_int (Filter.Eventually.of_forall fun _ ↦ by
          positivity), ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
        measure_univ, ENNReal.ofReal_one]
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ ↦ by positivity) zero_le_one).mp h1
  have h0_int_eq : ∫ s : SFin 3, s.1 0 ∂σFin 3 = 0 := by
    have hcoe_int : Integrable (fun s : SFin 3 ↦ (s : EFin 3)) (σFin 3) :=
      continuous_subtype_val.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hunif_zero :
        ∫ s : SFin 3, (s : EFin 3) ∂TauCeti.Probability.uniformSphereMeasure (EFin 3) = 0 :=
      TauCeti.Probability.integral_coe_uniformSphereMeasure
    rw [TauCeti.Probability.uniformSphereMeasure_def, integral_smul_measure,
      ENNReal.toReal_inv] at hunif_zero
    have hpos : 0 < ((σFin 3) Set.univ).toReal :=
      ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
        (measure_ne_top _ _)
    have hvec_zero : ∫ s : SFin 3, (s : EFin 3) ∂σFin 3 = 0 :=
      (smul_eq_zero.mp hunif_zero).resolve_left (inv_ne_zero hpos.ne')
    let L : EFin 3 →L[ℝ] ℝ :=
      { toFun := fun v ↦ v 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0 }
    have hL : ∫ s : SFin 3, L (s : EFin 3) ∂σFin 3 = 0 := by
      rw [L.integral_comp_comm hcoe_int, hvec_zero, map_zero]
    exact hL
  let f₁ : ContinuousSphereProbDensity 3 :=
    { density := fun _ ↦ (4 * Real.pi)⁻¹
      continuous_density := continuous_const
      nonneg_density := fun _ ↦ by positivity
      integral_eq_one := h1_int_eq }
  let f₂ : ContinuousSphereProbDensity 3 :=
    { density := fun s ↦ (4 * Real.pi)⁻¹ * (1 + s.1 0 / 2)
      continuous_density := continuous_const.mul (continuous_const.add
        (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).div_const 2))
      nonneg_density := fun s ↦ by
        have hle : |s.1 0| ≤ 1 := by
          have h1 := PiLp.norm_apply_le s.1 0
          rw [norm_eq_of_mem_sphere s, Real.norm_eq_abs] at h1
          exact h1
        have hge : 0 ≤ 1 + s.1 0 / 2 := by linarith [(abs_le.mp hle).1]
        exact mul_nonneg (by positivity) hge
      integral_eq_one := by
        have h1_int : Integrable (fun _ : SFin 3 ↦ (1 : ℝ)) (σFin 3) :=
          continuous_const.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hs0_int : Integrable (fun s : SFin 3 ↦ s.1 0 / 2) (σFin 3) :=
          (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).div_const
            2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        rw [integral_const_mul, integral_add h1_int hs0_int, integral_div, h0_int_eq, zero_div,
          add_zero, ← integral_const_mul]
        simpa only [mul_one] using h1_int_eq }
  have hf_ne : f₁ ≠ f₂ := by
    intro heq
    let e₀ : SFin 3 := ⟨EuclideanSpace.single 0 1, by simp⟩
    have hv := congrFun (congrArg ContinuousSphereProbDensity.density heq) e₀
    have he0 : e₀.1 0 = 1 := by simp [e₀]
    dsimp [f₁, f₂] at hv
    rw [he0] at hv
    have hpi : (0 : ℝ) < (4 * Real.pi)⁻¹ := by positivity
    linarith
  have hμ_ne : f₁.toMeasure ≠ f₂.toMeasure :=
    (ContinuousSphereProbDensity.toMeasure_injective (by omega : 2 ≤ 3)).ne hf_ne
  refine ⟨f₁, f₂, hf_ne, hμ_ne, ?_, fun p hp ↦ ?_⟩
  · exact lt_of_le_of_ne (lssot2_nonneg (by omega) _ _)
      (Ne.symm <| mt (lssot2_eq_zero_iff_of_continuous_density (by omega) f₁ f₂).mp hf_ne)
  · exact lt_of_le_of_ne (ssw_nonneg (by omega) p _ _)
      (Ne.symm <| mt (ssw_eq_zero_iff_of_continuous_density (by omega) hp f₁ f₂).mp hf_ne)

end Papers.arxiv_2411_06055
