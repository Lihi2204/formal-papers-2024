module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haojie Hou, Xicheng Zhang, "Heat kernel
   estimates for nonlocal kinetic operators", arXiv:2410.18614,
   https://arxiv.org/abs/2410.18614. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_18614/README.md.
-/

public import Papers.arxiv_2410_18614.CompoundPoissonKinetic
public import Papers.arxiv_2410_18614.LargeJumpCubeLower
public import Papers.arxiv_2410_18614.SmallJumpProcess

import Mathlib.MeasureTheory.Group.IntegralConvolution
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.PointProcess.Poisson.Finite
import TauCeti.Probability.PointProcess.Poisson.Independence
import TauCeti.Probability.PointProcess.Poisson.LaplaceCharacterization
import TauCeti.Probability.PointProcess.Poisson.Law

/-!
# Finite-Jump PRM Process and Poisson-Mixture Bridge

Pathwise construction of the uncompensated finite-jump PRM process `prmFiniteJumpPath`, its
càdlàg regularity, independent increments, and kinetic Lévy characteristic exponents, and its
exact Poisson-mixture series and cube-probability equivalence with `compoundPoissonPath`
(yielding Lemma 2.3 bounds on `smallJumpPrmLaw`) in Haojie Hou and Xicheng Zhang,
*"Heat kernel estimates for nonlocal kinetic operators"* (`arXiv:2410.18614`), proved in Lean with
standard Lean axioms.

## Main declarations

* **Sigma-finiteness and finite-jump PRM process**: `sigmaFinite_of_isLevyMeasure`,
  `prmFiniteGoodSet`, `ae_mem_prmFiniteGoodSet`, `prmFiniteJumpPath`,
  `isCadlag_prmFiniteJumpPath`, `measurable_prmFiniteJumpPath`,
  `measurable_uncurry_prmFiniteJumpPath`, `iIndepFun_prmFiniteJumpPath_increments`,
  `hasCharExponent_prmFiniteJumpPath`, `hasCharExponent_prmFiniteJumpPath_kineticLevyExponent`,
  `hasCharExponent_prmFiniteJumpPath_of_closedBall_null`,
  `hasCharExponent_prmFiniteJumpPath_annulus`.
* **Poisson-mixture expectation and cube-event bridge**:
  `lintegral_kineticPath_prmFiniteJumpPath`, `prob_prmFiniteJumpPath_mem_phaseCube_eq`,
  `prob_prmFiniteJumpPath_largeJump_bounds`.

## Source correspondence

* `Heat-Kernel-Estimate-11.18.tex`:
  * Section 1.3: finite-jump PRM velocity process and kinetic trajectories (`smallJumpPrmLaw`,
    `prmFiniteJumpPath`).
  * Section 2: Poisson-mixture expectation and cube-probability equivalence, and Lemma 2.3
    two-sided bounds.
-/

public section
noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open TauCeti.Probability (IsPoissonRandomMeasure compoundPoissonMeasure finitePoissonLaw)
open scoped ENNReal MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2410_18614

open scoped Papers.arxiv_2410_18614

section FiniteJumpPrm

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

/-- Every Lévy measure on $\mathbb{R}^d$ is $\sigma$-finite. -/
theorem sigmaFinite_of_isLevyMeasure {ν : Measure Ed} (hν : IsLevyMeasure ν) :
    SigmaFinite ν := by
  let S : ℕ → Set Ed := fun n ↦
    match n with
    | 0 => {0}
    | k + 1 => {x : Ed | ((k : ℝ) + 1)⁻¹ < ‖x‖}
  refine ⟨⟨{
    set := S
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      cases n with
      | zero => simp [S, hν.1]
      | succ k => exact measure_norm_gt_lt_top_of_isLevyMeasure hν (by positivity)
    spanning := by
      ext x
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hx : x = 0
      · exact ⟨0, hx⟩
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hx_pos
        exact ⟨k + 1, by simpa [S, one_div] using hk⟩ }⟩⟩

/-- Good PRM configuration set where jump-norm sums over $(0, N] \times \mathbb{R}^d$ are finite
for every $N \in \mathbb{N}$. -/
@[expose] def prmFiniteGoodSet : Set (Measure (ℝ × Ed)) :=
  {ω | ∀ N : ℕ, ∫⁻ p in Ioc (0 : ℝ) N ×ˢ univ, ENNReal.ofReal ‖p.2‖ ∂ω < ∞}

theorem measurableSet_prmFiniteGoodSet : MeasurableSet (prmFiniteGoodSet (d := d)) := by
  simp only [prmFiniteGoodSet, ofPred_forall]
  exact .iInter fun N ↦ measurableSet_lt
    (measurable_prmLintegFun
      (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp measurable_snd))
      ((measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) N)).prod .univ))
    measurable_const

/-- Under `smallJumpPrmLaw μ_fin` for any finite measure `μ_fin` (with no moment assumptions on
`μ_fin`), `prmFiniteGoodSet` has full probability because $(0, N] \times \mathbb{R}^d$ receives
almost surely finitely many Poisson atoms. -/
theorem ae_mem_prmFiniteGoodSet (μ_fin : Measure Ed) [IsFiniteMeasure μ_fin] :
    ∀ᵐ ω ∂smallJumpPrmLaw μ_fin, ω ∈ prmFiniteGoodSet := by
  simp only [prmFiniteGoodSet, mem_ofPred_eq]
  rw [ae_all_iff]
  intro N
  let A : Set (ℝ × Ed) := Ioc (0 : ℝ) N ×ˢ univ
  have hA : MeasurableSet A := measurableSet_Ioc.prod .univ
  let ΛA : Measure (ℝ × Ed) := (smallJumpIntensity μ_fin).restrict A
  have hΛA_fin : ΛA univ < ∞ := by
    rw [Measure.restrict_apply_univ, smallJumpIntensity_def, Measure.prod_prod]
    exact ENNReal.mul_lt_top
      ((Measure.restrict_apply_le _ _).trans_lt measure_Ioc_lt_top) (measure_lt_top μ_fin univ)
  have hPRM_A : IsPoissonRandomMeasure (smallJumpPrmLaw μ_fin) (fun ω ↦ ω.restrict A) ΛA :=
    (isPRM_smallJumpPrmLaw μ_fin).restrict hA
  let finSet : Set (Measure (ℝ × Ed)) :=
    {ξ | ∫⁻ p, ENNReal.ofReal ‖p.2‖ ∂ξ < ∞}
  have hfin_meas : MeasurableSet finSet :=
    measurableSet_lt
      (Measure.measurable_lintegral
        (ENNReal.measurable_ofReal.comp (continuous_norm.measurable.comp measurable_snd)))
      measurable_const
  by_cases hΛ0 : ΛA univ = 0
  · have hlaw0 := hPRM_A.hasLaw MeasurableSet.univ (by simp [hΛ0])
    rw [hΛ0, ENNReal.toNNReal_zero, TauCeti.Probability.poissonMeasure_zero,
      Measure.map_dirac' Measurable.of_discrete, Nat.cast_zero] at hlaw0
    filter_upwards [(ae_map_iff hlaw0.aemeasurable (measurableSet_singleton 0)).1
      (by rw [hlaw0.map_eq]; simp)] with ω hω
    have hzero : ω.restrict A = 0 := Measure.measure_univ_eq_zero.1 hω
    change ∫⁻ p, ENNReal.ofReal ‖p.2‖ ∂(ω.restrict A) < ∞
    simp [hzero]
  · have : IsFiniteMeasure ΛA := ⟨hΛA_fin⟩
    have : IsProbabilityMeasure (ProbabilityTheory.cond ΛA univ) := cond_isProbabilityMeasure hΛ0
    let rA := (ΛA univ).toNNReal
    let QA := ProbabilityTheory.cond ΛA univ
    have hPRM_fin : IsPoissonRandomMeasure (finitePoissonLaw rA QA) id ΛA := by
      have hsmul : (rA : ℝ≥0∞) • QA = ΛA := by
        ext s hs
        simp [rA, QA, ProbabilityTheory.cond, smul_apply, ENNReal.coe_toNNReal hΛA_fin.ne,
          ← mul_assoc, ENNReal.mul_inv_cancel hΛ0 hΛA_fin.ne]
      rw [← hsmul]
      exact TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
        fun _ ↦ TauCeti.Probability.laplaceFunctional_finitePoissonLaw rA QA
    have hid_eq := (hPRM_A.identDistrib hPRM_fin).map_eq
    rw [Measure.map_id] at hid_eq
    have hae_fin : ∀ᵐ ξ ∂finitePoissonLaw rA QA, ξ ∈ finSet := by
      rw [ae_iff, show {a | a ∉ finSet} = finSetᶜ from rfl,
        TauCeti.Probability.finitePoissonLaw_apply _ _ hfin_meas.compl]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun k ↦ ?_)
      dsimp only
      have hemp : {x : ℕ → ℝ × Ed |
          (∑ i ∈ Finset.range k, Measure.dirac (x i)) ∈ finSetᶜ} = ∅ := by
        ext x; simp only [mem_ofPred_eq, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
        change ∫⁻ p, ENNReal.ofReal ‖p.2‖ ∂(∑ i ∈ Finset.range k, Measure.dirac (x i)) < ∞
        have hsum : ∫⁻ p, ENNReal.ofReal ‖p.2‖ ∂(∑ i ∈ Finset.range k, Measure.dirac (x i)) =
            ∑ i ∈ Finset.range k, ENNReal.ofReal ‖(x i).2‖ := by
          induction k with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, Finset.sum_range_succ, lintegral_add_measure,
              lintegral_dirac' (x m) (f := fun a : ℝ × Ed ↦ ENNReal.ofReal ‖a.2‖)
                (ENNReal.measurable_ofReal.comp
                  (continuous_norm.measurable.comp measurable_snd)), ih]
        rw [hsum]
        exact ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.ofReal_lt_top
      rw [hemp, measure_empty, Pi.zero_apply]
    dsimp only [finSet, mem_ofPred_eq] at hae_fin
    rw [← hid_eq, ae_map_iff hPRM_A.measurable.aemeasurable hfin_meas] at hae_fin
    exact hae_fin

/-- Canonical càdlàg uncompensated pure-jump path on `Measure (ℝ × Ed)` summing all jumps in
$(0, t] \times \mathbb{R}^d$ on `prmFiniteGoodSet`. -/
@[expose] def prmFiniteJumpPath (t : ℝ) (ω : Measure (ℝ × Ed)) : Ed :=
  @ite _ (ω ∈ prmFiniteGoodSet ∧ 0 ≤ t) (Classical.propDecidable _)
    (prmVecSum (Ioc 0 t ×ˢ univ) ω) 0

theorem prmFiniteJumpPath_def (t : ℝ) (ω : Measure (ℝ × Ed)) :
    prmFiniteJumpPath t ω =
      @ite _ (ω ∈ prmFiniteGoodSet ∧ 0 ≤ t) (Classical.propDecidable _)
        (prmVecSum (Ioc 0 t ×ˢ univ) ω) 0 := rfl

@[simp] theorem prmFiniteJumpPath_zero (ω : Measure (ℝ × Ed)) :
    prmFiniteJumpPath (d := d) 0 ω = 0 := by
  classical
  by_cases h : ω ∈ prmFiniteGoodSet
  · ext i; simp [prmFiniteJumpPath, h, prmCoordSum_def, prmCoordPos_def, prmCoordNeg_def]
  · simp [prmFiniteJumpPath, h]

theorem prmFiniteJumpPath_of_neg {t : ℝ} (ht : t < 0) (ω : Measure (ℝ × Ed)) :
    prmFiniteJumpPath (d := d) t ω = 0 := by
  classical simp [prmFiniteJumpPath, not_le.2 ht]

/-- Every sample path of `prmFiniteJumpPath` is càdlàg on `ℝ≥0`. -/
theorem isCadlag_prmFiniteJumpPath (ω : Measure (ℝ × Ed)) :
    IsCadlag (fun t : ℝ≥0 ↦ prmFiniteJumpPath (d := d) (t : ℝ) ω) := by
  by_cases hω : ω ∈ prmFiniteGoodSet
  · have heq : (fun t : ℝ≥0 ↦ prmFiniteJumpPath (t : ℝ) ω) =
        fun t : ℝ≥0 ↦ prmVecCompBand (0 : Measure Ed) univ (t : ℝ) ω := by
      ext t i
      classical simp [prmFiniteJumpPath, hω, prmVecCompBand_def]
    rw [heq]
    exact isCadlag_prmVecCompBand_of_finite 0 MeasurableSet.univ hω
  · rw [show (fun t : ℝ≥0 ↦ prmFiniteJumpPath (t : ℝ) ω) = fun _ ↦ 0 from
      funext fun t ↦ by classical simp [prmFiniteJumpPath, hω]]
    exact IsCadlag.const

/-- Giry measurability of `prmFiniteJumpPath t`. -/
theorem measurable_prmFiniteJumpPath (t : ℝ) :
    Measurable (prmFiniteJumpPath (d := d) t) := by
  by_cases ht : 0 ≤ t
  · rw [show prmFiniteJumpPath (d := d) t =
        (prmFiniteGoodSet (d := d)).indicator (prmVecSum (Ioc 0 t ×ˢ univ)) from
      funext fun ω ↦ by
        classical
        by_cases hω : ω ∈ prmFiniteGoodSet <;> simp [prmFiniteJumpPath, hω, ht]]
    exact (measurable_prmVecSum (measurableSet_Ioc.prod .univ)).indicator
      measurableSet_prmFiniteGoodSet
  · rw [show prmFiniteJumpPath (d := d) t = fun _ ↦ 0 from
      funext fun ω ↦ prmFiniteJumpPath_of_neg (not_le.1 ht) ω]
    exact measurable_const

/-- Joint measurability of `(t, ω) ↦ prmFiniteJumpPath t ω` on `ℝ≥0 × Measure (ℝ × Ed)`. -/
theorem measurable_uncurry_prmFiniteJumpPath :
    Measurable fun p : ℝ≥0 × Measure (ℝ × Ed) ↦ prmFiniteJumpPath (p.1 : ℝ) p.2 := by
  let approx : ℕ → ℝ≥0 × Measure (ℝ × Ed) → Ed := fun k p ↦
    prmFiniteJumpPath (((⌊(2 : ℝ) ^ k * (p.1 : ℝ)⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k) p.2
  have hmeas_k : ∀ k : ℕ, Measurable (approx k) := fun k ↦ by
    let idx : ℝ≥0 × Measure (ℝ × Ed) → ℕ := fun p ↦ ⌊(2 : ℝ) ^ k * (p.1 : ℝ)⌋₊
    have hidx : Measurable idx :=
      Nat.measurable_floor.comp
        (measurable_const.mul (NNReal.continuous_coe.measurable.comp measurable_fst))
    let g_step : ℕ × Measure (ℝ × Ed) → Ed :=
      fun q ↦ prmFiniteJumpPath (((q.1 : ℝ) + 1) / (2 : ℝ) ^ k) q.2
    have hg_meas : Measurable g_step :=
      measurable_from_prod_countable_right fun m : ℕ ↦
        measurable_prmFiniteJumpPath (((m : ℝ) + 1) / (2 : ℝ) ^ k)
    exact hg_meas.comp (hidx.prodMk measurable_snd)
  refine measurable_of_tendsto_metrizable hmeas_k (tendsto_pi_nhds.2 fun ⟨t, ω⟩ ↦ ?_)
  have hcad := (isCadlag_prmFiniteJumpPath ω).1 t
  let tk : ℕ → ℝ≥0 := fun k ↦
    ⟨((⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k, by positivity⟩
  have hgt : ∀ k : ℕ, t < tk k := fun k ↦ by
    rw [← NNReal.coe_lt_coe]
    change (t : ℝ) < ((⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k
    rw [lt_div_iff₀ (by positivity), mul_comm (t : ℝ)]
    exact Nat.lt_floor_add_one _
  have hlim_t : Tendsto tk atTop (𝓝 t) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have htend0 : Tendsto (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨K, hK⟩ := eventually_atTop.1 (htend0.eventually (Iio_mem_nhds hε))
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [NNReal.dist_eq, abs_of_pos (sub_pos.2 (NNReal.coe_lt_coe.2 (hgt k)))]
    change ((⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k - (t : ℝ) < ε
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hfl : (⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ : ℝ) ≤ (2 : ℝ) ^ k * (t : ℝ) :=
      Nat.floor_le (by positivity)
    have hle : ((⌊(2 : ℝ) ^ k * (t : ℝ)⌋₊ : ℝ) + 1) / (2 : ℝ) ^ k - (t : ℝ) ≤
        (2 : ℝ)⁻¹ ^ k := by
      rw [inv_pow]; field_simp [hpos.ne']; linarith
    exact hle.trans_lt (by simpa using hK k hk)
  exact hcad.tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s := Ioi t) tk
      hlim_t (Eventually.of_forall hgt))

/-- Measurability of `ω ↦ kineticPath (prmFiniteJumpPath · ω) t` for $t \ge 0$. -/
theorem measurable_kineticPath_prmFiniteJumpPath {t : ℝ} (ht : 0 ≤ t) :
    Measurable fun ω : Measure (ℝ × Ed) ↦ kineticPath (fun s ↦ prmFiniteJumpPath s ω) t := by
  have hjoint : Measurable fun q : ℝ × Measure (ℝ × Ed) ↦
      if 0 ≤ q.1 then prmFiniteJumpPath q.1 q.2 else 0 := by
    have heq : (fun q : ℝ × Measure (ℝ × Ed) ↦
          if 0 ≤ q.1 then prmFiniteJumpPath q.1 q.2 else 0) =
        fun q ↦ if 0 ≤ q.1 then
          (fun p : ℝ≥0 × Measure (ℝ × Ed) ↦ prmFiniteJumpPath (p.1 : ℝ) p.2)
            (Real.toNNReal q.1, q.2)
        else 0 := by
      funext q; by_cases hq : 0 ≤ q.1
      · simp [hq, Real.coe_toNNReal _ hq]
      · simp [hq]
    rw [heq]
    exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
      (measurable_uncurry_prmFiniteJumpPath.comp
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))
      measurable_const
  have hpos : Measurable fun ω : Measure (ℝ × Ed) ↦ ∫ s in (0 : ℝ)..t, prmFiniteJumpPath s ω := by
    have heq : (fun ω : Measure (ℝ × Ed) ↦ ∫ s in (0 : ℝ)..t, prmFiniteJumpPath s ω) =
        fun ω ↦ ∫ s in Ioc 0 t, (if 0 ≤ s then prmFiniteJumpPath s ω else 0) := by
      funext ω
      rw [intervalIntegral.integral_of_le ht]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [hs.1.le]
    rw [heq]
    exact hjoint.stronglyMeasurable.integral_prod_left'.measurable
  exact Measurable.phaseVec hpos (measurable_prmFiniteJumpPath t)

/-- Measurability of `ω ↦ kineticPath (smallJumpLevyPath ν · ω) t` for $t \ge 0$. -/
theorem measurable_kineticPath_smallJumpLevyPath (ν : Measure Ed) {t : ℝ} (ht : 0 ≤ t) :
    Measurable fun ω : Measure (ℝ × Ed) ↦ kineticPath (fun s ↦ smallJumpLevyPath ν s ω) t := by
  have hjoint : Measurable fun q : ℝ × Measure (ℝ × Ed) ↦
      if 0 ≤ q.1 then smallJumpLevyPath ν q.1 q.2 else 0 := by
    have heq : (fun q : ℝ × Measure (ℝ × Ed) ↦
          if 0 ≤ q.1 then smallJumpLevyPath ν q.1 q.2 else 0) =
        fun q ↦ if 0 ≤ q.1 then
          (fun p : ℝ≥0 × Measure (ℝ × Ed) ↦ smallJumpLevyPath ν (p.1 : ℝ) p.2)
            (Real.toNNReal q.1, q.2)
        else 0 := by
      funext q; by_cases hq : 0 ≤ q.1
      · simp [hq, Real.coe_toNNReal _ hq]
      · simp [hq]
    rw [heq]
    exact Measurable.ite (measurableSet_le measurable_const measurable_fst)
      ((measurable_uncurry_smallJumpLevyPath ν).comp
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk measurable_snd))
      measurable_const
  have hpos : Measurable fun ω : Measure (ℝ × Ed) ↦
      ∫ s in (0 : ℝ)..t, smallJumpLevyPath ν s ω := by
    have heq : (fun ω : Measure (ℝ × Ed) ↦ ∫ s in (0 : ℝ)..t, smallJumpLevyPath ν s ω) =
        fun ω ↦ ∫ s in Ioc 0 t, (if 0 ≤ s then smallJumpLevyPath ν s ω else 0) := by
      funext ω
      rw [intervalIntegral.integral_of_le ht]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [hs.1.le]
    rw [heq]
    exact hjoint.stronglyMeasurable.integral_prod_left'.measurable
  exact Measurable.phaseVec hpos (measurable_smallJumpLevyPath ν t)

/-- Independent increments of `prmFiniteJumpPath` under `smallJumpPrmLaw μ_fin` for any finite
measure `μ_fin`. -/
theorem iIndepFun_prmFiniteJumpPath_increments (μ_fin : Measure Ed) [IsFiniteMeasure μ_fin]
    (n : ℕ) (t : Fin (n + 1) → ℝ) (ht : Monotone t) (ht0 : 0 ≤ t 0) :
    ProbabilityTheory.iIndepFun
      (fun j : Fin n ↦ fun ω ↦ prmFiniteJumpPath (t j.succ) ω -
        prmFiniteJumpPath (t j.castSucc) ω)
      (smallJumpPrmLaw μ_fin) := by
  have hdisj : Pairwise (Disjoint on fun j : Fin n ↦
      Ioc (t j.castSucc) (t j.succ) ×ˢ (univ : Set Ed)) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)).symm
    exact Set.disjoint_prod.2 (Or.inl (disjoint_left.2 fun _ h1 h2 ↦
      not_lt_of_ge (h1.2.trans (ht (Fin.succ_le_castSucc_iff.2 hlt))) h2.1))
  have hres := (isPRM_smallJumpPrmLaw μ_fin).iIndepFun_restrict
    (fun j : Fin n ↦
      (measurableSet_Ioc : MeasurableSet (Ioc (t j.castSucc) (t j.succ))).prod .univ) hdisj
  refine (hres.comp (fun _ μ ↦ prmVecSum (univ ×ˢ univ) μ)
    (fun _ ↦ measurable_prmVecSum (MeasurableSet.univ.prod .univ))).congr fun j ↦ ?_
  filter_upwards [ae_mem_prmFiniteGoodSet μ_fin] with ω hω
  obtain ⟨N, hN⟩ := exists_nat_ge (t j.succ)
  have hs0 : 0 ≤ t j.castSucc := ht0.trans (ht (Fin.zero_le _))
  have hst : t j.castSucc ≤ t j.succ := ht (Fin.castSucc_le_succ j)
  have hsub := prmVecSum_Ioc_sub MeasurableSet.univ hs0 hst
    (prmNormLinteg_ne_top_of_le hN (hω N))
  classical
  simp only [Function.comp_apply, id_eq, prmFiniteJumpPath, hω, hs0, hs0.trans hst, and_self,
    ↓reduceIte, hsub]
  exact prmVecSum_restrict_Ioc_prod MeasurableSet.univ (t j.castSucc) (t j.succ) ω

/-- Compound Poisson characteristic exponent of `prmFiniteJumpPath` under
`smallJumpPrmLaw μ_fin`. -/
theorem hasCharExponent_prmFiniteJumpPath (μ_fin : Measure Ed) [IsFiniteMeasure μ_fin] :
    HasCharExponent (smallJumpPrmLaw μ_fin) prmFiniteJumpPath
      (fun ξ ↦ ∫ y, (1 - Complex.exp (Complex.I * (⟪ξ, y⟫ : ℂ))) ∂μ_fin) := by
  refine ⟨inferInstance, fun {t} ht ξ ↦ ?_⟩
  have hae : (fun ω ↦ Complex.exp (Complex.I * (⟪ξ, prmFiniteJumpPath t ω⟫ : ℂ))) =ᵐ[
        smallJumpPrmLaw μ_fin]
      fun ω ↦ Complex.exp ((⟪prmVecSum (Ioc 0 t ×ˢ univ) ω, ξ⟫ : ℂ) * Complex.I) := by
    filter_upwards [ae_mem_prmFiniteGoodSet μ_fin] with ω hω
    classical
    simp only [prmFiniteJumpPath, hω, ht, and_self, ↓reduceIte, real_inner_comm ξ,
      mul_comm Complex.I]
  have hm := charFun_map_prmVecSum_Ioc MeasurableSet.univ (measure_lt_top μ_fin univ) le_rfl ht ξ
  rw [charFun_apply,
    integral_map (measurable_prmVecSum (measurableSet_Ioc.prod .univ)).aemeasurable
      (by fun_prop)] at hm
  rw [integral_congr_ae hae, hm, sub_zero]
  congr 1
  dsimp only
  rw [Measure.restrict_univ,
    show -(t : ℂ) * (∫ y, (1 - Complex.exp (Complex.I * (⟪ξ, y⟫ : ℂ))) ∂μ_fin) =
      (t : ℂ) * (-∫ y, (1 - Complex.exp (Complex.I * (⟪ξ, y⟫ : ℂ))) ∂μ_fin) by ring,
    ← integral_neg]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [real_inner_comm y ξ, mul_comm _ Complex.I]; ring

/-- Whenever `∫ y in closedBall 0 1, y ∂μ_fin = 0` (covering both `largeJumpMeasure1 α κ` and
balanced annuli `ν^{(0)}|_{\{1/3 < ‖x‖ ≤ 1\}}`), `prmFiniteJumpPath` has exact characteristic
exponent `kineticLevyExponent μ_fin`. -/
theorem hasCharExponent_prmFiniteJumpPath_kineticLevyExponent (μ_fin : Measure Ed)
    [IsFiniteMeasure μ_fin] (hzero : ∫ y in closedBall (0 : Ed) 1, y ∂μ_fin = 0) :
    HasCharExponent (smallJumpPrmLaw μ_fin) prmFiniteJumpPath (kineticLevyExponent μ_fin) := by
  have hexp_eq : (fun ξ : Ed ↦ ∫ y, (1 - Complex.exp (Complex.I * (⟪ξ, y⟫ : ℂ))) ∂μ_fin) =
      kineticLevyExponent μ_fin := by
    funext ξ
    rw [kineticLevyExponent_def]
    have h1 : Integrable (fun y : Ed ↦ 1 - Complex.exp (Complex.I * (⟪ξ, y⟫ : ℂ))) μ_fin :=
      Integrable.of_bound (by fun_prop) 2 (ae_of_all _ fun y ↦
        (norm_sub_le _ _).trans
          (by rw [mul_comm, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num))
    have hid_cb : IntegrableOn (fun y : Ed ↦ y) (closedBall (0 : Ed) 1) μ_fin :=
      Integrable.of_bound measurable_id.aestronglyMeasurable 1
        ((ae_restrict_iff' measurableSet_closedBall).2 (ae_of_all _ fun y hy ↦ by
          simpa [Metric.mem_closedBall, dist_zero_right] using hy))
    let Lξ : Ed →L[ℝ] ℂ := (Complex.I • Complex.ofRealCLM).comp (innerSL ℝ ξ)
    have h2 : Integrable (fun y : Ed ↦
        (closedBall (0 : Ed) 1).indicator (fun z ↦ Complex.I * (⟪ξ, z⟫ : ℂ)) y) μ_fin := by
      rw [integrable_indicator_iff measurableSet_closedBall]
      exact (Lξ.integrable_comp hid_cb).congr (ae_of_all _ fun z ↦ by simp [Lξ, smul_eq_mul])
    have h2_val : ∫ y, (closedBall (0 : Ed) 1).indicator (fun z ↦ Complex.I * (⟪ξ, z⟫ : ℂ)) y
        ∂μ_fin = 0 := by
      rw [integral_indicator measurableSet_closedBall]
      have hc := Lξ.integral_comp_comm hid_cb
      rw [hzero, map_zero] at hc
      simpa [Lξ, smul_eq_mul] using hc
    rw [integral_add h1 h2, h2_val, add_zero]
  exact hexp_eq ▸ hasCharExponent_prmFiniteJumpPath μ_fin

theorem hasCharExponent_prmFiniteJumpPath_of_closedBall_null (μ_fin : Measure Ed)
    [IsFiniteMeasure μ_fin] (hcb : μ_fin (closedBall (0 : Ed) 1) = 0) :
    HasCharExponent (smallJumpPrmLaw μ_fin) prmFiniteJumpPath (kineticLevyExponent μ_fin) := by
  refine hasCharExponent_prmFiniteJumpPath_kineticLevyExponent μ_fin ?_
  rw [Measure.restrict_eq_zero.2 hcb, integral_zero_measure]

theorem hasCharExponent_prmFiniteJumpPath_annulus (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ) {r₀ : ℝ} (hr₀ : 0 < r₀) :
    let μ_ann := (smallJumpMeasure0 α κ).restrict {x : Ed | r₀ < ‖x‖}
    let hfin : IsFiniteMeasure μ_ann :=
      ⟨lt_of_le_of_lt (by
          rw [Measure.restrict_apply_univ, smallJumpMeasure0_def]
          exact Measure.restrict_apply_le _ _)
        (measure_norm_gt_lt_top_of_isLevyMeasure
          (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ) hr₀)⟩
    HasCharExponent (@smallJumpPrmLaw d μ_ann hfin.toSigmaFinite)
      prmFiniteJumpPath (kineticLevyExponent μ_ann) := by
  have : NeZero d := ⟨by omega⟩
  let μ_ann := (smallJumpMeasure0 α κ).restrict {x : Ed | r₀ < ‖x‖}
  have hfin : μ_ann univ < ∞ :=
    lt_of_le_of_lt (by
        rw [Measure.restrict_apply_univ, smallJumpMeasure0_def]
        exact Measure.restrict_apply_le _ _)
      (measure_norm_gt_lt_top_of_isLevyMeasure
        (isLevyMeasure_stableLikeLevyMeasure hd hα0 hα2 hκ) hr₀)
  have : IsFiniteMeasure μ_ann := ⟨hfin⟩
  refine hasCharExponent_prmFiniteJumpPath_kineticLevyExponent μ_ann ?_
  have hmeas_gt : MeasurableSet {x : Ed | r₀ < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  have hres_eq : μ_ann.restrict (closedBall (0 : Ed) 1) =
      (stableLikeLevyMeasure α κ).restrict {x : Ed | r₀ < ‖x‖ ∧ ‖x‖ ≤ 1} := by
    dsimp [μ_ann]
    rw [smallJumpMeasure0_def, Measure.restrict_restrict measurableSet_closedBall,
      Measure.restrict_restrict (measurableSet_closedBall.inter hmeas_gt)]
    congr 1; ext x; simp [Metric.mem_closedBall, dist_zero_right, and_comm]
  rw [hres_eq]
  have hsph0 : stableLikeLevyMeasure α κ (sphere (0 : Ed) r₀) = 0 := by
    rw [stableLikeLevyMeasure_def, withDensity_apply _ isClosed_sphere.measurableSet]
    exact setLIntegral_measure_zero _ _ (Measure.addHaar_sphere volume 0 r₀)
  have hae_set : ({x : Ed | r₀ < ‖x‖ ∧ ‖x‖ ≤ 1} : Set Ed) =ᵐ[stableLikeLevyMeasure α κ]
      {x : Ed | r₀ ≤ ‖x‖ ∧ ‖x‖ ≤ 1} := by
    have hmem : (sphere (0 : Ed) r₀)ᶜ ∈ ae (stableLikeLevyMeasure α κ) := by
      rw [mem_ae_iff, compl_compl]; exact hsph0
    filter_upwards [hmem] with x hx
    simp only [mem_compl_iff, Metric.mem_sphere, dist_zero_right] at hx
    exact ⟨fun h ↦ ⟨h.1.le, h.2⟩, fun h ↦ ⟨lt_of_le_of_ne h.1 (Ne.symm hx), h.2⟩⟩
  rw [setIntegral_congr_set hae_set]
  exact integral_annulus_stableLikeLevyMeasure_eq_zero hd hκ hr₀

end FiniteJumpPrm

/-! ### Poisson-mixture expectation and cube-event bridge for `prmFiniteJumpPath` -/

section PoissonMixtureBridge

variable {d : ℕ}
local notation "Ed" => EuclideanSpace ℝ (Fin d)

private lemma lintegral_pi_prod_unzip {U : Measure ℝ} {V : Measure Ed}
    [IsProbabilityMeasure U] [IsProbabilityMeasure V] (n : ℕ)
    {G : (Fin n → ℝ) → (Fin n → Ed) → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    ∫⁻ w : Fin n → ℝ × Ed, G (fun j ↦ (w j).1) (fun j ↦ (w j).2)
        ∂(Measure.pi fun _ : Fin n ↦ U.prod V) =
      ∫⁻ s : Fin n → ℝ, ∫⁻ y : Fin n → Ed, G s y
        ∂(Measure.pi fun _ : Fin n ↦ V) ∂(Measure.pi fun _ : Fin n ↦ U) := by
  induction n with
  | zero =>
    have h0 : ∀ (X : Type) [MeasurableSpace X] (f : Fin 0 → X), f = isEmptyElim :=
      fun _ _ f ↦ funext fun i ↦ Fin.elim0 i
    rw [Measure.pi_of_empty (x := isEmptyElim), Measure.pi_of_empty (x := isEmptyElim),
      Measure.pi_of_empty (x := isEmptyElim)]
    have hm1 : Measurable fun w : Fin 0 → ℝ × Ed ↦ G (fun j ↦ (w j).1) (fun j ↦ (w j).2) :=
      hG.comp ((measurable_pi_iff.2 fun j ↦ measurable_fst.comp (measurable_pi_apply j)).prodMk
        (measurable_pi_iff.2 fun j ↦ measurable_snd.comp (measurable_pi_apply j)))
    have hm2 : Measurable fun s : Fin 0 → ℝ ↦
        ∫⁻ y : Fin 0 → Ed, G s y ∂Measure.dirac isEmptyElim :=
      hG.lintegral_prod_right'
    have hm3 : Measurable fun y : Fin 0 → Ed ↦ G isEmptyElim y :=
      hG.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_dirac' _ hm1, lintegral_dirac' _ hm2, lintegral_dirac' _ hm3,
      h0 ℝ (fun j ↦ ((isEmptyElim : Fin 0 → ℝ × Ed) j).1),
      h0 Ed (fun j ↦ ((isEmptyElim : Fin 0 → ℝ × Ed) j).2)]
  | succ m ih =>
    let e_uv := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ × Ed) 0
    let e_u := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
    let e_v := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Ed) 0
    have hmp_uv := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ U.prod V) 0).symm
    have hmp_u := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ U) 0).symm
    have hmp_v := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ V) 0).symm
    have hm_lhs : Measurable fun w : Fin (m + 1) → ℝ × Ed ↦
        G (fun j ↦ (w j).1) (fun j ↦ (w j).2) :=
      hG.comp ((measurable_pi_iff.2 fun j ↦ measurable_fst.comp (measurable_pi_apply j)).prodMk
        (measurable_pi_iff.2 fun j ↦ measurable_snd.comp (measurable_pi_apply j)))
    have hm_lhs_comp : Measurable fun a : (ℝ × Ed) × (Fin m → ℝ × Ed) ↦
        G (fun j ↦ (e_uv.symm a j).1) (fun j ↦ (e_uv.symm a j).2) :=
      hm_lhs.comp e_uv.symm.measurable
    rw [← hmp_uv.lintegral_comp hm_lhs, lintegral_prod _ hm_lhs_comp.aemeasurable]
    have hcons1 : ∀ (p : ℝ × Ed) (w : Fin m → ℝ × Ed),
        (fun j : Fin (m + 1) ↦ (e_uv.symm (p, w) j).1) =
          e_u.symm (p.1, fun j ↦ (w j).1) := fun p w ↦ by
      ext j; refine Fin.cases ?_ ?_ j <;> simp [e_uv, e_u]
    have hcons2 : ∀ (p : ℝ × Ed) (w : Fin m → ℝ × Ed),
        (fun j : Fin (m + 1) ↦ (e_uv.symm (p, w) j).2) =
          e_v.symm (p.2, fun j ↦ (w j).2) := fun p w ↦ by
      ext j; refine Fin.cases ?_ ?_ j <;> simp [e_uv, e_v]
    simp_rw [hcons1, hcons2]
    have hinner : ∀ p : ℝ × Ed,
        (∫⁻ w : Fin m → ℝ × Ed, G (e_u.symm (p.1, fun j ↦ (w j).1))
            (e_v.symm (p.2, fun j ↦ (w j).2)) ∂(Measure.pi fun _ : Fin m ↦ U.prod V)) =
          ∫⁻ s : Fin m → ℝ, ∫⁻ y : Fin m → Ed, G (e_u.symm (p.1, s)) (e_v.symm (p.2, y))
            ∂(Measure.pi fun _ : Fin m ↦ V) ∂(Measure.pi fun _ : Fin m ↦ U) := fun p ↦
      ih (G := fun s y ↦ G (e_u.symm (p.1, s)) (e_v.symm (p.2, y)))
        (hG.comp ((e_u.symm.measurable.comp (measurable_const.prodMk measurable_fst)).prodMk
          (e_v.symm.measurable.comp (measurable_const.prodMk measurable_snd))))
    simp_rw [hinner]
    have hm_p : Measurable fun p : ℝ × Ed ↦
        ∫⁻ s : Fin m → ℝ, ∫⁻ y : Fin m → Ed, G (e_u.symm (p.1, s)) (e_v.symm (p.2, y))
          ∂(Measure.pi fun _ : Fin m ↦ V) ∂(Measure.pi fun _ : Fin m ↦ U) := by
      have hm4 : Measurable fun q : ((ℝ × Ed) × (Fin m → ℝ)) × (Fin m → Ed) ↦
          G (e_u.symm (q.1.1.1, q.1.2)) (e_v.symm (q.1.1.2, q.2)) :=
        hG.comp ((e_u.symm.measurable.comp
            (((measurable_fst.comp (measurable_fst.comp measurable_fst)).prodMk
              (measurable_snd.comp measurable_fst)))).prodMk
          (e_v.symm.measurable.comp
            ((measurable_snd.comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)))
      exact hm4.lintegral_prod_right'.lintegral_prod_right'
    rw [lintegral_prod _ hm_p.aemeasurable]
    have hswap : ∀ u : ℝ,
        (∫⁻ v : Ed, ∫⁻ s : Fin m → ℝ, ∫⁻ y : Fin m → Ed,
            G (e_u.symm (u, s)) (e_v.symm (v, y))
          ∂(Measure.pi fun _ : Fin m ↦ V) ∂(Measure.pi fun _ : Fin m ↦ U) ∂V) =
        ∫⁻ s : Fin m → ℝ, ∫⁻ v : Ed, ∫⁻ y : Fin m → Ed,
            G (e_u.symm (u, s)) (e_v.symm (v, y))
          ∂(Measure.pi fun _ : Fin m ↦ V) ∂V ∂(Measure.pi fun _ : Fin m ↦ U) := fun u ↦ by
      have hm_vs : Measurable (Function.uncurry fun (v : Ed) (s : Fin m → ℝ) ↦
          ∫⁻ y : Fin m → Ed, G (e_u.symm (u, s)) (e_v.symm (v, y))
            ∂(Measure.pi fun _ : Fin m ↦ V)) := by
        have hm3 : Measurable fun q : (Ed × (Fin m → ℝ)) × (Fin m → Ed) ↦
            G (e_u.symm (u, q.1.2)) (e_v.symm (q.1.1, q.2)) :=
          hG.comp ((e_u.symm.measurable.comp
              (measurable_const.prodMk (measurable_snd.comp measurable_fst))).prodMk
            (e_v.symm.measurable.comp
              ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
        exact hm3.lintegral_prod_right'
      exact lintegral_lintegral_swap hm_vs.aemeasurable
    simp_rw [hswap]
    have hfold_v : ∀ (u : ℝ) (s : Fin m → ℝ),
        (∫⁻ v : Ed, ∫⁻ y : Fin m → Ed, G (e_u.symm (u, s)) (e_v.symm (v, y))
          ∂(Measure.pi fun _ : Fin m ↦ V) ∂V) =
        ∫⁻ y' : Fin (m + 1) → Ed, G (e_u.symm (u, s)) y'
          ∂(Measure.pi fun _ : Fin (m + 1) ↦ V) := fun u s ↦ by
      have hm_y' : Measurable fun y' : Fin (m + 1) → Ed ↦ G (e_u.symm (u, s)) y' :=
        hG.comp (measurable_const.prodMk measurable_id)
      have hm_yc : Measurable fun q : Ed × (Fin m → Ed) ↦ G (e_u.symm (u, s)) (e_v.symm q) :=
        hm_y'.comp e_v.symm.measurable
      rw [← hmp_v.lintegral_comp hm_y', lintegral_prod _ hm_yc.aemeasurable]
    simp_rw [hfold_v]
    have hm_s' : Measurable fun s' : Fin (m + 1) → ℝ ↦
        ∫⁻ y' : Fin (m + 1) → Ed, G s' y' ∂(Measure.pi fun _ : Fin (m + 1) ↦ V) :=
      hG.lintegral_prod_right'
    have hm_sc : Measurable fun q : ℝ × (Fin m → ℝ) ↦
        ∫⁻ y' : Fin (m + 1) → Ed, G (e_u.symm q) y' ∂(Measure.pi fun _ : Fin (m + 1) ↦ V) :=
      hm_s'.comp e_u.symm.measurable
    rw [← hmp_u.lintegral_comp hm_s', lintegral_prod _ hm_sc.aemeasurable]

/-- **Poisson-mixture expectation formula** for `kineticPath (prmFiniteJumpPath · ω) 1` under
`smallJumpPrmLaw μ_fin`. -/
theorem lintegral_kineticPath_prmFiniteJumpPath (μ_fin : Measure Ed) [IsFiniteMeasure μ_fin]
    (hμ : 0 < μ_fin.real univ) {F : PhaseSpace d → ℝ≥0∞} (hF : Measurable F) :
    let lam := μ_fin.real univ
    let μ := (ENNReal.ofReal lam⁻¹) • μ_fin
    ∫⁻ ω, F (kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1) ∂smallJumpPrmLaw μ_fin =
      ∑' n : ℕ, if n = 0 then ENNReal.ofReal (Real.exp (-lam)) * F 0
        else ENNReal.ofReal (lam ^ n * Real.exp (-lam) / (n.factorial : ℝ)) *
          ∫⁻ s in Set.Icc (0 : Fin n → ℝ) 1, ∫⁻ y : Fin n → Ed,
            F (phaseVec (∑ j, s j • y j) (∑ j, y j)) ∂(Measure.pi fun _ ↦ μ) := by
  intro lam μ
  have hμ_ne0 : μ_fin univ ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hμ
  have hμ_cond : μ = ProbabilityTheory.cond μ_fin univ := by
    dsimp [μ, lam]
    rw [ProbabilityTheory.cond, Measure.restrict_univ, measureReal_def,
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hμ_ne0 (measure_ne_top μ_fin univ)),
      ENNReal.ofReal_toReal (measure_ne_top μ_fin univ)]
  have : IsProbabilityMeasure μ := hμ_cond ▸ cond_isProbabilityMeasure hμ_ne0
  let U₀ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  let U₁ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsProbabilityMeasure U₀ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]⟩
  have : IsProbabilityMeasure U₁ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  let Q : Measure (ℝ × Ed) := U₀.prod μ
  let A : Set (ℝ × Ed) := Ioc (0 : ℝ) 1 ×ˢ univ
  have hA : MeasurableSet A := measurableSet_Ioc.prod .univ
  let r : ℝ≥0 := ⟨lam, hμ.le⟩
  have hr_coe : (r : ℝ) = lam := rfl
  have : IsFiniteMeasure ((smallJumpIntensity μ_fin).restrict A) :=
    ⟨by rw [Measure.restrict_apply_univ, smallJumpIntensity_def, Measure.prod_prod]
        exact ENNReal.mul_lt_top
          ((Measure.restrict_apply_le _ _).trans_lt measure_Ioc_lt_top)
          (measure_lt_top μ_fin univ)⟩
  have hΛ_eq : (smallJumpIntensity μ_fin).restrict A = (r : ℝ≥0∞) • Q := by
    refine Measure.ext_prod fun {u v} hu hv ↦ ?_
    rw [Measure.restrict_apply (hu.prod hv), Set.prod_inter_prod, inter_univ,
      smallJumpIntensity_def, Measure.prod_prod,
      Measure.restrict_apply (hu.inter measurableSet_Ioc),
      inter_assoc, inter_eq_self_of_subset_left Ioc_subset_Ioi_self,
      smul_apply, Measure.prod_prod, smul_eq_mul, ← mul_assoc,
      mul_comm (r : ℝ≥0∞), mul_assoc]
    congr 1
    · rw [Measure.restrict_apply hu]
    · dsimp [μ]
      rw [smul_apply, smul_eq_mul, ← ENNReal.ofReal_coe_nnreal, hr_coe,
        ← mul_assoc, ← ENNReal.ofReal_mul hμ.le, mul_inv_cancel₀ hμ.ne', ENNReal.ofReal_one,
        one_mul]
  have hPRM_A : IsPoissonRandomMeasure (smallJumpPrmLaw μ_fin) (fun ω ↦ ω.restrict A)
      ((r : ℝ≥0∞) • Q) := hΛ_eq ▸ ((isPRM_smallJumpPrmLaw μ_fin).restrict hA)
  have hPRM_fin : IsPoissonRandomMeasure (finitePoissonLaw r Q) id ((r : ℝ≥0∞) • Q) :=
    TauCeti.Probability.isPoissonRandomMeasure_of_laplaceFunctional measurable_id
      fun _ ↦ TauCeti.Probability.laplaceFunctional_finitePoissonLaw r Q
  have hid_eq := (hPRM_A.identDistrib hPRM_fin).map_eq
  rw [Measure.map_id] at hid_eq
  let kin : Measure (ℝ × Ed) → PhaseSpace d :=
    fun ξ ↦ kineticPath (fun s ↦ prmFiniteJumpPath s ξ) 1
  have hkin_meas : Measurable kin := measurable_kineticPath_prmFiniteJumpPath zero_le_one
  have hae_res : (fun ω ↦ F (kin ω)) =ᵐ[smallJumpPrmLaw μ_fin]
      fun ω ↦ F (kin (ω.restrict A)) := by
    filter_upwards [ae_mem_prmFiniteGoodSet μ_fin] with ω hω
    have hωA : ω.restrict A ∈ prmFiniteGoodSet := fun N ↦ by
      rw [Measure.restrict_comm ((measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) N)).prod .univ)]
      exact lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl) (hω N)
    have hpath_eq : ∀ s ∈ Icc (0 : ℝ) 1,
        prmFiniteJumpPath s ω = prmFiniteJumpPath s (ω.restrict A) := fun s hs ↦ by
      have hres_s : (ω.restrict A).restrict (Ioc 0 s ×ˢ univ) = ω.restrict (Ioc 0 s ×ˢ univ) := by
        rw [Measure.restrict_restrict (measurableSet_Ioc.prod .univ), Set.prod_inter_prod,
          inter_univ, inter_eq_self_of_subset_left (Ioc_subset_Ioc_right hs.2)]
      ext i
      classical
      simp [prmFiniteJumpPath, hω, hωA, hs.1, prmCoordSum_def, prmCoordPos_def,
        prmCoordNeg_def, hres_s]
    have hint_eq : ∫ s in (0 : ℝ)..1, prmFiniteJumpPath s ω =
        ∫ s in (0 : ℝ)..1, prmFiniteJumpPath s (ω.restrict A) := by
      rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hpath_eq s ⟨hs.1.le, hs.2⟩
    congr 1
    exact phaseSpace_ext hint_eq (hpath_eq 1 ⟨zero_le_one, le_rfl⟩)
  have hlmap := lintegral_map (μ := smallJumpPrmLaw μ_fin) (f := fun ξ ↦ F (kin ξ))
    (hF.comp hkin_meas) hPRM_A.measurable
  rw [lintegral_congr_ae hae_res, ← hlmap, hid_eq,
    TauCeti.Probability.lintegral_finitePoissonLaw r Q (g := fun a ↦ F (kin a))
      (hF.comp hkin_meas)]
  have hterm_eval : ∀ n : ℕ,
      (∫⁻ x : ℕ → ℝ × Ed, F (kin (∑ i ∈ Finset.range n, Measure.dirac (x i)))
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) =
      if n = 0 then F 0
      else ∫⁻ s in Set.Icc (0 : Fin n → ℝ) 1, ∫⁻ y : Fin n → Ed,
        F (phaseVec (∑ j, s j • y j) (∑ j, y j)) ∂(Measure.pi fun _ ↦ μ) := by
    intro n
    cases n with
    | zero =>
      simp only [↓reduceIte, Finset.range_zero, Finset.sum_empty]
      have h0 : kin 0 = 0 := by
        have hpath0 : ∀ s : ℝ, prmFiniteJumpPath (d := d) s 0 = 0 := fun s ↦ by
          by_cases hs : 0 ≤ s
          · have h0g : (0 : Measure (ℝ × Ed)) ∈ prmFiniteGoodSet := fun N ↦ by simp
            ext i; classical simp [prmFiniteJumpPath, h0g, hs, prmCoordSum_def,
              prmCoordPos_def, prmCoordNeg_def]
          · exact prmFiniteJumpPath_of_neg (not_le.1 hs) 0
        simp [kin, kineticPath_def, hpath0]
      simp [h0]
    | succ m =>
      let n := m + 1
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have hae_Ioc : ∀ᵐ x : ℕ → ℝ × Ed ∂Measure.infinitePi (fun _ : ℕ ↦ Q),
          ∀ j : Fin n, (x j.1).1 ∈ Ioc (0 : ℝ) 1 := by
        rw [ae_all_iff]
        intro j
        have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) j.1
        have hQ_Ioc : ∀ᵐ p : ℝ × Ed ∂Q, p.1 ∈ Ioc (0 : ℝ) 1 := by
          have hset : {p : ℝ × Ed | p.1 ∉ Ioc (0 : ℝ) 1} = (Ioc (0 : ℝ) 1)ᶜ ×ˢ univ := by
            ext p; simp
          rw [ae_iff, hset]
          dsimp [Q]
          rw [Measure.prod_prod]
          simp [U₀, Measure.restrict_apply measurableSet_Ioc.compl]
        exact hmp.quasiMeasurePreserving.tendsto_ae.eventually hQ_Ioc
      have hae_kin : (fun x : ℕ → ℝ × Ed ↦ F (kin (∑ i ∈ Finset.range n, Measure.dirac (x i)))) =ᵐ[
            Measure.infinitePi (fun _ : ℕ ↦ Q)]
          fun x ↦ F (phaseVec (∑ j : Fin n, (1 - (x j.1).1) • (x j.1).2)
            (∑ j : Fin n, (x j.1).2)) := by
        filter_upwards [hae_Ioc] with x hx
        let ξ : Measure (ℝ × Ed) := ∑ i ∈ Finset.range n, Measure.dirac (x i)
        have hξ_good : ξ ∈ prmFiniteGoodSet := fun N ↦ by
          refine lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl) ?_
          have hsum : ∫⁻ p, ENNReal.ofReal ‖p.2‖ ∂ξ =
              ∑ i ∈ Finset.range n, ENNReal.ofReal ‖(x i).2‖ := by
            dsimp [ξ]; clear hx
            induction n with
            | zero => simp
            | succ k ih =>
              rw [Finset.sum_range_succ, Finset.sum_range_succ, lintegral_add_measure,
                lintegral_dirac' (x k) (f := fun a : ℝ × Ed ↦ ENNReal.ofReal ‖a.2‖)
                  (ENNReal.measurable_ofReal.comp
                    (continuous_norm.measurable.comp measurable_snd)), ih]
          rw [hsum]
          exact ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.ofReal_lt_top
        have hξ_val : ∀ s : ℝ, 0 ≤ s → prmFiniteJumpPath s ξ =
            ∑ i ∈ Finset.range n, if (x i).1 ∈ Ioc 0 s then (x i).2 else 0 := fun s hs ↦ by
          have hlin_dirac : ∀ (g : Ed → ℝ), Measurable g → (∀ y, 0 ≤ g y) →
              (∫⁻ p in Ioc 0 s ×ˢ univ, ENNReal.ofReal (g p.2) ∂ξ).toReal =
                ∑ i ∈ Finset.range n, if (x i).1 ∈ Ioc 0 s then g (x i).2 else 0 := by
            intro g hg hgn
            have hind_m : Measurable ((Ioc (0 : ℝ) s ×ˢ (univ : Set Ed)).indicator
                fun p ↦ ENNReal.ofReal (g p.2)) :=
              (hg.ennreal_ofReal.comp measurable_snd).indicator (measurableSet_Ioc.prod .univ)
            rw [← lintegral_indicator (measurableSet_Ioc.prod .univ)]
            have hsum : (∫⁻ p, (Ioc (0 : ℝ) s ×ˢ (univ : Set Ed)).indicator
                  (fun q ↦ ENNReal.ofReal (g q.2)) p ∂ξ) =
                ∑ i ∈ Finset.range n, ENNReal.ofReal
                  (if (x i).1 ∈ Ioc 0 s then g (x i).2 else 0) := by
              dsimp [ξ]; clear hx hξ_good
              induction n with
              | zero => simp
              | succ k ih =>
                rw [Finset.sum_range_succ, Finset.sum_range_succ, lintegral_add_measure,
                  lintegral_dirac' _ hind_m, ih]
                congr 1
                by_cases hmem : (x k).1 ∈ Ioc 0 s <;> simp [hmem]
            rw [hsum, ENNReal.toReal_sum fun _ _ ↦ ENNReal.ofReal_ne_top]
            exact Finset.sum_congr rfl fun i _ ↦ ENNReal.toReal_ofReal
              (by split_ifs <;> [exact hgn _; exact le_rfl])
          ext k
          have hp := hlin_dirac (fun y ↦ max (y k) 0)
            (((EuclideanSpace.proj k).continuous.measurable).max measurable_const)
            (fun _ ↦ le_max_right _ _)
          have hn := hlin_dirac (fun y ↦ max (-y k) 0)
            ((((EuclideanSpace.proj k).continuous.measurable).neg).max measurable_const)
            (fun _ ↦ le_max_right _ _)
          have happly_sum : (∑ i ∈ Finset.range n,
              if (x i).1 ∈ Ioc 0 s then (x i).2 else 0) k =
              ∑ i ∈ Finset.range n, if (x i).1 ∈ Ioc 0 s then (x i).2 k else 0 := by
            clear hx hξ_good hp hn hlin_dirac
            induction n with
            | zero => rfl
            | succ l ih =>
              rw [Finset.sum_range_succ, Finset.sum_range_succ, PiLp.add_apply, ih]
              congr 1; split_ifs <;> rfl
          classical
          simp only [prmFiniteJumpPath, hξ_good, hs, and_self, ↓reduceIte, prmVecSum_apply,
            prmCoordSum_def, prmCoordPos_def, prmCoordNeg_def, hp, hn, happly_sum,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          split_ifs
          · exact max_zero_sub_max_neg_zero_eq_self ((x i).2 k)
          · ring
        have hvel : prmFiniteJumpPath 1 ξ = ∑ j : Fin n, (x j.1).2 := by
          rw [hξ_val 1 zero_le_one, ← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun j _ ↦ ite_eq_left_iff.2 fun h ↦ absurd (hx j) h
        have hpos : ∫ s in (0 : ℝ)..1, prmFiniteJumpPath s ξ =
            ∑ j : Fin n, (1 - (x j.1).1) • (x j.1).2 := by
          rw [intervalIntegral.integral_of_le zero_le_one,
            setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ hξ_val s hs.1.le]
          have hint_j : ∀ j : Fin n,
              IntegrableOn (fun s : ℝ ↦ (Icc (x j.1).1 1).indicator (fun _ ↦ (x j.1).2) s)
                (Ioc 0 1) := fun j ↦
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)
              (C := (x j.1).2)).indicator measurableSet_Icc
          have hcongr : ∫ s in Ioc (0 : ℝ) 1,
                (∑ i ∈ Finset.range n, if (x i).1 ∈ Ioc 0 s then (x i).2 else 0) =
              ∫ s in Ioc (0 : ℝ) 1,
                ∑ j : Fin n, (Icc (x j.1).1 1).indicator (fun _ ↦ (x j.1).2) s := by
            refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
            rw [← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hxj := hx j
            by_cases hle : (x j.1).1 ≤ s
            · rw [ite_eq_left_iff.2 fun h ↦ absurd ⟨hxj.1, hle⟩ h,
                Set.indicator_of_mem (s := Icc (x j.1).1 1) ⟨hle, hs.2⟩]
            · rw [ite_eq_right_iff.2 fun h ↦ absurd h.2 hle,
                Set.indicator_of_notMem (s := Icc (x j.1).1 1) fun h ↦ hle h.1]
          rw [hcongr, integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hxj := hx j
          rw [integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
            setIntegral_const]
          have hinter : Icc (x j.1).1 1 ∩ Ioc 0 1 = Icc (x j.1).1 1 :=
            inter_eq_left.2 fun u hu ↦ ⟨lt_of_lt_of_le hxj.1 hu.1, hu.2⟩
          rw [measureReal_def, hinter, Real.volume_Icc,
            ENNReal.toReal_ofReal (sub_nonneg.2 hxj.2)]
        congr 1
        exact phaseSpace_ext hpos hvel
      rw [lintegral_congr_ae hae_kin]
      have hm_refl : Measurable fun u : ℝ ↦ 1 - u := by fun_prop
      have hm_coord : Measurable fun p : ℝ × Ed ↦ (1 - p.1, p.2) := by fun_prop
      have hrefl_map : U₀.map (fun u : ℝ ↦ 1 - u) = U₁ := by
        ext E hE
        rw [Measure.map_apply hm_refl hE]
        have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' E ∩ Ioc 0 1 =
            (fun u : ℝ ↦ 1 - u) ⁻¹' (E ∩ Ico 0 1) := by
          ext u; simp only [mem_inter_iff, mem_preimage, mem_Ioc, mem_Ico]
          exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩,
            fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
        rw [Measure.restrict_apply (hE.preimage hm_refl), hpre,
          (Measure.measurePreserving_sub_left volume (1 : ℝ)).measure_preimage
            (hE.inter measurableSet_Ico).nullMeasurableSet,
          ← Measure.restrict_apply hE, Measure.restrict_congr_set Ico_ae_eq_Icc]
      have hcoord_map : Q.map (fun p : ℝ × Ed ↦ (1 - p.1, p.2)) = U₁.prod μ := by
        have h := Measure.map_prod_map U₀ μ hm_refl measurable_id
        simpa only [Prod.map_def, id_eq, Measure.map_id, hrefl_map] using h.symm
      let proj_fin : (ℕ → ℝ × Ed) → (Fin n → ℝ × Ed) :=
        fun x j ↦ (1 - (x j.1).1, (x j.1).2)
      have hproj_meas : Measurable proj_fin :=
        measurable_pi_iff.2 fun j ↦ hm_coord.comp (measurable_pi_apply j.1)
      have hproj_law : (Measure.infinitePi (fun _ : ℕ ↦ Q)).map proj_fin =
          Measure.pi (fun _ : Fin n ↦ U₁.prod μ) := by
        have hind := ((TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ Q).precomp
          (Fin.val_injective (n := n))).comp (fun _ (p : ℝ × Ed) ↦ (1 - p.1, p.2))
          (fun _ ↦ hm_coord)
        exact (hind.hasLaw_pi fun j ↦
          ⟨(hm_coord.comp (measurable_pi_apply j.1)).aemeasurable, by
            rw [← Measure.map_map hm_coord (measurable_pi_apply j.1),
              (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) j.1).map_eq, hcoord_map]⟩).map_eq
      let G : (Fin n → ℝ) → (Fin n → Ed) → ℝ≥0∞ :=
        fun s y ↦ F (phaseVec (∑ j, s j • y j) (∑ j, y j))
      have hG_meas : Measurable (Function.uncurry G) :=
        hF.comp (Measurable.phaseVec
          (Finset.measurable_fun_sum _ fun j _ ↦
            ((measurable_pi_apply j).comp measurable_fst).smul
              ((measurable_pi_apply j).comp measurable_snd))
          (Finset.measurable_fun_sum _ fun j _ ↦ (measurable_pi_apply j).comp measurable_snd))
      have hm_w : Measurable fun w : Fin n → ℝ × Ed ↦ G (fun j ↦ (w j).1) (fun j ↦ (w j).2) :=
        hG_meas.comp
          ((measurable_pi_iff.2 fun j ↦ measurable_fst.comp (measurable_pi_apply j)).prodMk
          (measurable_pi_iff.2 fun j ↦ measurable_snd.comp (measurable_pi_apply j)))
      have hlhs : (∫⁻ x : ℕ → ℝ × Ed,
            F (phaseVec (∑ j : Fin n, (1 - (x j.1).1) • (x j.1).2) (∑ j : Fin n, (x j.1).2))
            ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) =
          ∫⁻ w : Fin n → ℝ × Ed, G (fun j ↦ (w j).1) (fun j ↦ (w j).2)
            ∂Measure.pi (fun _ : Fin n ↦ U₁.prod μ) := by
        rw [← hproj_law, lintegral_map hm_w hproj_meas]
      have hpi_U₁ : Measure.pi (fun _ : Fin n ↦ U₁) =
          (volume : Measure (Fin n → ℝ)).restrict (Set.Icc (0 : Fin n → ℝ) 1) := by
        dsimp [U₁]
        rw [← Measure.restrict_pi_pi, Set.pi_univ_Icc]
        rfl
      rw [hlhs, lintegral_pi_prod_unzip n hG_meas, hpi_U₁]
  simp_rw [hterm_eval]
  rw [lintegral_countable' fun n ↦
    if n = 0 then F 0
    else ∫⁻ s in Set.Icc (0 : Fin n → ℝ) 1, ∫⁻ y : Fin n → Ed,
      F (phaseVec (∑ j, s j • y j) (∑ j, y j)) ∂(Measure.pi fun _ ↦ μ)]
  refine tsum_congr fun n ↦ ?_
  have hpmf : poissonMeasure r {n} =
      ENNReal.ofReal (lam ^ n * Real.exp (-lam) / (n.factorial : ℝ)) := by
    rw [poissonMeasure_singleton, hr_coe]
    congr 1; ring
  rw [hpmf]
  split_ifs with hn
  · subst hn; simp [mul_comm]
  · ring

/-- **Exact cube-probability equivalence** between `prmFiniteJumpPath` on `smallJumpPrmLaw μ_fin`
and `compoundPoissonPath` on `compoundPoissonLaw μ_fin`. -/
theorem prob_prmFiniteJumpPath_mem_phaseCube_eq (μ_fin : Measure Ed) [IsFiniteMeasure μ_fin]
    (hμ : 0 < μ_fin.real univ) (r : ℝ) (z : PhaseSpace d) :
    (smallJumpPrmLaw μ_fin).real
        {ω | kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1 ∈ phaseCube r z} =
      (compoundPoissonLaw μ_fin).real
        {ω | kineticPath (fun s ↦ compoundPoissonPath s ω) 1 ∈ phaseCube r z} := by
  let lam := μ_fin.real univ
  let μ := (ENNReal.ofReal lam⁻¹) • μ_fin
  have hμ_ne0 : μ_fin univ ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hμ
  have hμ_cond : μ = ProbabilityTheory.cond μ_fin univ := by
    dsimp [μ, lam]
    rw [ProbabilityTheory.cond, Measure.restrict_univ, measureReal_def,
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hμ_ne0 (measure_ne_top μ_fin univ)),
      ENNReal.ofReal_toReal (measure_ne_top μ_fin univ)]
  have : IsProbabilityMeasure μ := hμ_cond ▸ cond_isProbabilityMeasure hμ_ne0
  rw [prob_kineticPath_compoundPoisson_mem_phaseCube μ_fin hμ r z]
  have hmeas_ev : MeasurableSet
      {ω : Measure (ℝ × Ed) | kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1 ∈ phaseCube r z} :=
    (measurableSet_phaseCube r z).preimage (measurable_kineticPath_prmFiniteJumpPath zero_le_one)
  have hlin := lintegral_kineticPath_prmFiniteJumpPath μ_fin hμ
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator (measurableSet_phaseCube r z))
  change (∫⁻ ω, (phaseCube r z).indicator (fun _ ↦ (1 : ℝ≥0∞))
        (kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1) ∂smallJumpPrmLaw μ_fin) =
      ∑' n : ℕ, if n = 0 then
          ENNReal.ofReal (Real.exp (-lam)) * (phaseCube r z).indicator (fun _ ↦ (1 : ℝ≥0∞)) 0
        else ENNReal.ofReal (lam ^ n * Real.exp (-lam) / (n.factorial : ℝ)) *
          ∫⁻ s in Set.Icc (0 : Fin n → ℝ) 1, ∫⁻ y : Fin n → Ed,
            (phaseCube r z).indicator (fun _ ↦ (1 : ℝ≥0∞))
              (phaseVec (∑ j, s j • y j) (∑ j, y j)) ∂(Measure.pi fun _ ↦ μ) at hlin
  have hlhs_ind : (∫⁻ ω, (phaseCube r z).indicator (fun _ ↦ (1 : ℝ≥0∞))
        (kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1) ∂smallJumpPrmLaw μ_fin) =
      smallJumpPrmLaw μ_fin
        {ω | kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1 ∈ phaseCube r z} := by
    rw [← lintegral_indicator_one hmeas_ev]
    refine lintegral_congr fun ω ↦ ?_
    by_cases h : kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1 ∈ phaseCube r z
    · have h' : ω ∈ {ω | kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1 ∈ phaseCube r z} := h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h']; rfl
    · have h' : ω ∉ {ω | kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1 ∈ phaseCube r z} := h
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  rw [hlhs_ind] at hlin
  rw [measureReal_def, hlin]
  have hterm_eq : ∀ n : ℕ,
      (if n = 0 then
          ENNReal.ofReal (Real.exp (-lam)) *
            (phaseCube r z).indicator (fun _ ↦ (1 : ℝ≥0∞)) 0
        else
          ENNReal.ofReal (lam ^ n * Real.exp (-lam) / (n.factorial : ℝ)) *
            ∫⁻ s in Set.Icc (0 : Fin n → ℝ) 1, ∫⁻ y : Fin n → Ed,
              (phaseCube r z).indicator (fun _ ↦ (1 : ℝ≥0∞))
                (phaseVec (∑ j, s j • y j) (∑ j, y j)) ∂(Measure.pi fun _ ↦ μ)) =
      ENNReal.ofReal (if n = 0 then (phaseCube r z).indicator (fun _ ↦ Real.exp (-lam)) 0
        else (lam ^ n * Real.exp (-lam) / (n.factorial : ℝ)) *
          ∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
            ({y : Fin n → Ed | ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) r ∧
                ∑ j, y j ∈ Metric.closedBall (phaseVel z) r}).indicator (fun _ ↦ (1 : ℝ)) y
            ∂(Measure.pi fun _ ↦ μ)) := by
    intro n
    split_ifs with hn
    · by_cases h0 : (0 : PhaseSpace d) ∈ phaseCube r z <;> simp [h0]
    · have hinner_s : ∀ s : Fin n → ℝ,
          (∫⁻ y : Fin n → Ed, (phaseCube r z).indicator (fun _ ↦ (1 : ℝ≥0∞))
              (phaseVec (∑ j, s j • y j) (∑ j, y j)) ∂(Measure.pi fun _ ↦ μ)) =
            ENNReal.ofReal (∫ y : Fin n → Ed,
              ({y : Fin n → Ed | ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) r ∧
                  ∑ j, y j ∈ Metric.closedBall (phaseVel z) r}).indicator (fun _ ↦ (1 : ℝ)) y
              ∂(Measure.pi fun _ ↦ μ)) := fun s ↦ by
        let Sy : Set (Fin n → Ed) :=
          {y | ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) r ∧
            ∑ j, y j ∈ Metric.closedBall (phaseVel z) r}
        have hSy_meas : MeasurableSet Sy :=
          (measurableSet_closedBall.preimage
              (Finset.measurable_fun_sum _ fun j _ ↦
                (measurable_pi_apply j).const_smul (s j))).inter
            (measurableSet_closedBall.preimage
              (Finset.measurable_fun_sum _ fun j _ ↦ measurable_pi_apply j))
        have hind_eq : (fun y : Fin n → Ed ↦ (phaseCube r z).indicator (fun _ ↦ (1 : ℝ≥0∞))
              (phaseVec (∑ j, s j • y j) (∑ j, y j))) =
            fun y ↦ ENNReal.ofReal (Sy.indicator (fun _ ↦ (1 : ℝ)) y) := by
          ext y
          have hiff : phaseVec (∑ j, s j • y j) (∑ j, y j) ∈ phaseCube r z ↔ y ∈ Sy := by
            simp [Sy, mem_phaseCube, Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
          by_cases hy : y ∈ Sy
          · rw [Set.indicator_of_mem (hiff.2 hy), Set.indicator_of_mem hy, ENNReal.ofReal_one]
          · rw [Set.indicator_of_notMem fun h ↦ hy (hiff.1 h), Set.indicator_of_notMem hy,
              ENNReal.ofReal_zero]
        rw [hind_eq, ofReal_integral_eq_lintegral_ofReal
          ((integrable_const (1 : ℝ)).indicator hSy_meas)
          (ae_of_all _ fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y)]
      simp_rw [hinner_s]
      let gs : (Fin n → ℝ) → ℝ := fun s ↦
        ∫ y : Fin n → Ed,
          ({y : Fin n → Ed | ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) r ∧
              ∑ j, y j ∈ Metric.closedBall (phaseVel z) r}).indicator (fun _ ↦ (1 : ℝ)) y
          ∂(Measure.pi fun _ ↦ μ)
      have hgs_nn : ∀ s, 0 ≤ gs s := fun s ↦
        integral_nonneg fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y
      have hgs_le : ∀ s, gs s ≤ 1 := fun s ↦ by
        calc gs s ≤ ∫ _y : Fin n → Ed, (1 : ℝ) ∂(Measure.pi fun _ ↦ μ) :=
              integral_mono ((integrable_const (1 : ℝ)).indicator
                ((measurableSet_closedBall.preimage
                  (Finset.measurable_fun_sum _ fun j _ ↦
                    (measurable_pi_apply j).const_smul (s j))).inter
                  (measurableSet_closedBall.preimage
                    (Finset.measurable_fun_sum _ fun j _ ↦ measurable_pi_apply j))))
                (integrable_const 1) fun y ↦
                  Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
          _ = 1 := by simp
      have hgs_meas : Measurable gs := by
        have hm2 : Measurable fun p : (Fin n → ℝ) × (Fin n → Ed) ↦
            ({q : (Fin n → ℝ) × (Fin n → Ed) |
              ∑ j, q.1 j • q.2 j ∈ Metric.closedBall (phasePos z) r ∧
                ∑ j, q.2 j ∈ Metric.closedBall (phaseVel z) r}).indicator (fun _ ↦ (1 : ℝ)) p :=
          measurable_const.indicator
            ((measurableSet_closedBall.preimage
                (Finset.measurable_fun_sum _ fun j _ ↦
                  ((measurable_pi_apply j).comp measurable_fst).smul
                    ((measurable_pi_apply j).comp measurable_snd))).inter
              (measurableSet_closedBall.preimage
                (Finset.measurable_fun_sum _ fun j _ ↦
                  (measurable_pi_apply j).comp measurable_snd)))
        exact hm2.stronglyMeasurable.integral_prod_right'.measurable
      have hIcc_fin : (volume : Measure (Fin n → ℝ)) (Set.Icc (0 : Fin n → ℝ) 1) < ∞ := by
        rw [← Set.pi_univ_Icc, volume_pi, Measure.pi_pi]
        exact ENNReal.prod_lt_top fun _ _ ↦ by simp
      have hgs_int : IntegrableOn gs (Set.Icc (0 : Fin n → ℝ) 1) volume := by
        have : IsFiniteMeasure ((volume : Measure (Fin n → ℝ)).restrict
            (Set.Icc (0 : Fin n → ℝ) 1)) := isFiniteMeasure_restrict.2 hIcc_fin.ne
        exact Integrable.of_bound hgs_meas.aestronglyMeasurable 1
          (ae_of_all _ fun s ↦ by rw [Real.norm_of_nonneg (hgs_nn s)]; exact hgs_le s)
      rw [← ofReal_integral_eq_lintegral_ofReal hgs_int (ae_of_all _ hgs_nn),
        ← ENNReal.ofReal_mul (by positivity)]
  simp_rw [hterm_eq]
  let a : ℕ → ℝ := fun n ↦
    if n = 0 then (phaseCube r z).indicator (fun _ ↦ Real.exp (-lam)) 0
    else (lam ^ n * Real.exp (-lam) / (n.factorial : ℝ)) *
      ∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
        ({y : Fin n → Ed | ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) r ∧
            ∑ j, y j ∈ Metric.closedBall (phaseVel z) r}).indicator (fun _ ↦ (1 : ℝ)) y
        ∂(Measure.pi fun _ ↦ μ)
  have ha_nn : ∀ n, 0 ≤ a n := fun n ↦ by
    dsimp [a]; split_ifs
    · exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) 0
    · exact mul_nonneg (by positivity)
        (setIntegral_nonneg measurableSet_Icc fun _ _ ↦
          integral_nonneg fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
  have ha_sum : Summable a := by
    have hdom : ∀ n, a n ≤ lam ^ n * Real.exp (-lam) / (n.factorial : ℝ) := fun n ↦ by
      dsimp [a]; split_ifs with hn
      · subst hn; simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]
        exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ (Real.exp_pos _).le)
      · refine mul_le_of_le_one_right (by positivity) ?_
        have hvol1 : (volume : Measure (Fin n → ℝ)).real (Set.Icc (0 : Fin n → ℝ) 1) = 1 := by
          rw [measureReal_def, ← Set.pi_univ_Icc, volume_pi, Measure.pi_pi]
          simp
        calc (∫ s in Set.Icc (0 : Fin n → ℝ) 1, ∫ y : Fin n → Ed,
              ({y : Fin n → Ed | ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) r ∧
                  ∑ j, y j ∈ Metric.closedBall (phaseVel z) r}).indicator (fun _ ↦ (1 : ℝ)) y
              ∂(Measure.pi fun _ ↦ μ))
            ≤ ∫ _s in Set.Icc (0 : Fin n → ℝ) 1, (1 : ℝ) := by
              refine setIntegral_mono_on ?_
                (integrableOn_const (by
                  rw [← Set.pi_univ_Icc, volume_pi, Measure.pi_pi]
                  exact (ENNReal.prod_lt_top fun _ _ ↦ by simp).ne))
                measurableSet_Icc fun s _ ↦ ?_
              · have hIcc_fin : (volume : Measure (Fin n → ℝ)) (Set.Icc (0 : Fin n → ℝ) 1) < ∞ := by
                  rw [← Set.pi_univ_Icc, volume_pi, Measure.pi_pi]
                  exact ENNReal.prod_lt_top fun _ _ ↦ by simp
                have : IsFiniteMeasure ((volume : Measure (Fin n → ℝ)).restrict
                    (Set.Icc (0 : Fin n → ℝ) 1)) := isFiniteMeasure_restrict.2 hIcc_fin.ne
                have hm2 : Measurable fun p : (Fin n → ℝ) × (Fin n → Ed) ↦
                    ({q : (Fin n → ℝ) × (Fin n → Ed) |
                      ∑ j, q.1 j • q.2 j ∈ Metric.closedBall (phasePos z) r ∧
                        ∑ j, q.2 j ∈ Metric.closedBall (phaseVel z) r}).indicator
                      (fun _ ↦ (1 : ℝ)) p :=
                  measurable_const.indicator
                    ((measurableSet_closedBall.preimage
                        (Finset.measurable_fun_sum _ fun j _ ↦
                          ((measurable_pi_apply j).comp measurable_fst).smul
                            ((measurable_pi_apply j).comp measurable_snd))).inter
                      (measurableSet_closedBall.preimage
                        (Finset.measurable_fun_sum _ fun j _ ↦
                          (measurable_pi_apply j).comp measurable_snd)))
                have hm1 : Measurable fun s : Fin n → ℝ ↦ ∫ y : Fin n → Ed,
                    ({y : Fin n → Ed | ∑ j, s j • y j ∈ Metric.closedBall (phasePos z) r ∧
                        ∑ j, y j ∈ Metric.closedBall (phaseVel z) r}).indicator
                      (fun _ ↦ (1 : ℝ)) y ∂(Measure.pi fun _ ↦ μ) :=
                  hm2.stronglyMeasurable.integral_prod_right'.measurable
                exact Integrable.of_bound hm1.aestronglyMeasurable 1 (ae_of_all _ fun s ↦ by
                  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦
                    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)]
                  calc _ ≤ ∫ _y : Fin n → Ed, (1 : ℝ) ∂(Measure.pi fun _ ↦ μ) :=
                        integral_mono ((integrable_const (1 : ℝ)).indicator
                          ((measurableSet_closedBall.preimage
                            (Finset.measurable_fun_sum _ fun j _ ↦
                              (measurable_pi_apply j).const_smul (s j))).inter
                            (measurableSet_closedBall.preimage
                              (Finset.measurable_fun_sum _ fun j _ ↦ measurable_pi_apply j))))
                          (integrable_const 1) fun _ ↦
                            Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
                    _ = 1 := by simp)
              · calc _ ≤ ∫ _y : Fin n → Ed, (1 : ℝ) ∂(Measure.pi fun _ ↦ μ) :=
                      integral_mono ((integrable_const (1 : ℝ)).indicator
                        ((measurableSet_closedBall.preimage
                          (Finset.measurable_fun_sum _ fun j _ ↦
                            (measurable_pi_apply j).const_smul (s j))).inter
                          (measurableSet_closedBall.preimage
                            (Finset.measurable_fun_sum _ fun j _ ↦ measurable_pi_apply j))))
                        (integrable_const 1) fun _ ↦
                          Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
                  _ = 1 := by simp
          _ = 1 := by simp [hvol1]
    have hexp_sum : Summable fun n : ℕ ↦ lam ^ n * Real.exp (-lam) / (n.factorial : ℝ) := by
      have h1 : (fun n : ℕ ↦ lam ^ n * Real.exp (-lam) / (n.factorial : ℝ)) =
          fun n ↦ Real.exp (-lam) * (lam ^ n / (n.factorial : ℝ)) := funext fun n ↦ by ring
      rw [h1]
      exact (Real.summable_pow_div_factorial lam).mul_left _
    exact Summable.of_nonneg_of_le ha_nn hdom hexp_sum
  change (∑' n : ℕ, ENNReal.ofReal (a n)).toReal = ∑' n : ℕ, a n
  rw [← ENNReal.ofReal_tsum_of_nonneg ha_nn ha_sum,
    ENNReal.toReal_ofReal (tsum_nonneg ha_nn)]

/-- **Two-sided Lemma 2.3 bounds transferred to `prmFiniteJumpPath`** on `smallJumpPrmLaw`. -/
theorem prob_prmFiniteJumpPath_largeJump_bounds (hd : 1 ≤ d) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) :
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ), 1 ≤ hκ.κ₀ →
      ∀ z : PhaseSpace d,
        (@smallJumpPrmLaw d (largeJumpMeasure1 α κ)
            (largeJumpMeasure1_isFiniteMeasure hd hα0 hα2 hκ).toSigmaFinite).real
            {ω | kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1 ∈ phaseCube 1 z} ≤
          C₁ * hκ.κ₁ ^ (2 + 2 * (d : ℝ) + 2 * α) * kineticKernelN ((d : ℝ) + α) z) ∧
    (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ), 1 ≤ hκ.κ₀ →
      ∀ z : PhaseSpace d,
        C₀ * Real.exp (-cZero d α * hκ.κ₁) * kineticKernelN ((d : ℝ) + α) z ≤
          (@smallJumpPrmLaw d (largeJumpMeasure1 α κ)
              (largeJumpMeasure1_isFiniteMeasure hd hα0 hα2 hκ).toSigmaFinite).real
            {ω | kineticPath (fun s ↦ prmFiniteJumpPath s ω) 1 ∈ phaseCube 1 z}) := by
  obtain ⟨C₀, C₁, hC₀_pos, hC₁_pos, hbounds⟩ :=
    prob_largeJump_mem_phaseCube_profile_bounds hd hα0 hα2
  have hmass_pos : ∀ {κ : Ed → ℝ} (hκ : IsStableLikeKernel κ),
      0 < (largeJumpMeasure1 α κ).real univ := fun {κ} hκ ↦ by
    have hb := (largeJumpMass_bounds hd hα0 hα2 hκ).1
    exact lt_of_lt_of_le (mul_pos (cZero_pos hd hα0) hκ.κ₀_pos) hb
  refine ⟨⟨C₁, hC₁_pos, fun {κ} hκ hκ₀ z ↦ ?_⟩, ⟨C₀, hC₀_pos, fun {κ} hκ hκ₀ z ↦ ?_⟩⟩
  · have := largeJumpMeasure1_isFiniteMeasure hd hα0 hα2 hκ
    rw [prob_prmFiniteJumpPath_mem_phaseCube_eq (largeJumpMeasure1 α κ) (hmass_pos hκ) 1 z]
    exact (hbounds hκ hκ₀ z).2
  · have := largeJumpMeasure1_isFiniteMeasure hd hα0 hα2 hκ
    rw [prob_prmFiniteJumpPath_mem_phaseCube_eq (largeJumpMeasure1 α κ) (hmass_pos hκ) 1 z]
    exact (hbounds hκ hκ₀ z).1

end PoissonMixtureBridge

end Papers.arxiv_2410_18614
