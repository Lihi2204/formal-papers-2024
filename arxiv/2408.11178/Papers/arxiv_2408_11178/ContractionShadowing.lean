module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Bian, Jeroen S. W. Lamb, Tiago
   Pereira, "Mean-field and Fluctuations for Hub Dynamics in Heterogeneous Random Networks",
   arXiv:2408.11178, https://arxiv.org/abs/2408.11178, DOI:
   https://doi.org/10.1007/s00220-025-05335-0. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Ergodic.RandomDynamicalSystem.Letac
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2408_11178.StarReduction

import PaperLib.Dynamics.Ergodic.RandomDynamicalSystem.ContractionErgodic
import PaperLib.Dynamics.Ergodic.RandomDynamicalSystem.Product
import Mathlib.Probability.Independence.InfinitePi
import Papers.arxiv_2408_11178.LocallyStarLikeReduction
import Papers.arxiv_2408_11178.SineBerryEsseen

/-!
# Contraction Shadowing, Random Contraction Corollaries, and Absolutely Continuous Shadowing

Establishes geometric-series low-degree shadowing for uniformly contracting node dynamics, proves
almost-sure mean-field reduction across all initial conditions on star and locally star-like
networks (`cor:star_contractions`, `cor:PL_contractions`), formalizes absolutely continuous
shadowing (`AdmitsStarAbsContShadowing`) with concrete positive and negative witnesses on the
four-contraction circle system, and proves Theorem A.2 (`thm:star_ACS`(i)–(iii)): almost-sure
asymptotic reduction, finite- and stretched-exponential time-window bounds, and Berry–Esseen
Gaussian fluctuations under standard Lean axioms.

## Main declarations

* **Shadowing & empirical bridge**: `dist_networkOrbit_rds_le`,
  `dist_networkOrbit_starGraph_succ_le`, `tendsto_cesaro_of_tendsto_discreteEmpiricalProbMeasure`.
* **Contraction corollaries**: `star_contractions_reduction` (`cor:star_contractions`),
  `star_contractions_reduction_uniform`, `locallyStarLike_contractions_reduction`
  (`cor:PL_contractions`), `locallyStarLike_contractions_reduction_uniform`.
* **Absolutely continuous shadowing**: `AdmitsStarAbsContShadowing`,
  `admitsStarAbsContShadowing_id_of_isUniformContractionRDS`,
  `exists_admitsStarAbsContShadowing`, `exists_not_admitsStarAbsContShadowing`.
* **Theorem A.2 (`thm:star_ACS`(i)–(iii))**: `star_absContShadowing_asymptotic_reduction`,
  `star_absContShadowing_window_le`, `star_absContShadowing_long_window`,
  `star_absContShadowing_gaussian_fluctuation`.
-/

public section

open scoped Real NNReal Topology ENNReal

namespace Papers.arxiv_2408_11178

open MeasureTheory ProbabilityTheory Filter
open SimpleGraph (starGraph)

/-! ## Section 1: Geometric-Series Low-Degree Shadowing and Empirical-Measure Bridge -/

section ContractionShadowing

private lemma norm_coe_unitAddCircle_le_abs (c : ℝ) : ‖(c : UnitAddCircle)‖ ≤ |c| := by
  rw [UnitAddCircle.norm_eq]; simpa using round_le c 0

/-- **Geometric-series low-degree shadowing for uniform contractions** (`L1401–1408`, `L1574–1581`):
if node `j` (`G.degree j ≤ δ`) evolves under a cocycle `φ j` contracting distance by `r ∈ [0, 1)`
and `|h (θ^[t] ω) z y| ≤ C0`, then `networkOrbit` at `j` stays within
`(α * δ / G.maxDegree) * C0 / (1 - r)` of `φ j t ω (x j)` for all `t : ℕ`. -/
theorem dist_networkOrbit_rds_le {V Ω : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hGmax : 1 ≤ G.maxDegree) {θ : Ω → Ω}
    {φ : V → ℕ → Ω → UnitAddCircle → UnitAddCircle}
    {h : Ω → UnitAddCircle → UnitAddCircle → ℝ} {α C0 r : ℝ}
    (hα : 0 ≤ α) (hC0 : 0 ≤ C0) (hr0 : 0 ≤ r) (hr1 : r < 1) {δ : ℕ} {ω : Ω}
    (hC0_bd : ∀ t z y, |h (θ^[t] ω) z y| ≤ C0) {j : V} (hdeg : G.degree j ≤ δ)
    (hφ_zero : ∀ y, φ j 0 ω y = y)
    (hφ_succ : ∀ s y, φ j (s + 1) ω y = φ j 1 (θ^[s] ω) (φ j s ω y))
    (hcontr : ∀ s y₁ y₂, dist (φ j 1 (θ^[s] ω) y₁) (φ j 1 (θ^[s] ω) y₂) ≤ r * dist y₁ y₂)
    (t : ℕ) (x : V → UnitAddCircle) :
    dist (networkOrbit G θ (fun ω' i ↦ φ i 1 ω') h α t ω x j) (φ j t ω (x j)) ≤
      (α * (δ : ℝ) / (G.maxDegree : ℝ)) * C0 / (1 - r) := by
  let B : ℝ := (α * (δ : ℝ) / (G.maxDegree : ℝ)) * C0
  have hmax_pos : (0 : ℝ) < (G.maxDegree : ℝ) := Nat.cast_pos.mpr hGmax
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr1
  induction t with
  | zero =>
    rw [networkOrbit_zero, hφ_zero (x j), _root_.dist_self]
    exact div_nonneg (by positivity) h1r_pos.le
  | succ t ih =>
    let xt : V → UnitAddCircle := networkOrbit G θ (fun ω' i ↦ φ i 1 ω') h α t ω x
    let c : ℝ := (α / (G.maxDegree : ℝ)) * ∑ k ∈ G.neighborFinset j, h (θ^[t] ω) (xt j) (xt k)
    rw [networkOrbit_succ, networkStep_def, hφ_succ t (x j)]
    have htri : dist (φ j 1 (θ^[t] ω) (xt j) + (c : UnitAddCircle))
          (φ j 1 (θ^[t] ω) (φ j t ω (x j))) ≤
        dist (φ j 1 (θ^[t] ω) (xt j)) (φ j 1 (θ^[t] ω) (φ j t ω (x j))) +
          ‖(c : UnitAddCircle)‖ := by
      rw [dist_eq_norm, dist_eq_norm, add_sub_right_comm]; exact norm_add_le _ _
    have hstep1 : dist (φ j 1 (θ^[t] ω) (xt j)) (φ j 1 (θ^[t] ω) (φ j t ω (x j))) ≤
        r * (B / (1 - r)) :=
      (hcontr t (xt j) (φ j t ω (x j))).trans (mul_le_mul_of_nonneg_left ih hr0)
    have hstep2 : ‖(c : UnitAddCircle)‖ ≤ B := by
      refine (norm_coe_unitAddCircle_le_abs c).trans ?_
      dsimp only [c, B]; rw [abs_mul, abs_of_nonneg (div_nonneg hα hmax_pos.le)]
      calc (α / (G.maxDegree : ℝ)) * |∑ k ∈ G.neighborFinset j, h (θ^[t] ω) (xt j) (xt k)|
          ≤ (α / (G.maxDegree : ℝ)) * ∑ k ∈ G.neighborFinset j, |h (θ^[t] ω) (xt j) (xt k)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (div_nonneg hα hmax_pos.le)
        _ ≤ (α / (G.maxDegree : ℝ)) * ∑ _k ∈ G.neighborFinset j, C0 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hC0_bd t (xt j) (xt k))
              (div_nonneg hα hmax_pos.le)
        _ = (α / (G.maxDegree : ℝ)) * ((G.degree j : ℝ) * C0) := by
            rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
        _ ≤ (α / (G.maxDegree : ℝ)) * ((δ : ℝ) * C0) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hdeg) hC0)
              (div_nonneg hα hmax_pos.le)
        _ = (α * (δ : ℝ) / (G.maxDegree : ℝ)) * C0 := by ring
    calc dist (φ j 1 (θ^[t] ω) (xt j) + (c : UnitAddCircle)) (φ j 1 (θ^[t] ω) (φ j t ω (x j)))
        ≤ r * (B / (1 - r)) + B := htri.trans (add_le_add hstep1 hstep2)
      _ = B / (1 - r) := by field_simp [h1r_pos.ne']; ring

/-- **Star-leaf contraction shadowing** (`L1401–1408`): on `starGraph (0 : Fin (L + 1))` (`1 ≤ L`),
every leaf `j.succ` stays within `α * L⁻¹ * C0 / (1 - r)` of `t ↦ φ j.succ t ω (x j.succ)`. -/
theorem dist_networkOrbit_starGraph_succ_le {Ω : Type*} {L : ℕ} (hL : 1 ≤ L) {θ : Ω → Ω}
    {φ : Fin (L + 1) → ℕ → Ω → UnitAddCircle → UnitAddCircle}
    {h : Ω → UnitAddCircle → UnitAddCircle → ℝ} {α C0 r : ℝ}
    (hα : 0 ≤ α) (hC0 : 0 ≤ C0) (hr0 : 0 ≤ r) (hr1 : r < 1) {ω : Ω}
    (hC0_bd : ∀ t z y, |h (θ^[t] ω) z y| ≤ C0) (j : Fin L)
    (hφ_zero : ∀ y, φ j.succ 0 ω y = y)
    (hφ_succ : ∀ s y, φ j.succ (s + 1) ω y = φ j.succ 1 (θ^[s] ω) (φ j.succ s ω y))
    (hcontr : ∀ s y₁ y₂,
      dist (φ j.succ 1 (θ^[s] ω) y₁) (φ j.succ 1 (θ^[s] ω) y₂) ≤ r * dist y₁ y₂)
    (t : ℕ) (x : Fin (L + 1) → UnitAddCircle) :
    dist (networkOrbit (starGraph (0 : Fin (L + 1))) θ (fun ω' i ↦ φ i 1 ω') h α t ω x j.succ)
        (φ j.succ t ω (x j.succ)) ≤ α * (L : ℝ)⁻¹ * C0 / (1 - r) := by
  have hGmax : 1 ≤ (starGraph (0 : Fin (L + 1))).maxDegree := by rwa [maxDegree_starGraph_zero hL]
  have hdeg : (starGraph (0 : Fin (L + 1))).degree j.succ ≤ 1 := by rw [degree_starGraph_succ]
  refine (dist_networkOrbit_rds_le (starGraph (0 : Fin (L + 1))) hGmax hα hC0 hr0 hr1 hC0_bd hdeg
    hφ_zero hφ_succ hcontr t x).trans_eq ?_
  rw [maxDegree_starGraph_zero hL]; ring

/-- Weak convergence of `Dynamics.discreteEmpiricalProbMeasure u T` to `μ` on a compact space `X`
implies Cesàro convergence for every continuous observable `f : C(X, ℝ)`. -/
theorem tendsto_cesaro_of_tendsto_discreteEmpiricalProbMeasure
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {u : ℕ → X} {μ : ProbabilityMeasure X}
    (h : Tendsto (fun T ↦ Dynamics.discreteEmpiricalProbMeasure u T) atTop (𝓝 μ)) (f : C(X, ℝ)) :
    Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (u t)) atTop
      (𝓝 (∫ y, f y ∂(μ : Measure X))) := by
  let fb : BoundedContinuousFunction X ℝ := BoundedContinuousFunction.mkOfCompact f
  refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h) fb).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  exact Dynamics.integral_bcf_discreteEmpiricalProbMeasure u hT fb

end ContractionShadowing

/-! ## Section 2: Reduction Corollaries for Random Contraction Node Dynamics -/

section ContractionCorollaries

private lemma exists_pi_typical_event {ι Ω : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {θ : Ω → Ω}
    {ψ : ι → ℕ → Ω → UnitAddCircle → UnitAddCircle} {r : ℝ}
    (hψ : ∀ j : ι, Dynamics.IsUniformContractionRDS P θ (ψ j) r)
    (hind : iIndepFun (fun p : ι × ℕ ↦
      Dynamics.rdsStepMap θ (ψ p.1) (hψ p.1).isIIDContinuousRDS.continuous_one p.2) P)
    {m : Measure UnitAddCircle} (hm : ∀ j : ι, P.map (Dynamics.rdsCodingMap θ (ψ j) 0) = m) :
    IsProbabilityMeasure m ∧ ∃ Ω₀ : Set Ω, MeasurableSet Ω₀ ∧ P Ω₀ = 1 ∧
      ∀ ω ∈ Ω₀, ∀ y : ι → UnitAddCircle, ∀ f : C(ι → UnitAddCircle, ℝ),
        Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, f (fun j ↦ ψ j t ω (y j)))
          atTop (𝓝 (∫ z, f z ∂(Measure.pi fun _ : ι ↦ m))) := by
  let j₀ : ι := Classical.arbitrary ι
  have hm_prob : IsProbabilityMeasure m := hm j₀ ▸ (Measure.isProbabilityMeasure_map_iff
    ((hψ j₀).measurable_rdsCodingMap 0).aemeasurable).mpr inferInstance
  have hpi := Dynamics.isUniformContractionRDS_pi hψ hind
  obtain ⟨Ω₀, hΩ₀_meas, hΩ₀_prob, hΩ₀_typ⟩ :=
    Dynamics.exists_ae_forall_tendsto_discreteEmpirical_of_isUniformContractionRDS
      hpi (fun _ : ι ↦ (0 : UnitAddCircle))
  have hstat_eq : P.map (Dynamics.rdsCodingMap θ (Dynamics.rdsPi ψ)
      (fun _ : ι ↦ (0 : UnitAddCircle))) = Measure.pi fun _ : ι ↦ m := by
    rw [Dynamics.map_rdsCodingMap_pi_eq_pi hψ hind 0, funext hm]
  refine ⟨hm_prob, Ω₀, hΩ₀_meas, hΩ₀_prob, fun ω hω y f ↦ ?_⟩
  have h1 := tendsto_cesaro_of_tendsto_discreteEmpiricalProbMeasure (hΩ₀_typ ω hω y) f
  rwa [ProbabilityMeasure.coe_mk, hstat_eq] at h1

/-- **Corollary 3.5 (`cor:star_contractions`)**: on the star network (`L ≥ 1`) driven by
independent uniform contractions (`r ∈ [0, 1)`) with common stationary measure `m`, there exists a
measurable `Ω₀` (`P Ω₀ = 1`) such that for every `ω ∈ Ω₀` satisfying orbit `C⁴`, `C⁰`, and
Lipschitz bounds `K > 0`, `C0`, `Lh` with `4 * α ^ 2 * L⁻¹ * (1 - r)⁻¹ * C0 * Lh ≤ ε`, and every
`x`, `starFluctuation` admits `ε`-reduction with frequency at most
`4 * fourierCutoff α K ε * exp (-L * ε^2 * α⁻¹^2 * (450 / K^2))`. -/
theorem star_contractions_reduction {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θ : Ω → Ω} {L : ℕ} (hL : 1 ≤ L)
    {φ : Fin (L + 1) → ℕ → Ω → UnitAddCircle → UnitAddCircle} {r : ℝ}
    (hφ : ∀ i : Fin (L + 1), Dynamics.IsUniformContractionRDS P θ (φ i) r)
    (hind : iIndepFun (fun p : Fin L × ℕ ↦
      Dynamics.rdsStepMap θ (φ p.1.succ) (hφ p.1.succ).isIIDContinuousRDS.continuous_one p.2) P)
    {m : Measure UnitAddCircle} (hm : ∀ j : Fin L, P.map (Dynamics.rdsCodingMap θ (φ j.succ) 0) = m)
    (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ Ω₀ : Set Ω, MeasurableSet Ω₀ ∧ P Ω₀ = 1 ∧
      ∀ ω ∈ Ω₀, ∀ {K C0 Lh : ℝ}, 0 < K → 0 ≤ C0 → 0 ≤ Lh →
        (∀ t, IsTorusC4 (Function.uncurry (h (θ^[t] ω))) ∧
          torusC4Norm (Function.uncurry (h (θ^[t] ω))) ≤ K) →
        (∀ t z y, |h (θ^[t] ω) z y| ≤ C0) →
        (∀ t z y₁ y₂, |h (θ^[t] ω) z y₁ - h (θ^[t] ω) z y₂| ≤ Lh * dist y₁ y₂) →
        4 * α ^ 2 * (L : ℝ)⁻¹ * (1 - r)⁻¹ * C0 * Lh ≤ ε →
        ∀ x : Fin (L + 1) → UnitAddCircle,
          AdmitsEpsReductionWithFreq
            (fun t ↦ starFluctuation L m h α (θ^[t] ω)
              (networkOrbit (starGraph (0 : Fin (L + 1))) θ (fun ω' i ↦ φ i 1 ω') h α t ω x))
            ε (4 * (fourierCutoff α K ε : ℝ) *
              Real.exp (-(L : ℝ) * ε ^ 2 * α⁻¹ ^ 2 * (450 / K ^ 2))) := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  obtain ⟨_, Ω₀, hΩ₀_meas, hΩ₀_prob, hΩ₀_typ⟩ :=
    exists_pi_typical_event (fun j : Fin L ↦ hφ j.succ) hind hm
  refine ⟨Ω₀, hΩ₀_meas, hΩ₀_prob, fun ω hω {K C0 Lh} hK hC0 hLh hC4 hC0_bd hLip hε_shad x ↦ ?_⟩
  let xs : ℕ → Fin (L + 1) → UnitAddCircle := fun t i ↦ φ i t ω (x i)
  let δs : ℝ := α * (L : ℝ)⁻¹ * C0 / (1 - r)
  have hshad : ∀ t (j : Fin L),
      dist (networkOrbit (starGraph (0 : Fin (L + 1))) θ (fun ω' i ↦ φ i 1 ω') h α t ω x j.succ)
        (xs t j.succ) ≤ δs := fun t j ↦
    dist_networkOrbit_starGraph_succ_le hL hα.le hC0 (hφ 0).rate_nonneg (hφ 0).rate_lt_one hC0_bd j
      ((hφ j.succ).isIIDContinuousRDS.isRandomCocycle.apply_zero ω)
      (fun s y ↦ (hφ j.succ).isIIDContinuousRDS.isRandomCocycle.apply_succ s ω y)
      (fun s y₁ y₂ ↦ (hφ j.succ).dist_one_le (θ^[s] ω) y₁ y₂) t x
  have hε_δs : 4 * α * Lh * δs ≤ ε :=
    (le_of_eq (by dsimp only [δs]; rw [div_eq_mul_inv]; ring)).trans hε_shad
  exact star_reduction_theorem hL m hα hK hLh hε hC4 hLip hshad
    (fun f ↦ hΩ₀_typ ω hω (fun j ↦ x j.succ) f) hε_δs

/-- Uniform-in-`ω` `C⁴` specialization of `star_contractions_reduction` (`cor:star_contractions`).
-/
theorem star_contractions_reduction_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {θ : Ω → Ω} {L : ℕ} (hL : 1 ≤ L)
    {φ : Fin (L + 1) → ℕ → Ω → UnitAddCircle → UnitAddCircle} {r : ℝ}
    (hφ : ∀ i : Fin (L + 1), Dynamics.IsUniformContractionRDS P θ (φ i) r)
    (hind : iIndepFun (fun p : Fin L × ℕ ↦
      Dynamics.rdsStepMap θ (φ p.1.succ) (hφ p.1.succ).isIIDContinuousRDS.continuous_one p.2) P)
    {m : Measure UnitAddCircle} (hm : ∀ j : Fin L, P.map (Dynamics.rdsCodingMap θ (φ j.succ) 0) = m)
    {h : Ω → UnitAddCircle → UnitAddCircle → ℝ} {α K ε : ℝ} (hα : 0 < α) (hK : 0 < K) (hε : 0 < ε)
    (hC4 : ∀ ω', IsTorusC4 (Function.uncurry (h ω')) ∧
      torusC4Norm (Function.uncurry (h ω')) ≤ K)
    (hε_shad : 4 * α ^ 2 * (L : ℝ)⁻¹ * (1 - r)⁻¹ * K ^ 2 ≤ ε) :
    ∃ Ω₀ : Set Ω, MeasurableSet Ω₀ ∧ P Ω₀ = 1 ∧ ∀ ω ∈ Ω₀, ∀ x : Fin (L + 1) → UnitAddCircle,
      AdmitsEpsReductionWithFreq
        (fun t ↦ starFluctuation L m h α (θ^[t] ω)
          (networkOrbit (starGraph (0 : Fin (L + 1))) θ (fun ω' i ↦ φ i 1 ω') h α t ω x))
        ε (4 * (fourierCutoff α K ε : ℝ) *
          Real.exp (-(L : ℝ) * ε ^ 2 * α⁻¹ ^ 2 * (450 / K ^ 2))) := by
  obtain ⟨Ω₀, hΩ₀_meas, hΩ₀_prob, hΩ₀⟩ := star_contractions_reduction hL hφ hind hm h hα hε
  refine ⟨Ω₀, hΩ₀_meas, hΩ₀_prob, fun ω hω x ↦ hΩ₀ ω hω hK hK.le hK.le (fun t ↦ hC4 (θ^[t] ω))
    (fun t z y ↦ ((hC4 (θ^[t] ω)).1.abs_le_torusC4Norm z y).trans (hC4 (θ^[t] ω)).2)
    (fun t z y₁ y₂ ↦ ((hC4 (θ^[t] ω)).1.lipschitz_snd z y₁ y₂).trans
      (mul_le_mul_of_nonneg_right (hC4 (θ^[t] ω)).2 dist_nonneg))
    (by linarith [show 4 * α ^ 2 * (L : ℝ)⁻¹ * (1 - r)⁻¹ * K * K =
      4 * α ^ 2 * (L : ℝ)⁻¹ * (1 - r)⁻¹ * K ^ 2 by ring]) x⟩

/-- **Corollary 3.10 (`cor:PL_contractions`)**: on any `(Δ, δ, ν)`-locally star-like network `G`
with nonempty hub set (`1 ≤ Δ`, `1 ≤ G.maxDegree`, `0 < ν`), when nodes evolve under uniform
contractions mutually independent across `↥(lowDegSet G δ) × ℕ` with common stationary measure `m`,
there exists a measurable `Ω₀` (`P Ω₀ = 1`) such that for every `ω ∈ Ω₀` with orbit bounds and
`4 * α ^ 2 * δ * (G.maxDegree)⁻¹ * (1 - r)⁻¹ * C0 * Lh ≤ ε`, and every `x : V → UnitAddCircle`,
all hubs simultaneously admit `(ε + α * (1 - ν) * C0)`-reduction. -/
theorem locallyStarLike_contractions_reduction {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ δ : ℕ} {ν : ℝ}
    (hG : IsLocallyStarLike G Δ δ ν) (hHub : (hubSet G Δ).Nonempty)
    (hΔ : 1 ≤ Δ) (hGmax : 1 ≤ G.maxDegree) (hν : 0 < ν) {θ : Ω → Ω}
    {φ : V → ℕ → Ω → UnitAddCircle → UnitAddCircle} {r : ℝ}
    (hφ : ∀ i : V, Dynamics.IsUniformContractionRDS P θ (φ i) r)
    (hind : iIndepFun (fun p : ↥(lowDegSet G δ) × ℕ ↦
      Dynamics.rdsStepMap θ (φ p.1.1) (hφ p.1.1).isIIDContinuousRDS.continuous_one p.2) P)
    {m : Measure UnitAddCircle}
    (hm : ∀ j : ↥(lowDegSet G δ), P.map (Dynamics.rdsCodingMap θ (φ j.1) 0) = m)
    (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ Ω₀ : Set Ω, MeasurableSet Ω₀ ∧ P Ω₀ = 1 ∧
      ∀ ω ∈ Ω₀, ∀ {K C0 Lh : ℝ}, 0 < K → 0 ≤ C0 → 0 ≤ Lh →
        (∀ t, IsTorusC4 (Function.uncurry (h (θ^[t] ω))) ∧
          torusC4Norm (Function.uncurry (h (θ^[t] ω))) ≤ K) →
        (∀ t z y, |h (θ^[t] ω) z y| ≤ C0) →
        (∀ t z y₁ y₂, |h (θ^[t] ω) z y₁ - h (θ^[t] ω) z y₂| ≤ Lh * dist y₁ y₂) →
        4 * α ^ 2 * (δ : ℝ) * (G.maxDegree : ℝ)⁻¹ * (1 - r)⁻¹ * C0 * Lh ≤ ε →
        ∀ x : V → UnitAddCircle,
          AdmitsEpsReductionWithFreq
            (fun t ↦ (hubSet G Δ).sup' hHub fun i ↦
              |hubFluctuation G δ m h α (θ^[t] ω)
                (networkOrbit G θ (fun ω' k ↦ φ k 1 ω') h α t ω x) i|)
            (ε + α * (1 - ν) * C0)
            (4 * ((hubSet G Δ).card : ℝ) * (fourierCutoff α K ε : ℝ) *
              Real.exp (-ν * (Δ : ℝ) * ε ^ 2 * α⁻¹ ^ 2 * (450 / K ^ 2))) := by
  have ⟨i₀, hi₀⟩ := hHub
  obtain ⟨v₀, hv₀⟩ := inter_lowDegSet_nonempty hG hΔ hν hi₀
  have : Nonempty ↥(lowDegSet G δ) := ⟨⟨v₀, (Finset.mem_inter.mp hv₀).2⟩⟩
  obtain ⟨_, Ω₀, hΩ₀_meas, hΩ₀_prob, hΩ₀_typ⟩ :=
    exists_pi_typical_event (fun j : ↥(lowDegSet G δ) ↦ hφ j.1) hind hm
  refine ⟨Ω₀, hΩ₀_meas, hΩ₀_prob, fun ω hω {K C0 Lh} hK hC0 hLh hC4 hC0_bd hLip hε_shad x ↦ ?_⟩
  let xs : ℕ → V → UnitAddCircle := fun t k ↦ φ k t ω (x k)
  let δs : ℝ := (α * (δ : ℝ) / (G.maxDegree : ℝ)) * C0 / (1 - r)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr (hφ i₀).rate_lt_one
  have hshad : ∀ t, ∀ j ∈ lowDegSet G δ,
      dist (networkOrbit G θ (fun ω' k ↦ φ k 1 ω') h α t ω x j) (xs t j) ≤ δs :=
    fun t j hj ↦ dist_networkOrbit_rds_le G hGmax hα.le hC0 (hφ j).rate_nonneg (hφ j).rate_lt_one
      hC0_bd (mem_lowDegSet.mp hj) ((hφ j).isIIDContinuousRDS.isRandomCocycle.apply_zero ω)
      (fun s y ↦ (hφ j).isIIDContinuousRDS.isRandomCocycle.apply_succ s ω y)
      (fun s y₁ y₂ ↦ (hφ j).dist_one_le (θ^[s] ω) y₁ y₂) t x
  have hε_δs : 4 * α * Lh * δs ≤ ε :=
    (le_of_eq (by dsimp only [δs]; simp only [div_eq_mul_inv]; ring)).trans hε_shad
  exact locallyStarLike_reduction_theorem G hG hHub hΔ hν m h θ hα hK hC0 hLh
    (by dsimp only [δs]; positivity) hε ω
    (fun t ↦ networkOrbit G θ (fun ω' k ↦ φ k 1 ω') h α t ω x) xs
    (fun t ↦ (hC4 t).1) (fun t ↦ (hC4 t).2) hC0_bd hLip hshad hε_δs
    (fun f ↦ hΩ₀_typ ω hω (fun j ↦ x j.1) f)

/-- Uniform-in-`ω` `C⁴` specialization of `locallyStarLike_contractions_reduction`
(`cor:PL_contractions`). -/
theorem locallyStarLike_contractions_reduction_uniform {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ δ : ℕ} {ν : ℝ}
    (hG : IsLocallyStarLike G Δ δ ν) (hHub : (hubSet G Δ).Nonempty)
    (hΔ : 1 ≤ Δ) (hGmax : 1 ≤ G.maxDegree) (hν : 0 < ν) {θ : Ω → Ω}
    {φ : V → ℕ → Ω → UnitAddCircle → UnitAddCircle} {r : ℝ}
    (hφ : ∀ i : V, Dynamics.IsUniformContractionRDS P θ (φ i) r)
    (hind : iIndepFun (fun p : ↥(lowDegSet G δ) × ℕ ↦
      Dynamics.rdsStepMap θ (φ p.1.1) (hφ p.1.1).isIIDContinuousRDS.continuous_one p.2) P)
    {m : Measure UnitAddCircle}
    (hm : ∀ j : ↥(lowDegSet G δ), P.map (Dynamics.rdsCodingMap θ (φ j.1) 0) = m)
    {h : Ω → UnitAddCircle → UnitAddCircle → ℝ} {α K ε : ℝ} (hα : 0 < α) (hK : 0 < K) (hε : 0 < ε)
    (hC4 : ∀ ω', IsTorusC4 (Function.uncurry (h ω')) ∧
      torusC4Norm (Function.uncurry (h ω')) ≤ K)
    (hε_shad : 4 * α ^ 2 * (δ : ℝ) * (G.maxDegree : ℝ)⁻¹ * (1 - r)⁻¹ * K ^ 2 ≤ ε) :
    ∃ Ω₀ : Set Ω, MeasurableSet Ω₀ ∧ P Ω₀ = 1 ∧ ∀ ω ∈ Ω₀, ∀ x : V → UnitAddCircle,
      AdmitsEpsReductionWithFreq
        (fun t ↦ (hubSet G Δ).sup' hHub fun i ↦
          |hubFluctuation G δ m h α (θ^[t] ω)
            (networkOrbit G θ (fun ω' k ↦ φ k 1 ω') h α t ω x) i|)
        (ε + α * (1 - ν) * K)
        (4 * ((hubSet G Δ).card : ℝ) * (fourierCutoff α K ε : ℝ) *
          Real.exp (-ν * (Δ : ℝ) * ε ^ 2 * α⁻¹ ^ 2 * (450 / K ^ 2))) := by
  obtain ⟨Ω₀, hΩ₀_meas, hΩ₀_prob, hΩ₀⟩ :=
    locallyStarLike_contractions_reduction G hG hHub hΔ hGmax hν hφ hind hm h hα hε
  refine ⟨Ω₀, hΩ₀_meas, hΩ₀_prob, fun ω hω x ↦ hΩ₀ ω hω hK hK.le hK.le (fun t ↦ hC4 (θ^[t] ω))
    (fun t z y ↦ ((hC4 (θ^[t] ω)).1.abs_le_torusC4Norm z y).trans (hC4 (θ^[t] ω)).2)
    (fun t z y₁ y₂ ↦ ((hC4 (θ^[t] ω)).1.lipschitz_snd z y₁ y₂).trans
      (mul_le_mul_of_nonneg_right (hC4 (θ^[t] ω)).2 dist_nonneg))
    (by linarith [show 4 * α ^ 2 * (δ : ℝ) * (G.maxDegree : ℝ)⁻¹ * (1 - r)⁻¹ * K * K =
      4 * α ^ 2 * (δ : ℝ) * (G.maxDegree : ℝ)⁻¹ * (1 - r)⁻¹ * K ^ 2 by ring]) x⟩

end ContractionCorollaries

/-! ## Section 3: Absolutely Continuous Shadowing (`AdmitsStarAbsContShadowing`) and Witnesses -/

section AbsContShadowing

/-- **Absolutely continuous shadowing on the star network** (`appendix:ac_shad`, Definition A.1):
there exist a `P.prod (Measure.pi fun _ ↦ m)`-preserving map `acs` on
`Ω × (Fin (L + 1) → UnitAddCircle)` and decoupled leaf random cocycles `φ_leaf` over `θ` whose
time-`t` leaf evaluation pushes `P.prod (Measure.pi fun _ ↦ m)` forward to `m^{\otimes L}` at every
`t : ℕ`, such that for `P.prod (Measure.pi fun _ ↦ m)`-a.e. `(ω, x)`, `acs (ω, x)` shadows the
coupled leaf orbit within `δs` and is `m^{\otimes L}`-typical. -/
def AdmitsStarAbsContShadowing {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L : ℕ)
    (m : Measure UnitAddCircle) (θ : Ω → Ω)
    (φ₁ : Ω → Fin (L + 1) → UnitAddCircle → UnitAddCircle)
    (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (α δs : ℝ) : Prop :=
  ∃ (acs : Ω × (Fin (L + 1) → UnitAddCircle) → Ω × (Fin (L + 1) → UnitAddCircle))
    (φ_leaf : Fin L → ℕ → Ω → UnitAddCircle → UnitAddCircle),
    MeasurePreserving acs (P.prod (Measure.pi fun _ : Fin (L + 1) ↦ m))
      (P.prod (Measure.pi fun _ : Fin (L + 1) ↦ m)) ∧
    (∀ j : Fin L, Dynamics.IsRandomCocycle θ (φ_leaf j)) ∧
    (∀ t : ℕ, MeasurePreserving
      (fun p : Ω × (Fin (L + 1) → UnitAddCircle) ↦ fun j : Fin L ↦ φ_leaf j t p.1 (p.2 j.succ))
      (P.prod (Measure.pi fun _ : Fin (L + 1) ↦ m)) (Measure.pi fun _ : Fin L ↦ m)) ∧
    (∀ᵐ p ∂(P.prod (Measure.pi fun _ : Fin (L + 1) ↦ m)),
      (∀ (t : ℕ) (j : Fin L),
        dist (networkOrbit (starGraph (0 : Fin (L + 1))) θ φ₁ h α t p.1 p.2 j.succ)
          (φ_leaf j t (acs p).1 ((acs p).2 j.succ)) ≤ δs) ∧
      (∀ f : C(Fin L → UnitAddCircle, ℝ),
        Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
            f (fun j : Fin L ↦ φ_leaf j t (acs p).1 ((acs p).2 j.succ)))
          atTop (𝓝 (∫ y, f y ∂(Measure.pi fun _ : Fin L ↦ m)))))

theorem admitsStarAbsContShadowing_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (L : ℕ)
    (m : Measure UnitAddCircle) (θ : Ω → Ω)
    (φ₁ : Ω → Fin (L + 1) → UnitAddCircle → UnitAddCircle)
    (h : Ω → UnitAddCircle → UnitAddCircle → ℝ) (α δs : ℝ) :
    AdmitsStarAbsContShadowing P L m θ φ₁ h α δs ↔
      ∃ (acs : Ω × (Fin (L + 1) → UnitAddCircle) → Ω × (Fin (L + 1) → UnitAddCircle))
        (φ_leaf : Fin L → ℕ → Ω → UnitAddCircle → UnitAddCircle),
        MeasurePreserving acs (P.prod (Measure.pi fun _ : Fin (L + 1) ↦ m))
          (P.prod (Measure.pi fun _ : Fin (L + 1) ↦ m)) ∧
        (∀ j : Fin L, Dynamics.IsRandomCocycle θ (φ_leaf j)) ∧
        (∀ t : ℕ, MeasurePreserving
          (fun p : Ω × (Fin (L + 1) → UnitAddCircle) ↦ fun j : Fin L ↦ φ_leaf j t p.1 (p.2 j.succ))
          (P.prod (Measure.pi fun _ : Fin (L + 1) ↦ m)) (Measure.pi fun _ : Fin L ↦ m)) ∧
        (∀ᵐ p ∂(P.prod (Measure.pi fun _ : Fin (L + 1) ↦ m)),
          (∀ (t : ℕ) (j : Fin L),
            dist (networkOrbit (starGraph (0 : Fin (L + 1))) θ φ₁ h α t p.1 p.2 j.succ)
              (φ_leaf j t (acs p).1 ((acs p).2 j.succ)) ≤ δs) ∧
          (∀ f : C(Fin L → UnitAddCircle, ℝ),
            Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
                f (fun j : Fin L ↦ φ_leaf j t (acs p).1 ((acs p).2 j.succ)))
              atTop (𝓝 (∫ y, f y ∂(Measure.pi fun _ : Fin L ↦ m))))) := by rfl

@[simp, grind =]
theorem admitsStarAbsContShadowing_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℕ}
    {m : Measure UnitAddCircle} {θ : Ω → Ω}
    {φ₁ : Ω → Fin (L + 1) → UnitAddCircle → UnitAddCircle}
    {h : Ω → UnitAddCircle → UnitAddCircle → ℝ} {α δs : ℝ} :
    AdmitsStarAbsContShadowing P L m θ φ₁ h α δs ↔
      ∃ (acs : Ω × (Fin (L + 1) → UnitAddCircle) → Ω × (Fin (L + 1) → UnitAddCircle))
        (φ_leaf : Fin L → ℕ → Ω → UnitAddCircle → UnitAddCircle),
        MeasurePreserving acs (P.prod (Measure.pi fun _ : Fin (L + 1) ↦ m))
          (P.prod (Measure.pi fun _ : Fin (L + 1) ↦ m)) ∧
        (∀ j : Fin L, Dynamics.IsRandomCocycle θ (φ_leaf j)) ∧
        (∀ t : ℕ, MeasurePreserving
          (fun p : Ω × (Fin (L + 1) → UnitAddCircle) ↦ fun j : Fin L ↦ φ_leaf j t p.1 (p.2 j.succ))
          (P.prod (Measure.pi fun _ : Fin (L + 1) ↦ m)) (Measure.pi fun _ : Fin L ↦ m)) ∧
        (∀ᵐ p ∂(P.prod (Measure.pi fun _ : Fin (L + 1) ↦ m)),
          (∀ (t : ℕ) (j : Fin L),
            dist (networkOrbit (starGraph (0 : Fin (L + 1))) θ φ₁ h α t p.1 p.2 j.succ)
              (φ_leaf j t (acs p).1 ((acs p).2 j.succ)) ≤ δs) ∧
          (∀ f : C(Fin L → UnitAddCircle, ℝ),
            Tendsto (fun T : ℕ ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
                f (fun j : Fin L ↦ φ_leaf j t (acs p).1 ((acs p).2 j.succ)))
              atTop (𝓝 (∫ y, f y ∂(Measure.pi fun _ : Fin L ↦ m))))) := by rfl

private lemma measurePreserving_pi_succ {α : Type*} [MeasurableSpace α] (L : ℕ)
    (m : Measure α) [IsProbabilityMeasure m] :
    MeasurePreserving (fun (x : Fin (L + 1) → α) (j : Fin L) ↦ x j.succ)
      (Measure.pi fun _ : Fin (L + 1) ↦ m) (Measure.pi fun _ : Fin L ↦ m) := by
  have hdecomp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (L + 1) ↦ m) 0
  have hsnd : MeasurePreserving Prod.snd
      (m.prod (Measure.pi fun _ : Fin L ↦ m)) (Measure.pi fun _ : Fin L ↦ m) :=
    ⟨measurable_snd, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  convert hsnd.comp hdecomp using 1
  ext x j; simp [MeasurableEquiv.piFinSuccAbove, Fin.tail]

/-- **Identity ACS instantiation for uniform contractions**: every star network of mutually
independent uniform contractions (`r ∈ [0, 1)`) with common stationary measure `m` and uniform `C⁰`
coupling bound `C0` satisfies `AdmitsStarAbsContShadowing` via `acs = id` and
`δs = α * L⁻¹ * C0 / (1 - r)`. -/
theorem admitsStarAbsContShadowing_id_of_isUniformContractionRDS {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {θ : Ω → Ω} {L : ℕ} (hL : 1 ≤ L)
    {φ : Fin (L + 1) → ℕ → Ω → UnitAddCircle → UnitAddCircle} {r : ℝ}
    (hφ : ∀ i : Fin (L + 1), Dynamics.IsUniformContractionRDS P θ (φ i) r)
    (hind : iIndepFun (fun p : Fin L × ℕ ↦
      Dynamics.rdsStepMap θ (φ p.1.succ) (hφ p.1.succ).isIIDContinuousRDS.continuous_one p.2) P)
    {m : Measure UnitAddCircle} (hm : ∀ j : Fin L, P.map (Dynamics.rdsCodingMap θ (φ j.succ) 0) = m)
    {h : Ω → UnitAddCircle → UnitAddCircle → ℝ} {α C0 : ℝ} (hα : 0 ≤ α) (hC0 : 0 ≤ C0)
    (hC0_bd : ∀ ω' z y, |h ω' z y| ≤ C0) :
    AdmitsStarAbsContShadowing P L m θ (fun ω' i ↦ φ i 1 ω') h α
      (α * (L : ℝ)⁻¹ * C0 / (1 - r)) := by
  have : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  obtain ⟨_, Ω₀, hΩ₀_meas, hΩ₀_prob, hΩ₀_typ⟩ :=
    exists_pi_typical_event (fun j : Fin L ↦ hφ j.succ) hind hm
  let Φ := Dynamics.rdsPi (fun j : Fin L ↦ φ j.succ)
  have hpi := Dynamics.isUniformContractionRDS_pi (fun j : Fin L ↦ hφ j.succ) hind
  have hstat_eq : P.map (Dynamics.rdsCodingMap θ Φ (fun _ : Fin L ↦ (0 : UnitAddCircle))) =
      Measure.pi fun _ : Fin L ↦ m := by
    rw [Dynamics.map_rdsCodingMap_pi_eq_pi (fun j : Fin L ↦ hφ j.succ) hind 0, funext hm]
  have hinv : (Dynamics.rdsTransitionKernel P Φ
      (hpi.isIIDContinuousRDS.isRandomCocycle.measurable 1)).Invariant
      (Measure.pi fun _ : Fin L ↦ m) :=
    hstat_eq ▸ Dynamics.invariant_map_rdsCodingMap hpi (fun _ : Fin L ↦ (0 : UnitAddCircle))
  refine ⟨id, fun j ↦ φ j.succ, MeasurePreserving.id _,
    fun j ↦ (hφ j.succ).isIIDContinuousRDS.isRandomCocycle, fun t ↦ ?_, ?_⟩
  · have hmp_pi : MeasurePreserving (fun q : Ω × (Fin L → UnitAddCircle) ↦ Φ t q.1 q.2)
        (P.prod (Measure.pi fun _ : Fin L ↦ m)) (Measure.pi fun _ : Fin L ↦ m) :=
      ⟨hpi.isIIDContinuousRDS.isRandomCocycle.measurable t,
        Dynamics.map_rds_eq_of_invariant hpi.isIIDContinuousRDS hinv t⟩
    exact hmp_pi.comp ((MeasurePreserving.id P).prod (measurePreserving_pi_succ L m))
  · have hae_ω : ∀ᵐ ω ∂P, ω ∈ Ω₀ := by
      rw [ae_iff]; change P Ω₀ᶜ = 0
      rw [measure_compl hΩ₀_meas (measure_ne_top P Ω₀), hΩ₀_prob, measure_univ, tsub_self]
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_ω] with p hp
    exact ⟨fun t j ↦ dist_networkOrbit_starGraph_succ_le hL hα hC0 (hφ 0).rate_nonneg
      (hφ 0).rate_lt_one (fun s z y ↦ hC0_bd (θ^[s] p.1) z y) j
      ((hφ j.succ).isIIDContinuousRDS.isRandomCocycle.apply_zero p.1)
      (fun s y ↦ (hφ j.succ).isIIDContinuousRDS.isRandomCocycle.apply_succ s p.1 y)
      (fun s y₁ y₂ ↦ (hφ j.succ).dist_one_le (θ^[s] p.1) y₁ y₂) t p.2,
      fun f ↦ hΩ₀_typ p.1 hp (fun j ↦ p.2 j.succ) f⟩

private noncomputable def unifFin4Measure : Measure (Fin 4) :=
  ((4 : ℝ≥0∞)⁻¹) • ∑ a : Fin 4, Measure.dirac a

private instance instIsProbabilityMeasureUnifFin4 : IsProbabilityMeasure unifFin4Measure where
  measure_univ := by
    simp [unifFin4Measure,
      ENNReal.inv_mul_cancel (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num : (4 : ℝ≥0∞) ≠ ∞)]

private noncomputable def exampleBernoulliMeasure (L : ℕ) : Measure ((Fin (L + 1) × ℕ) → Fin 4) :=
  Measure.infinitePi fun _ : Fin (L + 1) × ℕ ↦ unifFin4Measure

private instance instIsProbabilityMeasureExampleBernoulli (L : ℕ) :
    IsProbabilityMeasure (exampleBernoulliMeasure L) := by
  dsimp only [exampleBernoulliMeasure]; infer_instance

private def exampleBernoulliShift {L : ℕ} (ω : (Fin (L + 1) × ℕ) → Fin 4)
    (p : Fin (L + 1) × ℕ) : Fin 4 := ω (p.1, p.2 + 1)

private lemma iterate_exampleBernoulliShift {L : ℕ} (t : ℕ)
    (ω : (Fin (L + 1) × ℕ) → Fin 4) (p : Fin (L + 1) × ℕ) :
    (exampleBernoulliShift (L := L))^[t] ω p = ω (p.1, p.2 + t) := by
  induction t generalizing ω with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, ih]; simp [exampleBernoulliShift, Nat.add_assoc]

private noncomputable def exampleNodeCocycle {L : ℕ} (i : Fin (L + 1)) :
    ℕ → ((Fin (L + 1) × ℕ) → Fin 4) → UnitAddCircle → UnitAddCircle
  | 0, _, x => x
  | t + 1, ω, x => exampleContraction (ω (i, t)) (exampleNodeCocycle i t ω x)

private lemma iIndepFun_exampleBernoulliEval (L : ℕ) :
    iIndepFun (fun q : Fin (L + 1) × ℕ ↦ fun ω : (Fin (L + 1) × ℕ) → Fin 4 ↦ ω q)
      (exampleBernoulliMeasure L) := by
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map fun q ↦ measurable_pi_apply q).mpr ?_
  rw [show (fun (ω : (Fin (L + 1) × ℕ) → Fin 4) q ↦ ω q) = id from rfl, Measure.map_id]
  have hmarg : ∀ q : Fin (L + 1) × ℕ,
      (exampleBernoulliMeasure L).map (fun ω ↦ ω q) = unifFin4Measure :=
    fun q ↦ Measure.infinitePi_map_eval (μ := fun _ ↦ unifFin4Measure) q
  simp_rw [hmarg]; rfl

private lemma isUniformContractionRDS_exampleNodeCocycle {L : ℕ} (i : Fin (L + 1)) :
    Dynamics.IsUniformContractionRDS (exampleBernoulliMeasure L) exampleBernoulliShift
      (exampleNodeCocycle i) (1 / 2) := by
  have hmp : MeasurePreserving (exampleBernoulliShift (L := L))
      (exampleBernoulliMeasure L) (exampleBernoulliMeasure L) :=
    ⟨measurable_pi_iff.mpr fun p ↦ measurable_pi_apply (p.1, p.2 + 1),
      Measure.map_infinitePi_infinitePi_of_inj fun p₁ p₂ h ↦
        Prod.ext (Prod.mk.inj h).1 (Nat.succ.inj (Prod.mk.inj h).2)⟩
  have hmeas1 : Measurable fun q : Fin 4 × UnitAddCircle ↦ exampleContraction q.1 q.2 :=
    (continuous_prod_of_discrete_left.mpr continuous_exampleContraction).measurable
  have hcoc : Dynamics.IsRandomCocycle exampleBernoulliShift (exampleNodeCocycle i) := by
    refine ⟨fun t ↦ ?_, fun _ _ ↦ rfl, fun t s ω x ↦ ?_⟩
    · induction t with
      | zero => exact measurable_snd
      | succ t ih =>
        exact hmeas1.comp (((measurable_pi_apply (i, t)).comp measurable_fst).prodMk ih)
    · induction t with
      | zero => simp [exampleNodeCocycle]
      | succ t ih =>
        rw [Nat.succ_add, exampleNodeCocycle, exampleNodeCocycle, ih, iterate_exampleBernoulliShift]
  have hcont1 : ∀ ω : (Fin (L + 1) × ℕ) → Fin 4, Continuous (exampleNodeCocycle i 1 ω) :=
    fun ω ↦ continuous_exampleContraction (ω (i, 0))
  let stepOfFin4 : Fin 4 → C(UnitAddCircle, UnitAddCircle) :=
    fun a ↦ ⟨exampleContraction a, continuous_exampleContraction a⟩
  have hind_i : iIndepFun (Dynamics.rdsStepMap exampleBernoulliShift (exampleNodeCocycle i) hcont1)
      (exampleBernoulliMeasure L) := by
    have hcomp : Dynamics.rdsStepMap exampleBernoulliShift (exampleNodeCocycle i) hcont1 =
        fun t ↦ stepOfFin4 ∘ (fun ω : (Fin (L + 1) × ℕ) → Fin 4 ↦ ω (i, t)) := by
      ext t ω x; simp [Dynamics.rdsStepMap_apply, stepOfFin4, exampleNodeCocycle,
        iterate_exampleBernoulliShift]
    rw [hcomp]
    exact ((iIndepFun_exampleBernoulliEval L).precomp (g := fun t : ℕ ↦ (i, t))
      fun _ _ h ↦ (Prod.mk.inj h).2).comp (fun _ ↦ stepOfFin4) (fun _ ↦ measurable_of_countable _)
  exact ⟨⟨hmp, hcoc, hcont1, hind_i⟩, by norm_num, by norm_num,
    fun ω x y ↦ dist_exampleContraction_le (ω (i, 0)) x y⟩

/-- **Concrete positive non-vacuity witness on Example 1.2**: the four-contraction circle star
network (`exampleContraction`, `exampleCoupling`, `AddCircle.haarAddCircle`) satisfies
`AdmitsStarAbsContShadowing` for all `L ≥ 1` and `α ≥ 0` with `δs = 17 * α / (3 * L)` (L1700). -/
theorem exists_admitsStarAbsContShadowing {L : ℕ} (hL : 1 ≤ L) {α : ℝ} (hα : 0 ≤ α) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (θ : Ω → Ω) (φ₁ : Ω → Fin (L + 1) → UnitAddCircle → UnitAddCircle) (sym : Ω → Fin 4),
      AdmitsStarAbsContShadowing P L AddCircle.haarAddCircle θ φ₁
        (fun ω ↦ exampleCoupling (sym ω)) α (17 * α / (3 * (L : ℝ))) := by
  refine ⟨(Fin (L + 1) × ℕ) → Fin 4, inferInstance, exampleBernoulliMeasure L, inferInstance,
    exampleBernoulliShift, fun ω i ↦ exampleNodeCocycle i 1 ω, fun ω ↦ ω (0, 0), ?_⟩
  have hφ := fun i : Fin (L + 1) ↦ isUniformContractionRDS_exampleNodeCocycle (L := L) i
  let stepOfFin4 : Fin 4 → C(UnitAddCircle, UnitAddCircle) :=
    fun a ↦ ⟨exampleContraction a, continuous_exampleContraction a⟩
  have hind : iIndepFun (fun p : Fin L × ℕ ↦
      Dynamics.rdsStepMap exampleBernoulliShift (exampleNodeCocycle p.1.succ)
        (hφ p.1.succ).isIIDContinuousRDS.continuous_one p.2) (exampleBernoulliMeasure L) := by
    have hcomp : (fun p : Fin L × ℕ ↦
        Dynamics.rdsStepMap exampleBernoulliShift (exampleNodeCocycle p.1.succ)
          (hφ p.1.succ).isIIDContinuousRDS.continuous_one p.2) =
        fun p : Fin L × ℕ ↦ stepOfFin4 ∘ fun ω ↦ ω (p.1.succ, p.2) := by
      ext p ω x; simp [Dynamics.rdsStepMap_apply, stepOfFin4, exampleNodeCocycle,
        iterate_exampleBernoulliShift]
    rw [hcomp]
    exact ((iIndepFun_exampleBernoulliEval L).precomp (g := fun p : Fin L × ℕ ↦ (p.1.succ, p.2))
      fun p₁ p₂ h ↦ Prod.ext (Fin.succ_injective _ (Prod.mk.inj h).1) (Prod.mk.inj h).2).comp
      (fun _ ↦ stepOfFin4) (fun _ ↦ measurable_of_countable _)
  have hm : ∀ j : Fin L, (exampleBernoulliMeasure L).map
      (Dynamics.rdsCodingMap exampleBernoulliShift (exampleNodeCocycle j.succ) 0) =
      AddCircle.haarAddCircle := fun j ↦ by
    symm; refine Dynamics.stationary_eq_map_rdsCodingMap (hφ j.succ) 0 ?_
    rw [Dynamics.invariant_rdsTransitionKernel_iff_forall_integral_eq]; intro g
    have hmarg : (exampleBernoulliMeasure L).map (fun ω ↦ ω (j.succ, 0)) = unifFin4Measure :=
      Measure.infinitePi_map_eval (μ := fun _ ↦ unifFin4Measure) (j.succ, 0)
    have hker : ∀ x : UnitAddCircle, ∫ y, g y ∂(Dynamics.rdsTransitionKernel
        (exampleBernoulliMeasure L) (exampleNodeCocycle j.succ)
        ((hφ j.succ).isIIDContinuousRDS.isRandomCocycle.measurable 1) x) =
        (4 : ℝ)⁻¹ * ∑ a : Fin 4, g (exampleContraction a x) := fun x ↦ by
      rw [Dynamics.integral_rdsTransitionKernel _ g g.continuous x]
      have hmap := integral_map (μ := exampleBernoulliMeasure L)
        (measurable_pi_apply (j.succ, 0)).aemeasurable
        (f := fun a : Fin 4 ↦ g (exampleContraction a x))
        (measurable_of_countable _).aestronglyMeasurable
      rw [hmarg] at hmap
      exact hmap.symm.trans (by simp [unifFin4Measure, integral_smul_measure,
        integral_finsetSum_measure])
    simp_rw [hker]
    have hint : ∀ a : Fin 4, Integrable (fun x : UnitAddCircle ↦ g (exampleContraction a x))
        AddCircle.haarAddCircle := fun a ↦
      (g.continuous.comp (continuous_exampleContraction a)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have h01 := integral_add (hint 0) (hint 1)
    have h012 := integral_add ((hint 0).add (hint 1)) (hint 2)
    have h0123 := integral_add (((hint 0).add (hint 1)).add (hint 2)) (hint 3)
    dsimp only [Pi.add_apply] at h01 h012 h0123
    have hsum4 : ∫ x : UnitAddCircle, (∑ a : Fin 4, g (exampleContraction a x))
        ∂AddCircle.haarAddCircle =
        ∑ a : Fin 4, ∫ x : UnitAddCircle, g (exampleContraction a x) ∂AddCircle.haarAddCircle := by
      simp_rw [Fin.sum_univ_four]; rw [h0123, h012, h01]
    rw [integral_const_mul, hsum4]
    exact exampleContraction_haar_stationary (g.integrable (μ := AddCircle.haarAddCircle))
  have hacs := admitsStarAbsContShadowing_id_of_isUniformContractionRDS hL hφ hind hm hα
    (by norm_num : (0 : ℝ) ≤ 17 / 6) (fun ω' z y ↦ abs_exampleCoupling_le (ω' (0, 0)) z y)
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rwa [show α * (L : ℝ)⁻¹ * (17 / 6 : ℝ) / (1 - (1 / 2 : ℝ)) = 17 * α / (3 * (L : ℝ)) by
    field_simp [hL0]; ring] at hacs

/-- **Concrete negative non-vacuity witness**: on the four-contraction circle star network
(`L ≥ 1`), `AdmitsStarAbsContShadowing` fails at negative precision `δs = -1`. -/
theorem exists_not_admitsStarAbsContShadowing {L : ℕ} (hL : 1 ≤ L) (α : ℝ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (θ : Ω → Ω) (φ₁ : Ω → Fin (L + 1) → UnitAddCircle → UnitAddCircle) (sym : Ω → Fin 4),
      ¬ AdmitsStarAbsContShadowing P L AddCircle.haarAddCircle θ φ₁
        (fun ω ↦ exampleCoupling (sym ω)) α (-1) := by
  refine ⟨(Fin (L + 1) × ℕ) → Fin 4, inferInstance, exampleBernoulliMeasure L, inferInstance,
    exampleBernoulliShift, fun ω i ↦ exampleNodeCocycle i 1 ω, fun ω ↦ ω (0, 0), ?_⟩
  rintro ⟨acs, φ_leaf, -, -, -, hae⟩
  obtain ⟨p, hp, -⟩ := hae.exists
  linarith [hp 0 ⟨0, hL⟩, dist_nonneg (x := networkOrbit (starGraph (0 : Fin (L + 1)))
    exampleBernoulliShift (fun ω i ↦ exampleNodeCocycle i 1 ω)
    (fun ω ↦ exampleCoupling (ω (0, 0))) α 0 p.1 p.2 (⟨0, hL⟩ : Fin L).succ)
    (y := φ_leaf ⟨0, hL⟩ 0 (acs p).1 ((acs p).2 (⟨0, hL⟩ : Fin L).succ))]

end AbsContShadowing

/-! ## Section 4: Theorem A.2 (`thm:star_ACS`(i)–(iii)) under Absolutely Continuous Shadowing -/

section StarACSTheorems

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Theorem A.2(i) (`thm:star_ACS`(i), almost-sure reduction in asymptotic time)**: under
`AdmitsStarAbsContShadowing` (`δs`), uniform `C⁴` bound `K > 0`, and `4 * α * K * δs ≤ ε`, for
`P.prod (Measure.pi fun _ ↦ m)`-a.e. `(ω, x)`, `starFluctuation` admits `ε`-reduction with
exceptional frequency `4 * fourierCutoff α K ε * exp (-L * ε^2 * α⁻¹^2 * (450 / K^2))`. -/
theorem star_absContShadowing_asymptotic_reduction {P : Measure Ω}
    {L : ℕ} (hL : 1 ≤ L) {m : Measure UnitAddCircle} [IsProbabilityMeasure m] {θ : Ω → Ω}
    {φ₁ : Ω → Fin (L + 1) → UnitAddCircle → UnitAddCircle}
    {h : Ω → UnitAddCircle → UnitAddCircle → ℝ} {α K δs ε : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hε : 0 < ε) (hacs : AdmitsStarAbsContShadowing P L m θ φ₁ h α δs)
    (hC4 : ∀ ω', IsTorusC4 (Function.uncurry (h ω')) ∧
      torusC4Norm (Function.uncurry (h ω')) ≤ K)
    (hε_shad : 4 * α * K * δs ≤ ε) :
    ∀ᵐ p ∂(P.prod (Measure.pi fun _ : Fin (L + 1) ↦ m)),
      AdmitsEpsReductionWithFreq
        (fun t ↦ starFluctuation L m h α (θ^[t] p.1)
          (networkOrbit (starGraph (0 : Fin (L + 1))) θ φ₁ h α t p.1 p.2))
        ε (4 * (fourierCutoff α K ε : ℝ) *
          Real.exp (-(L : ℝ) * ε ^ 2 * α⁻¹ ^ 2 * (450 / K ^ 2))) := by
  obtain ⟨acs, φ_leaf, -, -, -, hae⟩ := hacs
  filter_upwards [hae] with p hp
  let xs : ℕ → Fin (L + 1) → UnitAddCircle := fun t ↦
    Fin.cons 0 fun j ↦ φ_leaf j t (acs p).1 ((acs p).2 j.succ)
  exact star_reduction_theorem (xs := xs) hL m hα hK hK.le hε (fun t ↦ hC4 (θ^[t] p.1))
    (fun t z y₁ y₂ ↦ ((hC4 (θ^[t] p.1)).1.lipschitz_snd z y₁ y₂).trans
      (mul_le_mul_of_nonneg_right (hC4 (θ^[t] p.1)).2 dist_nonneg)) hp.1 hp.2 hε_shad

/-- **Theorem A.2(ii), general finite-window bound (`thm:star_ACS`(ii), L1633–1658)**: under
`AdmitsStarAbsContShadowing` and uniform `C⁴` bound `K > 0` with `4 * α * K * δs ≤ ε`, the
probability that `|starFluctuation| > ε` at some `t ∈ [t₀, t₀ + T)` is at most
`4 * T * fourierCutoff α K ε * exp (-L * ε^2 * α⁻¹^2 * (450 / K^2))`. -/
theorem star_absContShadowing_window_le {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℕ} (hL : 1 ≤ L) {m : Measure UnitAddCircle} [IsProbabilityMeasure m] {θ : Ω → Ω}
    {φ₁ : Ω → Fin (L + 1) → UnitAddCircle → UnitAddCircle}
    {h : Ω → UnitAddCircle → UnitAddCircle → ℝ} {α K δs ε : ℝ}
    (hα : 0 < α) (hK : 0 < K) (hε : 0 < ε) (hacs : AdmitsStarAbsContShadowing P L m θ φ₁ h α δs)
    (hC4 : ∀ ω', IsTorusC4 (Function.uncurry (h ω')) ∧
      torusC4Norm (Function.uncurry (h ω')) ≤ K)
    (hε_shad : 4 * α * K * δs ≤ ε) (t₀ T : ℕ) :
    (P.prod (Measure.pi fun _ : Fin (L + 1) ↦ m)).real
      {p | ∃ t ∈ Finset.Ico t₀ (t₀ + T),
        ε < |starFluctuation L m h α (θ^[t] p.1)
          (networkOrbit (starGraph (0 : Fin (L + 1))) θ φ₁ h α t p.1 p.2)|} ≤
      4 * (T : ℝ) * (fourierCutoff α K ε : ℝ) *
        Real.exp (-(L : ℝ) * ε ^ 2 * α⁻¹ ^ 2 * (450 / K ^ 2)) := by
  let μ := P.prod (Measure.pi fun _ : Fin (L + 1) ↦ m)
  obtain ⟨acs, φ_leaf, hacs_mp, -, hleaf_mp, hae⟩ := hacs
  let orb := fun (p : Ω × (Fin (L + 1) → UnitAddCircle)) t ↦
    networkOrbit (starGraph (0 : Fin (L + 1))) θ φ₁ h α t p.1 p.2
  let xs : (Ω × (Fin (L + 1) → UnitAddCircle)) → ℕ → Fin (L + 1) → UnitAddCircle :=
    fun p t ↦ Fin.cons (0 : UnitAddCircle) fun j ↦ φ_leaf j t (acs p).1 ((acs p).2 j.succ)
  let D : ℕ := fourierCutoff α K ε
  have hmp_xs : ∀ t ∈ Finset.Ico t₀ (t₀ + T),
      MeasurePreserving (fun p ↦ fun j : Fin L ↦ xs p t j.succ) μ
        (Measure.pi fun _ : Fin L ↦ m) := fun t _ ↦ (hleaf_mp t).comp hacs_mp
  have hae_sub : {p | ∃ t ∈ Finset.Ico t₀ (t₀ + T),
        ε < |starFluctuation L m h α (θ^[t] p.1) (orb p t)|} ≤ᵐ[μ]
      {p | ∃ t ∈ Finset.Ico t₀ (t₀ + T),
        ε / 4 < ‖starZetaL L m h θ α p.1 (orb p) (xs p) D t‖} := by
    filter_upwards [hae] with p hp ⟨t, ht, hgt⟩
    refine ⟨t, ht, ?_⟩
    have hLip : ∀ s z y₁ y₂, |h (θ^[s] p.1) z y₁ - h (θ^[s] p.1) z y₂| ≤ K * dist y₁ y₂ :=
      fun s z y₁ y₂ ↦ ((hC4 (θ^[s] p.1)).1.lipschitz_snd z y₁ y₂).trans
        (mul_le_mul_of_nonneg_right (hC4 (θ^[s] p.1)).2 dist_nonneg)
    have hdecomp := starFluctuation_eq_zetaD_add_zetaH_add_zetaL hL m h θ α p.1 (orb p) (xs p)
      D t (hC4 (θ^[t] p.1)).1
    have hD_le := abs_starZetaD_le (xs := xs p) hL hα.le hK.le hLip hp.1 hε_shad t
    have hH_le := norm_starZetaH_le (x := orb p) (xs := xs p) hL m hα hK hε le_rfl
      (fun s ↦ hC4 (θ^[s] p.1)) t
    have h1 : ‖(starFluctuation L m h α (θ^[t] p.1) (orb p t) : ℂ)‖ =
        |starFluctuation L m h α (θ^[t] p.1) (orb p t)| := by
      rw [Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖(starZetaD L h θ α p.1 (orb p) (xs p) t : ℂ)‖ =
        |starZetaD L h θ α p.1 (orb p) (xs p) t| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have htri := (norm_add_le
      ((starZetaD L h θ α p.1 (orb p) (xs p) t : ℂ) + starZetaH L m h θ α p.1 (orb p) (xs p) D t)
      (starZetaL L m h θ α p.1 (orb p) (xs p) D t)).trans (add_le_add (norm_add_le _ _) le_rfl)
    rw [← hdecomp, h1, h2] at htri; linarith
  exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hae_sub)).trans
    (star_badEvent_measureReal_le (ωof := Prod.fst) hL m hα hK hε D t₀ T
      (fun s t ↦ hC4 (θ^[t] s.1)) hmp_xs)

/-- **Theorem A.2(ii), stretched-exponential long-window bound (`thm:star_ACS`(ii), L1617–1620,
L1659–1661)**: for homogeneous threshold `ε = L ^ (-κ) * α * K` (`κ ∈ (0, 1/2)`), window length
`T ≤ exp (L ^ (1 - 2 * κ))`, and `4 * α * K * δs ≤ L ^ (-κ) * α * K`, the exceptional probability
on `[t₀, t₀ + T)` is bounded by
`4 * fourierCutoff α K (L ^ (-κ) * α * K) * exp (-449 * L ^ (1 - 2 * κ))`. -/
theorem star_absContShadowing_long_window {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℕ} (hL : 1 ≤ L) {m : Measure UnitAddCircle} [IsProbabilityMeasure m] {θ : Ω → Ω}
    {φ₁ : Ω → Fin (L + 1) → UnitAddCircle → UnitAddCircle}
    {h : Ω → UnitAddCircle → UnitAddCircle → ℝ} {α K δs κ : ℝ} (hα : 0 < α) (hK : 0 < K)
    (hacs : AdmitsStarAbsContShadowing P L m θ φ₁ h α δs)
    (hC4 : ∀ ω', IsTorusC4 (Function.uncurry (h ω')) ∧
      torusC4Norm (Function.uncurry (h ω')) ≤ K)
    (hδs : 4 * α * K * δs ≤ (L : ℝ) ^ (-κ) * α * K)
    (t₀ T : ℕ) (hT : (T : ℝ) ≤ Real.exp ((L : ℝ) ^ (1 - 2 * κ))) :
    (P.prod (Measure.pi fun _ : Fin (L + 1) ↦ m)).real
      {p | ∃ t ∈ Finset.Ico t₀ (t₀ + T),
        (L : ℝ) ^ (-κ) * α * K < |starFluctuation L m h α (θ^[t] p.1)
          (networkOrbit (starGraph (0 : Fin (L + 1))) θ φ₁ h α t p.1 p.2)|} ≤
      4 * (fourierCutoff α K ((L : ℝ) ^ (-κ) * α * K) : ℝ) *
        Real.exp (-449 * (L : ℝ) ^ (1 - 2 * κ)) := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  let ε : ℝ := (L : ℝ) ^ (-κ) * α * K
  have hε : 0 < ε := mul_pos (mul_pos (Real.rpow_pos_of_pos hLpos (-κ)) hα) hK
  have hwin := star_absContShadowing_window_le hL hα hK hε hacs hC4 hδs t₀ T
  have hexp_eq : -(L : ℝ) * ε ^ 2 * α⁻¹ ^ 2 * (450 / K ^ 2) = -450 * (L : ℝ) ^ (1 - 2 * κ) := by
    have hrpow : (L : ℝ) * ((L : ℝ) ^ (-κ)) ^ 2 = (L : ℝ) ^ (1 - 2 * κ) := by
      calc (L : ℝ) * ((L : ℝ) ^ (-κ)) ^ 2
          = (L : ℝ) ^ (1 : ℝ) * (L : ℝ) ^ (-κ * (2 : ℕ)) := by
            rw [Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
        _ = (L : ℝ) ^ ((1 : ℝ) + -κ * (2 : ℕ)) := (Real.rpow_add hLpos _ _).symm
        _ = (L : ℝ) ^ (1 - 2 * κ) := by congr 1; push_cast; ring
    dsimp only [ε]
    have hα0 : α ≠ 0 := hα.ne'
    have hK0 : K ≠ 0 := hK.ne'
    calc -(L : ℝ) * ((L : ℝ) ^ (-κ) * α * K) ^ 2 * α⁻¹ ^ 2 * (450 / K ^ 2)
        = -450 * ((L : ℝ) * ((L : ℝ) ^ (-κ)) ^ 2) := by field_simp [hα0, hK0]
      _ = -450 * (L : ℝ) ^ (1 - 2 * κ) := by rw [hrpow]
  calc (P.prod (Measure.pi fun _ : Fin (L + 1) ↦ m)).real
          {p | ∃ t ∈ Finset.Ico t₀ (t₀ + T),
            ε < |starFluctuation L m h α (θ^[t] p.1)
              (networkOrbit (starGraph (0 : Fin (L + 1))) θ φ₁ h α t p.1 p.2)|}
      ≤ 4 * (T : ℝ) * (fourierCutoff α K ε : ℝ) * Real.exp (-450 * (L : ℝ) ^ (1 - 2 * κ)) := by
        rwa [hexp_eq] at hwin
    _ ≤ 4 * Real.exp ((L : ℝ) ^ (1 - 2 * κ)) * (fourierCutoff α K ε : ℝ) *
          Real.exp (-450 * (L : ℝ) ^ (1 - 2 * κ)) := by gcongr
    _ = 4 * (fourierCutoff α K ε : ℝ) *
          (Real.exp ((L : ℝ) ^ (1 - 2 * κ)) * Real.exp (-450 * (L : ℝ) ^ (1 - 2 * κ))) := by ring
    _ = 4 * (fourierCutoff α K ε : ℝ) * Real.exp (-449 * (L : ℝ) ^ (1 - 2 * κ)) := by
        rw [← Real.exp_add]; congr 2; ring

/-- **Theorem A.2(iii) (`thm:star_ACS`(iii), Gaussian fluctuations)**: for a separable coupling
`h ω z y = ψ z - φ y + η ω` where `φ : C(UnitAddCircle, ℝ)` is `Lφ`-Lipschitz (`0 ≤ Lφ`), under
`AdmitsStarAbsContShadowing` (`δs`), for `α > 0`, `σ > 0` with
`σ ^ 2 = α ^ 2 * (∫ y, φ y ^ 2 ∂m - (∫ y, φ y ∂m) ^ 2)`, `t : ℕ`, and `s : ℝ`, the CDF of
`starFluctuation` at time `t` lies in `[cdf N(0, σ² / L) (s - c₁) - c₂,
cdf N(0, σ² / L) (s + c₁) + c₂]` with `c₁ = α * Lφ * δs` and
`c₂ = 27 * (α ^ 3 * ∫ y, |φ y - ∫ z, φ z ∂m| ^ 3 ∂m) / (σ ^ 3 * √L)`. -/
theorem star_absContShadowing_gaussian_fluctuation {P : Measure Ω} [IsProbabilityMeasure P]
    {L : ℕ} (hL : 1 ≤ L) {m : Measure UnitAddCircle} [IsProbabilityMeasure m] {θ : Ω → Ω}
    {φ₁ : Ω → Fin (L + 1) → UnitAddCircle → UnitAddCircle}
    {h : Ω → UnitAddCircle → UnitAddCircle → ℝ}
    {ψ : UnitAddCircle → ℝ} {φ : C(UnitAddCircle, ℝ)} {η : Ω → ℝ}
    (hh : ∀ ω z y, h ω z y = ψ z - φ y + η ω)
    {Lφ : ℝ} (hLφ : 0 ≤ Lφ) (hφ_lip : ∀ y₁ y₂, |φ y₁ - φ y₂| ≤ Lφ * dist y₁ y₂)
    {α δs σ : ℝ} (hα : 0 < α) (hσ : 0 < σ)
    (hacs : AdmitsStarAbsContShadowing P L m θ φ₁ h α δs)
    (hσ_sq : σ ^ 2 = α ^ 2 * (∫ y, φ y ^ 2 ∂m - (∫ y, φ y ∂m) ^ 2)) (t : ℕ) (s : ℝ) :
    let c₁ := α * Lφ * δs
    let c₂ := 27 * (α ^ 3 * ∫ y, |φ y - ∫ z, φ z ∂m| ^ 3 ∂m) / (σ ^ 3 * √(L : ℝ))
    (P.prod (Measure.pi fun _ : Fin (L + 1) ↦ m)).real
      {p | starFluctuation L m h α (θ^[t] p.1)
        (networkOrbit (starGraph (0 : Fin (L + 1))) θ φ₁ h α t p.1 p.2) ≤ s} ∈
      Set.Icc
        (cdf (gaussianReal 0 ⟨σ ^ 2 / (L : ℝ), by positivity⟩) (s - c₁) - c₂)
        (cdf (gaussianReal 0 ⟨σ ^ 2 / (L : ℝ), by positivity⟩) (s + c₁) + c₂) := by
  intro c₁ c₂
  let μ := P.prod (Measure.pi fun _ : Fin (L + 1) ↦ m)
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  obtain ⟨acs, φ_leaf, hacs_mp, -, hleaf_mp, hae⟩ := hacs
  let leafVec : Ω × (Fin (L + 1) → UnitAddCircle) → (Fin L → UnitAddCircle) :=
    (fun q : Ω × (Fin (L + 1) → UnitAddCircle) ↦
      fun j : Fin L ↦ φ_leaf j t q.1 (q.2 j.succ)) ∘ acs
  have hmp_vec : MeasurePreserving leafVec μ (Measure.pi fun _ : Fin L ↦ m) :=
    (hleaf_mp t).comp hacs_mp
  let X : Fin L → Ω × (Fin (L + 1) → UnitAddCircle) → UnitAddCircle := fun j p ↦ leafVec p j
  let φneg : C(UnitAddCircle, ℝ) := -φ
  let ξ := fun p : Ω × (Fin (L + 1) → UnitAddCircle) ↦ starFluctuation L m h α (θ^[t] p.1)
    (networkOrbit (starGraph (0 : Fin (L + 1))) θ φ₁ h α t p.1 p.2)
  let Y := fun p : Ω × (Fin (L + 1) → UnitAddCircle) ↦
    (α / (L : ℝ)) * ∑ j : Fin L, (φneg (X j p) - ∫ y, φneg y ∂m)
  have hφ_int : Integrable φ m :=
    φ.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hlin_neg : ∫ y : UnitAddCircle, φneg y ∂m = -∫ y : UnitAddCircle, φ y ∂m :=
    integral_neg (⇑φ)
  have hfluct_sep : ∀ (ω' : Ω) (u : Fin (L + 1) → UnitAddCircle),
      starFluctuation L m h α ω' u =
        (α / (L : ℝ)) * ∑ j : Fin L, (φneg (u j.succ) - ∫ y, φneg y ∂m) := fun ω' u ↦ by
    have hint_h : ∫ y : UnitAddCircle, h ω' (u 0) y ∂m =
        (ψ (u 0) + η ω') - ∫ y : UnitAddCircle, φ y ∂m := by
      have heq : (fun y : UnitAddCircle ↦ h ω' (u 0) y) = fun y ↦ (ψ (u 0) + η ω') - φ y := by
        ext y; rw [hh]; ring
      rw [heq, integral_sub (integrable_const _) hφ_int, integral_const, probReal_univ, one_smul]
    rw [starFluctuation_def, hint_h, hlin_neg]; simp_rw [hh ω' (u 0)]
    simp only [φneg, ContinuousMap.neg_apply, sub_neg_eq_add, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hLpos.ne']; ring
  have hpert : ∀ᵐ p ∂μ, |ξ p - Y p| ≤ c₁ := by
    filter_upwards [hae] with p hp
    dsimp only [ξ, Y, c₁]; rw [hfluct_sep]
    have hdiff : (α / (L : ℝ)) * ∑ j : Fin L, (φneg (networkOrbit (starGraph (0 : Fin (L + 1)))
          θ φ₁ h α t p.1 p.2 j.succ) - ∫ y, φneg y ∂m) -
        (α / (L : ℝ)) * ∑ j : Fin L, (φneg (X j p) - ∫ y, φneg y ∂m) =
        (α / (L : ℝ)) * ∑ j : Fin L, (φ (X j p) - φ (networkOrbit (starGraph (0 : Fin (L + 1)))
          θ φ₁ h α t p.1 p.2 j.succ)) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [φneg, ContinuousMap.neg_apply]; ring
    rw [hdiff, abs_mul, abs_of_pos (div_pos hα hLpos)]
    calc (α / (L : ℝ)) * |∑ j : Fin L, (φ (X j p) -
            φ (networkOrbit (starGraph (0 : Fin (L + 1))) θ φ₁ h α t p.1 p.2 j.succ))|
        ≤ (α / (L : ℝ)) * ∑ j : Fin L, |φ (X j p) -
            φ (networkOrbit (starGraph (0 : Fin (L + 1))) θ φ₁ h α t p.1 p.2 j.succ)| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (div_pos hα hLpos).le
      _ ≤ (α / (L : ℝ)) * ∑ _j : Fin L, (Lφ * δs) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (div_pos hα hLpos).le
          refine (hφ_lip _ _).trans (mul_le_mul_of_nonneg_left ?_ hLφ)
          rw [dist_comm]; exact hp.1 t j
      _ = α * Lφ * δs := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hLpos.ne']
  have hX_meas : ∀ j ∈ (Finset.univ : Finset (Fin L)), Measurable (X j) := fun j _ ↦
    (measurable_pi_apply j).comp hmp_vec.measurable
  have hX_law : ∀ j ∈ (Finset.univ : Finset (Fin L)), μ.map (X j) = m := fun j _ ↦ by
    have heq : X j = (fun y : Fin L → UnitAddCircle ↦ y j) ∘ leafVec := rfl
    rw [heq, ← Measure.map_map (measurable_pi_apply j) hmp_vec.measurable, hmp_vec.map_eq]
    exact (MeasureTheory.measurePreserving_eval (fun _ : Fin L ↦ m) j).map_eq
  have hX_ind : iIndepFun ((Finset.univ : Finset (Fin L)).restrict X) μ := by
    change iIndepFun (fun (j : ↥(Finset.univ : Finset (Fin L))) p ↦ X j.1 p) μ
    rw [iIndepFun_iff_map_fun_eq_pi_map
      (fun j : ↥(Finset.univ : Finset (Fin L)) ↦ (hX_meas j.1 j.2).aemeasurable)]
    simp_rw [hX_law _ (Finset.mem_univ _)]; symm; refine Measure.pi_eq fun E hE ↦ ?_
    have hm_res : Measurable fun p (j : ↥(Finset.univ : Finset (Fin L))) ↦ X j.1 p :=
      Measurable.of_eval fun j ↦ hX_meas j.1 j.2
    rw [Measure.map_apply hm_res (MeasurableSet.univ_pi hE)]
    have hpre : (fun p (j : ↥(Finset.univ : Finset (Fin L))) ↦ X j.1 p) ⁻¹' Set.univ.pi E =
        leafVec ⁻¹' (Set.univ.pi fun j : Fin L ↦ E ⟨j, Finset.mem_univ j⟩) := by ext p; simp [X]
    rw [hpre, ← Measure.map_apply hmp_vec.measurable
      (MeasurableSet.univ_pi fun j ↦ hE ⟨j, Finset.mem_univ j⟩), hmp_vec.map_eq, Measure.pi_pi]
    exact Fintype.prod_equiv
      { toFun := fun j ↦ ⟨j, Finset.mem_univ j⟩, invFun := Subtype.val,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } _ _ (fun _ ↦ rfl)
  have hσ_neg : σ ^ 2 = α ^ 2 * (∫ y, φneg y ^ 2 ∂m - (∫ y, φneg y ∂m) ^ 2) := by
    have hsq : (fun y : UnitAddCircle ↦ φneg y ^ 2) = fun y ↦ φ y ^ 2 := by ext y; simp [φneg]
    rw [hsq, hlin_neg, neg_sq, hσ_sq]
  have hcube_neg : ∫ y, |φneg y - ∫ z, φneg z ∂m| ^ 3 ∂m = ∫ y, |φ y - ∫ z, φ z ∂m| ^ 3 ∂m := by
    refine integral_congr_ae (ae_of_all m fun y ↦ ?_)
    dsimp only [φneg, ContinuousMap.neg_apply]
    rw [integral_neg, show -φ y - -∫ z, φ z ∂m = -(φ y - ∫ z, φ z ∂m) by ring, abs_neg]
  have hkolm : ∀ u : ℝ, |μ.real {p | Y p ≤ u} -
      cdf (gaussianReal 0 ⟨σ ^ 2 / (L : ℝ), by positivity⟩) u| ≤ c₂ := fun u ↦ by
    have hbe := abs_measureReal_avg_sub_cdf_gaussianReal_le_of_iIndepFun
      (S := (Finset.univ : Finset (Fin L)))
      (by simpa [Finset.card_univ, Fintype.card_fin] using hL)
      hX_meas hX_ind hX_law φneg hα hσ hσ_neg u
    simpa only [Finset.card_univ, Fintype.card_fin, Y, c₂, hcube_neg] using hbe
  exact measureReal_le_mem_Icc_of_perturbation_and_kolmogorov hpert hkolm s

end StarACSTheorems

end Papers.arxiv_2408_11178
