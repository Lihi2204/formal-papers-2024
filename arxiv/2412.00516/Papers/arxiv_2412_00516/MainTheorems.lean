module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karol Bołbotowski, Guy Bouchitté,
   "Kantorovich-Rubinstein duality theory for the Hessian", arXiv:2412.00516 (v3),
   https://arxiv.org/abs/2412.00516. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00516.TwoConvexDuality

import PaperLib.Probability.ConvexOrder.MultidimStrassen

/-!
# Main Kantorovich–Rubinstein Hessian Optimal-Transport and Minimal-Variance Duality Theorems

Subsections 3.4–3.5 proofs of the main minimal-variance and three-marginal optimal-transport strong
duality theorems for *Kantorovich-Rubinstein duality theory for the Hessian* (`arXiv:2412.00516v3`)
by Karol Bołbotowski and Guy Bouchitté, together with a non-degenerate planar witness, proved under
standard Lean axioms:

1. **Minimal-variance and three-marginal optimal-transport duality**: equality of
   `hessianKRValue (FirstOrderLoad.ofMeasure μ ν)`,
   `minVarValue μ ν - (measureVariance μ + measureVariance ν) / 2`, and `ot3Value μ ν`,
   characterization of optimal equilibrium three-plans by third-marginal minimal variance, and
   lifting of minimal-variance dominants in `ConvexDominantSet μ ν` to optimal plans in
   $\Sigma(\mu, \nu)$.
2. **Central Kantorovich–Rubinstein Hessian strong duality**: zero-gap identity
   `hessianKRValue (FirstOrderLoad.ofMeasure μ ν) = ot3Value μ ν`, joint primal-dual attainment by
   $1$-Lipschitz-gradient $C^{1,1}$ potentials and equilibrium three-plans, and characterization of
   joint optimality by Le Gruyer's three-point equality $\pi$-almost everywhere.
3. **Planar non-vacuity sanity witness**: explicit centered probability measures $\mu \ne \nu$ on
   `EuclideanSpace ℝ (Fin 2)` with strictly positive optimal value `ot3Value μ ν = 1 / 2`.

## Source correspondence (`grillage_arxivV3.tex`)

* Subsection 3.4, Theorem 1.3 `\label{thm2-intro}` (lines 541–556, 1173–1199):
  `hessianKRValue_eq_minVarValue_sub`, `minVarValue_sub_eq_ot3Value`,
  `threePointCost_eq_ot3Value_iff_measureVariance_eq_minVarValue`,
  `exists_optimal_threePlan_of_minVar_minimizer`, `hessianKR_minVar_ot3_duality`.
* Subsection 3.5, Theorem 1.1 `\label{main-intro}` (lines 455–474, 1207–1219):
  `hessianKRValue_ofMeasure_eq_ot3Value`, `exists_optimal_hasOneLipGrad_and_threePlan`,
  `isOptimal_hasOneLipGrad_and_threePlan_iff`, `hessianKR_ot3_strong_duality`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_00516

/-! ### 1. Minimal-Variance and Three-Marginal Optimal-Transport Duality -/

section MinVarAndThreePlanDuality

/-- **Second-order Kantorovich–Rubinstein value via minimal variance**: for equal-barycentre
probability measures $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^d)$,
$\mathcal{I}(\nu - \mu) = \mathcal{V}(\mu, \nu) - \frac{1}{2}(\mathrm{Var}(\mu) +
\mathrm{Var}(\nu))$. -/
theorem hessianKRValue_eq_minVarValue_sub {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    hessianKRValue (FirstOrderLoad.ofMeasure μ ν) =
      minVarValue μ ν - (measureVariance μ + measureVariance ν) / 2 := by
  have h1 := hessianKRValue_add_half_variance_eq_dualTwoConvexValue hμ hν hmean
  have h2 := minVarValue_eq_dualTwoConvexValue hμ hν hmean
  linarith

/-- **Minimal-variance and three-marginal optimal-transport identity**: for equal-barycentre
probability measures $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^d)$,
$\mathcal{V}(\mu, \nu) - \frac{1}{2}(\mathrm{Var}(\mu) + \mathrm{Var}(\nu)) =
\mathcal{J}(\mu, \nu)$. -/
theorem minVarValue_sub_eq_ot3Value {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    minVarValue μ ν - (measureVariance μ + measureVariance ν) / 2 = ot3Value μ ν := by
  obtain ⟨ρ₀, hρ₀_mem, hρ₀_var⟩ := exists_minimizer_minVarValue hμ hν hmean
  obtain ⟨π₀, hπ₀, hπ₀_trd⟩ :=
    (Set.ext_iff.mp (convexDominantSet_eq_thirdMarginal_image hμ hν) ρ₀).mp hρ₀_mem
  have hcost₀ : MeasureTheory.threePointCost π₀ =
      minVarValue μ ν - (measureVariance μ + measureVariance ν) / 2 := by
    rw [MeasureTheory.threePointCost_eq_variance_sub hπ₀, hπ₀_trd, hρ₀_var]
  rw [ot3Value_def]
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨_, π₀, hπ₀, rfl⟩ ?_
    rintro _ ⟨π, hπ, rfl⟩
    have hρ_mem : π.map (fun p ↦ p.2.2) ∈ ConvexDominantSet μ ν :=
      (Set.ext_iff.mp (convexDominantSet_eq_thirdMarginal_image hμ hν) _).mpr ⟨π, hπ, rfl⟩
    have hle : minVarValue μ ν ≤ measureVariance (π.map fun p ↦ p.2.2) := by
      rw [minVarValue_def]
      exact csInf_le ⟨0, by rintro _ ⟨η, _, rfl⟩; exact measureVariance_nonneg η⟩
        ⟨_, hρ_mem, rfl⟩
    rw [MeasureTheory.threePointCost_eq_variance_sub hπ]
    linarith
  · rw [← hcost₀]
    exact csInf_le ⟨0, by rintro _ ⟨π, _, rfl⟩; exact MeasureTheory.threePointCost_nonneg π⟩
      ⟨π₀, hπ₀, rfl⟩

/-- **Third-marginal optimality characterization for equilibrium three-plans**: an admissible
plan $\pi \in \Sigma(\mu, \nu)$ attains `ot3Value μ ν` if and only if its third marginal
$(\mathrm{pr}_3)_\# \pi$ attains `minVarValue μ ν`. -/
theorem threePointCost_eq_ot3Value_iff_measureVariance_eq_minVarValue {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    (hπ : MeasureTheory.IsEquilibriumThreePlan π μ ν) :
    MeasureTheory.threePointCost π = ot3Value μ ν ↔
      measureVariance (π.map fun p ↦ p.2.2) = minVarValue μ ν := by
  have := hπ.isProbabilityMeasure_left
  have := hπ.isProbabilityMeasure_right
  have hot := minVarValue_sub_eq_ot3Value hπ.memLp_left hπ.memLp_right hπ.measureMean_eq
  have hvar := MeasureTheory.threePointCost_eq_variance_sub hπ
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- **Lifting minimal-variance dominants to optimal equilibrium three-plans**: for any
$\rho \in \mathcal{A}(\mu, \nu)$ attaining `minVarValue μ ν`, there exists an optimal equilibrium
three-plan $\pi \in \Sigma(\mu, \nu)$ with third marginal $\rho$ attaining `ot3Value μ ν`. -/
theorem exists_optimal_threePlan_of_minVar_minimizer {d : ℕ}
    {μ ν ρ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hρ : ρ ∈ ConvexDominantSet μ ν) (hmin : measureVariance ρ = minVarValue μ ν) :
    ∃ π, MeasureTheory.IsEquilibriumThreePlan π μ ν ∧
      π.map (fun p ↦ p.2.2) = ρ ∧ MeasureTheory.threePointCost π = ot3Value μ ν := by
  obtain ⟨π, hπ, htrd⟩ :=
    (Set.ext_iff.mp (convexDominantSet_eq_thirdMarginal_image hμ hν) ρ).mp hρ
  exact ⟨π, hπ, htrd,
    (threePointCost_eq_ot3Value_iff_measureVariance_eq_minVarValue hπ).mpr (htrd ▸ hmin)⟩

/-- **Minimal-variance and three-marginal optimal-transport duality** (complete bundle): for
equal-barycentre probability measures $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^d)$,
$\mathcal{I}(\nu - \mu) = \mathcal{V}(\mu, \nu) - \frac{1}{2}(\mathrm{Var}(\mu) +
\mathrm{Var}(\nu)) = \mathcal{J}(\mu, \nu)$, third marginals characterize optimal equilibrium
three-plans, `minVarValue μ ν` is attained, and every minimal-variance dominant lifts to an optimal
equilibrium three-plan. -/
theorem hessianKR_minVar_ot3_duality {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    (hessianKRValue (FirstOrderLoad.ofMeasure μ ν) =
        minVarValue μ ν - (measureVariance μ + measureVariance ν) / 2 ∧
      minVarValue μ ν - (measureVariance μ + measureVariance ν) / 2 = ot3Value μ ν ∧
      ∀ π, MeasureTheory.IsEquilibriumThreePlan π μ ν →
        (MeasureTheory.threePointCost π = ot3Value μ ν ↔
          measureVariance (π.map fun p ↦ p.2.2) = minVarValue μ ν)) ∧
    ((∃ ρ ∈ ConvexDominantSet μ ν, measureVariance ρ = minVarValue μ ν) ∧
      ∀ ρ ∈ ConvexDominantSet μ ν, measureVariance ρ = minVarValue μ ν →
        ∃ π, MeasureTheory.IsEquilibriumThreePlan π μ ν ∧
          π.map (fun p ↦ p.2.2) = ρ ∧ MeasureTheory.threePointCost π = ot3Value μ ν) :=
  ⟨⟨hessianKRValue_eq_minVarValue_sub hμ hν hmean,
    minVarValue_sub_eq_ot3Value hμ hν hmean,
    fun _ hπ ↦ threePointCost_eq_ot3Value_iff_measureVariance_eq_minVarValue hπ⟩,
    ⟨exists_minimizer_minVarValue hμ hν hmean,
      fun _ hρ hmin ↦ exists_optimal_threePlan_of_minVar_minimizer hμ hν hρ hmin⟩⟩

end MinVarAndThreePlanDuality

/-! ### 2. Kantorovich–Rubinstein Hessian Optimal-Transport Strong Duality -/

section HessianKRStrongDuality

/-- **Central Kantorovich–Rubinstein Hessian duality equality**: for equal-barycentre probability
measures $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^d)$,
$\mathcal{I}(\nu - \mu) = \mathcal{J}(\mu, \nu)$. -/
theorem hessianKRValue_ofMeasure_eq_ot3Value {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    hessianKRValue (FirstOrderLoad.ofMeasure μ ν) = ot3Value μ ν :=
  (hessianKRValue_eq_minVarValue_sub hμ hν hmean).trans (minVarValue_sub_eq_ot3Value hμ hν hmean)

/-- **Joint attainment of optimal $C^{1,1}$ potential and optimal equilibrium three-plan**: for
equal-barycentre probability measures $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^d)$, there exist
$u$ with `MeasureTheory.HasOneLipGrad u` and $\pi \in \Sigma(\mu, \nu)$ attaining
`hessianKRValue (FirstOrderLoad.ofMeasure μ ν)` and `ot3Value μ ν`. -/
theorem exists_optimal_hasOneLipGrad_and_threePlan {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    ∃ (u : EuclideanSpace ℝ (Fin d) → ℝ)
      (π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d))),
      MeasureTheory.HasOneLipGrad u ∧
      MeasureTheory.IsEquilibriumThreePlan π μ ν ∧
      (FirstOrderLoad.ofMeasure μ ν).eval u = hessianKRValue (FirstOrderLoad.ofMeasure μ ν) ∧
      MeasureTheory.threePointCost π = ot3Value μ ν := by
  obtain ⟨u, hu, hu_val⟩ := MeasureTheory.exists_hasOneLipGrad_zolotarev2Dist_eq hμ hν hmean
  obtain ⟨ρ, hρ, hρ_min⟩ := exists_minimizer_minVarValue hμ hν hmean
  obtain ⟨π, hπ, _, hπ_opt⟩ := exists_optimal_threePlan_of_minVar_minimizer hμ hν hρ hρ_min
  refine ⟨u, π, hu, hπ, ?_, hπ_opt⟩
  rw [FirstOrderLoad.eval_ofMeasure (hu.integrable hμ) (hu.integrable hν), hu_val,
    hessianKRValue_ofMeasure_eq_zolotarev2Dist hμ hν hmean]

/-- **Three-point almost-everywhere optimality criterion**: for an admissible pair $(u, \pi)$ with
`MeasureTheory.HasOneLipGrad u` and `MeasureTheory.IsEquilibriumThreePlan π μ ν`, both solve their
respective variational problems if and only if
$(u(y) + \langle \nabla u(y), z - y \rangle) - (u(x) + \langle \nabla u(x), z - x \rangle) =
c(x, y, z)$ holds for $\pi$-almost every $(x, y, z)$. -/
theorem isOptimal_hasOneLipGrad_and_threePlan_iff {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {u : EuclideanSpace ℝ (Fin d) → ℝ}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    (hu : MeasureTheory.HasOneLipGrad u) (hπ : MeasureTheory.IsEquilibriumThreePlan π μ ν) :
    ((FirstOrderLoad.ofMeasure μ ν).eval u =
        hessianKRValue (FirstOrderLoad.ofMeasure μ ν) ∧
      MeasureTheory.threePointCost π = ot3Value μ ν) ↔
      ∀ᵐ p ∂π,
        (u p.2.1 + ⟪gradient u p.2.1, p.2.2 - p.2.1⟫) -
          (u p.1 + ⟪gradient u p.1, p.2.2 - p.1⟫) = cost3 p.1 p.2.1 p.2.2 := by
  let E := EuclideanSpace ℝ (Fin d)
  have := hπ.isProbabilityMeasure
  have hμ := hπ.memLp_left
  have hν := hπ.memLp_right
  have hmean := hπ.measureMean_eq
  obtain ⟨hu_c1, hu_lip⟩ := MeasureTheory.hasOneLipGrad_iff.mp hu
  have hgrad_bd : ∃ C : ℝ, ∀ x : E, ‖gradient u x‖ ≤ C * (1 + ‖x‖) :=
    ⟨max ‖gradient u 0‖ 1, fun x ↦ by
      have h1 : ‖gradient u x - gradient u 0‖ ≤ ‖x‖ := by
        simpa only [sub_zero] using hu.norm_gradient_sub_le x 0
      have h2 : ‖gradient u x‖ ≤ ‖gradient u 0‖ + ‖x‖ :=
        (norm_le_norm_sub_add _ _).trans (by linarith)
      nlinarith [le_max_left ‖gradient u 0‖ 1, le_max_right ‖gradient u 0‖ 1, norm_nonneg x]⟩
  have hzero1 : ∫ p : E × E × E, ⟪gradient u p.1, p.2.2 - p.1⟫ ∂π = 0 := by
    simpa only [real_inner_comm] using
      hπ.integral_inner_sub_eq_zero_of_linearGrowth hu_lip.continuous.measurable hgrad_bd
  have hzero2 : ∫ p : E × E × E, ⟪gradient u p.2.1, p.2.2 - p.2.1⟫ ∂π = 0 := by
    simpa only [real_inner_comm] using
      hπ.integral_inner_sub_snd_eq_zero_of_linearGrowth hu_lip.continuous.measurable hgrad_bd
  have hgrad_sq : ∀ {f : E × E × E → E}, Continuous f → MemLp f 2 π →
      Integrable (fun p : E × E × E ↦ ‖gradient u (f p)‖ ^ 2) π := fun {f} hf_c hf_lp ↦ by
    refine ((integrable_const (2 * ‖gradient u 0‖ ^ 2)).add
      ((hf_lp.integrable_norm_pow two_ne_zero).const_mul 2)).mono'
      ((hu_lip.continuous.comp hf_c).norm.pow 2).aestronglyMeasurable (ae_of_all π fun p ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [Pi.add_apply]
    have h1 : ‖gradient u (f p) - gradient u 0‖ ≤ ‖f p‖ := by
      simpa only [sub_zero] using hu.norm_gradient_sub_le (f p) 0
    have h2 : ‖gradient u (f p)‖ ≤ ‖gradient u 0‖ + ‖f p‖ :=
      (norm_le_norm_sub_add _ _).trans (by linarith)
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h2 2, sq_nonneg (‖gradient u 0‖ - ‖f p‖)]
  have hinn1_int : Integrable (fun p : E × E × E ↦ ⟪gradient u p.1, p.2.2 - p.1⟫) π := by
    refine ((hgrad_sq continuous_fst hπ.memLp_fst).add
      ((hπ.memLp_snd_snd.sub hπ.memLp_fst).integrable_norm_pow two_ne_zero)).mono'
      ((hu_lip.continuous.comp continuous_fst).inner
        ((continuous_snd.comp continuous_snd).sub continuous_fst)).aestronglyMeasurable
      (ae_of_all π fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    dsimp only [Pi.add_apply, Pi.sub_apply]
    nlinarith [sq_nonneg (‖gradient u p.1‖ - ‖p.2.2 - p.1‖), norm_nonneg (gradient u p.1),
      norm_nonneg (p.2.2 - p.1)]
  have hinn2_int : Integrable (fun p : E × E × E ↦ ⟪gradient u p.2.1, p.2.2 - p.2.1⟫) π := by
    refine ((hgrad_sq (continuous_fst.comp continuous_snd) hπ.memLp_snd_fst).add
      ((hπ.memLp_snd_snd.sub hπ.memLp_snd_fst).integrable_norm_pow two_ne_zero)).mono'
      ((hu_lip.continuous.comp (continuous_fst.comp continuous_snd)).inner
        ((continuous_snd.comp continuous_snd).sub
          (continuous_fst.comp continuous_snd))).aestronglyMeasurable
      (ae_of_all π fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    dsimp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply]
    nlinarith [sq_nonneg (‖gradient u p.2.1‖ - ‖p.2.2 - p.2.1‖), norm_nonneg (gradient u p.2.1),
      norm_nonneg (p.2.2 - p.2.1)]
  have hu1_int : Integrable (fun p : E × E × E ↦ u p.1) π :=
    (integrable_map_measure hu_c1.continuous.aestronglyMeasurable measurable_fst.aemeasurable).mp
      (hπ.map_fst ▸ hu.integrable hμ)
  have hp21_meas : Measurable (fun p : E × E × E ↦ p.2.1) := measurable_fst.comp measurable_snd
  have hu2_int : Integrable (fun p : E × E × E ↦ u p.2.1) π :=
    (integrable_map_measure hu_c1.continuous.aestronglyMeasurable hp21_meas.aemeasurable).mp
      (hπ.map_snd_fst ▸ hu.integrable hν)
  have hcost_int : Integrable (fun p : E × E × E ↦ cost3 p.1 p.2.1 p.2.2) π := by
    refine ((((hπ.memLp_snd_snd.sub hπ.memLp_fst).integrable_norm_pow two_ne_zero).add
      ((hπ.memLp_snd_snd.sub hπ.memLp_snd_fst).integrable_norm_pow two_ne_zero)).div_const 2).congr
      (ae_of_all π fun p ↦ ?_)
    simp only [cost3_apply, Pi.add_apply, Pi.sub_apply]
  have ht2_int : Integrable (fun p : E × E × E ↦ u p.2.1 + ⟪gradient u p.2.1, p.2.2 - p.2.1⟫) π :=
    hu2_int.add hinn2_int
  have ht1_int : Integrable (fun p : E × E × E ↦ u p.1 + ⟪gradient u p.1, p.2.2 - p.1⟫) π :=
    hu1_int.add hinn1_int
  have htaylor_int : Integrable (fun p : E × E × E ↦
      (u p.2.1 + ⟪gradient u p.2.1, p.2.2 - p.2.1⟫) -
        (u p.1 + ⟪gradient u p.1, p.2.2 - p.1⟫)) π := ht2_int.sub ht1_int
  have hgap_nn : 0 ≤ fun p : E × E × E ↦ cost3 p.1 p.2.1 p.2.2 -
      ((u p.2.1 + ⟪gradient u p.2.1, p.2.2 - p.2.1⟫) -
        (u p.1 + ⟪gradient u p.1, p.2.2 - p.1⟫)) := fun p ↦ by
    dsimp only [Pi.zero_apply]
    rw [sub_nonneg, cost3_apply]
    exact (MeasureTheory.hasOneLipGrad_iff_threePoint (hu_c1.differentiable one_ne_zero)).mp hu
      p.1 p.2.1 p.2.2
  have hgap_eq : ∫ p : E × E × E, (cost3 p.1 p.2.1 p.2.2 -
      ((u p.2.1 + ⟪gradient u p.2.1, p.2.2 - p.2.1⟫) -
        (u p.1 + ⟪gradient u p.1, p.2.2 - p.1⟫))) ∂π =
      MeasureTheory.threePointCost π - (FirstOrderLoad.ofMeasure μ ν).eval u := by
    have hu1_map : ∫ p : E × E × E, u p.1 ∂π = ∫ x, u x ∂μ := by
      rw [← hπ.map_fst, integral_map measurable_fst.aemeasurable
        hu_c1.continuous.aestronglyMeasurable]
    have hu2_map : ∫ p : E × E × E, u p.2.1 ∂π = ∫ y, u y ∂ν := by
      rw [← hπ.map_snd_fst, integral_map hp21_meas.aemeasurable
        hu_c1.continuous.aestronglyMeasurable]
    rw [integral_sub hcost_int htaylor_int, integral_cost3_eq_threePointCost,
      integral_sub ht2_int ht1_int, integral_add hu2_int hinn2_int,
      integral_add hu1_int hinn1_int, hzero1, hzero2, add_zero, add_zero, hu1_map, hu2_map,
      FirstOrderLoad.eval_ofMeasure (hu.integrable hμ) (hu.integrable hν)]
  have hnogap := hessianKRValue_ofMeasure_eq_ot3Value hμ hν hmean
  have heval_le : (FirstOrderLoad.ofMeasure μ ν).eval u ≤
      hessianKRValue (FirstOrderLoad.ofMeasure μ ν) := by
    rw [FirstOrderLoad.eval_ofMeasure (hu.integrable hμ) (hu.integrable hν),
      hessianKRValue_ofMeasure_eq_zolotarev2Dist hμ hν hmean]
    exact MeasureTheory.integral_sub_le_zolotarev2Dist hu
      (MeasureTheory.zolotarev2EDist_ne_top_of_measureMean_eq hμ hν hmean)
  have hot_le : ot3Value μ ν ≤ MeasureTheory.threePointCost π := by
    rw [ot3Value_def]
    exact csInf_le ⟨0, by rintro _ ⟨π', _, rfl⟩; exact MeasureTheory.threePointCost_nonneg π'⟩
      ⟨π, hπ, rfl⟩
  have h0_iff := integral_eq_zero_iff_of_nonneg hgap_nn (hcost_int.sub htaylor_int)
  rw [hgap_eq, sub_eq_zero] at h0_iff
  refine ⟨fun ⟨hu_opt, hπ_opt⟩ ↦ ?_, fun hae ↦ ?_⟩
  · exact (h0_iff.mp (by linarith)).mono fun p hp ↦ by
      dsimp only [Pi.zero_apply] at hp
      exact (sub_eq_zero.mp hp).symm
  · have heq : MeasureTheory.threePointCost π = (FirstOrderLoad.ofMeasure μ ν).eval u :=
      h0_iff.mpr (hae.mono fun p hp ↦ by
        dsimp only [Pi.zero_apply]
        exact sub_eq_zero.mpr hp.symm)
    exact ⟨by linarith, by linarith⟩

/-- **Kantorovich–Rubinstein Hessian optimal-transport strong duality** (complete bundle): for
equal-barycentre probability measures $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^d)$,
$\mathcal{I}(\nu - \mu) = \mathcal{J}(\mu, \nu)$, optimal pairs $(u, \pi)$ exist, and joint
optimality is characterized by the $\pi$-almost-everywhere three-point equality against `cost3`. -/
theorem hessianKR_ot3_strong_duality {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ)
    (hν : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 ν)
    (hmean : measureMean μ = measureMean ν) :
    (hessianKRValue (FirstOrderLoad.ofMeasure μ ν) = ot3Value μ ν ∧
      ∃ u π, MeasureTheory.HasOneLipGrad u ∧ MeasureTheory.IsEquilibriumThreePlan π μ ν ∧
        (FirstOrderLoad.ofMeasure μ ν).eval u = hessianKRValue (FirstOrderLoad.ofMeasure μ ν) ∧
        MeasureTheory.threePointCost π = ot3Value μ ν) ∧
    (∀ u π, MeasureTheory.HasOneLipGrad u → MeasureTheory.IsEquilibriumThreePlan π μ ν →
      (((FirstOrderLoad.ofMeasure μ ν).eval u =
          hessianKRValue (FirstOrderLoad.ofMeasure μ ν) ∧
        MeasureTheory.threePointCost π = ot3Value μ ν) ↔
        ∀ᵐ p ∂π,
          (u p.2.1 + ⟪gradient u p.2.1, p.2.2 - p.2.1⟫) -
            (u p.1 + ⟪gradient u p.1, p.2.2 - p.1⟫) = cost3 p.1 p.2.1 p.2.2)) :=
  ⟨⟨hessianKRValue_ofMeasure_eq_ot3Value hμ hν hmean,
    exists_optimal_hasOneLipGrad_and_threePlan hμ hν hmean⟩,
    fun _ _ hu hπ ↦ isOptimal_hasOneLipGrad_and_threePlan_iff hu hπ⟩

end HessianKRStrongDuality

/-! ### 3. Intended-Domain Non-Vacuity Witness on $\mathbb{R}^2$ -/

section NonVacuityWitness

/-- Non-degenerate planar sanity check (`d = 2`): on `EuclideanSpace ℝ (Fin 2)`, the centered
Dirac-to-symmetric-dipole pair $\mu = \delta_0$ and $\nu = \frac{1}{2}\delta_{e_1} +
\frac{1}{2}\delta_{-e_1}$ satisfies $\mu \ne \nu$, `measureMean μ = measureMean ν = 0`,
`hessianKRValue (FirstOrderLoad.ofMeasure μ ν) = ot3Value μ ν = 1 / 2 > 0`, and
`minVarValue μ ν = dualTwoConvexValue μ ν = 1`, jointly inhabiting all hypotheses and conclusions
of the main duality theorems. -/
theorem exists_planar_strict_pos_hessianKR_ot3_witness :
    ∃ (μ ν ρ : Measure (EuclideanSpace ℝ (Fin 2)))
      (u : EuclideanSpace ℝ (Fin 2) → ℝ)
      (π : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ×
        EuclideanSpace ℝ (Fin 2)))
      (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν),
      μ ≠ ν ∧
      MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 μ ∧
      MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 ν ∧
      measureMean μ = measureMean ν ∧
      0 < ot3Value μ ν ∧ ot3Value μ ν = 1 / 2 ∧
      hessianKRValue (FirstOrderLoad.ofMeasure μ ν) = 1 / 2 ∧
      minVarValue μ ν = 1 ∧ dualTwoConvexValue μ ν = 1 ∧
      MeasureTheory.HasOneLipGrad u ∧
      MeasureTheory.IsEquilibriumThreePlan π μ ν ∧
      ρ ∈ ConvexDominantSet μ ν ∧ π.map (fun p ↦ p.2.2) = ρ ∧
      (FirstOrderLoad.ofMeasure μ ν).eval u = hessianKRValue (FirstOrderLoad.ofMeasure μ ν) ∧
      MeasureTheory.threePointCost π = ot3Value μ ν ∧
      measureVariance ρ = minVarValue μ ν := by
  let E := EuclideanSpace ℝ (Fin 2)
  let e₀ : E := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := EuclideanSpace.orthonormal_single.1 0
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at he₀_norm; norm_num at he₀_norm
  let μ : Measure E := Measure.dirac 0
  let ν : Measure E := (2 : ℝ≥0∞)⁻¹ • Measure.dirac e₀ + (2 : ℝ≥0∞)⁻¹ • Measure.dirac (-e₀)
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, ENNReal.inv_two_add_inv_two]⟩
  have hmem_dirac : ∀ a : E, MemLp (id : E → E) 2 (Measure.dirac a) := fun a ↦
    MemLp.of_bound measurable_id.aestronglyMeasurable ‖a‖
      ((ae_eq_dirac' measurable_id).mono fun _ hx ↦ le_of_eq (congrArg norm hx))
  have hμ_lp := hmem_dirac 0
  have hν_lp : MemLp (id : E → E) 2 ν :=
    ((hmem_dirac e₀).smul_measure (by simp)).add_measure
      ((hmem_dirac (-e₀)).smul_measure (by simp))
  have hν_mean : measureMean ν = 0 := by
    have hi : ∀ a : E, Integrable (fun x : E ↦ x) ((2 : ℝ≥0∞)⁻¹ • Measure.dirac a) := fun a ↦
      (integrable_dirac (f := fun x : E ↦ x) (by simp)).smul_measure (by simp)
    rw [measureMean_def, integral_add_measure (hi e₀) (hi (-e₀)), integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]
    simp [ENNReal.toReal_inv, smul_neg]
  have hmean : measureMean μ = measureMean ν := by rw [measureMean_dirac, hν_mean]
  have hcx : ProbabilityTheory.ConvexOrder μ ν :=
    ProbabilityTheory.convexOrder_dirac_of_integral_id_eq
      (ProbabilityTheory.hasFiniteFirstMoment_iff.mpr ⟨hν_prob, hν_lp.integrable one_le_two⟩)
      (by simpa only [measureMean_def] using hν_mean)
  have hvar_ν : measureVariance ν = 1 := by
    have hi : ∀ a : E, Integrable (fun x : E ↦ ‖x‖ ^ 2) ((2 : ℝ≥0∞)⁻¹ • Measure.dirac a) :=
      fun a ↦ (integrable_dirac (f := fun x : E ↦ ‖x‖ ^ 2) (by simp)).smul_measure (by simp)
    rw [measureVariance_def, hν_mean]
    simp_rw [sub_zero]
    rw [integral_add_measure (hi e₀) (hi (-e₀)), integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, norm_neg, he₀_norm, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    ring
  have hz2 : MeasureTheory.zolotarev2Dist μ ν = 1 / 2 := by
    rw [MeasureTheory.zolotarev2Dist_eq_half_variance_sub_of_convexOrder hcx hμ_lp hν_lp,
      measureVariance_dirac, hvar_ν]
    ring
  have hkr : hessianKRValue (FirstOrderLoad.ofMeasure μ ν) = 1 / 2 :=
    (hessianKRValue_ofMeasure_eq_zolotarev2Dist hμ_lp hν_lp hmean).trans hz2
  have hot : ot3Value μ ν = 1 / 2 :=
    (hessianKRValue_ofMeasure_eq_ot3Value hμ_lp hν_lp hmean).symm.trans hkr
  have hmv : minVarValue μ ν = 1 := by
    have h1 := hessianKRValue_eq_minVarValue_sub hμ_lp hν_lp hmean
    rw [hkr, measureVariance_dirac, hvar_ν] at h1
    linarith
  have hdv : dualTwoConvexValue μ ν = 1 :=
    (minVarValue_eq_dualTwoConvexValue hμ_lp hν_lp hmean).symm.trans hmv
  have hne : μ ≠ ν := fun heq ↦ by
    have hval := congrArg (fun η : Measure E ↦ η ({0} : Set E)) heq
    simp only [μ, ν, add_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_singleton (0 : E)), smul_eq_mul,
      Set.indicator_of_mem (Set.mem_singleton (0 : E)),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr he₀_ne),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr fun h ↦ he₀_ne (neg_eq_zero.mp h))]
      at hval
    simp at hval
  obtain ⟨u, hu, hu_val⟩ := MeasureTheory.exists_hasOneLipGrad_zolotarev2Dist_eq hμ_lp hν_lp hmean
  obtain ⟨ρ, hρ, hρ_min⟩ := exists_minimizer_minVarValue hμ_lp hν_lp hmean
  obtain ⟨π, hπ, hπ_trd, hπ_opt⟩ :=
    exists_optimal_threePlan_of_minVar_minimizer hμ_lp hν_lp hρ hρ_min
  refine ⟨μ, ν, ρ, u, π, inferInstance, hν_prob, hne, hμ_lp, hν_lp, hmean,
    by rw [hot]; norm_num, hot, hkr, hmv, hdv, hu, hπ, hρ, hπ_trd, ?_, hπ_opt, hρ_min⟩
  rw [FirstOrderLoad.eval_ofMeasure (hu.integrable hμ_lp) (hu.integrable hν_lp), hu_val,
    hessianKRValue_ofMeasure_eq_zolotarev2Dist hμ_lp hν_lp hmean]

end NonVacuityWitness

end Papers.arxiv_2412_00516
