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

public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2412_00516.GrillageMeasure

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Papers.arxiv_2412_00516.BeckmannDuality
import Papers.arxiv_2412_00516.MainTheorems
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support

/-!
# Beckmann Optimality, Midpoint Disintegration, and Diameter-Ball Support Bounds

Optimal second-order Beckmann recovery from optimal equilibrium three-plans, midpoint-gradient
disintegration, diameter-ball support concentration, and the planar non-closedness counterexample
for *Kantorovich-Rubinstein duality theory for the Hessian* (`arXiv:2412.00516v3`) by Karol
Bołbotowski and Guy Bouchitté, proved under standard Lean axioms:

1. **Eq. (3.15) admissibility and energy bound**:
   `hasDiv2_grillageMeasure_of_isEquilibriumThreePlan` and
   `beckmannEnergy_grillageMeasure_le_threePointCost`.
2. **Corollary 1.2 optimality and disintegration (`coro1_intro_part1`, `coro1_intro_part2`)**:
   second-order Beckmann optimality of `grillageMeasure πbar`, disintegration along
   `MeasureTheory.midpointGradTarget`, concentration and topological support bounds in
   `diameterBallUnion`, and literal compactness/containment when endpoint supports are compact.
3. **Planar unbounded-support erratum witness (`erratum_coro1_2_diameterBallUnion_not_isClosed`)**:
   centered probability measures $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^2)$ for which
   $\mathcal{B}(\mathrm{spt}\,\mu, \mathrm{spt}\,\nu)$ is not closed.

## Source correspondence (`grillage_arxivV3.tex`)

* Corollary 1.2 `\label{coro1-intro}` (lines 512–529) and Subsection 3.6, Eq. (3.15)
  `\label{si-admi}` (lines 1223–1272): `integrable_cost3_of_isEquilibriumThreePlan`,
  `hasDiv2_grillageMeasure_of_isEquilibriumThreePlan`,
  `beckmannEnergy_grillageMeasure_le_threePointCost`, `coro1_intro_part1`, `coro1_intro_part2`,
  `erratum_coro1_2_diameterBallUnion_not_isClosed`.

## Formalization Notes

* In `arXiv:2412.00516v3`, Corollary 1.2(ii) (`\label{coro1-intro}`, lines 523–527, Eq. `(1.16)`)
  describes $\mathcal{B}(\mathrm{spt}\,\mu, \mathrm{spt}\,\nu)$ as a closed subset containing
  $\mathrm{spt}\,\bar{\sigma}$. When $\mathrm{spt}\,\mu$ and $\mathrm{spt}\,\nu$ are compact,
  $\mathcal{B}(\mathrm{spt}\,\mu, \mathrm{spt}\,\nu)$ is indeed compact (hence closed) and contains
  $\mathrm{spt}\,\bar{\sigma}$ literally. For unbounded supports in $\mathcal{P}_2(\mathbb{R}^2)$,
  `erratum_coro1_2_diameterBallUnion_not_isClosed` exhibits centered probability measures
  $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^2)$ for which `diameterBallUnion μ.support ν.support` is
  not closed; unconditionally, $\bar{\sigma}$ gives zero variation mass to
  `(diameterBallUnion μ.support ν.support)ᶜ` and its topological support lies in
  `closure (diameterBallUnion μ.support ν.support)`.
-/

public section

open Filter InnerProductSpace MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ContDiff ENNReal Matrix MatrixOrder NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_00516

/-! ### 1. Subsection 3.6 & Corollary 1.2: Beckmann Optimality, Disintegration, Support Bounds -/

section CorollaryOnePointTwo

/-- Any `IsEquilibriumThreePlan` has finite second moments and therefore integrable `cost3`. -/
lemma integrable_cost3_of_isEquilibriumThreePlan {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    (hπ : MeasureTheory.IsEquilibriumThreePlan π μ ν) :
    Integrable (fun p ↦ cost3 p.1 p.2.1 p.2.2) π := by
  have := hπ.isProbabilityMeasure
  refine ((((hπ.memLp_snd_snd.sub hπ.memLp_fst).integrable_norm_pow two_ne_zero).add
    ((hπ.memLp_snd_snd.sub hπ.memLp_snd_fst).integrable_norm_pow two_ne_zero)).div_const 2).congr
    (ae_of_all π fun p ↦ ?_)
  simp only [cost3_apply, Pi.add_apply, Pi.sub_apply]

/-- **Eq. (3.15) admissibility**: for any equilibrium three-plan $\pi \in \Sigma(\mu, \nu)$, the
induced grillage superposition measure $\sigma_\pi$ satisfies
$\mathrm{div}^2 \sigma_\pi = \nu - \mu$ in $\mathcal{D}'(\mathbb{R}^d)$. -/
theorem hasDiv2_grillageMeasure_of_isEquilibriumThreePlan {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    (hπ : MeasureTheory.IsEquilibriumThreePlan π μ ν) :
    HasDiv2 (grillageMeasure π) (FirstOrderLoad.ofMeasure μ ν) := by
  have := hπ.isProbabilityMeasure
  refine hasDiv2_iff.mpr ⟨isSymmMatrixMeasure_grillageMeasure π, fun φ hφ_s hφ_cs ↦ ?_⟩
  have hφ_c2 : ContDiff ℝ 2 φ := hφ_s.of_le (by simp)
  have hcost := integrable_cost3_of_isEquilibriumThreePlan hπ
  obtain ⟨_, hpair⟩ := pairMatrix_hessianMatrix_grillageMeasure hcost hφ_c2 hφ_cs
  have hφ_int_μ : Integrable φ μ := hφ_s.continuous.integrable_of_hasCompactSupport hφ_cs
  have hφ_int_ν : Integrable φ ν := hφ_s.continuous.integrable_of_hasCompactSupport hφ_cs
  obtain ⟨B₀, hB₀⟩ := hφ_cs.exists_bound_of_continuous hφ_s.continuous
  have hg_cont : Continuous (gradient φ) := continuous_gradient_of_contDiff (hφ_c2.of_le one_le_two)
  have hg_cs : HasCompactSupport (gradient φ) := by
    have heq : gradient φ = (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ φ :=
      funext fun _ ↦ (toDual ℝ _).symm_apply_eq.mpr toDual_gradient.symm
    rw [heq]
    exact (hφ_cs.fderiv ℝ).comp_left (map_zero _)
  obtain ⟨B₁, hB₁⟩ := hg_cs.exists_bound_of_continuous hg_cont
  have hB_lin : ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖gradient φ x‖ ≤ C * (1 + ‖x‖) :=
    ⟨max B₁ 0, fun x ↦ by
      nlinarith [hB₁ x, le_max_left B₁ 0, le_max_right B₁ 0, norm_nonneg x]⟩
  have hzero1 : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d), ⟪gradient φ p.1, p.2.2 - p.1⟫ ∂π = 0 := by
    simpa only [real_inner_comm] using
      hπ.integral_inner_sub_eq_zero_of_linearGrowth hg_cont.measurable hB_lin
  have hzero2 : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d), ⟪gradient φ p.2.1, p.2.2 - p.2.1⟫ ∂π = 0 := by
    simpa only [real_inner_comm] using
      hπ.integral_inner_sub_snd_eq_zero_of_linearGrowth hg_cont.measurable hB_lin
  have hφ1_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ φ p.1) π :=
    (integrable_const (max B₀ 0)).mono'
      (hφ_s.continuous.comp continuous_fst).aestronglyMeasurable
      (ae_of_all π fun p ↦ (hB₀ p.1).trans (le_max_left _ _))
  have hφ2_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ φ p.2.1) π :=
    (integrable_const (max B₀ 0)).mono'
      (hφ_s.continuous.comp (continuous_fst.comp continuous_snd)).aestronglyMeasurable
      (ae_of_all π fun p ↦ (hB₀ p.2.1).trans (le_max_left _ _))
  have hinn1_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ ⟪gradient φ p.1, p.2.2 - p.1⟫) π := by
    refine (((hπ.memLp_snd_snd.sub hπ.memLp_fst).integrable one_le_two).norm.const_mul
      (max B₁ 0)).mono' ((hg_cont.comp continuous_fst).inner
        ((continuous_snd.comp continuous_snd).sub continuous_fst)).aestronglyMeasurable
      (ae_of_all π fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((hB₁ p.1).trans (le_max_left _ _)) (norm_nonneg _))
  have hinn2_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ ⟪gradient φ p.2.1, p.2.2 - p.2.1⟫) π := by
    refine (((hπ.memLp_snd_snd.sub hπ.memLp_snd_fst).integrable one_le_two).norm.const_mul
      (max B₁ 0)).mono' ((hg_cont.comp (continuous_fst.comp continuous_snd)).inner
        ((continuous_snd.comp continuous_snd).sub
          (continuous_fst.comp continuous_snd))).aestronglyMeasurable
      (ae_of_all π fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
      ((hB₁ p.2.1).trans (le_max_left _ _)) (norm_nonneg _))
  have h1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ φ p.1 + ⟪gradient φ p.1, p.2.2 - p.1⟫) π :=
    hφ1_int.add hinn1_int
  have h2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ φ p.2.1 + ⟪gradient φ p.2.1, p.2.2 - p.2.1⟫) π :=
    hφ2_int.add hinn2_int
  have hbpl : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) ↦ (basicPointLoad p.1 p.2.1 p.2.2).eval φ) =
      fun p ↦ (φ p.2.1 + ⟪gradient φ p.2.1, p.2.2 - p.2.1⟫) -
        (φ p.1 + ⟪gradient φ p.1, p.2.2 - p.1⟫) := funext fun p ↦ basicPointLoad_eval _ _ _ _
  have hm1 : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d), φ p.1 ∂π = ∫ x, φ x ∂μ := by
    rw [← hπ.map_fst, integral_map measurable_fst.aemeasurable hφ_s.continuous.aestronglyMeasurable]
  have hm2 : ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d), φ p.2.1 ∂π = ∫ y, φ y ∂ν := by
    have h21_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) ↦ p.2.1) := by fun_prop
    rw [← hπ.map_snd_fst,
      integral_map h21_meas.aemeasurable hφ_s.continuous.aestronglyMeasurable]
  rw [hpair, hbpl, integral_sub h2 h1, integral_add hφ2_int hinn2_int,
    integral_add hφ1_int hinn1_int, hzero1, hzero2, add_zero, add_zero, hm1, hm2,
    FirstOrderLoad.eval_ofMeasure hφ_int_μ hφ_int_ν]

/-- **Eq. (3.15) energy bound**: for any equilibrium three-plan $\pi \in \Sigma(\mu, \nu)$,
`beckmannEnergy (grillageMeasure π) ≤ MeasureTheory.threePointCost π`. -/
theorem beckmannEnergy_grillageMeasure_le_threePointCost {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))}
    {π : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    (hπ : MeasureTheory.IsEquilibriumThreePlan π μ ν) :
    beckmannEnergy (grillageMeasure π) ≤ MeasureTheory.threePointCost π := by
  have := hπ.isProbabilityMeasure
  exact (beckmannEnergy_grillageMeasure_le
    (integrable_cost3_of_isEquilibriumThreePlan hπ)).trans_eq (integral_cost3_eq_threePointCost π)

/-- **Corollary 1.2(i)**: if $\bar{\pi} \in \Sigma(\mu, \nu)$ is an optimal equilibrium three-plan
with `threePointCost πbar = ot3Value μ ν`, then $\bar{\sigma} = \sigma_{\bar{\pi}}$ solves the
second-order Beckmann problem for $f = \nu - \mu$. -/
theorem coro1_intro_part1 {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {πbar : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    (hπbar : MeasureTheory.IsEquilibriumThreePlan πbar μ ν)
    (hopt : MeasureTheory.threePointCost πbar = ot3Value μ ν) :
    HasDiv2 (grillageMeasure πbar) (FirstOrderLoad.ofMeasure μ ν) ∧
      beckmannEnergy (grillageMeasure πbar) = beckmannValue (FirstOrderLoad.ofMeasure μ ν) := by
  have hadm : (FirstOrderLoad.ofMeasure μ ν).IsAdmissible :=
    FirstOrderLoad.isAdmissible_ofMeasure hπbar.memLp_left hπbar.memLp_right
  have hbal : (FirstOrderLoad.ofMeasure μ ν).IsBalanced :=
    (FirstOrderLoad.isBalanced_ofMeasure_iff hπbar.memLp_left hπbar.memLp_right).mpr
      hπbar.measureMean_eq
  have hdiv : HasDiv2 (grillageMeasure πbar) (FirstOrderLoad.ofMeasure μ ν) :=
    hasDiv2_grillageMeasure_of_isEquilibriumThreePlan hπbar
  have hlow : beckmannValue (FirstOrderLoad.ofMeasure μ ν) ≤
      beckmannEnergy (grillageMeasure πbar) := by
    rw [beckmannValue_def]
    exact csInf_le ⟨0, by rintro _ ⟨σ, _, rfl⟩; exact beckmannEnergy_nonneg σ⟩
      ⟨grillageMeasure πbar, hdiv, rfl⟩
  have hhigh : beckmannEnergy (grillageMeasure πbar) ≤
      beckmannValue (FirstOrderLoad.ofMeasure μ ν) :=
    calc beckmannEnergy (grillageMeasure πbar) ≤ MeasureTheory.threePointCost πbar :=
          beckmannEnergy_grillageMeasure_le_threePointCost hπbar
      _ = ot3Value μ ν := hopt
      _ = hessianKRValue (FirstOrderLoad.ofMeasure μ ν) :=
          (hessianKRValue_ofMeasure_eq_ot3Value hπbar.memLp_left hπbar.memLp_right
            hπbar.measureMean_eq).symm
      _ = beckmannValue (FirstOrderLoad.ofMeasure μ ν) := hessianKRValue_eq_beckmannValue hadm hbal
  exact ⟨hdiv, le_antisymm hhigh hlow⟩

/-- **Corollary 1.2(ii)**: for any optimal pair $(\bar{\pi}, \bar{u})$ with
$\bar{\pi} \in \Sigma(\mu, \nu)$ and `HasOneLipGrad ubar`, $\bar{\pi}$ disintegrates onto the graph
of `MeasureTheory.midpointGradTarget ubar` over $\bar{\gamma} = (\mathrm{pr}_{1,2})_\# \bar{\pi}$,
`grillageMeasure πbar` vanishes outside `diameterBallUnion μ.support ν.support` and has topological
support in `closure (diameterBallUnion μ.support ν.support)`, and when `μ.support` and `ν.support`
are compact, `diameterBallUnion μ.support ν.support` is compact and contains
`(matrixControlMeasure (grillageMeasure πbar)).support` literally. -/
theorem coro1_intro_part2 {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {πbar : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d))}
    {ubar : EuclideanSpace ℝ (Fin d) → ℝ}
    (hπbar : MeasureTheory.IsEquilibriumThreePlan πbar μ ν)
    (hubar : MeasureTheory.HasOneLipGrad ubar)
    (hπbar_opt : MeasureTheory.threePointCost πbar = ot3Value μ ν)
    (hubar_opt : (FirstOrderLoad.ofMeasure μ ν).eval ubar =
      hessianKRValue (FirstOrderLoad.ofMeasure μ ν)) :
    let γbar := πbar.map fun p ↦ (p.1, p.2.1)
    let S := diameterBallUnion μ.support ν.support
    (πbar = γbar.map fun q ↦ (q.1, q.2, MeasureTheory.midpointGradTarget ubar q.1 q.2)) ∧
      (∀ φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) → ℝ,
        Integrable φ πbar →
        ∫ p, φ p ∂πbar = ∫ q, φ (q.1, q.2, MeasureTheory.midpointGradTarget ubar q.1 q.2) ∂γbar) ∧
      (matrixControlMeasure (grillageMeasure πbar) Sᶜ = 0 ∧
        (∀ s, MeasurableSet s → Disjoint s S → grillageMeasure πbar s = 0) ∧
        (∀ i j, ((grillageMeasure πbar).matrixEntry i j).totalVariation.support ⊆ closure S) ∧
        (matrixControlMeasure (grillageMeasure πbar)).support ⊆ closure S) ∧
      (IsCompact μ.support → IsCompact ν.support →
        IsCompact S ∧ (matrixControlMeasure (grillageMeasure πbar)).support ⊆ S) := by
  intro γbar S
  have := hπbar.isProbabilityMeasure
  have hμ := hπbar.memLp_left
  have hν := hπbar.memLp_right
  have hmean := hπbar.measureMean_eq
  have hz2_ubar : (∫ x, ubar x ∂ν) - ∫ x, ubar x ∂μ = MeasureTheory.zolotarev2Dist μ ν := by
    rw [← FirstOrderLoad.eval_ofMeasure (hubar.integrable hμ) (hubar.integrable hν), hubar_opt,
      hessianKRValue_ofMeasure_eq_zolotarev2Dist hμ hν hmean]
  have hz2_πbar : MeasureTheory.threePointCost πbar = MeasureTheory.zolotarev2Dist μ ν := by
    rw [hπbar_opt, ← hessianKRValue_ofMeasure_eq_ot3Value hμ hν hmean,
      hessianKRValue_ofMeasure_eq_zolotarev2Dist hμ hν hmean]
  obtain ⟨hdisint, _⟩ := (MeasureTheory.isOptimal_threePlan_and_hasOneLipGrad_iff hπbar hubar).mp
    ⟨hz2_πbar, hz2_ubar⟩
  have hT_cont : Continuous (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (q.1, q.2, MeasureTheory.midpointGradTarget ubar q.1 q.2)) :=
    continuous_fst.prodMk
      (continuous_snd.prodMk (MeasureTheory.continuous_midpointGradTarget hubar))
  have hint_eq : ∀ φ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
      EuclideanSpace ℝ (Fin d) → ℝ,
      Integrable φ πbar →
      ∫ p, φ p ∂πbar = ∫ q, φ (q.1, q.2, MeasureTheory.midpointGradTarget ubar q.1 q.2) ∂γbar := by
    intro φ hφ
    have hφ_map : Integrable φ
        (γbar.map fun q ↦ (q.1, q.2, MeasureTheory.midpointGradTarget ubar q.1 q.2)) :=
      hdisint ▸ hφ
    conv_lhs => rw [hdisint]
    exact integral_map hT_cont.measurable.aemeasurable hφ_map.aestronglyMeasurable
  have hae_z : ∀ᵐ p ∂πbar, p.2.2 = MeasureTheory.midpointGradTarget ubar p.1 p.2.1 := by
    let A : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d)) := {p | p.2.2 = MeasureTheory.midpointGradTarget ubar p.1 p.2.1}
    have hA_closed : IsClosed A :=
      isClosed_eq (continuous_snd.comp continuous_snd)
        ((MeasureTheory.continuous_midpointGradTarget hubar).comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    have hproj12_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ (p.1, p.2.1)) := by fun_prop
    have hA1 : πbar A = 1 := by
      conv_lhs => rw [hdisint]
      rw [Measure.map_apply hT_cont.measurable hA_closed.measurableSet,
        show (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (q.1, q.2, MeasureTheory.midpointGradTarget ubar q.1 q.2)) ⁻¹' A = Set.univ by
          ext q; simp only [Set.mem_preimage, Set.mem_univ, iff_true, A]; rfl,
        Measure.map_apply hproj12_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]
    have hAc : πbar Aᶜ = 0 := by
      rw [measure_compl hA_closed.measurableSet (measure_ne_top πbar _), hA1, measure_univ,
        tsub_self]
    exact ae_iff.mpr hAc
  have hae_x : ∀ᵐ p ∂πbar, p.1 ∈ μ.support := by
    have h21 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) ↦ p.1) := measurable_fst
    exact (ae_map_iff h21.aemeasurable Measure.isClosed_support.measurableSet).mp
      (by rw [hπbar.map_fst]; exact Measure.support_mem_ae)
  have hae_y : ∀ᵐ p ∂πbar, p.2.1 ∈ ν.support := by
    have h21 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d) ↦ p.2.1) := by fun_prop
    exact (ae_map_iff h21.aemeasurable Measure.isClosed_support.measurableSet).mp
      (by rw [hπbar.map_snd_fst]; exact Measure.support_mem_ae)
  have hae_ball : ∀ᵐ p ∂πbar, p.1 ∈ μ.support ∧ p.2.1 ∈ ν.support ∧
      p.2.2 ∈ diameterBall p.1 p.2.1 := by
    filter_upwards [hae_x, hae_y, hae_z] with p hx hy hz
    exact ⟨hx, hy, hz ▸ midpointGradTarget_mem_diameterBall hubar p.1 p.2.1⟩
  have hconc := matrixControlMeasure_grillageMeasure_compl_diameterBallUnion_eq_zero
    Measure.isClosed_support Measure.isClosed_support hae_ball
  refine ⟨hdisint, hint_eq, hconc, fun hμ_cpt hν_cpt ↦ ?_⟩
  have hS_cpt := isCompact_diameterBallUnion hμ_cpt hν_cpt
  refine ⟨hS_cpt, ?_⟩
  dsimp [S]
  rw [← hS_cpt.isClosed.closure_eq]
  exact hconc.2.2.2

/-- **Erratum witness for Corollary 1.2(ii) (`arXiv:2412.00516v3`, lines 523–527, Eq. (1.16))**:
when supports are unbounded, `diameterBallUnion μ.support ν.support` need not be closed! On
$\mathbb{R}^2$, $\mu = \delta_0$ and $\nu = \sum_{n=0}^\infty 2^{-(n+2)}(\delta_{(0, n+1)} +
\delta_{(0, -(n+1))})$ satisfy $\mu, \nu \in \mathcal{P}_2(\mathbb{R}^2)$ with $[\mu] = [\nu]$,
while $(1, 2/(k+2)) \in \mathcal{B}(\mathrm{spt}\,\mu, \mathrm{spt}\,\nu)$ converges to
$(1, 0) \notin \mathcal{B}(\mathrm{spt}\,\mu, \mathrm{spt}\,\nu)$. -/
theorem erratum_coro1_2_diameterBallUnion_not_isClosed :
    ∃ (μ ν : Measure (EuclideanSpace ℝ (Fin 2)))
      (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure ν),
      MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 μ ∧
      MemLp (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) 2 ν ∧
      measureMean μ = measureMean ν ∧
      ¬ IsClosed (diameterBallUnion μ.support ν.support) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let pt : ℝ → E := fun y ↦ WithLp.toLp 2 ![0, y]
  have hpt_norm : ∀ y : ℝ, ‖pt y‖ = |y| := fun y ↦ by
    rw [EuclideanSpace.norm_eq]
    simp_rw [pt, Real.norm_eq_abs, Fin.sum_univ_two]
    simp [Real.sqrt_sq_eq_abs]
  let w : ℕ → ℝ≥0∞ := fun n ↦ (2 : ℝ≥0∞)⁻¹ ^ (n + 2)
  have hw_sum : ∑' n : ℕ, w n = (2 : ℝ≥0∞)⁻¹ := by
    have hgeo : ∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n = 2 := by
      rw [ENNReal.tsum_geometric]
      have h1 : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
        rw [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_left (by norm_num)]
      rw [h1, inv_inv]
    have hrew : (fun n : ℕ ↦ w n) = fun n ↦ (4 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ n :=
      funext fun n ↦ by
        dsimp [w]
        rw [pow_add, mul_comm (((2 : ℝ≥0∞)⁻¹) ^ n)]
        congr 1
        rw [sq, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          show (2 : ℝ≥0∞) * 2 = 4 by norm_num]
    rw [hrew, ENNReal.tsum_mul_left, hgeo,
      show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  let μ : Measure E := Measure.dirac 0
  let ν : Measure E := Measure.sum fun n : ℕ ↦
    w n • (Measure.dirac (pt (n + 1)) + Measure.dirac (pt (-(n + 1))))
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    dsimp [ν]
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, one_add_one_eq_two]
    rw [ENNReal.tsum_mul_right, hw_sum, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  have hμ_lp : MemLp (id : E → E) 2 μ := memLp_dirac (by simp)
  have hν_lp : MemLp (id : E → E) 2 ν := by
    refine (memLp_two_iff_integrable_sq_norm measurable_id.aestronglyMeasurable).mpr ?_
    refine ⟨(measurable_id.norm.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_sum_measure]
    have hnorm_enorm : ∀ x : E, ‖‖id x‖ ^ 2‖ₑ = ‖id x‖ₑ ^ 2 := fun x ↦ by
      rw [Real.eNorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
        ENNReal.ofReal_eq_coe_nnreal]; rfl
    simp_rw [hnorm_enorm]
    have hterm : ∀ n : ℕ, ∫⁻ x, ‖id x‖ₑ ^ 2 ∂(w n •
        (Measure.dirac (pt (n + 1)) + Measure.dirac (pt (-(n + 1))))) =
        w n * (2 * ((n : ℝ≥0∞) + 1) ^ 2) := fun n ↦ by
      rw [lintegral_smul_measure, lintegral_add_measure, lintegral_dirac, lintegral_dirac,
        eNorm_eq_nnNorm, eNorm_eq_nnNorm]
      have hn1 : ‖pt (n + 1)‖₊ = (n : ℝ≥0) + 1 := by
        ext; rw [coe_nnNorm, hpt_norm, abs_of_nonneg (by positivity)]; simp
      have hn2 : ‖pt (-(n + 1))‖₊ = (n : ℝ≥0) + 1 := by
        ext; rw [coe_nnNorm, hpt_norm, abs_neg, abs_of_nonneg (by positivity)]; simp
      simp only [id_eq, hn1, hn2, ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one]
      ring
    simp_rw [hterm]
    have hle : (∑' n : ℕ, w n * (2 * ((n : ℝ≥0∞) + 1) ^ 2)) =
        ENNReal.ofReal (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 2) * (2 * ((n : ℝ) + 1) ^ 2)) := by
      have hsumm : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 2) * (2 * ((n : ℝ) + 1) ^ 2)) := by
        have hdom : Summable (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) := by
          have := summable_pow_mul_geometric_of_norm_lt_one 2 (r := (1 / 2 : ℝ)) (by norm_num)
          simpa [norm_inv] using this
        have hsum_lin : Summable (fun n : ℕ ↦ (n : ℝ) * (1 / 2 : ℝ) ^ n) := by
          have := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 2 : ℝ)) (by norm_num)
          simpa [pow_one] using this
        have hsum_0 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        refine (((hdom.add (hsum_lin.mul_left 2)).add hsum_0).mul_left (1 / 2)).congr fun n ↦ ?_
        ring
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by positivity) hsumm]
      refine tsum_congr fun n ↦ ?_
      have hhalf : ENNReal.ofReal (1 / 2 : ℝ) = (2 : ℝ≥0∞)⁻¹ := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), hhalf,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      norm_num [w]
    rw [hle]
    exact ENNReal.ofReal_lt_top
  have hν_mean : measureMean ν = 0 := by
    rw [measureMean_def]
    have hint : Integrable (fun x : E ↦ x) ν := hν_lp.integrable one_le_two
    have hsum_meas : ν = Measure.sum fun n : ℕ ↦
        w n • (Measure.dirac (pt (n + 1)) + Measure.dirac (pt (-(n + 1)))) := rfl
    change ∫ x : E, (fun y : E ↦ y) x ∂ν = 0
    rw [hsum_meas, integral_sum_measure hint]
    have hterm0 : ∀ n : ℕ, ∫ x, (fun y : E ↦ y) x ∂(w n •
        (Measure.dirac (pt (n + 1)) + Measure.dirac (pt (-(n + 1))))) = 0 := fun n ↦ by
      have hi1 : Integrable (fun y : E ↦ y) (Measure.dirac (pt (n + 1))) :=
        integrable_dirac (by simp)
      have hi2 : Integrable (fun y : E ↦ y) (Measure.dirac (pt (-(n + 1)))) :=
        integrable_dirac (by simp)
      rw [integral_smul_measure, integral_add_measure hi1 hi2, integral_dirac, integral_dirac]
      have hneg : pt (-(n + 1)) = -pt (n + 1) := by
        dsimp [pt]; rw [← WithLp.toLp_neg]; congr 1; ext i; fin_cases i <;> simp
      simp only [hneg, add_neg_cancel, smul_zero]
    rw [tsum_congr hterm0, tsum_zero]
  have hmean : measureMean μ = measureMean ν := by rw [measureMean_dirac, hν_mean]
  have hμ_supp : μ.support = {0} := by
    rw [Measure.support_dirac, isClosed_singleton.closure_eq]
  have hν_supp_eq : ν.support = Set.range (fun n : ℕ ↦ pt (n + 1)) ∪
      Set.range (fun n : ℕ ↦ pt (-(n + 1))) := by
    let A : Set E := Set.range (fun n : ℕ ↦ pt (n + 1)) ∪ Set.range (fun n : ℕ ↦ pt (-(n + 1)))
    have hA_closed : IsClosed A := by
      rw [← isSeqClosed_iff_isClosed]
      intro f p hf hp
      by_contra hpA
      have hp_mem : ∀ k : ℕ, (∃ n : ℕ, f k = pt (n + 1)) ∨ (∃ n : ℕ, f k = pt (-(n + 1))) :=
        fun k ↦ by simpa [A, eq_comm] using hf k
      obtain ⟨K, hK⟩ :=
        Filter.eventually_atTop.mp ((Metric.tendsto_nhds.mp hp) (1 / 2 : ℝ) (by norm_num))
      have hconst : ∀ k ≥ K, f k = f K := fun k hk ↦ by
        have hdist : dist (f k) (f K) < 1 :=
          (dist_triangle (f k) p (f K)).trans_lt
            (by linarith [hK k hk, dist_comm (f K) p ▸ hK K le_rfl])
        have h1 : ∀ y z : ℝ, dist (pt y) (pt z) = |y - z| := fun y z ↦ by
          rw [dist_eq_norm]
          have hsub : pt y - pt z = pt (y - z) := by
            dsimp [pt]; rw [← WithLp.toLp_sub]; congr 1; ext i; fin_cases i <;> simp
          rw [hsub, hpt_norm]
        rcases hp_mem k with ⟨nk, hfk⟩ | ⟨nk, hfk⟩ <;>
          rcases hp_mem K with ⟨nK, hfK⟩ | ⟨nK, hfK⟩
        · rw [hfk, hfK, h1] at hdist
          have hlt : |(nk : ℝ) - nK| < 1 := by convert hdist using 2; ring
          obtain ⟨h1, h2⟩ := abs_lt.mp hlt
          have hlt1 : nk < nK + 1 := by exact_mod_cast (by linarith : (nk : ℝ) < (nK : ℝ) + 1)
          have hlt2 : nK < nk + 1 := by exact_mod_cast (by linarith : (nK : ℝ) < (nk : ℝ) + 1)
          have heq : nk = nK := by omega
          rw [hfk, hfK, heq]
        · rw [hfk, hfK, h1] at hdist
          have hge : (2 : ℝ) ≤ |(nk : ℝ) + 1 - -((nK : ℝ) + 1)| := by
            rw [sub_neg_eq_add, abs_of_nonneg (by positivity)]
            linarith [Nat.cast_nonneg (α := ℝ) nk, Nat.cast_nonneg (α := ℝ) nK]
          linarith [hdist, hge]
        · rw [hfk, hfK, h1] at hdist
          have hge : (2 : ℝ) ≤ |-((nk : ℝ) + 1) - ((nK : ℝ) + 1)| := by
            rw [show -((nk : ℝ) + 1) - ((nK : ℝ) + 1) = -((nk : ℝ) + nK + 2) by ring,
              abs_neg, abs_of_nonneg (by positivity)]
            linarith [Nat.cast_nonneg (α := ℝ) nk, Nat.cast_nonneg (α := ℝ) nK]
          linarith [hdist, hge]
        · rw [hfk, hfK, h1] at hdist
          have hlt : |(nk : ℝ) - nK| < 1 := by
            rw [← abs_neg ((nk : ℝ) - nK)]
            convert hdist using 2; ring
          obtain ⟨h1, h2⟩ := abs_lt.mp hlt
          have hlt1 : nk < nK + 1 := by exact_mod_cast (by linarith : (nk : ℝ) < (nK : ℝ) + 1)
          have hlt2 : nK < nk + 1 := by exact_mod_cast (by linarith : (nK : ℝ) < (nk : ℝ) + 1)
          have heq : nk = nK := by omega
          rw [hfk, hfK, heq]
      have hlim : p = f K := tendsto_nhds_unique hp
        (tendsto_const_nhds.congr'
          ((Filter.eventually_ge_atTop K).mono fun k hk ↦ (hconst k hk).symm))
      exact hpA (hlim ▸ hf K)
    refine Subset.antisymm (Measure.support_subset_of_isClosed hA_closed ?_) ?_
    · rw [mem_ae_iff]
      dsimp [ν]
      rw [Measure.sum_apply _ hA_closed.measurableSet.compl, tsum_eq_zero_iff]
      intro n
      rw [smul_apply, add_apply,
        Measure.dirac_apply' _ hA_closed.measurableSet.compl,
        Measure.dirac_apply' _ hA_closed.measurableSet.compl]
      simp [A]
    · rintro y (⟨n, rfl⟩ | ⟨n, rfl⟩)
      · rw [Measure.mem_support_iff_forall]
        intro U hU
        have hpos : 0 < ν {pt (n + 1)} := by
          dsimp [ν]
          rw [Measure.sum_apply _ (measurableSet_singleton _)]
          refine lt_of_lt_of_le ?_ (le_tsum _ n)
          rw [smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _), smul_eq_mul]
          exact ENNReal.mul_pos (ENNReal.pow_pos (by simp) _).ne' (by simp)
        exact hpos.trans_le (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
      · rw [Measure.mem_support_iff_forall]
        intro U hU
        have hpos : 0 < ν {pt (-(n + 1))} := by
          dsimp [ν]
          rw [Measure.sum_apply _ (measurableSet_singleton _)]
          refine lt_of_lt_of_le ?_ (le_tsum _ n)
          rw [smul_apply, add_apply, Measure.dirac_apply_of_mem (Set.mem_singleton _), smul_eq_mul]
          exact ENNReal.mul_pos (ENNReal.pow_pos (by simp) _).ne' (by simp)
        exact hpos.trans_le (measure_mono (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)))
  let zseq : ℕ → E := fun k ↦ WithLp.toLp 2 ![1, 2 / ((k : ℝ) + 2)]
  let zlim : E := WithLp.toLp 2 ![1, 0]
  have hzseq_mem : ∀ k : ℕ, zseq k ∈ diameterBallUnion μ.support ν.support := fun k ↦ by
    refine mem_diameterBallUnion_iff.mpr ⟨0, by simp [hμ_supp], pt ((k : ℝ) + 2), ?_, ?_⟩
    · rw [hν_supp_eq]; exact Or.inl ⟨k + 1, by push_cast; ring_nf⟩
    · rw [mem_diameterBall_iff_inner_nonpos, zero_sub, inner_neg_left,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, star_trivial]
      have hcalc : -((zseq k).ofLp ⬝ᵥ (pt ((k : ℝ) + 2) - zseq k).ofLp) =
          -(1 * (0 - 1) + (2 / ((k : ℝ) + 2)) * (((k : ℝ) + 2) - 2 / ((k : ℝ) + 2))) := by
        rw [show (pt ((k : ℝ) + 2) - zseq k).ofLp =
          (pt ((k : ℝ) + 2)).ofLp - (zseq k).ofLp from rfl]
        simp [zseq, pt, dotProduct, Fin.sum_univ_two]
      rw [hcalc]
      have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hge2 : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hsq4 : (4 : ℝ) ≤ ((k : ℝ) + 2) ^ 2 := by nlinarith
      have hle1 : (2 / ((k : ℝ) + 2)) ^ 2 ≤ 1 := by
        rw [div_pow]
        exact div_le_one_of_le₀ (by norm_num at hsq4 ⊢; linarith) (sq_nonneg _)
      have hprod : (2 / ((k : ℝ) + 2)) * ((k : ℝ) + 2) = 2 := div_mul_cancel₀ 2 hpos.ne'
      nlinarith
  have hzlim_not_mem : zlim ∉ diameterBallUnion μ.support ν.support := by
    rw [mem_diameterBallUnion_iff]
    rintro ⟨x, hx, y, hy, hz⟩
    rw [hμ_supp, Set.mem_singleton_iff] at hx
    subst hx
    rw [mem_diameterBall_iff_inner_nonpos, zero_sub, inner_neg_left,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, star_trivial] at hz
    have hy0 : y 0 = 0 := by
      rw [hν_supp_eq] at hy
      rcases hy with ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> simp [pt]
    have hval : -(zlim.ofLp ⬝ᵥ (y - zlim).ofLp) = 1 := by
      rw [show (y - zlim).ofLp = y.ofLp - zlim.ofLp from rfl]
      simp [zlim, dotProduct, Fin.sum_univ_two, hy0]
    linarith
  refine ⟨μ, ν, inferInstance, hν_prob, hμ_lp, hν_lp, hmean, fun hclosed ↦ ?_⟩
  have hmem : zlim ∈ diameterBallUnion μ.support ν.support := by
    have htend : Tendsto zseq atTop (𝓝 zlim) := by
      have h1 : Tendsto (fun k : ℕ ↦ 2 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
      rw [Metric.tendsto_nhds] at h1 ⊢
      intro ε hε
      filter_upwards [h1 ε hε] with k hk
      rw [dist_eq_norm]
      have hsub : zseq k - zlim = pt (2 / ((k : ℝ) + 2)) := by
        dsimp [zseq, zlim, pt]; rw [← WithLp.toLp_sub]; congr 1; ext i; fin_cases i <;> simp
      rw [hsub, hpt_norm, abs_of_nonneg (by positivity)]
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hk
      exact hk
    exact hclosed.mem_of_tendsto htend (Eventually.of_forall hzseq_mem)
  exact hzlim_not_mem hmem

end CorollaryOnePointTwo

end Papers.arxiv_2412_00516
