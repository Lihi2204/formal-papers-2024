module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Boufelja Y., Anthony Quinn, Robert
   Shorten, "Randomized Transport Plans via Hierarchical Fully Probabilistic Design",
   arXiv:2408.02701 (v2), https://arxiv.org/abs/2408.02701. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02701.HierarchicalModel

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.Compact
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Tilted

/-!
# Hierarchical FPD-OT Strong Duality, Dual Attainment, and Non-Vacuity

Slater strong duality, dual Kantorovich-potential attainment, complementary slackness, base-level
Gibbs-ideal specialization, general supremum duality, and joint non-vacuity witness on
`Fin 2 × Fin 2` for Hierarchical Fully Probabilistic Design for Optimal Transport
(`arXiv:2408.02701v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_02701.gibbsPartitionIntegral_pos`,
  `Papers.arxiv_2408_02701.repairedDualObjective_le_sub_mul_add`,
  `Papers.arxiv_2408_02701.continuous_gibbsPartitionIntegral`: partition positivity, Slater
  coercivity, and continuity of `gibbsPartitionIntegral`.
* `Papers.arxiv_2408_02701.hfpd_strong_duality`,
  `Papers.arxiv_2408_02701.hfpd_strong_duality_of_gibbsIdealMeasure`,
  `Papers.arxiv_2408_02701.hfpd_primal_attainment_and_sup_duality`: strong duality, dual
  attainment, primal Gibbs optimality, and complementary slackness (for both `repairedDualObjective`
  and `paperDualObjective`).
* `Papers.arxiv_2408_02701.exists_nondegenerate_hfpd_witness`: concrete non-Dirac `Fin 2 × Fin 2`
  witness satisfying all hypotheses of `hfpd_strong_duality` jointly.

## Source correspondence

Read against `main.tex` (`arXiv:2408.02701v2`):
* `\label{main_theorem}`, `\label{eq:optKant}` (lines 391–416):
  `gibbsPartitionIntegral_pos`, `repairedDualObjective_le_sub_mul_add`,
  `continuous_gibbsPartitionIntegral`, `hfpd_strong_duality`,
  `hfpd_strong_duality_of_gibbsIdealMeasure`, `hfpd_primal_attainment_and_sup_duality`,
  `exists_nondegenerate_hfpd_witness`.

## Formalization Notes

* Under `\label{normalization}`, `paperDualObjective` equals `repairedDualObjective + 1`, so dual
  maxima of `paperDualObjective` equal `(hfpdPrimalObjective S_opt π_I S_I).toReal + 1` while
  `repairedDualObjective` attains `(hfpdPrimalObjective S_opt π_I S_I).toReal` with zero gap.
* Dual attainment (`IsGreatest`) requires Slater strict feasibility
  (`IsStrictlyFeasibleHyperprior`); at the boundary `η = ζ = 0`, dual attainment can fail even
  when `inf (P) = sup (D)` is finite.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_02701

open MeasureTheory InformationTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Strong duality, dual attainment, and complementary slackness -/

section StrongDuality

variable {ΩX ΩY : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]

/-- Under any feasible hyperprior `S₀` with finite primal objective, the Gibbs partition integral
`gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam` is strictly positive for all `lam : Fin 2 → ℝ≥0`. -/
theorem gibbsPartitionIntegral_pos [MeasurableSpace.CountablyGenerated ΩX]
    [MeasurableSpace.CountablyGenerated ΩY]
    {S₀ S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsProbabilityMeasure S_I]
    {π_I : Measure (ΩX × ΩY)} [IsProbabilityMeasure π_I]
    {μ₀ : Measure ΩX} [IsFiniteMeasure μ₀] {ν₀ : Measure ΩY} [IsFiniteMeasure ν₀]
    {η ζ : ℝ} (hS₀ : IsFeasibleHyperprior S₀ μ₀ ν₀ η ζ)
    (hfin₀ : hfpdPrimalObjective S₀ π_I S_I ≠ ∞) (lam : Fin 2 → ℝ≥0) :
    0 < gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam := by
  obtain ⟨hprob₀, _, _, hR0, hR1⟩ := isFeasibleHyperprior_iff _ _ _ _ _ |>.mp hS₀
  let _ : IsProbabilityMeasure S₀ := hprob₀
  rw [hfpdPrimalObjective_eq_klDiv_add_lintegral] at hfin₀
  have hkl₀ : klDiv S₀ S_I ≠ ∞ := fun htop ↦ hfin₀ (by rw [htop, top_add])
  have hbase₀ : (∫⁻ π, klDiv (evalPlanKernel π) π_I ∂S₀) ≠ ∞ :=
    fun htop ↦ hfin₀ (by rw [htop, add_top])
  have hac₀ : S₀ ≪ S_I := (klDiv_ne_top_iff.mp hkl₀).1
  have hE_top : (∫⁻ π, gibbsEnergyExtended π_I μ₀ ν₀ lam π ∂S₀) ≠ ∞ := by
    rw [lintegral_gibbsEnergyExtended_eq]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hbase₀,
      ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR0)⟩,
      ENNReal.mul_ne_top ENNReal.coe_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR1)⟩
  rw [gibbsPartitionIntegral_def,
    pos_integral_boltzmannWeight_iff (measurable_gibbsEnergyExtended π_I μ₀ ν₀ lam)]
  intro hae_top
  have h_false : ∀ᵐ _ : ProbabilityMeasure (ΩX × ΩY) ∂S₀, False := by
    filter_upwards [hac₀.ae_le hae_top,
      ae_lt_top (measurable_gibbsEnergyExtended π_I μ₀ ν₀ lam) hE_top] with _ h1 h2
    exact h2.ne h1
  have h0 := ae_iff.mp h_false; simp at h0

/-- Slater coercivity bound on `Fin 2 → ℝ≥0`: a strictly feasible hyperprior `S₀` with finite
primal value forces `repairedDualObjective ... lam` to decay linearly in `lam 0 + lam 1`. -/
theorem repairedDualObjective_le_sub_mul_add [MeasurableSpace.CountablyGenerated ΩX]
    [MeasurableSpace.CountablyGenerated ΩY]
    {S₀ S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsProbabilityMeasure S_I]
    {π_I : Measure (ΩX × ΩY)} [IsProbabilityMeasure π_I]
    {μ₀ : Measure ΩX} [IsFiniteMeasure μ₀] {ν₀ : Measure ΩY} [IsFiniteMeasure ν₀]
    {η ζ : ℝ} (hS₀ : IsStrictlyFeasibleHyperprior S₀ μ₀ ν₀ η ζ)
    (hfin₀ : hfpdPrimalObjective S₀ π_I S_I ≠ ∞) :
    ∃ δ > 0, ∀ lam : Fin 2 → ℝ≥0,
      repairedDualObjective S_I π_I μ₀ ν₀ η ζ lam ≤
        (hfpdPrimalObjective S₀ π_I S_I).toReal - δ * ((lam 0 : ℝ) + (lam 1 : ℝ)) := by
  obtain ⟨_, hη_pos, hζ_pos, hlt0, hlt1⟩ := isStrictlyFeasibleHyperprior_def _ _ _ _ _ |>.mp hS₀
  have hr0 : (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 0 ∂S₀).toReal < η := by
    simpa [ENNReal.toReal_ofReal hη_pos.le] using
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt0
  have hr1 : (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 1 ∂S₀).toReal < ζ := by
    simpa [ENNReal.toReal_ofReal hζ_pos.le] using
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt1
  set δ := min (η - (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 0 ∂S₀).toReal)
    (ζ - (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 1 ∂S₀).toReal)
  refine ⟨δ, lt_min (sub_pos.mpr hr0) (sub_pos.mpr hr1), fun lam ↦ ?_⟩
  rw [toReal_hfpdPrimalObjective_eq_repairedDualObjective_add hS₀.isFeasibleHyperprior hfin₀
    (gibbsPartitionIntegral_pos hS₀.isFeasibleHyperprior hfin₀ lam)]
  have hm0 : (lam 0 : ℝ) * δ ≤
      (lam 0 : ℝ) * (η - (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 0 ∂S₀).toReal) :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (NNReal.coe_nonneg _)
  have hm1 : (lam 1 : ℝ) * δ ≤
      (lam 1 : ℝ) * (ζ - (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 1 ∂S₀).toReal) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (NNReal.coe_nonneg _)
  linarith [ENNReal.toReal_nonneg (a := klDiv S₀ (gibbsHyperprior S_I π_I μ₀ ν₀ lam))]

/-- When marginal KL divergences are `S_I`-almost everywhere finite on the effective domain
`{π | klDiv (evalPlanKernel π) π_I ≠ ∞}`, `gibbsPartitionIntegral S_I π_I μ₀ ν₀` is continuous on
all of `Fin 2 → ℝ≥0`. -/
theorem continuous_gibbsPartitionIntegral [MeasurableSpace.CountablyGenerated ΩX]
    [MeasurableSpace.CountablyGenerated ΩY]
    {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsFiniteMeasure S_I]
    {π_I : Measure (ΩX × ΩY)} [IsFiniteMeasure π_I]
    {μ₀ : Measure ΩX} [IsFiniteMeasure μ₀] {ν₀ : Measure ΩY} [IsFiniteMeasure ν₀]
    (hR : ∀ᵐ π ∂S_I, klDiv (evalPlanKernel π) π_I ≠ ∞ →
      marginalKLRiskExtended μ₀ ν₀ π 0 ≠ ∞ ∧ marginalKLRiskExtended μ₀ ν₀ π 1 ≠ ∞) :
    Continuous (gibbsPartitionIntegral S_I π_I μ₀ ν₀) := by
  rw [continuous_iff_seqContinuous]
  intro u lam₀ hu
  change Tendsto (fun n ↦ gibbsPartitionIntegral S_I π_I μ₀ ν₀ (u n)) atTop
    (𝓝 (gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam₀))
  simp_rw [gibbsPartitionIntegral_def]
  refine tendsto_integral_of_dominated_convergence
    (F := fun n π ↦ boltzmannWeight (gibbsEnergyExtended π_I μ₀ ν₀ (u n) π))
    (f := fun π ↦ boltzmannWeight (gibbsEnergyExtended π_I μ₀ ν₀ lam₀ π))
    (fun _ ↦ (1 : ℝ))
    (fun n ↦ (measurable_boltzmannWeight.comp
      (measurable_gibbsEnergyExtended π_I μ₀ ν₀ (u n))).aestronglyMeasurable)
    (integrable_const (1 : ℝ) (μ := S_I))
    (fun _ ↦ Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg (boltzmannWeight_nonneg _)]; exact boltzmannWeight_le_one _) ?_
  filter_upwards [hR] with π hπ
  by_cases hd : klDiv (evalPlanKernel π) π_I = ∞
  · have h0 : ∀ lam, boltzmannWeight (gibbsEnergyExtended π_I μ₀ ν₀ lam π) = 0 := fun lam ↦ by
      rw [gibbsEnergyExtended_def, hd, top_add, top_add, boltzmannWeight_top]
    simp [h0]
  · obtain ⟨hr0, hr1⟩ := hπ hd
    have hfin_eq : ∀ lam : Fin 2 → ℝ≥0,
        boltzmannWeight (gibbsEnergyExtended π_I μ₀ ν₀ lam π) =
          Real.exp (-((klDiv (evalPlanKernel π) π_I).toReal +
            (lam 0 : ℝ) * (marginalKLRiskExtended μ₀ ν₀ π 0).toReal +
            (lam 1 : ℝ) * (marginalKLRiskExtended μ₀ ν₀ π 1).toReal)) := fun lam ↦ by
      have hm0 := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := lam 0)) hr0
      have hm1 := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := lam 1)) hr1
      have hne : gibbsEnergyExtended π_I μ₀ ν₀ lam π ≠ ∞ := by
        rw [gibbsEnergyExtended_def]
        exact ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hd, hm0⟩, hm1⟩
      rw [boltzmannWeight_of_ne_top hne, gibbsEnergyExtended_def,
        ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hd, hm0⟩) hm1,
        ENNReal.toReal_add hd hm0, ENNReal.toReal_mul, ENNReal.toReal_mul,
        ENNReal.coe_toReal, ENNReal.coe_toReal]
    simp_rw [hfin_eq]
    have hu_i : ∀ i, Tendsto (fun n ↦ (u n i : ℝ)) atTop (𝓝 (lam₀ i : ℝ)) := fun i ↦
      NNReal.continuous_coe.continuousAt.tendsto.comp ((tendsto_pi_nhds.mp hu) i)
    exact Real.continuous_exp.continuousAt.tendsto.comp
      (((tendsto_const_nhds.add ((hu_i 0).mul_const _)).add ((hu_i 1).mul_const _)).neg)

private lemma exists_isMaxOn_repairedDualObjective [MeasurableSpace.CountablyGenerated ΩX]
    [MeasurableSpace.CountablyGenerated ΩY]
    {S₀ S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsProbabilityMeasure S_I]
    {π_I : Measure (ΩX × ΩY)} [IsProbabilityMeasure π_I]
    {μ₀ : Measure ΩX} [IsFiniteMeasure μ₀] {ν₀ : Measure ΩY} [IsFiniteMeasure ν₀]
    {η ζ : ℝ} (hS₀ : IsStrictlyFeasibleHyperprior S₀ μ₀ ν₀ η ζ)
    (hfin₀ : hfpdPrimalObjective S₀ π_I S_I ≠ ∞)
    (hR : ∀ᵐ π ∂S_I, klDiv (evalPlanKernel π) π_I ≠ ∞ →
      marginalKLRiskExtended μ₀ ν₀ π 0 ≠ ∞ ∧ marginalKLRiskExtended μ₀ ν₀ π 1 ≠ ∞) :
    ∃ lam_opt : Fin 2 → ℝ≥0,
      IsMaxOn (repairedDualObjective S_I π_I μ₀ ν₀ η ζ) Set.univ lam_opt := by
  have hcont : Continuous (repairedDualObjective S_I π_I μ₀ ν₀ η ζ) := by
    rw [funext (repairedDualObjective_def S_I π_I μ₀ ν₀ η ζ)]
    exact ((continuous_gibbsPartitionIntegral hR).log
      (fun lam ↦ (gibbsPartitionIntegral_pos hS₀.isFeasibleHyperprior hfin₀ lam).ne')).neg.sub
      (by fun_prop)
  obtain ⟨δ, hδ, hcoerc⟩ := repairedDualObjective_le_sub_mul_add hS₀ hfin₀
  set f := repairedDualObjective S_I π_I μ₀ ν₀ η ζ
  set C := (hfpdPrimalObjective S₀ π_I S_I).toReal
  set B : ℝ≥0 := Real.toNNReal ((C - f 0 + 1) / δ)
  set K : Set (Fin 2 → ℝ≥0) := Set.Icc 0 (fun _ ↦ B)
  have h0_mem : (0 : Fin 2 → ℝ≥0) ∈ K := ⟨le_rfl, fun _ ↦ by positivity⟩
  obtain ⟨lam_opt, _, hmax_K⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0_mem⟩ hcont.continuousOn
  refine ⟨lam_opt, fun lam _ ↦ ?_⟩
  by_cases hmem : lam ∈ K
  · exact hmax_K hmem
  · have hsum_gt : (B : ℝ) < (lam 0 : ℝ) + (lam 1 : ℝ) := by
      have hnot : ¬ (∀ i : Fin 2, lam i ≤ B) := fun hall ↦ hmem ⟨fun _ ↦ by positivity, hall⟩
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      fin_cases i
      · have hi' : (B : ℝ) < (lam 0 : ℝ) := by exact_mod_cast hi
        linarith [NNReal.coe_nonneg (lam 1)]
      · have hi' : (B : ℝ) < (lam 1 : ℝ) := by exact_mod_cast hi
        linarith [NNReal.coe_nonneg (lam 0)]
    have h1 : C - f 0 + 1 ≤ δ * (B : ℝ) := by
      have := mul_le_mul_of_nonneg_left (Real.le_coe_toNNReal ((C - f 0 + 1) / δ)) hδ.le
      rwa [mul_div_cancel₀ _ hδ.ne'] at this
    have hlt_0 : f lam < f 0 := by linarith [hcoerc lam, mul_lt_mul_of_pos_left hsum_gt hδ]
    exact hlt_0.le.trans (hmax_K h0_mem)

private lemma tendsto_one_sub_exp_div_nat (r : ℝ) :
    Tendsto (fun n : ℕ ↦ (1 - Real.exp (-((n + 1 : ℝ)⁻¹ * r))) / (n + 1 : ℝ)⁻¹)
      atTop (𝓝 r) := by
  have hn : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlo : Tendsto (fun n : ℕ ↦ r * Real.exp (-((n + 1 : ℝ)⁻¹ * r))) atTop (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := r)).mul
      (Real.continuous_exp.continuousAt.tendsto.comp ((hn.mul_const r).neg))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ ?_)
  · have hn_pos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    set u := (n + 1 : ℝ)⁻¹ * r
    have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) (Real.exp_pos (-u)).le
    rw [add_mul, one_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
    rw [le_div_iff₀ hn_pos]; linarith [show u * Real.exp (-u) = r * Real.exp (-u) * (n + 1 : ℝ)⁻¹
      from by simp [u]; ring]
  · have hn_pos : (0 : ℝ) < (n + 1 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
    rw [div_le_iff₀ hn_pos, mul_comm r]; linarith [Real.add_one_le_exp (-((n + 1 : ℝ)⁻¹ * r))]

private lemma tendsto_exp_sub_one_div_nat (c r : ℝ) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ (Real.exp ((c * (n + 1 : ℝ)⁻¹) * r) - 1) / (c * (n + 1 : ℝ)⁻¹))
      atTop (𝓝 r) := by
  have hn : Tendsto (fun n : ℕ ↦ c * (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_const_nhds (x := c)).mul
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hhi : Tendsto (fun n : ℕ ↦ r * Real.exp ((c * (n + 1 : ℝ)⁻¹) * r)) atTop (𝓝 r) := by
    simpa using (tendsto_const_nhds (x := r)).mul
      (Real.continuous_exp.continuousAt.tendsto.comp (hn.mul_const r))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi (fun n ↦ ?_) (fun n ↦ ?_)
  · have hh_pos : 0 < c * (n + 1 : ℝ)⁻¹ := mul_pos hc (inv_pos.mpr (by positivity))
    rw [le_div_iff₀ hh_pos, mul_comm r]; linarith [Real.add_one_le_exp ((c * (n + 1 : ℝ)⁻¹) * r)]
  · have hh_pos : 0 < c * (n + 1 : ℝ)⁻¹ := mul_pos hc (inv_pos.mpr (by positivity))
    set u := (c * (n + 1 : ℝ)⁻¹) * r
    have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [add_mul, one_mul, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
    rw [div_le_iff₀ hh_pos]; linarith [show u * Real.exp u = r * Real.exp u * (c * (n + 1 : ℝ)⁻¹)
      from by simp [u]; ring]

private lemma gibbsEnergyExtended_update_add (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX)
    (ν₀ : Measure ΩY) (lam : Fin 2 → ℝ≥0) (i : Fin 2) (x y : ℝ≥0)
    (π : ProbabilityMeasure (ΩX × ΩY)) :
    gibbsEnergyExtended π_I μ₀ ν₀ (Function.update lam i (x + y)) π =
      gibbsEnergyExtended π_I μ₀ ν₀ (Function.update lam i x) π +
        (y : ℝ≥0∞) * marginalKLRiskExtended μ₀ ν₀ π i := by
  fin_cases i <;> { simp [gibbsEnergyExtended_def, add_mul]; ac_rfl }

private lemma mul_marginalKLRiskExtended_le_gibbsEnergyExtended
    (π_I : Measure (ΩX × ΩY)) (μ₀ : Measure ΩX) (ν₀ : Measure ΩY) (lam : Fin 2 → ℝ≥0)
    (i : Fin 2) (π : ProbabilityMeasure (ΩX × ΩY)) :
    (lam i : ℝ≥0∞) * marginalKLRiskExtended μ₀ ν₀ π i ≤
      gibbsEnergyExtended π_I μ₀ ν₀ lam π := by
  rw [gibbsEnergyExtended_def]
  fin_cases i <;> dsimp only
  · exact le_add_self.trans le_self_add
  · exact le_add_self

private lemma linear_dual_update_sub (lam : Fin 2 → ℝ≥0) (i : Fin 2) (u : ℝ≥0) (η ζ : ℝ) :
    ((Function.update lam i u 0 : ℝ) * η + (Function.update lam i u 1 : ℝ) * ζ) -
      ((lam 0 : ℝ) * η + (lam 1 : ℝ) * ζ) = ((u : ℝ) - (lam i : ℝ)) * (![η, ζ] i) := by
  fin_cases i <;> simp <;> ring

private lemma lintegral_marginalKLRiskExtended_le_of_isMaxOn
    [MeasurableSpace.CountablyGenerated ΩX] [MeasurableSpace.CountablyGenerated ΩY]
    {S₀ S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsProbabilityMeasure S_I]
    {π_I : Measure (ΩX × ΩY)} [IsProbabilityMeasure π_I]
    {μ₀ : Measure ΩX} [IsFiniteMeasure μ₀] {ν₀ : Measure ΩY} [IsFiniteMeasure ν₀]
    {η ζ : ℝ} {lam_opt : Fin 2 → ℝ≥0}
    (hS₀ : IsFeasibleHyperprior S₀ μ₀ ν₀ η ζ) (hfin₀ : hfpdPrimalObjective S₀ π_I S_I ≠ ∞)
    (hmax : IsMaxOn (repairedDualObjective S_I π_I μ₀ ν₀ η ζ) Set.univ lam_opt) (i : Fin 2) :
    ∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π i ∂(gibbsHyperprior S_I π_I μ₀ ν₀ lam_opt) ≤
      ENNReal.ofReal (![η, ζ] i) := by
  set S_opt := gibbsHyperprior S_I π_I μ₀ ν₀ lam_opt
  set Z₀ := gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam_opt
  have hZ₀ : 0 < Z₀ := gibbsPartitionIntegral_pos hS₀ hfin₀ lam_opt
  set R : ProbabilityMeasure (ΩX × ΩY) → ℝ≥0∞ := fun π ↦ marginalKLRiskExtended μ₀ ν₀ π i
  have hE_meas := measurable_gibbsEnergyExtended π_I μ₀ ν₀ lam_opt
  set h_nn : ℕ → ℝ≥0 := fun n ↦ (n + 1 : ℝ≥0)⁻¹
  set q : ℕ → ProbabilityMeasure (ΩX × ΩY) → ℝ≥0∞ := fun n π ↦
    ENNReal.ofReal ((1 - boltzmannWeight ((h_nn n : ℝ≥0∞) * R π)) / (h_nn n : ℝ))
  have hq_meas : ∀ n, Measurable (q n) := fun n ↦
    ((measurable_const.sub (measurable_boltzmannWeight.comp
      ((measurable_marginalKLRiskExtended μ₀ ν₀ i).const_mul _))).div_const _).ennreal_ofReal
  have h_step : ∀ n : ℕ, ∫⁻ π, q n π ∂S_opt ≤ ENNReal.ofReal (![η, ζ] i) := fun n ↦ by
    have hhn_pos : (0 : ℝ) < (h_nn n : ℝ) := by dsimp only [h_nn]; positivity
    set lam' : Fin 2 → ℝ≥0 := Function.update lam_opt i (lam_opt i + h_nn n)
    have hZ' : 0 < gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam' :=
      gibbsPartitionIntegral_pos hS₀ hfin₀ lam'
    have h_opt_le : repairedDualObjective S_I π_I μ₀ ν₀ η ζ lam' ≤
        repairedDualObjective S_I π_I μ₀ ν₀ η ζ lam_opt := hmax (mem_univ lam')
    have h_lin := linear_dual_update_sub lam_opt i (lam_opt i + h_nn n) η ζ
    rw [NNReal.coe_add, add_sub_cancel_left] at h_lin
    have h_one_sub : 1 - gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam' / Z₀ ≤
        (h_nn n : ℝ) * (![η, ζ] i) := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hZ' hZ₀)
      rw [Real.log_div hZ'.ne' hZ₀.ne'] at hlog
      rw [repairedDualObjective_def, repairedDualObjective_def] at h_opt_le
      linarith
    have h_int_E := integrable_boltzmannWeight_comp hE_meas (ν := S_I)
    have h_int_E' := integrable_boltzmannWeight_comp
      (measurable_gibbsEnergyExtended π_I μ₀ ν₀ lam') (ν := S_I)
    set g_real : ProbabilityMeasure (ΩX × ΩY) → ℝ := fun π ↦
      Z₀⁻¹ * boltzmannWeight (gibbsEnergyExtended π_I μ₀ ν₀ lam_opt π) *
        ((1 - boltzmannWeight ((h_nn n : ℝ≥0∞) * R π)) / (h_nn n : ℝ))
    have hg_nonneg : ∀ π, 0 ≤ g_real π := fun _ ↦
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hZ₀.le) (boltzmannWeight_nonneg _))
        (div_nonneg (sub_nonneg.mpr (boltzmannWeight_le_one _)) hhn_pos.le)
    have hg_eq : ∀ π, g_real π =
        (Z₀⁻¹ * boltzmannWeight (gibbsEnergyExtended π_I μ₀ ν₀ lam_opt π) -
          Z₀⁻¹ * boltzmannWeight (gibbsEnergyExtended π_I μ₀ ν₀ lam' π)) / (h_nn n : ℝ) :=
      fun π ↦ by
        have h_add := gibbsEnergyExtended_update_add π_I μ₀ ν₀ lam_opt i (lam_opt i) (h_nn n) π
        rw [Function.update_eq_self] at h_add
        simp only [g_real, lam', h_add, boltzmannWeight_add, R]; ring
    have hg_int : Integrable g_real S_I :=
      (integrable_congr (Eventually.of_forall hg_eq)).mpr
        (((h_int_E.const_mul Z₀⁻¹).sub (h_int_E'.const_mul Z₀⁻¹)).div_const _)
    have h_int_val : ∫ π, g_real π ∂S_I =
        (1 - gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam' / Z₀) / (h_nn n : ℝ) := by
      rw [integral_congr_ae (Eventually.of_forall hg_eq), integral_div,
        integral_sub (h_int_E.const_mul _) (h_int_E'.const_mul _),
        integral_const_mul, integral_const_mul, ← gibbsPartitionIntegral_def,
        ← gibbsPartitionIntegral_def, show gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam_opt = Z₀
          from rfl, inv_mul_cancel₀ hZ₀.ne']
      ring
    have hw₀ : Measurable fun π ↦
        ENNReal.ofReal ((gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam_opt)⁻¹ *
          boltzmannWeight (gibbsEnergyExtended π_I μ₀ ν₀ lam_opt π)) := by fun_prop
    have h_lint : ∫⁻ π, q n π ∂S_opt = ∫⁻ π, ENNReal.ofReal (g_real π) ∂S_I := by
      rw [show S_opt = _ from gibbsHyperprior_def S_I π_I μ₀ ν₀ lam_opt,
        lintegral_withDensity_eq_lintegral_mul₀ hw₀.aemeasurable (hq_meas n).aemeasurable]
      exact lintegral_congr fun _ ↦ (ENNReal.ofReal_mul
        (mul_nonneg (inv_nonneg.mpr hZ₀.le) (boltzmannWeight_nonneg _))).symm
    rw [h_lint, ← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_nonneg),
      h_int_val]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hhn_pos).mpr (by linarith [h_one_sub]))
  have h_ptwise : ∀ π, liminf (fun n ↦ q n π) atTop = R π := fun π ↦ Tendsto.liminf_eq <| by
    by_cases htop : R π = ∞
    · have h_eq_nat : (fun n : ℕ ↦ q n π) = fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ≥0∞) := funext fun n ↦ by
        have hne0 : (h_nn n : ℝ≥0∞) ≠ 0 := by simp [h_nn]
        have hdiv : (1 : ℝ) / (h_nn n : ℝ) = (n + 1 : ℝ) := by simp [h_nn]
        simp only [q, htop, ENNReal.mul_top hne0, boltzmannWeight_top, sub_zero, hdiv]; norm_cast
      rw [htop, h_eq_nat]; exact ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1)
    · set r := (R π).toReal
      have h_eq_real : (fun n : ℕ ↦ q n π) = fun n : ℕ ↦
          ENNReal.ofReal ((1 - Real.exp (-((n + 1 : ℝ)⁻¹ * r))) / (n + 1 : ℝ)⁻¹) :=
        funext fun n ↦ by
          have hhn_real : (h_nn n : ℝ) = (n + 1 : ℝ)⁻¹ := by simp [h_nn]
          have hprod : (h_nn n : ℝ≥0∞) * R π = ENNReal.ofReal ((n + 1 : ℝ)⁻¹ * r) := by
            rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_coe_nnreal,
              ← ENNReal.ofReal_mul (NNReal.coe_nonneg _), hhn_real]
          dsimp only [q]
          rw [hprod, boltzmannWeight_ofReal (mul_nonneg (inv_nonneg.mpr (by positivity))
            ENNReal.toReal_nonneg), hhn_real]
      rw [h_eq_real, ← ENNReal.ofReal_toReal htop]
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_one_sub_exp_div_nat r)
  calc ∫⁻ π, R π ∂S_opt
      = ∫⁻ π, liminf (fun n ↦ q n π) atTop ∂S_opt := by simp_rw [h_ptwise]
    _ ≤ liminf (fun n ↦ ∫⁻ π, q n π ∂S_opt) atTop := lintegral_liminf_le hq_meas
    _ ≤ ENNReal.ofReal (![η, ζ] i) := liminf_le_of_frequently_le' (Frequently.of_forall h_step)

private lemma toReal_lintegral_marginalKLRiskExtended_eq_of_pos_of_isMaxOn
    [MeasurableSpace.CountablyGenerated ΩX] [MeasurableSpace.CountablyGenerated ΩY]
    {S₀ S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsProbabilityMeasure S_I]
    {π_I : Measure (ΩX × ΩY)} [IsProbabilityMeasure π_I]
    {μ₀ : Measure ΩX} [IsFiniteMeasure μ₀] {ν₀ : Measure ΩY} [IsFiniteMeasure ν₀]
    {η ζ : ℝ} {lam_opt : Fin 2 → ℝ≥0}
    (hS₀ : IsStrictlyFeasibleHyperprior S₀ μ₀ ν₀ η ζ) (hfin₀ : hfpdPrimalObjective S₀ π_I S_I ≠ ∞)
    (hmax : IsMaxOn (repairedDualObjective S_I π_I μ₀ ν₀ η ζ) Set.univ lam_opt)
    (i : Fin 2) (hpos : 0 < lam_opt i) :
    (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π i
      ∂(gibbsHyperprior S_I π_I μ₀ ν₀ lam_opt)).toReal = ![η, ζ] i := by
  set S_opt := gibbsHyperprior S_I π_I μ₀ ν₀ lam_opt
  set Z₀ := gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam_opt
  have hZ₀ : 0 < Z₀ := gibbsPartitionIntegral_pos hS₀.isFeasibleHyperprior hfin₀ lam_opt
  have h_le_enn := lintegral_marginalKLRiskExtended_le_of_isMaxOn hS₀.isFeasibleHyperprior
    hfin₀ hmax i
  have hθ_nonneg : 0 ≤ ![η, ζ] i := by
    obtain ⟨_, hη, hζ, _⟩ := isStrictlyFeasibleHyperprior_def _ _ _ _ _ |>.mp hS₀
    fin_cases i <;> simp [hη.le, hζ.le]
  have h_le : (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π i ∂S_opt).toReal ≤ ![η, ζ] i := by
    simpa [ENNReal.toReal_ofReal hθ_nonneg] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h_le_enn
  refine le_antisymm h_le ?_
  set a : ℝ≥0 := lam_opt i
  have ha_real : 0 < (a : ℝ) := by exact_mod_cast hpos
  set c : ℝ := (a : ℝ) / 2
  have hc_pos : 0 < c := half_pos ha_real
  set h_nn : ℕ → ℝ≥0 := fun n ↦ a / (2 * (n + 1 : ℝ≥0))
  set R : ProbabilityMeasure (ΩX × ΩY) → ℝ≥0∞ := fun π ↦ marginalKLRiskExtended μ₀ ν₀ π i
  set E₀ : ProbabilityMeasure (ΩX × ΩY) → ℝ≥0∞ := gibbsEnergyExtended π_I μ₀ ν₀ lam_opt
  set F : ℕ → ProbabilityMeasure (ΩX × ΩY) → ℝ := fun n π ↦
    (boltzmannWeight (gibbsEnergyExtended π_I μ₀ ν₀ (Function.update lam_opt i (a - h_nn n)) π) -
      boltzmannWeight (E₀ π)) / (h_nn n : ℝ)
  have hh_real : ∀ n : ℕ, (h_nn n : ℝ) = c * (n + 1 : ℝ)⁻¹ := fun n ↦ by
    simp only [h_nn, c, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_ofNat, NNReal.coe_one]; field_simp
  have hh_le_half : ∀ n : ℕ, h_nn n ≤ a / 2 := fun n ↦ by
    have h1 : (1 : ℝ≥0) ≤ (n + 1 : ℝ≥0) := le_add_self
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by simp)
  have hh_le_a : ∀ n : ℕ, h_nn n ≤ a := fun n ↦ (hh_le_half n).trans (NNReal.half_le_self a)
  have hE_decomp : ∀ (n : ℕ) (π : ProbabilityMeasure (ΩX × ΩY)),
      gibbsEnergyExtended π_I μ₀ ν₀ (Function.update lam_opt i (a - h_nn n)) π +
        (h_nn n : ℝ≥0∞) * R π = E₀ π := fun n π ↦ by
    have h := gibbsEnergyExtended_update_add π_I μ₀ ν₀ lam_opt i (a - h_nn n) (h_nn n) π
    rw [tsub_add_cancel_of_le (hh_le_a n), show a = lam_opt i from rfl,
      Function.update_eq_self] at h
    exact h.symm
  have hE_iff_top : ∀ (n : ℕ) (π : ProbabilityMeasure (ΩX × ΩY)),
      gibbsEnergyExtended π_I μ₀ ν₀ (Function.update lam_opt i (a - h_nn n)) π = ∞ ↔ E₀ π = ∞ :=
    fun n π ↦ ⟨fun ht ↦ by rw [← hE_decomp n π, ht, top_add], fun ht ↦ by
      rw [← hE_decomp n π, ENNReal.add_eq_top] at ht
      refine ht.elim id fun hmul ↦ ?_
      have hsub_pos : 0 < a - h_nn n :=
        tsub_pos_iff_lt.mpr ((hh_le_half n).trans_lt (NNReal.half_lt_self hpos.ne'))
      have hsub0 : ((a - h_nn n : ℝ≥0) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hsub_pos.ne'
      have hR_top : R π = ∞ :=
        ((ENNReal.mul_eq_top.mp hmul).resolve_right fun h ↦ ENNReal.coe_ne_top h.1).2
      have hle := mul_marginalKLRiskExtended_le_gibbsEnergyExtended π_I μ₀ ν₀
        (Function.update lam_opt i (a - h_nn n)) i π
      rw [Function.update_self, show marginalKLRiskExtended μ₀ ν₀ π i = R π from rfl,
        hR_top, ENNReal.mul_top hsub0] at hle
      exact top_unique hle⟩
  have hF_expr : ∀ (n : ℕ) (π : ProbabilityMeasure (ΩX × ΩY)),
      F n π = boltzmannWeight (E₀ π) *
        ((Real.exp ((h_nn n : ℝ) * (R π).toReal) - 1) / (h_nn n : ℝ)) := fun n π ↦ by
    by_cases htop : E₀ π = ∞
    · simp [F, htop, (hE_iff_top n π).mpr htop]
    · have htop' := mt (hE_iff_top n π).mp htop
      have hR_ne : R π ≠ ∞ := fun hrtop ↦ htop <| top_unique <| by
        have ha0 : (a : ℝ≥0∞) ≠ 0 := by exact_mod_cast hpos.ne'
        have hle := mul_marginalKLRiskExtended_le_gibbsEnergyExtended π_I μ₀ ν₀ lam_opt i π
        rwa [show lam_opt i = a from rfl, show marginalKLRiskExtended μ₀ ν₀ π i = R π from rfl,
          hrtop, ENNReal.mul_top ha0] at hle
      have h_tr := congrArg ENNReal.toReal (hE_decomp n π)
      rw [ENNReal.toReal_add htop' (ENNReal.mul_ne_top ENNReal.coe_ne_top hR_ne),
        ENNReal.toReal_mul, ENNReal.coe_toReal] at h_tr
      have hexp : boltzmannWeight (gibbsEnergyExtended π_I μ₀ ν₀
          (Function.update lam_opt i (a - h_nn n)) π) =
          boltzmannWeight (E₀ π) * Real.exp ((h_nn n : ℝ) * (R π).toReal) := by
        rw [boltzmannWeight_of_ne_top htop', boltzmannWeight_of_ne_top htop, ← Real.exp_add]
        congr 1; linarith
      simp only [F, hexp]; ring
  have hF_bound : ∀ (n : ℕ) (π : ProbabilityMeasure (ΩX × ΩY)), ‖F n π‖ ≤ c⁻¹ := fun n π ↦ by
    by_cases htop : E₀ π = ∞
    · rw [hF_expr n π, htop, boltzmannWeight_top, zero_mul, norm_zero]
      exact inv_nonneg.mpr hc_pos.le
    · have hh_pos : 0 < (h_nn n : ℝ) := by
        rw [hh_real n]; exact mul_pos hc_pos (inv_pos.mpr (by positivity))
      set r := (R π).toReal
      have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
      have hF_nonneg : 0 ≤ F n π := by
        rw [hF_expr n π]
        exact mul_nonneg (boltzmannWeight_nonneg _)
          (div_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hh_pos.le hr0))) hh_pos.le)
      rw [Real.norm_of_nonneg hF_nonneg, hF_expr n π, boltzmannWeight_of_ne_top htop]
      have h_ar_le : (a : ℝ) * r ≤ (E₀ π).toReal := by
        simpa [ENNReal.toReal_mul, ENNReal.coe_toReal, a, R] using ENNReal.toReal_mono htop
          (mul_marginalKLRiskExtended_le_gibbsEnergyExtended π_I μ₀ ν₀ lam_opt i π)
      have h_quot : (Real.exp ((h_nn n : ℝ) * r) - 1) / (h_nn n : ℝ) ≤
          r * Real.exp ((h_nn n : ℝ) * r) := by
        set u := (h_nn n : ℝ) * r
        have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
        rw [add_mul, one_mul, neg_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
        rw [div_le_iff₀ hh_pos]; linarith [show u * Real.exp u = r * Real.exp u * (h_nn n : ℝ)
          from by simp [u]; ring]
      have hh_c : (h_nn n : ℝ) ≤ c := by
        simpa [c, NNReal.coe_div] using NNReal.coe_le_coe.mpr (hh_le_half n)
      calc Real.exp (-(E₀ π).toReal) * ((Real.exp ((h_nn n : ℝ) * r) - 1) / (h_nn n : ℝ))
          ≤ Real.exp (-(E₀ π).toReal) * (r * Real.exp ((h_nn n : ℝ) * r)) :=
            mul_le_mul_of_nonneg_left h_quot (Real.exp_pos _).le
        _ = r * Real.exp (-(E₀ π).toReal + (h_nn n : ℝ) * r) := by
            rw [mul_comm _ (r * _), mul_assoc, ← Real.exp_add, add_comm]
        _ ≤ r * Real.exp (-(c * r)) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hr0
            have h1 := mul_le_mul_of_nonneg_right hh_c hr0
            have h2 : (a : ℝ) * r = 2 * (c * r) := by simp [c]; ring
            linarith
        _ ≤ c⁻¹ := by
            have hm := mul_le_mul_of_nonneg_right
              (by linarith [Real.add_one_le_exp (c * r)] : c * r ≤ Real.exp (c * r))
              (Real.exp_pos (-(c * r))).le
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hm
            rw [inv_eq_one_div, le_div_iff₀ hc_pos]; linarith
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) S_I := fun n ↦
    (((measurable_boltzmannWeight.comp (measurable_gibbsEnergyExtended π_I μ₀ ν₀ _)).sub
      (measurable_boltzmannWeight.comp
        (measurable_gibbsEnergyExtended π_I μ₀ ν₀ lam_opt))).div_const _).aestronglyMeasurable
  have h_int_tendsto : Tendsto (fun n ↦ Z₀⁻¹ * ∫ π, F n π ∂S_I) atTop
      (𝓝 (Z₀⁻¹ * ∫ π, boltzmannWeight (E₀ π) * (R π).toReal ∂S_I)) :=
    tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence (fun _ ↦ c⁻¹) hF_meas
      (integrable_const _) (fun n ↦ Eventually.of_forall (hF_bound n))
      (Eventually.of_forall fun π ↦ by
        simp_rw [hF_expr _ π, hh_real]
        exact tendsto_const_nhds.mul (tendsto_exp_sub_one_div_nat c (R π).toReal hc_pos)))
  have h_lower : ∀ n : ℕ, ![η, ζ] i ≤ Z₀⁻¹ * ∫ π, F n π ∂S_I := fun n ↦ by
    have hh_pos : 0 < (h_nn n : ℝ) := by
      rw [hh_real n]; exact mul_pos hc_pos (inv_pos.mpr (by positivity))
    set lam' := Function.update lam_opt i (a - h_nn n)
    have hZ' : 0 < gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam' :=
      gibbsPartitionIntegral_pos hS₀.isFeasibleHyperprior hfin₀ lam'
    have h_opt_le : repairedDualObjective S_I π_I μ₀ ν₀ η ζ lam' ≤
        repairedDualObjective S_I π_I μ₀ ν₀ η ζ lam_opt := hmax (mem_univ lam')
    have h_lin := linear_dual_update_sub lam_opt i (a - h_nn n) η ζ
    rw [NNReal.coe_sub (hh_le_a n), show (a : ℝ) = (lam_opt i : ℝ) from rfl,
      sub_sub_cancel_left, neg_mul] at h_lin
    have h_sub_one : (h_nn n : ℝ) * (![η, ζ] i) ≤
        gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam' / Z₀ - 1 := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos hZ' hZ₀)
      rw [Real.log_div hZ'.ne' hZ₀.ne'] at hlog
      rw [repairedDualObjective_def, repairedDualObjective_def] at h_opt_le
      linarith
    have h_int_E := integrable_boltzmannWeight_comp
      (measurable_gibbsEnergyExtended π_I μ₀ ν₀ lam_opt) (ν := S_I)
    have h_int_E' := integrable_boltzmannWeight_comp
      (measurable_gibbsEnergyExtended π_I μ₀ ν₀ lam') (ν := S_I)
    have h_int_F : Z₀⁻¹ * ∫ π, F n π ∂S_I =
        (gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam' / Z₀ - 1) / (h_nn n : ℝ) := by
      dsimp only [F, E₀]
      rw [integral_div, integral_sub h_int_E' h_int_E, ← gibbsPartitionIntegral_def,
        ← gibbsPartitionIntegral_def, show gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam_opt = Z₀
          from rfl]
      field_simp [hZ₀.ne', hh_pos.ne']
    rw [h_int_F, le_div_iff₀ hh_pos, mul_comm]; exact h_sub_one
  have h_lim_ge := le_of_tendsto_of_tendsto' tendsto_const_nhds h_int_tendsto h_lower
  have hR_meas := measurable_marginalKLRiskExtended μ₀ ν₀ i
  have h_eq_S_opt : Z₀⁻¹ * ∫ π, boltzmannWeight (E₀ π) * (R π).toReal ∂S_I =
      (∫⁻ π, R π ∂S_opt).toReal := by
    rw [← integral_toReal hR_meas.aemeasurable
      (ae_lt_top hR_meas (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_le_enn)),
      gibbsHyperprior_def]
    have hw_meas : Measurable fun π ↦
        ENNReal.ofReal ((gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam_opt)⁻¹ *
          boltzmannWeight (E₀ π)) :=
      ((measurable_boltzmannWeight.comp
        (measurable_gibbsEnergyExtended π_I μ₀ ν₀ lam_opt)).const_mul _).ennreal_ofReal
    rw [integral_withDensity_eq_integral_toReal_smul hw_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun π ↦ ?_)
    have hnonneg := mul_nonneg (inv_nonneg.mpr hZ₀.le) (boltzmannWeight_nonneg (E₀ π))
    dsimp only [Z₀, E₀] at hnonneg ⊢
    rw [smul_eq_mul, ENNReal.toReal_ofReal hnonneg]; ring
  rwa [← h_eq_S_opt]

/-- Strong duality, dual attainment, primal Gibbs optimality, and complementary slackness for
Hierarchical FPD-OT: under Slater strict feasibility and `S_I`-almost-everywhere finiteness of
marginal KL divergences on `{π | klDiv (evalPlanKernel π) π_I ≠ ∞}`, there exist optimal
Kantorovich potentials `lam_opt : Fin 2 → ℝ≥0` such that `gibbsHyperprior S_I π_I μ₀ ν₀ lam_opt` is
primal feasible and optimal, `lam_opt` maximizes both `repairedDualObjective` and
`paperDualObjective` with zero repaired gap, and exact complementary slackness holds. -/
theorem hfpd_strong_duality [MeasurableSpace.CountablyGenerated ΩX]
    [MeasurableSpace.CountablyGenerated ΩY]
    {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsProbabilityMeasure S_I]
    {π_I : Measure (ΩX × ΩY)} [IsProbabilityMeasure π_I]
    {μ₀ : Measure ΩX} [IsProbabilityMeasure μ₀] {ν₀ : Measure ΩY} [IsProbabilityMeasure ν₀]
    {η ζ : ℝ}
    (hslater : ∃ S₀, IsStrictlyFeasibleHyperprior S₀ μ₀ ν₀ η ζ ∧
      hfpdPrimalObjective S₀ π_I S_I ≠ ∞)
    (hR : ∀ᵐ π ∂S_I, klDiv (evalPlanKernel π) π_I ≠ ∞ →
      marginalKLRiskExtended μ₀ ν₀ π 0 ≠ ∞ ∧ marginalKLRiskExtended μ₀ ν₀ π 1 ≠ ∞) :
    ∃ lam_opt : Fin 2 → ℝ≥0,
      let S_opt := gibbsHyperprior S_I π_I μ₀ ν₀ lam_opt
      IsFeasibleHyperprior S_opt μ₀ ν₀ η ζ ∧
        IsLeast ((fun S ↦ hfpdPrimalObjective S π_I S_I) ''
          {S | IsFeasibleHyperprior S μ₀ ν₀ η ζ})
          (hfpdPrimalObjective S_opt π_I S_I) ∧
        IsGreatest (Set.range (repairedDualObjective S_I π_I μ₀ ν₀ η ζ))
          (hfpdPrimalObjective S_opt π_I S_I).toReal ∧
        IsGreatest (Set.range (paperDualObjective S_I π_I μ₀ ν₀ η ζ))
          ((hfpdPrimalObjective S_opt π_I S_I).toReal + 1) ∧
        (lam_opt 0 : ℝ) * (η - (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 0 ∂S_opt).toReal) = 0 ∧
        (lam_opt 1 : ℝ) * (ζ - (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 1 ∂S_opt).toReal) = 0 := by
  obtain ⟨S₀, hS₀, hfin₀⟩ := hslater
  obtain ⟨lam_opt, hmax⟩ := exists_isMaxOn_repairedDualObjective hS₀ hfin₀ hR
  refine ⟨lam_opt, ?_⟩
  set S_opt := gibbsHyperprior S_I π_I μ₀ ν₀ lam_opt
  have hZ_all := gibbsPartitionIntegral_pos hS₀.isFeasibleHyperprior hfin₀
  let _ : IsProbabilityMeasure S_opt := isProbabilityMeasure_gibbsHyperprior (hZ_all lam_opt)
  obtain ⟨_, hη_pos, hζ_pos, _⟩ := isStrictlyFeasibleHyperprior_def _ _ _ _ _ |>.mp hS₀
  have hfeas_opt : IsFeasibleHyperprior S_opt μ₀ ν₀ η ζ := by
    have h0_le : ∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 0 ∂S_opt ≤ ENNReal.ofReal η := by
      simpa using lintegral_marginalKLRiskExtended_le_of_isMaxOn hS₀.isFeasibleHyperprior
        hfin₀ hmax 0
    have h1_le : ∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 1 ∂S_opt ≤ ENNReal.ofReal ζ := by
      simpa using lintegral_marginalKLRiskExtended_le_of_isMaxOn hS₀.isFeasibleHyperprior
        hfin₀ hmax 1
    exact (isFeasibleHyperprior_iff _ _ _ _ _).mpr ⟨inferInstance, hη_pos.le, hζ_pos.le,
      h0_le, h1_le⟩
  have hcs0 : (lam_opt 0 : ℝ) *
      (η - (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 0 ∂S_opt).toReal) = 0 := by
    rcases eq_or_lt_of_le (by positivity : (0 : ℝ≥0) ≤ lam_opt 0) with h0 | hpos
    · rw [← h0]; simp
    · have hsat := toReal_lintegral_marginalKLRiskExtended_eq_of_pos_of_isMaxOn
        hS₀ hfin₀ hmax 0 hpos
      simp only [Matrix.cons_val_zero] at hsat; rw [hsat, sub_self, mul_zero]
  have hcs1 : (lam_opt 1 : ℝ) *
      (ζ - (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 1 ∂S_opt).toReal) = 0 := by
    rcases eq_or_lt_of_le (by positivity : (0 : ℝ≥0) ≤ lam_opt 1) with h0 | hpos
    · rw [← h0]; simp
    · have hsat := toReal_lintegral_marginalKLRiskExtended_eq_of_pos_of_isMaxOn
        hS₀ hfin₀ hmax 1 hpos
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hsat; rw [hsat, sub_self, mul_zero]
  have hfin_opt : hfpdPrimalObjective S_opt π_I S_I ≠ ∞ := by
    have h_id := hfpdPrimalObjective_add_potentials_eq_klDiv_gibbsHyperprior S_opt π_I μ₀ ν₀
      lam_opt (hZ_all lam_opt)
    rw [show gibbsHyperprior S_I π_I μ₀ ν₀ lam_opt = S_opt from rfl, klDiv_self, zero_add] at h_id
    exact fun htop ↦ ENNReal.ofReal_ne_top (by rw [htop, top_add, top_add] at h_id; exact h_id.symm)
  have hgap0 : (hfpdPrimalObjective S_opt π_I S_I).toReal =
      repairedDualObjective S_I π_I μ₀ ν₀ η ζ lam_opt := by
    rw [toReal_hfpdPrimalObjective_eq_repairedDualObjective_add hfeas_opt hfin_opt
      (hZ_all lam_opt), show gibbsHyperprior S_I π_I μ₀ ν₀ lam_opt = S_opt from rfl,
      klDiv_self, ENNReal.toReal_zero, hcs0, hcs1]; ring
  refine ⟨hfeas_opt, ⟨⟨S_opt, hfeas_opt, rfl⟩, ?_⟩, ⟨⟨lam_opt, hgap0.symm⟩, ?_⟩,
    ⟨⟨lam_opt, by rw [paperDualObjective_eq_repairedDualObjective_add_one (hZ_all lam_opt), hgap0]⟩,
      ?_⟩, hcs0, hcs1⟩
  · rintro _ ⟨S, hS, rfl⟩
    by_cases hSfin : hfpdPrimalObjective S π_I S_I = ∞
    · simp [hSfin]
    · have hw := repairedDualObjective_le_toReal_hfpdPrimalObjective hS hSfin (hZ_all lam_opt)
      rw [← hgap0] at hw; exact (ENNReal.toReal_le_toReal hfin_opt hSfin).mp hw
  · rintro _ ⟨lam, rfl⟩; rw [hgap0]; exact hmax (mem_univ lam)
  · rintro _ ⟨lam, rfl⟩
    rw [paperDualObjective_eq_repairedDualObjective_add_one (hZ_all lam), hgap0]
    exact add_le_add_left (hmax (mem_univ lam)) 1

/-- When the base-level ideal `π_I` is `gibbsIdealMeasure C ε (μ₀.prod ν₀)` for a non-negative
measurable cost `C ≥ 0` and `ε > 0`, finiteness of `klDiv π π_I` automatically implies finiteness
of both marginal KL divergences, yielding full strong duality and dual attainment directly from
Slater strict feasibility. -/
theorem hfpd_strong_duality_of_gibbsIdealMeasure [MeasurableSpace.CountablyGenerated ΩX]
    [MeasurableSpace.CountablyGenerated ΩY]
    {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsProbabilityMeasure S_I]
    {μ₀ : Measure ΩX} [IsProbabilityMeasure μ₀] {ν₀ : Measure ΩY} [IsProbabilityMeasure ν₀]
    {C : ΩX × ΩY → ℝ} {ε η ζ : ℝ} (hC_meas : Measurable C) (hC_nonneg : ∀ z, 0 ≤ C z)
    (hε : 0 < ε)
    (hslater : ∃ S₀, IsStrictlyFeasibleHyperprior S₀ μ₀ ν₀ η ζ ∧
      hfpdPrimalObjective S₀ (gibbsIdealMeasure C ε (μ₀.prod ν₀)) S_I ≠ ∞) :
    let π_I := gibbsIdealMeasure C ε (μ₀.prod ν₀)
    ∃ lam_opt : Fin 2 → ℝ≥0,
      let S_opt := gibbsHyperprior S_I π_I μ₀ ν₀ lam_opt
      IsFeasibleHyperprior S_opt μ₀ ν₀ η ζ ∧
        IsLeast ((fun S ↦ hfpdPrimalObjective S π_I S_I) ''
          {S | IsFeasibleHyperprior S μ₀ ν₀ η ζ})
          (hfpdPrimalObjective S_opt π_I S_I) ∧
        IsGreatest (Set.range (repairedDualObjective S_I π_I μ₀ ν₀ η ζ))
          (hfpdPrimalObjective S_opt π_I S_I).toReal ∧
        IsGreatest (Set.range (paperDualObjective S_I π_I μ₀ ν₀ η ζ))
          ((hfpdPrimalObjective S_opt π_I S_I).toReal + 1) ∧
        (lam_opt 0 : ℝ) * (η - (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 0 ∂S_opt).toReal) = 0 ∧
        (lam_opt 1 : ℝ) * (ζ - (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 1 ∂S_opt).toReal) = 0 := by
  intro π_I
  have hf_meas : Measurable fun z ↦ C z / ε := hC_meas.div_const ε
  have hf_nonneg : ∀ z, 0 ≤ C z / ε := fun z ↦ div_nonneg (hC_nonneg z) hε.le
  have hexp_int : Integrable (fun z ↦ Real.exp (-C z / ε)) (μ₀.prod ν₀) :=
    (integrable_const (1 : ℝ)).mono' (hC_meas.neg.div_const ε).exp.aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff, neg_div]
        exact neg_nonpos.mpr (hf_nonneg z))
  let _ : IsProbabilityMeasure π_I := by
    rw [show π_I = _ from gibbsIdealMeasure_def C ε (μ₀.prod ν₀)]
    exact isProbabilityMeasure_tilted hexp_int
  refine hfpd_strong_duality hslater (Eventually.of_forall fun π hkl ↦ ?_)
  have h_tilt := TauCeti.klDiv_tilted_neg_add_ofReal_neg_log (μ := (π : Measure (ΩX × ΩY)))
    (ν := μ₀.prod ν₀) hf_meas.aemeasurable (Eventually.of_forall hf_nonneg)
  have h_eq_tilt : (μ₀.prod ν₀).tilted (fun z ↦ -(C z / ε)) = π_I := by
    rw [show π_I = _ from gibbsIdealMeasure_def C ε (μ₀.prod ν₀)]; congr 1; ext z; ring
  rw [h_eq_tilt] at h_tilt
  rw [evalPlanKernel_apply] at hkl
  have hprod_fin : klDiv (π : Measure (ΩX × ΩY)) (μ₀.prod ν₀) ≠ ∞ := fun htop ↦ by
    rw [htop, add_top] at h_tilt
    exact (ENNReal.add_ne_top.mpr ⟨hkl, ENNReal.ofReal_ne_top⟩) h_tilt
  refine ⟨?_, ?_⟩
  · rw [marginalKLRiskExtended_zero]
    refine ne_top_of_le_ne_top hprod_fin ?_
    simpa [Measure.fst] using klDiv_map_le (π : Measure (ΩX × ΩY)) (μ₀.prod ν₀) measurable_fst
  · rw [marginalKLRiskExtended_one]
    refine ne_top_of_le_ne_top hprod_fin ?_
    simpa [Measure.snd] using klDiv_map_le (π : Measure (ΩX × ΩY)) (μ₀.prod ν₀) measurable_snd

/-- Under Slater strict feasibility alone (for arbitrary probability measures `S_I, π_I, μ₀, ν₀`),
the primal problem attains a finite minimum at a feasible hyperprior `S_opt`, and strong duality
holds for the supremum (`IsLUB`) of both `repairedDualObjective` and `paperDualObjective`. -/
theorem hfpd_primal_attainment_and_sup_duality [MeasurableSpace.CountablyGenerated ΩX]
    [MeasurableSpace.CountablyGenerated ΩY]
    {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsProbabilityMeasure S_I]
    {π_I : Measure (ΩX × ΩY)} [IsProbabilityMeasure π_I]
    {μ₀ : Measure ΩX} [IsProbabilityMeasure μ₀] {ν₀ : Measure ΩY} [IsProbabilityMeasure ν₀]
    {η ζ : ℝ}
    (hslater : ∃ S₀, IsStrictlyFeasibleHyperprior S₀ μ₀ ν₀ η ζ ∧
      hfpdPrimalObjective S₀ π_I S_I ≠ ∞) :
    ∃ S_opt : Measure (ProbabilityMeasure (ΩX × ΩY)),
      IsFeasibleHyperprior S_opt μ₀ ν₀ η ζ ∧
        hfpdPrimalObjective S_opt π_I S_I ≠ ∞ ∧
        IsLeast ((fun S ↦ hfpdPrimalObjective S π_I S_I) ''
          {S | IsFeasibleHyperprior S μ₀ ν₀ η ζ})
          (hfpdPrimalObjective S_opt π_I S_I) ∧
        IsLUB (Set.range (repairedDualObjective S_I π_I μ₀ ν₀ η ζ))
          (hfpdPrimalObjective S_opt π_I S_I).toReal ∧
        IsLUB (Set.range (paperDualObjective S_I π_I μ₀ ν₀ η ζ))
          ((hfpdPrimalObjective S_opt π_I S_I).toReal + 1) := by
  classical
  obtain ⟨S₀, hS₀, hfin₀⟩ := hslater
  let _ : IsProbabilityMeasure S₀ := (isStrictlyFeasibleHyperprior_def _ _ _ _ _ |>.mp hS₀).1
  set F : Set (ProbabilityMeasure (ΩX × ΩY)) :=
    {π | marginalKLRiskExtended μ₀ ν₀ π 0 ≠ ∞ ∧ marginalKLRiskExtended μ₀ ν₀ π 1 ≠ ∞}
  have hF_meas : MeasurableSet F :=
    ((measurable_marginalKLRiskExtended μ₀ ν₀ 0 (measurableSet_singleton ∞)).compl).inter
      ((measurable_marginalKLRiskExtended μ₀ ν₀ 1 (measurableSet_singleton ∞)).compl)
  set E_ind : ProbabilityMeasure (ΩX × ΩY) → ℝ≥0∞ := fun π ↦ if π ∈ F then 0 else ∞
  have hE_ind_meas : Measurable E_ind := Measurable.ite hF_meas measurable_const measurable_const
  have h_ae_F : ∀ {S : Measure (ProbabilityMeasure (ΩX × ΩY))},
      IsFeasibleHyperprior S μ₀ ν₀ η ζ → ∀ᵐ π ∂S, π ∈ F := fun hS ↦ by
    obtain ⟨_, _, _, h0, h1⟩ := isFeasibleHyperprior_iff _ _ _ _ _ |>.mp hS
    filter_upwards [ae_lt_top (measurable_marginalKLRiskExtended μ₀ ν₀ 0)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h0),
      ae_lt_top (measurable_marginalKLRiskExtended μ₀ ν₀ 1)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1)] with _ hp0 hp1
    exact ⟨hp0.ne, hp1.ne⟩
  set Z_F := ∫ π, boltzmannWeight (E_ind π) ∂S_I
  have hZ_F : 0 < Z_F := by
    rw [pos_integral_boltzmannWeight_iff hE_ind_meas]
    intro hae_top
    have hdecomp := hfpdPrimalObjective_eq_klDiv_add_lintegral S₀ π_I S_I
    have hac₀ : S₀ ≪ S_I := (klDiv_ne_top_iff.mp fun ht ↦ hfin₀ (by rw [hdecomp, ht, top_add])).1
    have h_false : ∀ᵐ _ ∂S₀, False := by
      filter_upwards [hac₀.ae_le hae_top, h_ae_F hS₀.isFeasibleHyperprior] with π h1 h2
      simp [E_ind, h2] at h1
    have h0 := ae_iff.mp h_false; simp at h0
  have hZ_F_le : Z_F ≤ 1 := integral_boltzmannWeight_le_one hE_ind_meas
  set S_I' := S_I.withDensity fun π ↦ ENNReal.ofReal (Z_F⁻¹ * boltzmannWeight (E_ind π))
  let _ : IsProbabilityMeasure S_I' :=
    isProbabilityMeasure_withDensity_boltzmannWeight hE_ind_meas hZ_F
  have h_primal_shift : ∀ {S : Measure (ProbabilityMeasure (ΩX × ΩY))},
      IsFeasibleHyperprior S μ₀ ν₀ η ζ →
      hfpdPrimalObjective S π_I S_I =
        hfpdPrimalObjective S π_I S_I' + ENNReal.ofReal (-Real.log Z_F) := fun {S} hS ↦ by
    let _ : IsProbabilityMeasure S := (isFeasibleHyperprior_iff _ _ _ _ _ |>.mp hS).1
    have h_id := klDiv_withDensity_boltzmannWeight_add_ofReal_neg_log (μ := S) hE_ind_meas hZ_F
    have h_lint0 : ∫⁻ π, E_ind π ∂S = 0 :=
      (lintegral_eq_zero_iff hE_ind_meas).mpr ((h_ae_F hS).mono fun _ hπ ↦ by simp [E_ind, hπ])
    rw [h_lint0, zero_add] at h_id
    rw [hfpdPrimalObjective_eq_klDiv_add_lintegral S π_I S_I,
      hfpdPrimalObjective_eq_klDiv_add_lintegral S π_I S_I',
      ← show klDiv S S_I' + ENNReal.ofReal (-Real.log Z_F) = klDiv S S_I from h_id]
    ac_rfl
  have hfin₀' : hfpdPrimalObjective S₀ π_I S_I' ≠ ∞ := fun htop ↦
    hfin₀ (by rw [h_primal_shift hS₀.isFeasibleHyperprior, htop, top_add])
  have hR_I' : ∀ᵐ π ∂S_I', klDiv (evalPlanKernel π) π_I ≠ ∞ →
      marginalKLRiskExtended μ₀ ν₀ π 0 ≠ ∞ ∧ marginalKLRiskExtended μ₀ ν₀ π 1 ≠ ∞ := by
    have hcompl_zero : S_I' Fᶜ = 0 := by
      rw [show S_I' = _ from rfl, withDensity_apply _ hF_meas.compl,
        lintegral_eq_zero_iff (by fun_prop)]
      filter_upwards [ae_restrict_mem hF_meas.compl] with π hπ
      simp [E_ind, show π ∉ F from hπ]
    filter_upwards [ae_iff.mpr (show S_I' {π | π ∉ F} = 0 from hcompl_zero)] with π hπ _
    exact hπ
  obtain ⟨lam_opt, hfeas_opt, hleast', _, _, hcs0, hcs1⟩ :=
    hfpd_strong_duality (S_I := S_I') ⟨S₀, hS₀, hfin₀'⟩ hR_I'
  set S_opt := gibbsHyperprior S_I' π_I μ₀ ν₀ lam_opt
  have hfin_opt' : hfpdPrimalObjective S_opt π_I S_I' ≠ ∞ :=
    ne_top_of_le_ne_top hfin₀' (hleast'.2 ⟨S₀, hS₀.isFeasibleHyperprior, rfl⟩)
  have hfin_opt : hfpdPrimalObjective S_opt π_I S_I ≠ ∞ := by
    rw [h_primal_shift hfeas_opt]; exact ENNReal.add_ne_top.mpr ⟨hfin_opt', ENNReal.ofReal_ne_top⟩
  have hleast : IsLeast ((fun S ↦ hfpdPrimalObjective S π_I S_I) ''
      {S | IsFeasibleHyperprior S μ₀ ν₀ η ζ}) (hfpdPrimalObjective S_opt π_I S_I) := by
    refine ⟨⟨S_opt, hfeas_opt, rfl⟩, ?_⟩
    rintro _ ⟨S, hS, rfl⟩; dsimp only
    rw [h_primal_shift hfeas_opt, h_primal_shift hS]; gcongr
    exact hleast'.2 ⟨S, hS, rfl⟩
  have hZ_I' := gibbsPartitionIntegral_pos hS₀.isFeasibleHyperprior hfin₀'
  have hZ_I := gibbsPartitionIntegral_pos hS₀.isFeasibleHyperprior hfin₀
  have hgap' : (hfpdPrimalObjective S_opt π_I S_I').toReal =
      repairedDualObjective S_I' π_I μ₀ ν₀ η ζ lam_opt := by
    let _ : IsProbabilityMeasure S_opt := (isFeasibleHyperprior_iff _ _ _ _ _ |>.mp hfeas_opt).1
    rw [toReal_hfpdPrimalObjective_eq_repairedDualObjective_add hfeas_opt hfin_opt' (hZ_I' lam_opt),
      show gibbsHyperprior S_I' π_I μ₀ ν₀ lam_opt = S_opt from rfl,
      klDiv_self, ENNReal.toReal_zero, hcs0, hcs1]; ring
  have hval_eq : (hfpdPrimalObjective S_opt π_I S_I).toReal =
      repairedDualObjective S_I' π_I μ₀ ν₀ η ζ lam_opt - Real.log Z_F := by
    rw [h_primal_shift hfeas_opt, ENNReal.toReal_add hfin_opt' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos hZ_F.le hZ_F_le)), hgap']; ring
  have hlub_rep : IsLUB (Set.range (repairedDualObjective S_I π_I μ₀ ν₀ η ζ))
      (hfpdPrimalObjective S_opt π_I S_I).toReal := by
    refine ⟨?_, fun b hb ↦ ?_⟩
    · rintro _ ⟨lam, rfl⟩
      exact repairedDualObjective_le_toReal_hfpdPrimalObjective hfeas_opt hfin_opt (hZ_I lam)
    · set lam_n : ℕ → Fin 2 → ℝ≥0 := fun n i ↦ lam_opt i + (n + 1 : ℝ≥0)⁻¹
      have h_Z_rel : ∀ n, gibbsPartitionIntegral S_I' π_I μ₀ ν₀ (lam_n n) =
          Z_F⁻¹ * gibbsPartitionIntegral S_I π_I μ₀ ν₀ (lam_n n) := fun n ↦ by
        have hw_ind : Measurable fun π ↦ ENNReal.ofReal (Z_F⁻¹ * boltzmannWeight (E_ind π)) := by
          fun_prop
        rw [gibbsPartitionIntegral_def, gibbsPartitionIntegral_def, show S_I' = _ from rfl,
          integral_withDensity_eq_integral_toReal_smul hw_ind
            (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun π ↦ ?_)
        have hnonneg := mul_nonneg (inv_nonneg.mpr hZ_F.le) (boltzmannWeight_nonneg (E_ind π))
        dsimp only
        rw [smul_eq_mul, ENNReal.toReal_ofReal hnonneg]
        by_cases hπ : π ∈ F
        · simp [E_ind, hπ]
        · have h_pos : ∀ i, 0 < lam_n n i := fun i ↦ by dsimp only [lam_n]; positivity
          have h0_ne : (lam_n n 0 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (h_pos 0).ne'
          have h1_ne : (lam_n n 1 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (h_pos 1).ne'
          have hE_top : gibbsEnergyExtended π_I μ₀ ν₀ (lam_n n) π = ∞ := by
            have hnot : ¬ (marginalKLRiskExtended μ₀ ν₀ π 0 ≠ ∞ ∧
                marginalKLRiskExtended μ₀ ν₀ π 1 ≠ ∞) := hπ
            rcases not_and_or.mp hnot with hr0 | hr1
            · simp [gibbsEnergyExtended_def, not_not.mp hr0, ENNReal.mul_top h0_ne]
            · simp [gibbsEnergyExtended_def, not_not.mp hr1, ENNReal.mul_top h1_ne]
          simp [E_ind, hπ, hE_top]
      have h_dual_eq : ∀ n, repairedDualObjective S_I' π_I μ₀ ν₀ η ζ (lam_n n) - Real.log Z_F =
          repairedDualObjective S_I π_I μ₀ ν₀ η ζ (lam_n n) := fun n ↦ by
        rw [repairedDualObjective_def, repairedDualObjective_def, h_Z_rel n,
          Real.log_mul (inv_pos.mpr hZ_F).ne' (hZ_I (lam_n n)).ne', Real.log_inv]; ring
      have hcont' : Continuous (repairedDualObjective S_I' π_I μ₀ ν₀ η ζ) := by
        rw [funext (repairedDualObjective_def S_I' π_I μ₀ ν₀ η ζ)]
        exact ((continuous_gibbsPartitionIntegral hR_I').log
          (fun lam ↦ (hZ_I' lam).ne')).neg.sub (by fun_prop)
      have hlam_tendsto : Tendsto lam_n atTop (𝓝 lam_opt) :=
        tendsto_pi_nhds.mpr fun i ↦ by
          have hn_real : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
            simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          have hn_nn : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ≥0)⁻¹) atTop (𝓝 0) :=
            NNReal.tendsto_coe.mp (by simpa using hn_real)
          simpa using tendsto_const_nhds.add hn_nn
      rw [hval_eq]
      exact le_of_tendsto_of_tendsto'
        ((hcont'.continuousAt.tendsto.comp hlam_tendsto).sub tendsto_const_nhds)
        tendsto_const_nhds (fun n ↦ by
          dsimp only [Function.comp_apply]; rw [h_dual_eq n]; exact hb ⟨lam_n n, rfl⟩)
  refine ⟨S_opt, hfeas_opt, hfin_opt, hleast, hlub_rep, ⟨?_, fun b hb ↦ ?_⟩⟩
  · rintro _ ⟨lam, rfl⟩
    exact paperDualObjective_le_toReal_hfpdPrimalObjective_add_one hfeas_opt hfin_opt (hZ_I lam)
  · have h_ub : b - 1 ∈ upperBounds (Set.range (repairedDualObjective S_I π_I μ₀ ν₀ η ζ)) := by
      rintro _ ⟨lam, rfl⟩
      linarith [hb ⟨lam, rfl⟩,
        paperDualObjective_eq_repairedDualObjective_add_one (η := η) (ζ := ζ) (hZ_I lam)]
    linarith [hlub_rep.2 h_ub]

end StrongDuality

/-! ### Joint non-vacuity witness on `Fin 2 × Fin 2` -/

section NonVacuityWitness

private lemma half_add_half_ennreal : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 := by
  exact_mod_cast (by norm_num : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1)

private def unifFin2 : Measure (Fin 2) :=
  (2⁻¹ : ℝ≥0) • Measure.dirac 0 + (2⁻¹ : ℝ≥0) • Measure.dirac 1

private instance instIsProbabilityMeasureUnifFin2 : IsProbabilityMeasure unifFin2 := by
  refine ⟨?_⟩; simp only [unifFin2, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem, Pi.one_apply, mul_one,
    half_add_half_ennreal]

private lemma unifFin2_singleton (x : Fin 2) : unifFin2 {x} = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  fin_cases x <;> simp [unifFin2, ENNReal.smul_def]

/-- Concrete non-degenerate HFPD-OT witness on `ΩX = Fin 2`, `ΩY = Fin 2`: exhibits probability
marginals `μ₀, ν₀`, a base-level ideal `π_I`, and a non-Dirac `50-50` mixture hyperprior `S_I` with
`expectedPlan S_I ≠ π_I` satisfying all hypotheses of `hfpd_strong_duality` jointly at
`η = ζ = 1`. -/
theorem exists_nondegenerate_hfpd_witness :
    ∃ (μ₀ : Measure (Fin 2)) (ν₀ : Measure (Fin 2)) (π_I : Measure (Fin 2 × Fin 2))
      (S_I : Measure (ProbabilityMeasure (Fin 2 × Fin 2))),
      IsProbabilityMeasure μ₀ ∧ IsProbabilityMeasure ν₀ ∧
      IsProbabilityMeasure π_I ∧ IsProbabilityMeasure S_I ∧
      (∀ π₀, S_I ≠ Measure.dirac π₀) ∧
      expectedPlan S_I ≠ π_I ∧
      (∃ S₀, IsStrictlyFeasibleHyperprior S₀ μ₀ ν₀ 1 1 ∧ hfpdPrimalObjective S₀ π_I S_I ≠ ∞) ∧
      (∀ᵐ π ∂S_I, klDiv (evalPlanKernel π) π_I ≠ ∞ →
        marginalKLRiskExtended μ₀ ν₀ π 0 ≠ ∞ ∧ marginalKLRiskExtended μ₀ ν₀ π 1 ≠ ∞) := by
  set μ_diag : Measure (Fin 2 × Fin 2) :=
    (2⁻¹ : ℝ≥0) • Measure.dirac (0, 0) + (2⁻¹ : ℝ≥0) • Measure.dirac (1, 1)
  have hdiag_prob : IsProbabilityMeasure μ_diag := ⟨by
    simp only [μ_diag, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem, Pi.one_apply, mul_one,
      half_add_half_ennreal]⟩
  set π₁ : ProbabilityMeasure (Fin 2 × Fin 2) := ⟨μ_diag, hdiag_prob⟩
  set π₂ : ProbabilityMeasure (Fin 2 × Fin 2) := ⟨Measure.dirac (0, 0), inferInstance⟩
  set π_I : Measure (Fin 2 × Fin 2) := unifFin2.prod unifFin2
  set S_I : Measure (ProbabilityMeasure (Fin 2 × Fin 2)) :=
    (2⁻¹ : ℝ≥0) • Measure.dirac π₁ + (2⁻¹ : ℝ≥0) • Measure.dirac π₂
  have hSI_prob : IsProbabilityMeasure S_I := ⟨by
    simp only [S_I, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem, Pi.one_apply, mul_one,
      half_add_half_ennreal]⟩
  let _ : IsProbabilityMeasure S_I := hSI_prob
  have h_unif_ne : ∀ x : Fin 2, unifFin2 {x} ≠ 0 := fun x ↦ by
    rw [unifFin2_singleton]; exact_mod_cast (by norm_num : (2⁻¹ : ℝ≥0) ≠ 0)
  have h_πI_ne : ∀ z : Fin 2 × Fin 2, π_I {z} ≠ 0 := fun ⟨x, y⟩ ↦ by
    rw [show ({(x, y)} : Set (Fin 2 × Fin 2)) = {x} ×ˢ {y} by ext ⟨a, b⟩; simp,
      show π_I = _ from rfl, Measure.prod_prod]
    exact mul_ne_zero (h_unif_ne x) (h_unif_ne y)
  have h_kl_unif_fin : ∀ ν : Measure (Fin 2), [IsFiniteMeasure ν] → klDiv ν unifFin2 ≠ ∞ :=
    fun ν _ ↦ by
      rw [TauCeti.klDiv_eq_sum_klFun_singleton h_unif_ne]
      exact ENNReal.sum_ne_top.mpr fun _ _ ↦
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have h_kl_πI_fin : ∀ μ : Measure (Fin 2 × Fin 2), [IsFiniteMeasure μ] → klDiv μ π_I ≠ ∞ :=
    fun μ _ ↦ by
      rw [TauCeti.klDiv_eq_sum_klFun_singleton h_πI_ne]
      exact ENNReal.sum_ne_top.mpr fun _ _ ↦
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hm00 : Measurable (fun π : ProbabilityMeasure (Fin 2 × Fin 2) ↦
      (π : Measure (Fin 2 × Fin 2)) {(0, 0)}) := by
    simpa using (evalPlanKernel (ΩX := Fin 2) (ΩY := Fin 2)).measurable_coe
      (MeasurableSet.singleton (0, 0))
  have h1 : (π₁ : Measure (Fin 2 × Fin 2)) {(0, 0)} = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    simp [π₁, μ_diag, ENNReal.smul_def]
  have h2 : (π₂ : Measure (Fin 2 × Fin 2)) {(0, 0)} = 1 := by simp [π₂]
  refine ⟨unifFin2, unifFin2, π_I, S_I, inferInstance, inferInstance, inferInstance, hSI_prob,
    ?_, ?_, ⟨S_I, ?_, ?_⟩, Eventually.of_forall fun _ _ ↦
      ⟨by rw [marginalKLRiskExtended_zero]; exact h_kl_unif_fin _,
       by rw [marginalKLRiskExtended_one]; exact h_kl_unif_fin _⟩⟩
  · intro π₀ hdir
    set A : Set (ProbabilityMeasure (Fin 2 × Fin 2)) :=
      {π | (π : Measure (Fin 2 × Fin 2)) {(0, 0)} = 1}
    have hAm : MeasurableSet A := hm00 (MeasurableSet.singleton 1)
    have hπ₁_not : π₁ ∉ A := by
      change ¬ (π₁ : Measure (Fin 2 × Fin 2)) {(0, 0)} = 1
      rw [h1]; exact_mod_cast (by norm_num : (2⁻¹ : ℝ≥0) ≠ 1)
    have hπ₂_mem : π₂ ∈ A := h2
    have h_eq := congrArg (fun μ ↦ μ A) hdir
    rw [show S_I A = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) from by
      simp [S_I, Measure.dirac_apply' _ hAm, hπ₁_not, hπ₂_mem, ENNReal.smul_def],
      Measure.dirac_apply' _ hAm] at h_eq
    by_cases h0 : π₀ ∈ A <;> simp [h0] at h_eq
  · intro heq
    have h_eval := congrArg (fun μ ↦ μ {(0, 0)}) heq
    rw [expectedPlan_apply _ (MeasurableSet.singleton (0, 0)),
      show S_I = _ from rfl, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ hm00, lintegral_dirac' _ hm00, h1, h2,
      show ({((0 : Fin 2), (0 : Fin 2))} : Set (Fin 2 × Fin 2)) = {0} ×ˢ {0} by ext ⟨a, b⟩; simp,
      show π_I = _ from rfl, Measure.prod_prod, unifFin2_singleton] at h_eval
    simp only [ENNReal.smul_def, smul_eq_mul, mul_one] at h_eval
    have h_cast : ((2⁻¹ : ℝ≥0) * (2⁻¹ : ℝ≥0) + 2⁻¹ : ℝ≥0) = (2⁻¹ : ℝ≥0) * 2⁻¹ := by
      exact_mod_cast h_eval
    norm_num at h_cast
  · rw [isStrictlyFeasibleHyperprior_def]
    have h_π₁_fst : (π₁ : Measure (Fin 2 × Fin 2)).map Prod.fst = unifFin2 := by
      ext s hs; rw [Measure.map_apply measurable_fst hs]
      by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1' : (1 : Fin 2) ∈ s <;>
        simp [π₁, μ_diag, unifFin2, h0, h1']
    have h_π₁_snd : (π₁ : Measure (Fin 2 × Fin 2)).map Prod.snd = unifFin2 := by
      ext s hs; rw [Measure.map_apply measurable_snd hs]
      by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1' : (1 : Fin 2) ∈ s <;>
        simp [π₁, μ_diag, unifFin2, h0, h1']
    have h_π₂_fst : (π₂ : Measure (Fin 2 × Fin 2)).map Prod.fst = Measure.dirac 0 := by
      ext s hs; rw [Measure.map_apply measurable_fst hs]
      by_cases h0 : (0 : Fin 2) ∈ s <;> simp [π₂, h0]
    have h_π₂_snd : (π₂ : Measure (Fin 2 × Fin 2)).map Prod.snd = Measure.dirac 0 := by
      ext s hs; rw [Measure.map_apply measurable_snd hs]
      by_cases h0 : (0 : Fin 2) ∈ s <;> simp [π₂, h0]
    have h_kl_dir0 : klDiv (Measure.dirac (0 : Fin 2)) unifFin2 = ENNReal.ofReal (Real.log 2) := by
      rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton h_unif_ne, Fin.sum_univ_two]
      norm_num [Measure.real, unifFin2_singleton]
    have h_risk_lt : ∀ i : Fin 2,
        ∫⁻ π, marginalKLRiskExtended unifFin2 unifFin2 π i ∂S_I < ENNReal.ofReal 1 := fun i ↦ by
      rw [show S_I = _ from rfl, lintegral_add_measure, lintegral_smul_measure,
        lintegral_smul_measure,
        lintegral_dirac' _ (measurable_marginalKLRiskExtended unifFin2 unifFin2 i),
        lintegral_dirac' _ (measurable_marginalKLRiskExtended unifFin2 unifFin2 i),
        show marginalKLRiskExtended unifFin2 unifFin2 π₁ i = 0 by
          fin_cases i <;> simp [marginalKLRiskExtended_zero, marginalKLRiskExtended_one,
            h_π₁_fst, h_π₁_snd],
        show marginalKLRiskExtended unifFin2 unifFin2 π₂ i = ENNReal.ofReal (Real.log 2) by
          fin_cases i <;> simp [marginalKLRiskExtended_zero, marginalKLRiskExtended_one,
            h_π₂_fst, h_π₂_snd, h_kl_dir0]]
      simp only [ENNReal.smul_def, smul_eq_mul, mul_zero, zero_add]
      have hlog_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos zero_lt_two]
      calc ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (Real.log 2)
          ≤ ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal 1 := by gcongr
        _ = ENNReal.ofReal (2⁻¹ : ℝ) := by
            rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
        _ < ENNReal.ofReal 1 := ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr (by norm_num)
    exact ⟨hSI_prob, zero_lt_one, zero_lt_one, h_risk_lt 0, h_risk_lt 1⟩
  · rw [hfpdPrimalObjective_eq_klDiv_add_lintegral, klDiv_self, zero_add,
      show S_I = _ from rfl, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (measurable_klDiv_evalPlanKernel π_I),
      lintegral_dirac' _ (measurable_klDiv_evalPlanKernel π_I)]
    simp only [ENNReal.smul_def, smul_eq_mul, evalPlanKernel_apply]
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top (h_kl_πI_fin _),
      ENNReal.mul_ne_top ENNReal.coe_ne_top (h_kl_πI_fin _)⟩

end NonVacuityWitness

end Papers.arxiv_2408_02701
