module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olena Melnikov, Johannes Milz, "Convergence
   Rates for Ensemble-Based Solutions to Optimal Control of Uncertain Dynamical Systems",
   arXiv:2407.18182 (v2), https://arxiv.org/abs/2407.18182v2, DOI:
   https://doi.org/10.1137/24m1693076.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.HilbertChainingExt
public import Papers.arxiv_2407_18182.ControlRegularity

import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Nonasymptotic SAA Convergence Rates for Optimal Values and Critical Points

Nonasymptotic mean convergence rates for Sample Average Approximation (SAA) optimal values and
proximal-gradient criticality measures evaluated at SAA critical points, together with explicit
$\alpha$-dependent $\mathcal{O}(N^{-1/2}(1 + \alpha^{-1/2}))$ rate bounds with constants
independent of both the sample size $N$ and the strong convexity parameter $\alpha$, for Melnikov
and Milz (`arXiv:2407.18182v2`, Sections 6, 7, and 1.1 Contributions (a)–(b)), formalized under
standard Lean axioms.

## Main declarations

- Mean convergence rate for SAA optimal values:
  `integrable_reducedCost_zero_of_memLp_of_mem_closedBall`, `abs_expectedReducedCost_sub_le`,
  `convergence_optimal_values`.
- Mean convergence rate for SAA critical points:
  `continuousOn_trueCriticality`, `convergence_criticality`,
  `convergence_criticality_of_measurable`.
- Uniform $\alpha$-explicit rate bounds (Contributions (a)–(b)):
  `rateConvergenceConst`, `rateConvergenceConst_def`, `convergence_optimal_values_alpha_rate`,
  `convergence_criticality_alpha_rate`, `exists_uniform_convergence_rates_alpha_indep`.

## Source correspondence

Anchored to `EnsembleControl-arXiv-v2.tex` (`arXiv:2407.18182v2`):
`\label{contribution:a}`,
and `\label{sec:ratescritialponts}`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2407_18182

/-! ### 1. Integrability, Expectation Lipschitzness, and Chaining Helpers -/

section RateHelpers

variable {n m : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : MeasureTheory.Measure Ω}
  {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
  {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n}
  {ψ : ControlSpace m → EReal} {X₀ : Set (StateSpace n)} {Lf LF' α rψ : ℝ}

/-- Derives $P$-integrability of $T(0, \xi_{\mathrm{base}})$ from `MemLp` at any bounded control
$u_0 \in \overline{\mathbb{B}}_{L^\infty}(0; r_\psi)$. -/
theorem integrable_reducedCost_zero_of_memLp_of_mem_closedBall [IsProbabilityMeasure P]
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {ξ_base : Ω → Ξ} (hξ : AEMeasurable ξ_base P) (hrψ : 0 < rψ)
    {u₀ : ControlSpace m} (hu₀ : u₀ ∈ lInftyClosedBall m rψ)
    (h_lp₀ : MeasureTheory.MemLp (fun ω ↦ reducedCost f₀ f₁ F x₀ u₀ (ξ_base ω)) 2 P) :
    Integrable (fun ω ↦ reducedCost f₀ f₁ F x₀ 0 (ξ_base ω)) P := by
  have h0_op := zero_mem_lInftyOpenBall (m := m) (by positivity : 0 < 2 * rψ)
  have hu₀_op : u₀ ∈ lInftyOpenBall m (2 * rψ) :=
    lInftyClosedBall_subset_lInftyOpenBall (by linarith) hu₀
  have hasm : AEStronglyMeasurable (fun ω ↦ reducedCost f₀ f₁ F x₀ 0 (ξ_base ω)) P :=
    (measurable_reducedCost hX hR hx₀ h0_op).comp_aemeasurable hξ |>.aestronglyMeasurable
  refine ((h_lp₀.integrable one_le_two).norm.add
    (integrable_const (reducedCostLipschitzConst Lf LF' rψ * ‖u₀‖))).mono' hasm
    (Eventually.of_forall fun ω ↦ ?_)
  have hlip := abs_reducedCost_sub_le hX hR h0_op hu₀_op (ξ_base ω)
  rw [zero_sub, norm_neg] at hlip
  simp only [Real.norm_eq_abs]
  have htri : |reducedCost f₀ f₁ F x₀ 0 (ξ_base ω)| ≤
      |reducedCost f₀ f₁ F x₀ u₀ (ξ_base ω)| +
        |reducedCost f₀ f₁ F x₀ 0 (ξ_base ω) - reducedCost f₀ f₁ F x₀ u₀ (ξ_base ω)| := by
    simpa only [add_sub_cancel] using abs_add_le (reducedCost f₀ f₁ F x₀ u₀ (ξ_base ω))
      (reducedCost f₀ f₁ F x₀ 0 (ξ_base ω) - reducedCost f₀ f₁ F x₀ u₀ (ξ_base ω))
  exact htri.trans (add_le_add le_rfl hlip)

/-- Global $L_T'$-Lipschitz continuity of `expectedReducedCost` on
`lInftyOpenBall m (2 * rψ)`. -/
theorem abs_expectedReducedCost_sub_le [IsProbabilityMeasure P]
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {ξ : Ω → Ξ} (hξ : AEMeasurable ξ P)
    (hint₀ : Integrable (fun ω ↦ reducedCost f₀ f₁ F x₀ 0 (ξ ω)) P)
    {u₁ u₂ : ControlSpace m} (hu₁ : u₁ ∈ lInftyOpenBall m (2 * rψ))
    (hu₂ : u₂ ∈ lInftyOpenBall m (2 * rψ)) :
    |expectedReducedCost f₀ f₁ F x₀ P ξ u₁ - expectedReducedCost f₀ f₁ F x₀ P ξ u₂| ≤
      reducedCostLipschitzConst Lf LF' rψ * ‖u₁ - u₂‖ := by
  have hi₁ := integrable_reducedCost_of_mem_openBall hX hR hx₀ hξ hint₀ hu₁
  have hi₂ := integrable_reducedCost_of_mem_openBall hX hR hx₀ hξ hint₀ hu₂
  rw [expectedReducedCost_apply, expectedReducedCost_apply, ← integral_sub hi₁ hi₂,
    ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmono := integral_mono (hi₁.sub hi₂).norm
    (integrable_const (reducedCostLipschitzConst Lf LF' rψ * ‖u₁ - u₂‖))
    (fun ω ↦ abs_reducedCost_sub_le hX hR hu₁ hu₂ (ξ ω))
  exact hmono.trans_eq (by rw [integral_const, probReal_univ, one_smul])

private lemma norm_expectedGradL2_sub_le [IsProbabilityMeasure P]
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {ξ : Ω → Ξ} (hξ : AEMeasurable ξ P)
    {u₁ u₂ : ControlSpace m} (hu₁ : u₁ ∈ VariationalAnalysis.effectiveDomain ψ)
    (hu₂ : u₂ ∈ VariationalAnalysis.effectiveDomain ψ) :
    ‖(∫ ω, reducedGradL2 f₀ f₁ F x₀ u₁ (ξ ω) ∂P) -
        (∫ ω, reducedGradL2 f₀ f₁ F x₀ u₂ (ξ ω) ∂P)‖ ≤
      reducedGradLipschitzConst Lf LF' rψ * ‖u₁ - u₂‖ := by
  have hi₁ := integrable_reducedGradL2 hψ hX hR hx₀ hξ hu₁
  have hi₂ := integrable_reducedGradL2 hψ hX hR hx₀ hξ hu₂
  rw [← integral_sub hi₁ hi₂]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmono := integral_mono (hi₁.sub hi₂).norm
    (integrable_const (reducedGradLipschitzConst Lf LF' rψ * ‖u₁ - u₂‖))
    (fun ω ↦ norm_reducedGradL2_sub_le hX hR hψ.rψ_pos
      (hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu₁))
      (hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu₂))
      (ξ ω))
  exact hmono.trans_eq (by rw [integral_const, probReal_univ, one_smul])

/-- Continuity of `trueCriticality` on `VariationalAnalysis.effectiveDomain ψ`. -/
theorem continuousOn_trueCriticality [IsProbabilityMeasure P]
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {ξ : Ω → Ξ} (hξ : AEMeasurable ξ P)
    (hint₀ : Integrable (fun ω ↦ reducedCost f₀ f₁ F x₀ 0 (ξ ω)) P) :
    ContinuousOn (trueCriticality f₀ f₁ F x₀ ψ α rψ P ξ)
      (VariationalAnalysis.effectiveDomain ψ) := by
  let gBar : ControlSpace m → ControlSpace m :=
    fun u ↦ ∫ ω, reducedGradL2 f₀ f₁ F x₀ u (ξ ω) ∂P
  have hgBar_lip : LipschitzOnWith (Real.toNNReal (reducedGradLipschitzConst Lf LF' rψ))
      gBar (VariationalAnalysis.effectiveDomain ψ) :=
    LipschitzOnWith.of_dist_le_mul fun _ hu₁ _ hu₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _
        (reducedGradLipschitzConst_pos hR.lf_pos hR.lf'_pos rψ).le]
      exact norm_expectedGradL2_sub_le hψ hX hR hx₀ hξ hu₁ hu₂
  refine (VariationalAnalysis.continuousOn_compositeCriticality hψ_prop hψ_lsc hψ_sc
    hgBar_lip.continuousOn).congr fun u hu ↦ ?_
  rw [trueCriticality_apply, relGateauxGrad_expectedReducedCost_eq hψ hX hR hx₀ hξ hint₀ hu]

private lemma measurable_comp_of_continuousOn_of_stronglyMeasurable
    {C : Set (ControlSpace m)} {f : ControlSpace m → ℝ} {u : Ω → ControlSpace m}
    (hcont : ContinuousOn f C) (hu_str : StronglyMeasurable u) (hu_mem : ∀ ω, u ω ∈ C) :
    Measurable (fun ω ↦ f (u ω)) := by
  let _mC : MeasurableSpace (ControlSpace m) := borel (ControlSpace m)
  have _hBC : BorelSpace (ControlSpace m) := ⟨rfl⟩
  have hu_meas : Measurable u := hu_str.measurable
  refine measurable_of_isOpen fun W hW ↦ ?_
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp
    ((continuousOn_iff_continuous_domRestrict.mp hcont).isOpen_preimage W hW)
  have hpre : (fun ω ↦ f (u ω)) ⁻¹' W = u ⁻¹' V := by
    ext ω
    have hmem : (⟨u ω, hu_mem ω⟩ : C) ∈ C.domRestrict f ⁻¹' W ↔ f (u ω) ∈ W := Iff.rfl
    have hval : (⟨u ω, hu_mem ω⟩ : C) ∈ Subtype.val ⁻¹' V ↔ u ω ∈ V := Iff.rfl
    change f (u ω) ∈ W ↔ u ω ∈ V
    rw [← hmem, ← hV_eq, hval]
  rw [hpre]
  exact hu_meas hV_open.measurableSet

private lemma aemeasurable_and_initial_bound_nonneg
    {N : ℕ} [IsProbabilityMeasure P]
    {x₀ : Ξ → StateSpace n} {V₀ : ℝ} (hV₀ : ∀ z, ‖x₀ z‖ ≤ V₀) (hN : 0 < N)
    {ξ : Fin N → Ω → Ξ} {ξ_base : Ω → Ξ}
    (h_ident : ∀ i, ProbabilityTheory.IdentDistrib (ξ i) ξ_base P P) :
    AEMeasurable ξ_base P ∧ 0 ≤ V₀ := by
  have hξ_base : AEMeasurable ξ_base P := (h_ident ⟨0, hN⟩).aemeasurable_snd
  have hne : Nonempty Ω := by
    by_contra h
    have hemp : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_forall_notMem fun ω _ ↦ h ⟨ω⟩
    have h1 : P Set.univ = 1 := measure_univ
    rw [hemp, measure_empty] at h1
    exact zero_ne_one h1
  obtain ⟨ω₀⟩ := hne
  exact ⟨hξ_base, (norm_nonneg (x₀ (ξ_base ω₀))).trans (hV₀ _)⟩

omit [MeasurableSpace Ω] [MeasurableSpace Ξ] in
private lemma bddAbove_norm_saaHilbertAvg_of_lipschitz {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {N : ℕ} {C : Set (ControlSpace m)} {u₀ : ControlSpace m} (hu₀ : u₀ ∈ C)
    {D M : ℝ} (hM : 0 ≤ M) (hN : 0 < N) (hdiam : ∀ x ∈ C, ‖x - u₀‖ ≤ D)
    {ξ : Fin N → Ω → Ξ} {G : ControlSpace m → Ξ → H}
    (hG_lip : ∀ z : Ξ, LipschitzOnWith (Real.toNNReal M) (fun u ↦ G u z) C) (ω : Ω) :
    BddAbove (Set.range fun x : C ↦ ‖ProbabilityTheory.saaHilbertAvg G ξ x.1 ω‖) := by
  refine ⟨‖ProbabilityTheory.saaHilbertAvg G ξ u₀ ω‖ + M * D, ?_⟩
  rintro _ ⟨⟨x, hxC⟩, rfl⟩
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h_avg_lip : ‖ProbabilityTheory.saaHilbertAvg G ξ x ω -
      ProbabilityTheory.saaHilbertAvg G ξ u₀ ω‖ ≤ M * D := by
    rw [ProbabilityTheory.saaHilbertAvg_sub, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr (Nat.cast_nonneg N))]
    have hsum_le : ‖∑ i : Fin N, (G x (ξ i ω) - G u₀ (ξ i ω))‖ ≤ N * (M * D) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin N, ‖G x (ξ i ω) - G u₀ (ξ i ω)‖
        _ ≤ ∑ _i : Fin N, M * ‖x - u₀‖ := Finset.sum_le_sum fun i _ ↦ by
            simpa only [dist_eq_norm, Real.coe_toNNReal M hM] using
              (hG_lip (ξ i ω)).dist_le_mul x hxC u₀ hu₀
        _ = (N : ℝ) * (M * ‖x - u₀‖) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (M * D) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdiam x hxC) hM)
              (Nat.cast_nonneg N)
    calc (N : ℝ)⁻¹ * ‖∑ i : Fin N, (G x (ξ i ω) - G u₀ (ξ i ω))‖
      _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * (M * D)) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (Nat.cast_nonneg N))
      _ = M * D := inv_mul_cancel_left₀ hN_ne _
  simpa only [add_sub_cancel] using (norm_add_le (ProbabilityTheory.saaHilbertAvg G ξ u₀ ω)
    (ProbabilityTheory.saaHilbertAvg G ξ x ω -
      ProbabilityTheory.saaHilbertAvg G ξ u₀ ω)).trans (add_le_add le_rfl h_avg_lip)

private lemma chaining_criticalControlSet_spec {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {N : ℕ} [IsProbabilityMeasure P]
    {ψ : ControlSpace m → EReal} {α R rψ L : ℝ}
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (hR : 0 ≤ R) (hL : 0 ≤ L) (hN : 0 < N)
    {u₀ : ControlSpace m} (hu₀ : u₀ ∈ criticalControlSet m ψ α R)
    {ξ : Fin N → Ω → Ξ} {ξ_base : Ω → Ξ}
    (h_indep : ProbabilityTheory.iIndepFun ξ P)
    (h_ident : ∀ i, ProbabilityTheory.IdentDistrib (ξ i) ξ_base P P)
    (hξ_base : AEMeasurable ξ_base P)
    {G : ControlSpace m → Ξ → H}
    (hG_lip : ∀ z : Ξ,
      LipschitzOnWith (Real.toNNReal (2 * L)) (fun u ↦ G u z) (criticalControlSet m ψ α R))
    (hG_meas : ∀ u ∈ criticalControlSet m ψ α R, StronglyMeasurable (fun z ↦ G u z))
    (hG_lp₀ : MemLp (fun ω ↦ G u₀ (ξ_base ω)) 2 P)
    (hG_int : ∀ u ∈ criticalControlSet m ψ α R, Integrable (fun ω ↦ G u (ξ_base ω)) P)
    (hG_mean : ∀ u ∈ criticalControlSet m ψ α R, ∫ ω, G u (ξ_base ω) ∂P = 0) :
    Integrable (fun ω ↦ ⨆ x : criticalControlSet m ψ α R,
        ‖ProbabilityTheory.saaHilbertAvg G ξ x.1 ω‖) P ∧
      ∫ ω, (⨆ x : criticalControlSet m ψ α R,
          ‖ProbabilityTheory.saaHilbertAvg G ξ x.1 ω‖) ∂P ≤
        Real.sqrt (∫ ω, ‖G u₀ (ξ_base ω)‖ ^ 2 ∂P) / Real.sqrt N +
          (16 * Real.sqrt 3 * L / Real.sqrt N) *
            (Real.sqrt (rψ * MeasureTheory.sobolevIntervalCoveringConst *
              (R * ((m : ℝ) ^ ((3 : ℝ) / 2) / α))) + rψ) := by
  let C := criticalControlSet m ψ α R
  let M : ℝ := 2 * L
  let c : ℝ := MeasureTheory.sobolevIntervalCoveringConst * Real.sqrt m * (R * m / α)
  have hα := hψ_sc.alpha_pos
  have hrψ := hψ.rψ_pos
  have := MeasureTheory.sobolevIntervalCoveringConst_nonneg
  have hM : 0 ≤ M := by positivity
  have hc : 0 ≤ c := by positivity
  have hD : 0 < 2 * rψ := by positivity
  have hdiam : Metric.diam C ≤ 2 * rψ := diam_criticalControlSet_le hψ hψ_prop hψ_lsc hψ_sc
  have hcov_fin : ∀ ε ∈ Set.Ioc 0 ((2 * rψ) / 2), Metric.coveringNumber (Real.toNNReal ε) C < ⊤ :=
    fun _ hε ↦ coveringNumber_criticalControlSet_lt_top hψ_prop hψ_lsc hψ_sc hε.1
  have hcov_le : ∀ ε ∈ Set.Ioc 0 ((2 * rψ) / 2),
      ((Metric.coveringNumber (Real.toNNReal ε) C).toNat : ℝ) ≤ (2 : ℝ) ^ (c / ε) :=
    fun ε hε ↦ by
      have hexp : c / ε =
          MeasureTheory.sobolevIntervalCoveringConst * Real.sqrt m * (R * m / (α * ε)) := by
        dsimp only [c]; rw [mul_div_assoc, div_div]
      rw [hexp]
      exact coveringNumber_criticalControlSet_le hψ_prop hψ_lsc hψ_sc hR hε.1
  have hG_cosh : ∀ x ∈ C, ∀ y ∈ C,
      ProbabilityTheory.HasSubgaussianCosh (fun ω ↦ G x (ξ_base ω) - G y (ξ_base ω))
        (Real.toNNReal M * nndist x y) P := fun x hx y hy ↦
    ProbabilityTheory.hasSubgaussianCosh_sub_of_lipschitzOnWith
      (G := fun u ω ↦ G u (ξ_base ω))
      (fun u hu v hv ↦
        (((hG_meas u hu).sub (hG_meas v hv)).aestronglyMeasurable.comp_aemeasurable hξ_base).norm)
      (Eventually.of_forall fun ω ↦ hG_lip (ξ_base ω)) hx hy
  refine ⟨ProbabilityTheory.integrable_iSup_norm_saaHilbertAvg hu₀ hD hdiam hM hN h_indep h_ident
    (fun z ↦ (hG_lip z).continuousOn) hG_meas hG_int hG_mean hG_cosh hcov_fin
    (ProbabilityTheory.intervalIntegrable_coveringEntropyIntegrand_of_rpow_le ⟨u₀, hu₀⟩ hc hD
      hcov_fin hcov_le), ?_⟩
  have hchain := ProbabilityTheory.integral_iSup_norm_saaHilbertAvg_le_of_lipschitz_of_covering
    hu₀ hD hdiam hM hc hN h_indep h_ident hG_lip hG_meas hG_lp₀ hG_mean hcov_fin hcov_le
  have hm_pow : Real.sqrt (m : ℝ) * (m : ℝ) = (m : ℝ) ^ ((3 : ℝ) / 2) := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [Nat.cast_zero, Real.sqrt_zero, mul_zero]
      exact (Real.zero_rpow (by norm_num)).symm
    · rw [Real.sqrt_eq_rpow]
      conv_lhs => rhs; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add (Nat.cast_pos.mpr hm)]
      norm_num
  have hrad : 2 * c * (2 * rψ) =
      2 ^ 2 * (rψ * MeasureTheory.sobolevIntervalCoveringConst *
        (R * ((m : ℝ) ^ ((3 : ℝ) / 2) / α))) := by
    dsimp only [c]; rw [← hm_pow]; ring
  have h_ent : Real.sqrt (2 * c * (2 * rψ)) + (2 * rψ) / 2 ≤
      2 * (Real.sqrt (rψ * MeasureTheory.sobolevIntervalCoveringConst *
        (R * ((m : ℝ) ^ ((3 : ℝ) / 2) / α))) + rψ) := by
    rw [hrad, Real.sqrt_mul (by norm_num), Real.sqrt_sq zero_le_two]
    linarith [hrψ]
  refine hchain.trans ?_
  rw [add_div, div_mul_eq_mul_div (16 * Real.sqrt 3 * L)]
  refine add_le_add le_rfl (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg N))
  exact (mul_le_mul_of_nonneg_left h_ent (by positivity)).trans_eq (by dsimp only [M]; ring)

private lemma real_sqrt_integral_sub_sq_le_add
    {f g : Ω → ℝ} {c : ℝ} [IsProbabilityMeasure P]
    (hf : MeasureTheory.MemLp f 2 P) (hg : MeasureTheory.MemLp g 2 P)
    (hc : 0 ≤ c) (hfg : ∀ ω, |f ω - g ω| ≤ c) :
    Real.sqrt (∫ ω, (f ω - ∫ ω', f ω' ∂P) ^ 2 ∂P) ≤
      Real.sqrt (∫ ω, (g ω - ∫ ω', g ω' ∂P) ^ 2 ∂P) + c := by
  set mf : ℝ := ∫ ω, f ω ∂P
  set mg : ℝ := ∫ ω, g ω ∂P
  have hf_int : Integrable f P := hf.integrable one_le_two
  have hvar_le : ∫ ω, (f ω - mf) ^ 2 ∂P ≤ ∫ ω, (f ω - mg) ^ 2 ∂P := by
    have h_f_mf : MemLp (fun ω ↦ f ω - mf) 2 P := hf.sub (memLp_const mf)
    have h_sq_mf : Integrable (fun ω ↦ (f ω - mf) ^ 2) P := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq_norm h_f_mf.aestronglyMeasurable).mp h_f_mf
    have h_lin : Integrable (fun ω ↦ 2 * (mf - mg) * (f ω - mf)) P :=
      (hf_int.sub (integrable_const mf)).const_mul _
    have h12 : Integrable (fun ω ↦ (f ω - mf) ^ 2 + 2 * (mf - mg) * (f ω - mf)) P :=
      h_sq_mf.add h_lin
    rw [show (fun ω ↦ (f ω - mg) ^ 2) =
        fun ω ↦ ((f ω - mf) ^ 2 + 2 * (mf - mg) * (f ω - mf)) + (mf - mg) ^ 2 by ext ω; ring,
      integral_add h12 (integrable_const _),
      integral_add (f := fun ω ↦ (f ω - mf) ^ 2)
        (g := fun ω ↦ 2 * (mf - mg) * (f ω - mf)) h_sq_mf h_lin,
      integral_const_mul, integral_sub hf_int (integrable_const mf), integral_const,
      integral_const, probReal_univ, one_smul, one_smul, sub_self, mul_zero, add_zero]
    linarith [sq_nonneg (mf - mg)]
  have hf_mg : MemLp (fun ω ↦ f ω - mg) 2 P := hf.sub (memLp_const mg)
  have hg_mg : MemLp (fun ω ↦ g ω - mg) 2 P := hg.sub (memLp_const mg)
  have h_fg : MemLp (fun ω ↦ f ω - g ω) 2 P := hf.sub hg
  have h_diff_norm : ‖hf_mg.toLp _ - hg_mg.toLp _‖ ≤ c := by
    have heq : hf_mg.toLp _ - hg_mg.toLp _ = h_fg.toLp _ := by
      refine Lp.ext ?_
      filter_upwards [Lp.coeFn_sub (hf_mg.toLp _) (hg_mg.toLp _), hf_mg.coeFn_toLp,
        hg_mg.coeFn_toLp, h_fg.coeFn_toLp] with ω hsub hfω hgω hfgω
      rw [hsub, Pi.sub_apply, hfω, hgω, hfgω]; ring
    rw [heq]
    refine le_of_sq_le_sq ?_ hc
    rw [h_fg.norm_toLp_sq]
    have h_sq_fg : Integrable (fun ω ↦ ‖f ω - g ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm h_fg.aestronglyMeasurable).mp h_fg
    have hmono := integral_mono h_sq_fg (integrable_const (c ^ 2)) fun ω ↦ by
      rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hfg ω) 2
    exact hmono.trans_eq (by rw [integral_const, probReal_univ, one_smul])
  have h_nf : ‖hf_mg.toLp _‖ = Real.sqrt (∫ ω, (f ω - mg) ^ 2 ∂P) := by
    have hsq : ‖hf_mg.toLp _‖ ^ 2 = ∫ ω, (f ω - mg) ^ 2 ∂P := by
      simpa only [Real.norm_eq_abs, sq_abs] using hf_mg.norm_toLp_sq
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have h_ng : ‖hg_mg.toLp _‖ = Real.sqrt (∫ ω, (g ω - mg) ^ 2 ∂P) := by
    have hsq : ‖hg_mg.toLp _‖ ^ 2 = ∫ ω, (g ω - mg) ^ 2 ∂P := by
      simpa only [Real.norm_eq_abs, sq_abs] using hg_mg.norm_toLp_sq
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have htri : ‖hf_mg.toLp _‖ ≤ ‖hg_mg.toLp _‖ + ‖hf_mg.toLp _ - hg_mg.toLp _‖ := by
    simpa only [add_sub_cancel] using norm_add_le (hg_mg.toLp _) (hf_mg.toLp _ - hg_mg.toLp _)
  exact (Real.sqrt_le_sqrt hvar_le).trans
    (h_nf ▸ h_ng ▸ htri.trans (add_le_add le_rfl h_diff_norm))

private lemma hilbert_sqrt_integral_sub_sq_le {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {P : MeasureTheory.Measure Ω} [IsProbabilityMeasure P]
    {Y : Ω → H} {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hY_asm : AEStronglyMeasurable Y P) (hY_bdd : ∀ ω, ‖Y ω‖ ≤ R₀) :
    Real.sqrt (∫ ω, ‖Y ω - ∫ ω', Y ω' ∂P‖ ^ 2 ∂P) ≤ R₀ := by
  set mY : H := ∫ ω', Y ω' ∂P
  have hY_lp : MemLp Y 2 P := MemLp.of_bound hY_asm R₀ (Eventually.of_forall hY_bdd)
  have hY_int : Integrable Y P := hY_lp.integrable one_le_two
  have hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hY_asm).mp hY_lp
  have hcomm : (fun ω ↦ ⟪Y ω, mY⟫_ℝ) = fun ω ↦ innerSL ℝ mY (Y ω) :=
    funext fun ω ↦ real_inner_comm mY (Y ω)
  have h_in_int : Integrable (fun ω ↦ 2 * ⟪Y ω, mY⟫_ℝ) P := by
    rw [show (fun ω ↦ 2 * ⟪Y ω, mY⟫_ℝ) = fun ω ↦ 2 * innerSL ℝ mY (Y ω) by
      ext ω; rw [real_inner_comm, innerSL_apply_apply]]
    exact ((innerSL ℝ mY).integrable_comp hY_int).const_mul 2
  have h_in_eq : ∫ ω, 2 * ⟪Y ω, mY⟫_ℝ ∂P = 2 * ‖mY‖ ^ 2 := by
    rw [integral_const_mul, hcomm, (innerSL ℝ mY).integral_comp_comm hY_int, innerSL_apply_apply,
      real_inner_self_eq_norm_sq]
  have h_expand : ∫ ω, ‖Y ω - mY‖ ^ 2 ∂P = (∫ ω, ‖Y ω‖ ^ 2 ∂P) - ‖mY‖ ^ 2 := by
    have hsub : Integrable (fun ω ↦ ‖Y ω‖ ^ 2 - 2 * ⟪Y ω, mY⟫_ℝ) P := hY_sq.sub h_in_int
    rw [show (fun ω ↦ ‖Y ω - mY‖ ^ 2) = fun ω ↦ (‖Y ω‖ ^ 2 - 2 * ⟪Y ω, mY⟫_ℝ) + ‖mY‖ ^ 2 by
        ext ω; exact norm_sub_sq_real (Y ω) mY,
      integral_add hsub (integrable_const _),
      integral_sub (f := fun ω ↦ ‖Y ω‖ ^ 2) (g := fun ω ↦ 2 * ⟪Y ω, mY⟫_ℝ) hY_sq h_in_int,
      h_in_eq, integral_const, probReal_univ, one_smul]
    ring
  have hle_sq : ∫ ω, ‖Y ω - mY‖ ^ 2 ∂P ≤ R₀ ^ 2 := by
    rw [h_expand]
    have hmono := integral_mono hY_sq (integrable_const (R₀ ^ 2)) fun ω ↦
      pow_le_pow_left₀ (norm_nonneg _) (hY_bdd ω) 2
    rw [integral_const, probReal_univ, one_smul] at hmono
    linarith [sq_nonneg ‖mY‖]
  exact (Real.sqrt_le_sqrt hle_sq).trans_eq (Real.sqrt_sq hR₀)

end RateHelpers

/-! ### 2. Convergence Rates of SAA Optimal Values (§6, `thm:convergence-optimal-values`) -/

section OptimalValueRates

/-- **Theorem 6.1 — Mean convergence rate for SAA optimal values**: for every $N > 0$ and every
deterministic reference
control $u_0 \in \mathcal{C}$,
$\mathbb{E}[|\widehat{v}_N^* - v^*|] \le
\frac{(\mathbb{E}[(T(u_0, \xi) - \mathbb{E}[T(u_0, \xi)])^2])^{1/2}}{\sqrt{N}} +
\frac{16 \sqrt{3} L_T'}{\sqrt{N}}
\left[\left(\frac{r_\psi \varrho R m^{3/2}}{\alpha}\right)^{1/2} + r_\psi\right]$. -/
theorem convergence_optimal_values
    {n m N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : MeasureTheory.Measure Ω} [IsProbabilityMeasure P]
    {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
    {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n}
    {ψ : ControlSpace m → EReal} {X₀ : Set (StateSpace n)} {Lf LF' α rψ V₀ : ℝ}
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    (hV₀ : ∀ z, ‖x₀ z‖ ≤ V₀)
    (hN : 0 < N)
    {ξ : Fin N → Ω → Ξ} {ξ_base : Ω → Ξ}
    (h_indep : ProbabilityTheory.iIndepFun ξ P)
    (h_ident : ∀ i, ProbabilityTheory.IdentDistrib (ξ i) ξ_base P P)
    {uStar : ControlSpace m}
    (huStar : IsMinOn
      (VariationalAnalysis.compositeObj (expectedReducedCost f₀ f₁ F x₀ P ξ_base) ψ)
      (VariationalAnalysis.effectiveDomain ψ) uStar)
    {uNStar : Ω → ControlSpace m}
    (huNStar : ∀ ω, IsMinOn
      (VariationalAnalysis.compositeObj (saaReducedCost f₀ f₁ F x₀ ξ ω) ψ)
      (VariationalAnalysis.effectiveDomain ψ) (uNStar ω))
    {vHatNStar : Ω → ℝ} (hvHatN_meas : Measurable vHatNStar)
    (hvHatN : ∀ ω, vHatNStar ω =
      (VariationalAnalysis.compositeObj (saaReducedCost f₀ f₁ F x₀ ξ ω) ψ (uNStar ω)).toReal)
    {u₀ : ControlSpace m}
    (hu₀ : u₀ ∈ criticalControlSet m ψ α (gradSobolevRadius Lf LF' rψ V₀))
    (h_lp₀ : MeasureTheory.MemLp (fun ω ↦ reducedCost f₀ f₁ F x₀ u₀ (ξ_base ω)) 2 P) :
    let vStar : ℝ :=
      (VariationalAnalysis.compositeObj (expectedReducedCost f₀ f₁ F x₀ P ξ_base) ψ uStar).toReal
    let R := gradSobolevRadius Lf LF' rψ V₀
    ∫ ω, |vHatNStar ω - vStar| ∂P ≤
      Real.sqrt (∫ ω, (reducedCost f₀ f₁ F x₀ u₀ (ξ_base ω) -
          expectedReducedCost f₀ f₁ F x₀ P ξ_base u₀) ^ 2 ∂P) / Real.sqrt N +
        (16 * Real.sqrt 3 * reducedCostLipschitzConst Lf LF' rψ / Real.sqrt N) *
          (Real.sqrt (rψ * MeasureTheory.sobolevIntervalCoveringConst *
            (R * ((m : ℝ) ^ ((3 : ℝ) / 2) / α))) + rψ) := by
  have hrψ := hψ.rψ_pos
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  obtain ⟨hξ_base, hV₀_nn⟩ := aemeasurable_and_initial_bound_nonneg hV₀ hN h_ident
  let R : ℝ := gradSobolevRadius Lf LF' rψ V₀
  have hR_pos : 0 < R := gradSobolevRadius_pos hR.lf_pos hR.lf'_pos hrψ.le hV₀_nn
  let C : Set (ControlSpace m) := criticalControlSet m ψ α R
  have hC_sub : C ⊆ VariationalAnalysis.effectiveDomain ψ :=
    criticalControlSet_subset_effectiveDomain hψ_prop hψ_lsc hψ_sc
  have hu₀_dom : u₀ ∈ VariationalAnalysis.effectiveDomain ψ := hC_sub hu₀
  have hint₀ : Integrable (fun ω ↦ reducedCost f₀ f₁ F x₀ 0 (ξ_base ω)) P :=
    integrable_reducedCost_zero_of_memLp_of_mem_closedBall hX hR hx₀ hξ_base hrψ
      (hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu₀_dom))
      h_lp₀
  have huStar_mem : uStar ∈ C :=
    mem_criticalControlSet_of_isMinOn hψ hψ_prop hψ_lsc hψ_sc hX hR hx₀ hξ_base hint₀ hV₀ huStar
  have huNStar_mem : ∀ ω, uNStar ω ∈ C := fun ω ↦
    mem_criticalControlSet_of_isSAAMinOn hψ hψ_prop hψ_lsc hψ_sc hX hR hV₀_nn hV₀ (huNStar ω)
  have huStar_dom : uStar ∈ VariationalAnalysis.effectiveDomain ψ := hC_sub huStar_mem
  have huNStar_dom : ∀ ω, uNStar ω ∈ VariationalAnalysis.effectiveDomain ψ :=
    fun ω ↦ hC_sub (huNStar_mem ω)
  let G : ControlSpace m → Ξ → ℝ := fun u z ↦
    reducedCost f₀ f₁ F x₀ u z - expectedReducedCost f₀ f₁ F x₀ P ξ_base u
  have hLT'_pos : 0 < reducedCostLipschitzConst Lf LF' rψ :=
    reducedCostLipschitzConst_pos hR.lf_pos hR.lf'_pos rψ
  let M : ℝ := 2 * reducedCostLipschitzConst Lf LF' rψ
  have hM : 0 ≤ M := by positivity
  have hG_lip : ∀ z : Ξ, LipschitzOnWith (Real.toNNReal M) (fun u ↦ G u z) C := by
    intro z
    refine LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_
    have hu₁_op : u₁ ∈ lInftyOpenBall m (2 * rψ) :=
      lInftyClosedBall_subset_lInftyOpenBall (by linarith)
        (hψ.mem_lInftyClosedBall
          (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp (hC_sub hu₁)))
    have hu₂_op : u₂ ∈ lInftyOpenBall m (2 * rψ) :=
      lInftyClosedBall_subset_lInftyOpenBall (by linarith)
        (hψ.mem_lInftyClosedBall
          (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp (hC_sub hu₂)))
    have h1 := abs_reducedCost_sub_le hX hR hu₁_op hu₂_op z
    have h2 := abs_expectedReducedCost_sub_le hX hR hx₀ hξ_base hint₀ hu₁_op hu₂_op
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal M hM]
    calc |G u₁ z - G u₂ z|
      _ = |(reducedCost f₀ f₁ F x₀ u₁ z - reducedCost f₀ f₁ F x₀ u₂ z) -
            (expectedReducedCost f₀ f₁ F x₀ P ξ_base u₁ -
              expectedReducedCost f₀ f₁ F x₀ P ξ_base u₂)| := by dsimp only [G]; ring_nf
      _ ≤ |reducedCost f₀ f₁ F x₀ u₁ z - reducedCost f₀ f₁ F x₀ u₂ z| +
            |expectedReducedCost f₀ f₁ F x₀ P ξ_base u₁ -
              expectedReducedCost f₀ f₁ F x₀ P ξ_base u₂| := abs_sub _ _
      _ ≤ M * ‖u₁ - u₂‖ := by dsimp only [M]; linarith
  have hG_meas : ∀ u ∈ C, StronglyMeasurable (fun z ↦ G u z) := fun u hu ↦
    ((measurable_reducedCost_effectiveDomain hψ hX hR hx₀ (hC_sub hu)).sub
      measurable_const).stronglyMeasurable
  have hG_lp₀ : MemLp (fun ω ↦ G u₀ (ξ_base ω)) 2 P := h_lp₀.sub (memLp_const _)
  have hG_int : ∀ u ∈ C, Integrable (fun ω ↦ G u (ξ_base ω)) P := fun u hu ↦
    (integrable_reducedCost_of_mem_openBall hX hR hx₀ hξ_base hint₀
      (lInftyClosedBall_subset_lInftyOpenBall (show rψ < 2 * rψ by linarith)
        (hψ.mem_lInftyClosedBall
          (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp (hC_sub hu))))).sub
      (integrable_const _)
  have hG_mean : ∀ u ∈ C, ∫ ω, G u (ξ_base ω) ∂P = 0 := fun u hu ↦ by
    have hu_op := lInftyClosedBall_subset_lInftyOpenBall (show rψ < 2 * rψ by linarith)
      (hψ.mem_lInftyClosedBall
        (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp (hC_sub hu)))
    dsimp only [G]
    rw [integral_sub (integrable_reducedCost_of_mem_openBall hX hR hx₀ hξ_base hint₀ hu_op)
      (integrable_const _), integral_const, probReal_univ, one_smul, expectedReducedCost_apply,
      sub_self]
  have hsaa_eq : ∀ u ω, ProbabilityTheory.saaHilbertAvg G ξ u ω =
      saaReducedCost f₀ f₁ F x₀ ξ ω u - expectedReducedCost f₀ f₁ F x₀ P ξ_base u := fun u ω ↦ by
    rw [ProbabilityTheory.saaHilbertAvg_apply, saaReducedCost_apply]
    dsimp only [G]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, smul_sub, smul_eq_mul, smul_eq_mul, inv_mul_cancel_left₀ hN_ne]
  let vStar : ℝ :=
    (VariationalAnalysis.compositeObj (expectedReducedCost f₀ f₁ F x₀ P ξ_base) ψ uStar).toReal
  have hpt_bound : ∀ ω, |vHatNStar ω - vStar| ≤
      ⨆ x : C, ‖ProbabilityTheory.saaHilbertAvg G ξ x.1 ω‖ := fun ω ↦ by
    have hvStar_eq : vStar = expectedReducedCost f₀ f₁ F x₀ P ξ_base uStar + (ψ uStar).toReal :=
      VariationalAnalysis.toReal_compositeObj (hψ_prop.ne_bot uStar)
        (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp huStar_dom)
    have hvHat_eq :
        vHatNStar ω = saaReducedCost f₀ f₁ F x₀ ξ ω (uNStar ω) + (ψ (uNStar ω)).toReal :=
      (hvHatN ω).trans
        (VariationalAnalysis.toReal_compositeObj (hψ_prop.ne_bot _)
          (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp (huNStar_dom ω)))
    have hF_le : vStar ≤ expectedReducedCost f₀ f₁ F x₀ P ξ_base (uNStar ω) +
        (ψ (uNStar ω)).toReal := by
      rw [← VariationalAnalysis.toReal_compositeObj (hψ_prop.ne_bot _)
        (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp (huNStar_dom ω))]
      exact EReal.toReal_le_toReal (huStar (huNStar_dom ω))
        (VariationalAnalysis.compositeObj_ne_bot_iff.mpr (hψ_prop.ne_bot uStar))
        (VariationalAnalysis.compositeObj_ne_top_iff.mpr
          (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp (huNStar_dom ω)))
    have hFHat_le : vHatNStar ω ≤ saaReducedCost f₀ f₁ F x₀ ξ ω uStar + (ψ uStar).toReal := by
      rw [hvHatN ω, ← VariationalAnalysis.toReal_compositeObj (hψ_prop.ne_bot uStar)
        (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp huStar_dom)]
      exact EReal.toReal_le_toReal (huNStar ω huStar_dom)
        (VariationalAnalysis.compositeObj_ne_bot_iff.mpr (hψ_prop.ne_bot _))
        (VariationalAnalysis.compositeObj_ne_top_iff.mpr
          (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp huStar_dom))
    have hbdd := bddAbove_norm_saaHilbertAvg_of_lipschitz hu₀ hM hN (D := 2 * rψ)
      (fun x hxC ↦ (norm_sub_le x u₀).trans (by
        have hx := norm_le_of_mem_lInftyClosedBall
          (hψ.mem_lInftyClosedBall
            (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp (hC_sub hxC)))
        have hu0 := norm_le_of_mem_lInftyClosedBall
          (hψ.mem_lInftyClosedBall
            (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu₀_dom))
        linarith)) (ξ := ξ) hG_lip ω
    have h1 : vHatNStar ω - vStar ≤ ⨆ x : C, ‖ProbabilityTheory.saaHilbertAvg G ξ x.1 ω‖ := by
      have h_le : vHatNStar ω - vStar ≤ ‖ProbabilityTheory.saaHilbertAvg G ξ uStar ω‖ := by
        rw [hsaa_eq uStar ω, Real.norm_eq_abs]
        exact (show vHatNStar ω - vStar ≤ saaReducedCost f₀ f₁ F x₀ ξ ω uStar -
          expectedReducedCost f₀ f₁ F x₀ P ξ_base uStar by linarith).trans (le_abs_self _)
      exact h_le.trans (le_ciSup hbdd ⟨uStar, huStar_mem⟩)
    have h2 : -(vHatNStar ω - vStar) ≤ ⨆ x : C, ‖ProbabilityTheory.saaHilbertAvg G ξ x.1 ω‖ := by
      have h_le : -(vHatNStar ω - vStar) ≤
          ‖ProbabilityTheory.saaHilbertAvg G ξ (uNStar ω) ω‖ := by
        rw [hsaa_eq (uNStar ω) ω, Real.norm_eq_abs]
        exact (show -(vHatNStar ω - vStar) ≤ -(saaReducedCost f₀ f₁ F x₀ ξ ω (uNStar ω) -
          expectedReducedCost f₀ f₁ F x₀ P ξ_base (uNStar ω)) by linarith).trans (neg_le_abs _)
      exact h_le.trans (le_ciSup hbdd ⟨uNStar ω, huNStar_mem ω⟩)
    exact abs_le.mpr ⟨by linarith, h1⟩
  obtain ⟨hint_sup, hchain⟩ := chaining_criticalControlSet_spec hψ hψ_prop hψ_lsc hψ_sc
    hR_pos.le hLT'_pos.le hN hu₀ h_indep h_ident hξ_base hG_lip hG_meas hG_lp₀ hG_int hG_mean
  have hint_lhs : Integrable (fun ω ↦ |vHatNStar ω - vStar|) P :=
    hint_sup.mono'
      (continuous_abs.measurable.comp (hvHatN_meas.sub measurable_const)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt_bound ω)
  have h_sq_eq : ∫ ω, ‖G u₀ (ξ_base ω)‖ ^ 2 ∂P =
      ∫ ω, (reducedCost f₀ f₁ F x₀ u₀ (ξ_base ω) -
        expectedReducedCost f₀ f₁ F x₀ P ξ_base u₀) ^ 2 ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only [G]; rw [Real.norm_eq_abs, sq_abs])
  rw [h_sq_eq] at hchain
  exact (integral_mono hint_lhs hint_sup hpt_bound).trans hchain

end OptimalValueRates

/-! ### 3. Convergence Rates for SAA Critical Points (§7, `sec:ratescritialponts`) -/

section CriticalityRates

/-- **Theorem 7.1 — Mean convergence rate for SAA critical points**: for every $N > 0$, every
strongly measurable selection
$u_N^* : \Omega \to L^2(0, 1; \mathbb{R}^m)$ of SAA critical points, and every
$u_0 \in \mathcal{C}$ (under $P$-integrability of $T(0, \xi)$),
$\mathbb{E}[\chi(u_N^*)] \le
\frac{(\mathbb{E}[\|\nabla_u T(u_0, \xi) - \mathbb{E}[\nabla_u T(u_0, \xi)]\|_{L^2}^2])^{1/2}}
{\sqrt{N}} +
\frac{16 \sqrt{3} L_{\nabla T}'}{\sqrt{N}}
\left[\left(\frac{r_\psi \varrho R m^{3/2}}{\alpha}\right)^{1/2} + r_\psi\right]$. -/
theorem convergence_criticality
    {n m N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : MeasureTheory.Measure Ω} [IsProbabilityMeasure P]
    {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
    {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n}
    {ψ : ControlSpace m → EReal} {X₀ : Set (StateSpace n)} {Lf LF' α rψ V₀ : ℝ}
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    (hV₀ : ∀ z, ‖x₀ z‖ ≤ V₀)
    (hN : 0 < N)
    {ξ : Fin N → Ω → Ξ} {ξ_base : Ω → Ξ}
    (h_indep : ProbabilityTheory.iIndepFun ξ P)
    (h_ident : ∀ i, ProbabilityTheory.IdentDistrib (ξ i) ξ_base P P)
    (hint₀ : Integrable (fun ω ↦ reducedCost f₀ f₁ F x₀ 0 (ξ_base ω)) P)
    {uNStar : Ω → ControlSpace m} (huN_meas : StronglyMeasurable uNStar)
    (huN_crit : ∀ ω, IsSAACriticalPoint f₀ f₁ F x₀ ψ α rψ ξ ω (uNStar ω))
    {u₀ : ControlSpace m}
    (hu₀ : u₀ ∈ criticalControlSet m ψ α (gradSobolevRadius Lf LF' rψ V₀)) :
    let R := gradSobolevRadius Lf LF' rψ V₀
    ∫ ω, trueCriticality f₀ f₁ F x₀ ψ α rψ P ξ_base (uNStar ω) ∂P ≤
      Real.sqrt (∫ ω, ‖reducedGradL2 f₀ f₁ F x₀ u₀ (ξ_base ω) -
          ∫ ω', reducedGradL2 f₀ f₁ F x₀ u₀ (ξ_base ω') ∂P‖ ^ 2 ∂P) / Real.sqrt N +
        (16 * Real.sqrt 3 * reducedGradLipschitzConst Lf LF' rψ / Real.sqrt N) *
          (Real.sqrt (rψ * MeasureTheory.sobolevIntervalCoveringConst *
            (R * ((m : ℝ) ^ ((3 : ℝ) / 2) / α))) + rψ) := by
  have hrψ := hψ.rψ_pos
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  obtain ⟨hξ_base, hV₀_nn⟩ := aemeasurable_and_initial_bound_nonneg hV₀ hN h_ident
  let R : ℝ := gradSobolevRadius Lf LF' rψ V₀
  have hR_pos : 0 < R := gradSobolevRadius_pos hR.lf_pos hR.lf'_pos hrψ.le hV₀_nn
  let C : Set (ControlSpace m) := criticalControlSet m ψ α R
  have hC_sub : C ⊆ VariationalAnalysis.effectiveDomain ψ :=
    criticalControlSet_subset_effectiveDomain hψ_prop hψ_lsc hψ_sc
  have huN_mem : ∀ ω, uNStar ω ∈ C := fun ω ↦
    mem_criticalControlSet_of_isSAACriticalPoint_of_pos hψ hψ_prop hψ_lsc hψ_sc hX hR hV₀ hN
      (huN_crit ω)
  let G : ControlSpace m → Ξ → ControlSpace m := fun u z ↦
    reducedGradL2 f₀ f₁ F x₀ u z - ∫ ω', reducedGradL2 f₀ f₁ F x₀ u (ξ_base ω') ∂P
  have hLgT'_pos : 0 < reducedGradLipschitzConst Lf LF' rψ :=
    reducedGradLipschitzConst_pos hR.lf_pos hR.lf'_pos rψ
  let M : ℝ := 2 * reducedGradLipschitzConst Lf LF' rψ
  have hM : 0 ≤ M := by positivity
  have hG_lip : ∀ z : Ξ, LipschitzOnWith (Real.toNNReal M) (fun u ↦ G u z) C := by
    intro z
    refine LipschitzOnWith.of_dist_le_mul fun u₁ hu₁ u₂ hu₂ ↦ ?_
    have h1 := norm_reducedGradL2_sub_le hX hR hrψ
      (hψ.mem_lInftyClosedBall
        (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp (hC_sub hu₁)))
      (hψ.mem_lInftyClosedBall
        (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp (hC_sub hu₂))) z
    have h2 := norm_expectedGradL2_sub_le hψ hX hR hx₀ hξ_base (hC_sub hu₁) (hC_sub hu₂)
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal M hM]
    calc ‖G u₁ z - G u₂ z‖
      _ = ‖(reducedGradL2 f₀ f₁ F x₀ u₁ z - reducedGradL2 f₀ f₁ F x₀ u₂ z) -
            ((∫ ω', reducedGradL2 f₀ f₁ F x₀ u₁ (ξ_base ω') ∂P) -
              (∫ ω', reducedGradL2 f₀ f₁ F x₀ u₂ (ξ_base ω') ∂P))‖ := by
          dsimp only [G]; congr 1; abel
      _ ≤ ‖reducedGradL2 f₀ f₁ F x₀ u₁ z - reducedGradL2 f₀ f₁ F x₀ u₂ z‖ +
            ‖(∫ ω', reducedGradL2 f₀ f₁ F x₀ u₁ (ξ_base ω') ∂P) -
              (∫ ω', reducedGradL2 f₀ f₁ F x₀ u₂ (ξ_base ω') ∂P)‖ := norm_sub_le _ _
      _ ≤ M * ‖u₁ - u₂‖ := by dsimp only [M]; linarith
  have hG_meas : ∀ u ∈ C, StronglyMeasurable (fun z ↦ G u z) := fun u hu ↦
    (stronglyMeasurable_reducedGradL2 hX hR hx₀
      (lInftyClosedBall_subset_lInftyOpenBall (show rψ < 2 * rψ by linarith)
        (hψ.mem_lInftyClosedBall
          (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp (hC_sub hu))))).sub
      stronglyMeasurable_const
  have hG_bdd : ∀ u ∈ C, ∀ z, ‖G u z‖ ≤ 2 * gradRadiusBase Lf LF' rψ := fun u hu z ↦ by
    have hu_dom := hC_sub hu
    have h_z := norm_reducedGradL2_le hψ hX hR hu_dom z
    have h_exp : ‖∫ ω', reducedGradL2 f₀ f₁ F x₀ u (ξ_base ω') ∂P‖ ≤
        gradRadiusBase Lf LF' rψ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hmono := integral_mono (integrable_reducedGradL2 hψ hX hR hx₀ hξ_base hu_dom).norm
        (integrable_const (gradRadiusBase Lf LF' rψ))
        (fun ω' ↦ norm_reducedGradL2_le hψ hX hR hu_dom (ξ_base ω'))
      exact hmono.trans_eq (by rw [integral_const, probReal_univ, one_smul])
    exact (norm_sub_le _ _).trans (by linarith)
  have hG_int : ∀ u ∈ C, Integrable (fun ω ↦ G u (ξ_base ω)) P := fun u hu ↦
    (integrable_reducedGradL2 hψ hX hR hx₀ hξ_base (hC_sub hu)).sub (integrable_const _)
  have hG_lp₀ : MemLp (fun ω ↦ G u₀ (ξ_base ω)) 2 P :=
    MemLp.of_bound ((hG_meas u₀ hu₀).aestronglyMeasurable.comp_aemeasurable hξ_base)
      (2 * gradRadiusBase Lf LF' rψ) (Eventually.of_forall fun ω ↦ hG_bdd u₀ hu₀ (ξ_base ω))
  have hG_mean : ∀ u ∈ C, ∫ ω, G u (ξ_base ω) ∂P = 0 := fun u hu ↦ by
    dsimp only [G]
    rw [integral_sub (integrable_reducedGradL2 hψ hX hR hx₀ hξ_base (hC_sub hu))
      (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hsaa_eq : ∀ u ω, ProbabilityTheory.saaHilbertAvg G ξ u ω =
      ((N : ℝ)⁻¹ • ∑ i : Fin N, reducedGradL2 f₀ f₁ F x₀ u (ξ i ω)) -
        ∫ ω', reducedGradL2 f₀ f₁ F x₀ u (ξ_base ω') ∂P := fun u ω ↦ by
    rw [ProbabilityTheory.saaHilbertAvg_apply]
    dsimp only [G]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_sub, ← Nat.cast_smul_eq_nsmul ℝ N, smul_smul, inv_mul_cancel₀ hN_ne, one_smul]
  have hpt_bound : ∀ ω, trueCriticality f₀ f₁ F x₀ ψ α rψ P ξ_base (uNStar ω) ≤
      ⨆ x : C, ‖ProbabilityTheory.saaHilbertAvg G ξ x.1 ω‖ := fun ω ↦ by
    have hcrit := isSAACriticalPoint_iff.mp (huN_crit ω)
    have huN_dom : uNStar ω ∈ VariationalAnalysis.effectiveDomain ψ := hcrit.1
    have hchi_le : trueCriticality f₀ f₁ F x₀ ψ α rψ P ξ_base (uNStar ω) ≤
        ‖ProbabilityTheory.saaHilbertAvg G ξ (uNStar ω) ω‖ := by
      have hsub : trueCriticality f₀ f₁ F x₀ ψ α rψ P ξ_base (uNStar ω) =
          |trueCriticality f₀ f₁ F x₀ ψ α rψ P ξ_base (uNStar ω) -
            saaCriticality f₀ f₁ F x₀ ψ α rψ ξ ω (uNStar ω)| := by
        rw [hcrit.2, sub_zero, abs_of_nonneg (trueCriticality_nonneg _ _ _ _ _ _ _ _ _ _)]
      rw [hsub, trueCriticality_apply, saaCriticality_apply,
        relGateauxGrad_expectedReducedCost_eq hψ hX hR hx₀ hξ_base hint₀ huN_dom,
        relGateauxGrad_saaReducedCost_eq hψ hX hR ξ ω huN_dom]
      refine (VariationalAnalysis.abs_compositeCriticality_sub_le
        hψ_prop hψ_lsc hψ_sc _ _ (uNStar ω)).trans ?_
      rw [norm_sub_rev, hsaa_eq (uNStar ω) ω]
    have hbdd := bddAbove_norm_saaHilbertAvg_of_lipschitz hu₀ hM hN (D := 2 * rψ)
      (fun x hxC ↦ (norm_sub_le x u₀).trans (by
        have hx := norm_le_of_mem_lInftyClosedBall
          (hψ.mem_lInftyClosedBall
            (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp (hC_sub hxC)))
        have hu0 := norm_le_of_mem_lInftyClosedBall
          (hψ.mem_lInftyClosedBall
            (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp (hC_sub hu₀)))
        linarith)) (ξ := ξ) hG_lip ω
    exact hchi_le.trans (le_ciSup hbdd ⟨uNStar ω, huN_mem ω⟩)
  obtain ⟨hint_sup, hchain⟩ := chaining_criticalControlSet_spec hψ hψ_prop hψ_lsc hψ_sc
    hR_pos.le hLgT'_pos.le hN hu₀ h_indep h_ident hξ_base hG_lip hG_meas hG_lp₀ hG_int hG_mean
  have hcont_chi : ContinuousOn (trueCriticality f₀ f₁ F x₀ ψ α rψ P ξ_base) C :=
    (continuousOn_trueCriticality hψ hψ_prop hψ_lsc hψ_sc hX hR hx₀ hξ_base hint₀).mono hC_sub
  have hmeas_chi : Measurable (fun ω ↦ trueCriticality f₀ f₁ F x₀ ψ α rψ P ξ_base (uNStar ω)) :=
    measurable_comp_of_continuousOn_of_stronglyMeasurable hcont_chi huN_meas huN_mem
  have hint_lhs : Integrable
      (fun ω ↦ trueCriticality f₀ f₁ F x₀ ψ α rψ P ξ_base (uNStar ω)) P :=
    hint_sup.mono' hmeas_chi.aestronglyMeasurable (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (trueCriticality_nonneg _ _ _ _ _ _ _ _ _ _)]
      exact hpt_bound ω)
  exact (integral_mono hint_lhs hint_sup hpt_bound).trans hchain

/-- Borel-measurable convenience form of `convergence_criticality` when `ControlSpace m` carries
a measurable space compatible with `OpensMeasurableSpace` and `uNStar` is measurable. -/
theorem convergence_criticality_of_measurable
    {n m N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {mC : MeasurableSpace (ControlSpace m)} (hOC : @OpensMeasurableSpace (ControlSpace m) _ mC)
    {P : MeasureTheory.Measure Ω} [IsProbabilityMeasure P]
    {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
    {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n}
    {ψ : ControlSpace m → EReal} {X₀ : Set (StateSpace n)} {Lf LF' α rψ V₀ : ℝ}
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    (hV₀ : ∀ z, ‖x₀ z‖ ≤ V₀)
    (hN : 0 < N)
    {ξ : Fin N → Ω → Ξ} {ξ_base : Ω → Ξ}
    (h_indep : ProbabilityTheory.iIndepFun ξ P)
    (h_ident : ∀ i, ProbabilityTheory.IdentDistrib (ξ i) ξ_base P P)
    (hint₀ : Integrable (fun ω ↦ reducedCost f₀ f₁ F x₀ 0 (ξ_base ω)) P)
    {uNStar : Ω → ControlSpace m} (huN_meas : @Measurable Ω (ControlSpace m) _ mC uNStar)
    (huN_crit : ∀ ω, IsSAACriticalPoint f₀ f₁ F x₀ ψ α rψ ξ ω (uNStar ω))
    {u₀ : ControlSpace m}
    (hu₀ : u₀ ∈ criticalControlSet m ψ α (gradSobolevRadius Lf LF' rψ V₀)) :
    let R := gradSobolevRadius Lf LF' rψ V₀
    ∫ ω, trueCriticality f₀ f₁ F x₀ ψ α rψ P ξ_base (uNStar ω) ∂P ≤
      Real.sqrt (∫ ω, ‖reducedGradL2 f₀ f₁ F x₀ u₀ (ξ_base ω) -
          ∫ ω', reducedGradL2 f₀ f₁ F x₀ u₀ (ξ_base ω') ∂P‖ ^ 2 ∂P) / Real.sqrt N +
        (16 * Real.sqrt 3 * reducedGradLipschitzConst Lf LF' rψ / Real.sqrt N) *
          (Real.sqrt (rψ * MeasureTheory.sobolevIntervalCoveringConst *
            (R * ((m : ℝ) ^ ((3 : ℝ) / 2) / α))) + rψ) := by
  let _m := mC
  let _hO := hOC
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  have : SecondCountableTopology (ControlSpace m) := Lp.SecondCountableTopology
  exact convergence_criticality hψ hψ_prop hψ_lsc hψ_sc hX hR hx₀ hV₀ hN h_indep h_ident hint₀
    huN_meas.stronglyMeasurable huN_crit hu₀

end CriticalityRates

/-! ### 4. Explicit $\alpha$-Independent Constant Rate Bounds (§1.1 Contributions (a)–(b)) -/

section AlphaExplicitRates

/-- Explicit constant `Const` depending only on the problem data `(m, Lf, LF', rψ, V₀, T₀DevL2)`
— independent of both sample size `N` and strong convexity parameter `α` — governing the
$\mathcal{O}(N^{-1/2}(1 + \alpha^{-1/2}))$ convergence rates in Section 1.1 (a)–(b). -/
noncomputable def rateConvergenceConst (m : ℕ) (Lf LF' rψ V₀ T₀DevL2 : ℝ) : ℝ :=
  let R := gradSobolevRadius Lf LF' rψ V₀
  let R₀ := gradRadiusBase Lf LF' rψ
  let LT' := reducedCostLipschitzConst Lf LF' rψ
  let LgT' := reducedGradLipschitzConst Lf LF' rψ
  let entRoot := Real.sqrt (rψ * MeasureTheory.sobolevIntervalCoveringConst *
    R * (m : ℝ) ^ ((3 : ℝ) / 2))
  let constA := T₀DevL2 + LT' * rψ + 16 * Real.sqrt 3 * LT' * (entRoot + rψ)
  let constB := R₀ + 16 * Real.sqrt 3 * LgT' * (entRoot + rψ)
  max constA constB

theorem rateConvergenceConst_def (m : ℕ) (Lf LF' rψ V₀ T₀DevL2 : ℝ) :
    rateConvergenceConst m Lf LF' rψ V₀ T₀DevL2 =
      let R := gradSobolevRadius Lf LF' rψ V₀
      let R₀ := gradRadiusBase Lf LF' rψ
      let LT' := reducedCostLipschitzConst Lf LF' rψ
      let LgT' := reducedGradLipschitzConst Lf LF' rψ
      let entRoot := Real.sqrt (rψ * MeasureTheory.sobolevIntervalCoveringConst *
        R * (m : ℝ) ^ ((3 : ℝ) / 2))
      max (T₀DevL2 + LT' * rψ + 16 * Real.sqrt 3 * LT' * (entRoot + rψ))
        (R₀ + 16 * Real.sqrt 3 * LgT' * (entRoot + rψ)) := by rfl

private lemma alpha_ent_factor_le (m : ℕ) {rψ R α : ℝ}
    (hrψ : 0 ≤ rψ) (hR : 0 ≤ R) (hα : 0 < α) :
    Real.sqrt (rψ * MeasureTheory.sobolevIntervalCoveringConst *
        (R * ((m : ℝ) ^ ((3 : ℝ) / 2) / α))) + rψ ≤
      (Real.sqrt (rψ * MeasureTheory.sobolevIntervalCoveringConst *
        R * (m : ℝ) ^ ((3 : ℝ) / 2)) + rψ) * (1 + 1 / Real.sqrt α) := by
  let A : ℝ := rψ * MeasureTheory.sobolevIntervalCoveringConst * R * (m : ℝ) ^ ((3 : ℝ) / 2)
  have hA : 0 ≤ A := by
    have hpow : 0 ≤ (m : ℝ) ^ ((3 : ℝ) / 2) := Real.rpow_nonneg (Nat.cast_nonneg m) _
    have hϱ := MeasureTheory.sobolevIntervalCoveringConst_nonneg
    dsimp only [A]
    positivity
  have hsplit : rψ * MeasureTheory.sobolevIntervalCoveringConst *
      (R * ((m : ℝ) ^ ((3 : ℝ) / 2) / α)) = A * (1 / α) := by
    dsimp only [A]; ring
  rw [hsplit, Real.sqrt_mul hA, Real.sqrt_div zero_le_one, Real.sqrt_one]
  have h1 : 0 ≤ Real.sqrt A := Real.sqrt_nonneg A
  have h2 : 0 ≤ 1 / Real.sqrt α := by positivity
  nlinarith

private lemma alpha_rate_div_sqrt_le {A B K C_ent E Const α N : ℝ}
    (hA : A ≤ B * (1 + 1 / Real.sqrt α)) (hK : 0 ≤ K)
    (hEnt : C_ent ≤ E * (1 + 1 / Real.sqrt α))
    (hConst : B + K * E ≤ Const) (hα : 0 < α) :
    A / Real.sqrt N + (K / Real.sqrt N) * C_ent ≤
      (Const / Real.sqrt N) * (1 + 1 / Real.sqrt α) := by
  have h1 : 0 ≤ 1 + 1 / Real.sqrt α := by positivity
  have hnum : A + K * C_ent ≤ Const * (1 + 1 / Real.sqrt α) := by
    calc A + K * C_ent
      _ ≤ B * (1 + 1 / Real.sqrt α) + K * (E * (1 + 1 / Real.sqrt α)) :=
          add_le_add hA (mul_le_mul_of_nonneg_left hEnt hK)
      _ = (B + K * E) * (1 + 1 / Real.sqrt α) := by ring
      _ ≤ Const * (1 + 1 / Real.sqrt α) := mul_le_mul_of_nonneg_right hConst h1
  calc A / Real.sqrt N + (K / Real.sqrt N) * C_ent
    _ = (A + K * C_ent) / Real.sqrt N := by ring
    _ ≤ (Const * (1 + 1 / Real.sqrt α)) / Real.sqrt N :=
        div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg N)
    _ = (Const / Real.sqrt N) * (1 + 1 / Real.sqrt α) := by ring

private lemma rateConvergenceConst_nonneg {Lf LF' rψ V₀ T₀DevL2 : ℝ} (m : ℕ)
    (hLf : 0 < Lf) (hLF' : 0 < LF') (hrψ : 0 ≤ rψ) (hV₀ : 0 ≤ V₀) (hT₀ : 0 ≤ T₀DevL2) :
    0 ≤ rateConvergenceConst m Lf LF' rψ V₀ T₀DevL2 := by
  have := gradSobolevRadius_pos hLf hLF' hrψ hV₀
  have := reducedCostLipschitzConst_pos hLf hLF' rψ
  have := MeasureTheory.sobolevIntervalCoveringConst_nonneg
  have h1 : 0 ≤ T₀DevL2 + reducedCostLipschitzConst Lf LF' rψ * rψ +
      16 * Real.sqrt 3 * reducedCostLipschitzConst Lf LF' rψ *
        (Real.sqrt (rψ * MeasureTheory.sobolevIntervalCoveringConst *
          gradSobolevRadius Lf LF' rψ V₀ * (m : ℝ) ^ ((3 : ℝ) / 2)) + rψ) := by positivity
  rw [rateConvergenceConst_def]
  exact h1.trans (le_max_left _ _)

/-- **Section 1.1 Contribution (a)**:
$\mathbb{E}[|\widehat{v}_N^* - v^*|] \le
\frac{\mathrm{Const}}{\sqrt{N}}(1 + \frac{1}{\sqrt{\alpha}})$
with `Const = rateConvergenceConst ...` independent of $N$ and $\alpha$. -/
theorem convergence_optimal_values_alpha_rate
    {n m N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : MeasureTheory.Measure Ω} [IsProbabilityMeasure P]
    {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
    {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n}
    {ψ : ControlSpace m → EReal} {X₀ : Set (StateSpace n)} {Lf LF' α rψ V₀ : ℝ}
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    (hV₀ : ∀ z, ‖x₀ z‖ ≤ V₀)
    (hN : 0 < N)
    {ξ : Fin N → Ω → Ξ} {ξ_base : Ω → Ξ}
    (h_indep : ProbabilityTheory.iIndepFun ξ P)
    (h_ident : ∀ i, ProbabilityTheory.IdentDistrib (ξ i) ξ_base P P)
    (h_lp_zero : MeasureTheory.MemLp (fun ω ↦ reducedCost f₀ f₁ F x₀ 0 (ξ_base ω)) 2 P)
    {uStar : ControlSpace m}
    (huStar : IsMinOn
      (VariationalAnalysis.compositeObj (expectedReducedCost f₀ f₁ F x₀ P ξ_base) ψ)
      (VariationalAnalysis.effectiveDomain ψ) uStar)
    {uNStar : Ω → ControlSpace m}
    (huNStar : ∀ ω, IsMinOn
      (VariationalAnalysis.compositeObj (saaReducedCost f₀ f₁ F x₀ ξ ω) ψ)
      (VariationalAnalysis.effectiveDomain ψ) (uNStar ω))
    {vHatNStar : Ω → ℝ} (hvHatN_meas : Measurable vHatNStar)
    (hvHatN : ∀ ω, vHatNStar ω =
      (VariationalAnalysis.compositeObj (saaReducedCost f₀ f₁ F x₀ ξ ω) ψ (uNStar ω)).toReal) :
    let vStar : ℝ :=
      (VariationalAnalysis.compositeObj (expectedReducedCost f₀ f₁ F x₀ P ξ_base) ψ uStar).toReal
    let T₀DevL2 : ℝ := Real.sqrt (∫ ω, (reducedCost f₀ f₁ F x₀ 0 (ξ_base ω) -
      expectedReducedCost f₀ f₁ F x₀ P ξ_base 0) ^ 2 ∂P)
    ∫ ω, |vHatNStar ω - vStar| ∂P ≤
      (rateConvergenceConst m Lf LF' rψ V₀ T₀DevL2 / Real.sqrt N) * (1 + 1 / Real.sqrt α) := by
  have hα := hψ_sc.alpha_pos
  have hrψ := hψ.rψ_pos
  obtain ⟨hξ_base, hV₀_nn⟩ := aemeasurable_and_initial_bound_nonneg hV₀ hN h_ident
  let R : ℝ := gradSobolevRadius Lf LF' rψ V₀
  have hR_pos : 0 < R := gradSobolevRadius_pos hR.lf_pos hR.lf'_pos hrψ.le hV₀_nn
  obtain ⟨u₀, hu₀⟩ := nonempty_criticalControlSet (m := m) (ψ := ψ) (α := α) hR_pos.le
  have hu₀_dom : u₀ ∈ VariationalAnalysis.effectiveDomain ψ :=
    criticalControlSet_subset_effectiveDomain hψ_prop hψ_lsc hψ_sc hu₀
  have hu₀_cl : u₀ ∈ lInftyClosedBall m rψ :=
    hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu₀_dom)
  have hu₀_op : u₀ ∈ lInftyOpenBall m (2 * rψ) :=
    lInftyClosedBall_subset_lInftyOpenBall (by linarith) hu₀_cl
  have h0_op := zero_mem_lInftyOpenBall (m := m) (by positivity : 0 < 2 * rψ)
  have hLT'_pos : 0 < reducedCostLipschitzConst Lf LF' rψ :=
    reducedCostLipschitzConst_pos hR.lf_pos hR.lf'_pos rψ
  have h_diff_bdd : ∀ ω, |reducedCost f₀ f₁ F x₀ u₀ (ξ_base ω) -
      reducedCost f₀ f₁ F x₀ 0 (ξ_base ω)| ≤ reducedCostLipschitzConst Lf LF' rψ * rψ := fun ω ↦
    (abs_reducedCost_sub_le hX hR hu₀_op h0_op (ξ_base ω)).trans
      (mul_le_mul_of_nonneg_left
        (by simpa only [sub_zero] using norm_le_of_mem_lInftyClosedBall hu₀_cl) hLT'_pos.le)
  have h_lp_u₀ : MemLp (fun ω ↦ reducedCost f₀ f₁ F x₀ u₀ (ξ_base ω)) 2 P := by
    have hdiff_lp : MemLp (fun ω ↦ reducedCost f₀ f₁ F x₀ u₀ (ξ_base ω) -
        reducedCost f₀ f₁ F x₀ 0 (ξ_base ω)) 2 P :=
      MemLp.of_bound
        (((measurable_reducedCost hX hR hx₀ hu₀_op).sub
          (measurable_reducedCost hX hR hx₀ h0_op)).aestronglyMeasurable.comp_aemeasurable
          hξ_base)
        (reducedCostLipschitzConst Lf LF' rψ * rψ) (Eventually.of_forall h_diff_bdd)
    exact MemLp.ae_eq (Eventually.of_forall fun ω ↦ by simp only [Pi.add_apply]; ring)
      (h_lp_zero.add hdiff_lp)
  have hmain := convergence_optimal_values hψ hψ_prop hψ_lsc hψ_sc hX hR hx₀ hV₀ hN
    h_indep h_ident huStar huNStar hvHatN_meas hvHatN hu₀ h_lp_u₀
  have h_dev := real_sqrt_integral_sub_sq_le_add h_lp_u₀ h_lp_zero
    (mul_nonneg hLT'_pos.le hrψ.le) h_diff_bdd
  have h1_le : (1 : ℝ) ≤ 1 + 1 / Real.sqrt α := by
    linarith [show (0 : ℝ) < 1 / Real.sqrt α by positivity]
  let T₀DevL2 : ℝ := Real.sqrt (∫ ω, (reducedCost f₀ f₁ F x₀ 0 (ξ_base ω) -
    expectedReducedCost f₀ f₁ F x₀ P ξ_base 0) ^ 2 ∂P)
  have h_dev' : Real.sqrt (∫ ω, (reducedCost f₀ f₁ F x₀ u₀ (ξ_base ω) -
      expectedReducedCost f₀ f₁ F x₀ P ξ_base u₀) ^ 2 ∂P) ≤
      T₀DevL2 + reducedCostLipschitzConst Lf LF' rψ * rψ := by
    dsimp only [T₀DevL2]
    rw [expectedReducedCost_apply, expectedReducedCost_apply]
    exact h_dev
  refine hmain.trans (alpha_rate_div_sqrt_le
    (h_dev'.trans (le_mul_of_one_le_right (by positivity) h1_le)) (by positivity)
    (alpha_ent_factor_le m hrψ.le hR_pos.le hα) ?_ hα)
  rw [rateConvergenceConst_def]
  exact le_max_left _ _

/-- **Section 1.1 Contribution (b)**:
$\mathbb{E}[\chi(u_N^*)] \le \frac{\mathrm{Const}}{\sqrt{N}}(1 + \frac{1}{\sqrt{\alpha}})$
with the **same** constant `Const = rateConvergenceConst ...` as in Contribution (a), independent
of $N$ and $\alpha$. -/
theorem convergence_criticality_alpha_rate
    {n m N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : MeasureTheory.Measure Ω} [IsProbabilityMeasure P]
    {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
    {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n}
    {ψ : ControlSpace m → EReal} {X₀ : Set (StateSpace n)} {Lf LF' α rψ V₀ : ℝ}
    (hψ : IsBoundedControlRegularizer ψ rψ)
    (hψ_prop : VariationalAnalysis.IsProperPotential ψ)
    (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_sc : VariationalAnalysis.IsStronglyConvexPotential ψ α)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    (hV₀ : ∀ z, ‖x₀ z‖ ≤ V₀)
    (hN : 0 < N)
    {ξ : Fin N → Ω → Ξ} {ξ_base : Ω → Ξ}
    (h_indep : ProbabilityTheory.iIndepFun ξ P)
    (h_ident : ∀ i, ProbabilityTheory.IdentDistrib (ξ i) ξ_base P P)
    (h_lp_zero : MeasureTheory.MemLp (fun ω ↦ reducedCost f₀ f₁ F x₀ 0 (ξ_base ω)) 2 P)
    {uNStar : Ω → ControlSpace m} (huN_meas : StronglyMeasurable uNStar)
    (huN_crit : ∀ ω, IsSAACriticalPoint f₀ f₁ F x₀ ψ α rψ ξ ω (uNStar ω)) :
    let T₀DevL2 : ℝ := Real.sqrt (∫ ω, (reducedCost f₀ f₁ F x₀ 0 (ξ_base ω) -
      expectedReducedCost f₀ f₁ F x₀ P ξ_base 0) ^ 2 ∂P)
    ∫ ω, trueCriticality f₀ f₁ F x₀ ψ α rψ P ξ_base (uNStar ω) ∂P ≤
      (rateConvergenceConst m Lf LF' rψ V₀ T₀DevL2 / Real.sqrt N) * (1 + 1 / Real.sqrt α) := by
  have hα := hψ_sc.alpha_pos
  have hrψ := hψ.rψ_pos
  obtain ⟨hξ_base, hV₀_nn⟩ := aemeasurable_and_initial_bound_nonneg hV₀ hN h_ident
  let R : ℝ := gradSobolevRadius Lf LF' rψ V₀
  have hR_pos : 0 < R := gradSobolevRadius_pos hR.lf_pos hR.lf'_pos hrψ.le hV₀_nn
  obtain ⟨u₀, hu₀⟩ := nonempty_criticalControlSet (m := m) (ψ := ψ) (α := α) hR_pos.le
  have hu₀_dom : u₀ ∈ VariationalAnalysis.effectiveDomain ψ :=
    criticalControlSet_subset_effectiveDomain hψ_prop hψ_lsc hψ_sc hu₀
  have hmain := convergence_criticality hψ hψ_prop hψ_lsc hψ_sc hX hR hx₀ hV₀ hN h_indep h_ident
    (h_lp_zero.integrable one_le_two) huN_meas huN_crit hu₀
  have hR₀_pos : 0 < gradRadiusBase Lf LF' rψ := gradRadiusBase_pos hR.lf_pos hR.lf'_pos rψ
  have hu₀_op : u₀ ∈ lInftyOpenBall m (2 * rψ) :=
    lInftyClosedBall_subset_lInftyOpenBall (by linarith)
      (hψ.mem_lInftyClosedBall (VariationalAnalysis.mem_effectiveDomain_iff_ne_top.mp hu₀_dom))
  have h_gdev : Real.sqrt (∫ ω, ‖reducedGradL2 f₀ f₁ F x₀ u₀ (ξ_base ω) -
        ∫ ω', reducedGradL2 f₀ f₁ F x₀ u₀ (ξ_base ω') ∂P‖ ^ 2 ∂P) ≤
      gradRadiusBase Lf LF' rψ :=
    hilbert_sqrt_integral_sub_sq_le hR₀_pos.le
      ((stronglyMeasurable_reducedGradL2 hX hR hx₀ hu₀_op).aestronglyMeasurable.comp_aemeasurable
        hξ_base)
      (fun ω ↦ norm_reducedGradL2_le hψ hX hR hu₀_dom (ξ_base ω))
  have h1_le : (1 : ℝ) ≤ 1 + 1 / Real.sqrt α := by
    linarith [show (0 : ℝ) < 1 / Real.sqrt α by positivity]
  have hLgT'_pos := reducedGradLipschitzConst_pos hR.lf_pos hR.lf'_pos rψ
  refine hmain.trans (alpha_rate_div_sqrt_le
    (h_gdev.trans (le_mul_of_one_le_right hR₀_pos.le h1_le)) (by positivity)
    (alpha_ent_factor_le m hrψ.le hR_pos.le hα) ?_ hα)
  rw [rateConvergenceConst_def]
  exact le_max_right _ _

/-- **Joint Uniform $\alpha$- and $N$-Independent Constant Statement (Contributions (a) & (b))**:
for fixed dynamical/cost data `(f₀, f₁, F, x₀, X₀, Lf, LF', rψ, P, ξ_base)`, there exists a
single constant `Const ≥ 0` independent of `N`, `α`, `ψ`, and the i.i.d. sample realizations
such that both
$\mathbb{E}[|\widehat{v}_N^* - v^*|] \le \frac{\mathrm{Const}}{\sqrt{N}}(1 + \alpha^{-1/2})$ and
$\mathbb{E}[\chi(u_N^*)] \le \frac{\mathrm{Const}}{\sqrt{N}}(1 + \alpha^{-1/2})$ hold uniformly
over all $N > 0$, $\alpha > 0$, regularizers $\psi$ satisfying the standing assumptions,
global minimizers, and SAA critical points. -/
theorem exists_uniform_convergence_rates_alpha_indep
    {n m : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : MeasureTheory.Measure Ω} [IsProbabilityMeasure P]
    {f₀ : StateSpace n → Ξ → StateSpace n} {f₁ : StateSpace n → Ξ → ControlMatrix n m}
    {F : StateSpace n → Ξ → ℝ} {x₀ : Ξ → StateSpace n}
    {X₀ : Set (StateSpace n)} {Lf LF' rψ : ℝ}
    (hrψ : 0 < rψ)
    (hX : HasInvariantCompactTube f₀ f₁ x₀ rψ X₀)
    (hR : HasDynamicalCostRegularity f₀ f₁ F X₀ Lf LF') (hx₀ : Measurable x₀)
    {ξ_base : Ω → Ξ}
    (h_lp_zero : MeasureTheory.MemLp (fun ω ↦ reducedCost f₀ f₁ F x₀ 0 (ξ_base ω)) 2 P) :
    ∃ Const : ℝ, 0 ≤ Const ∧
      ∀ (N : ℕ), 0 < N → ∀ (α : ℝ) (ψ : ControlSpace m → EReal),
        IsBoundedControlRegularizer ψ rψ →
        VariationalAnalysis.IsProperPotential ψ →
        LowerSemicontinuous ψ →
        VariationalAnalysis.IsStronglyConvexPotential ψ α →
        ∀ (ξ : Fin N → Ω → Ξ),
          ProbabilityTheory.iIndepFun ξ P →
          (∀ i, ProbabilityTheory.IdentDistrib (ξ i) ξ_base P P) →
          (∀ (uStar : ControlSpace m),
            IsMinOn
              (VariationalAnalysis.compositeObj (expectedReducedCost f₀ f₁ F x₀ P ξ_base) ψ)
              (VariationalAnalysis.effectiveDomain ψ) uStar →
            ∀ (uNStar : Ω → ControlSpace m),
              (∀ ω, IsMinOn
                (VariationalAnalysis.compositeObj (saaReducedCost f₀ f₁ F x₀ ξ ω) ψ)
                (VariationalAnalysis.effectiveDomain ψ) (uNStar ω)) →
              ∀ (vHatNStar : Ω → ℝ), Measurable vHatNStar →
                (∀ ω, vHatNStar ω =
                  (VariationalAnalysis.compositeObj
                    (saaReducedCost f₀ f₁ F x₀ ξ ω) ψ (uNStar ω)).toReal) →
                ∫ ω, |vHatNStar ω - (VariationalAnalysis.compositeObj
                    (expectedReducedCost f₀ f₁ F x₀ P ξ_base) ψ uStar).toReal| ∂P ≤
                  (Const / Real.sqrt N) * (1 + 1 / Real.sqrt α)) ∧
          (∀ (uNStar : Ω → ControlSpace m), StronglyMeasurable uNStar →
            (∀ ω, IsSAACriticalPoint f₀ f₁ F x₀ ψ α rψ ξ ω (uNStar ω)) →
            ∫ ω, trueCriticality f₀ f₁ F x₀ ψ α rψ P ξ_base (uNStar ω) ∂P ≤
              (Const / Real.sqrt N) * (1 + 1 / Real.sqrt α)) := by
  obtain ⟨V₀, hV₀_pos, hV₀⟩ := hX.exists_initial_bound hrψ
  let T₀DevL2 : ℝ := Real.sqrt (∫ ω, (reducedCost f₀ f₁ F x₀ 0 (ξ_base ω) -
    expectedReducedCost f₀ f₁ F x₀ P ξ_base 0) ^ 2 ∂P)
  refine ⟨rateConvergenceConst m Lf LF' rψ V₀ T₀DevL2,
    rateConvergenceConst_nonneg m hR.lf_pos hR.lf'_pos hrψ.le hV₀_pos.le (Real.sqrt_nonneg _),
    fun N hN α ψ hψ hψ_prop hψ_lsc hψ_sc ξ h_indep h_ident ↦ ⟨?_, ?_⟩⟩
  · intro uStar huStar uNStar huNStar vHatNStar hvHatN_meas hvHatN
    exact convergence_optimal_values_alpha_rate hψ hψ_prop hψ_lsc hψ_sc hX hR hx₀ hV₀ hN
      h_indep h_ident h_lp_zero huStar huNStar hvHatN_meas hvHatN
  · intro uNStar huN_meas huN_crit
    exact convergence_criticality_alpha_rate hψ hψ_prop hψ_lsc hψ_sc hX hR
      hx₀ hV₀ hN h_indep h_ident h_lp_zero huN_meas huN_crit

end AlphaExplicitRates

end Papers.arxiv_2407_18182
