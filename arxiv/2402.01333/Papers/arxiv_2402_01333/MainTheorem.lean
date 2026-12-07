module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Athreya, Frank den Hollander, Adrian
   Röllin, "The Moran model with random resampling rates", arXiv:2402.01333 (v2),
   https://arxiv.org/abs/2402.01333, DOI: https://doi.org/10.1214/25-aap2159. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_01333.SubprobBridge
public import Papers.arxiv_2402_01333.TailExamples
public import Papers.arxiv_2402_01333.TermFourCoupling

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.InfinitePi

/-!
# Main Theorem: Meyer–Zheng Convergence to the Fisher–Wright Diffusion

This module completes the main convergence theorem of *The Moran model with random resampling
rates* (`arXiv:2402.01333v2`) under standard Lean axioms:

1. **Four-term triangle inequality `(3.12)`, combined `ℓ²` convergence on compacts in `(0, ∞)`, and
   Lemma 3.1**:
   `norm_configCoordLp_sub_smul_rateWeightLp_le`, `ae_tendstoUniformlyOn_lp2_driftAligned`, and
   `lemma_3_1` combining Terms 1–3 with the Skorokhod coupling `(S_tilde_N, S_tilde)` from
   `TermFourCoupling`.
2. **Theorem 1.2**:
   * `TendstoMeyerZhengFisherWright`: Meyer–Zheng weak convergence of `moranSubprobProcess` and
     `moranMeasureProcess` to `t ↦ limitingSubprobOfScalar μ r (S t)` for the Fisher–Wright
     diffusion `S` with diffusion constant `D = diffusionConst μ r`.
   * `theorem_1_2_random_init`: quenched Meyer–Zheng weak convergence for general random initial
     Moran laws `μ₀` converging weakly to `ν : SubprobMeasure`, with
     `(ν.1 : Measure ℝ) ≤ rateLaw μ r` and effective initial value
     `S(0) = effectiveInitMass μ r ν.1 = D ∫_{(0, ∞)} x⁻¹ dν(x)`.
   * `theorem_1_2_general`: deterministic initial configurations `σ₀ : ∀ N, MoranConfig N` with
     `configSubprob N R (σ₀ N) → ν`.
   * `theorem_1_2`: verbatim on-manifold Theorem 1.2 for `ν = s₀ • rateLawFiniteMeasure μ r`
     (`s₀ ∈ [0, 1]`), where `S(0) = s₀ = (ν.1 : Measure ℝ).real (Set.Ioi 0)`.
3. **Tail criteria recalls and joint non-vacuity witness**:
   `corollary_2_2_a`, `corollary_2_2_b_repaired`, `example_2_3_I`, `example_2_3_II`, and the
   unconditional witness `theorem_1_2_joint_nonvacuity`.

## Source correspondence

`main.tex`:
* Section 1.3: `TendstoMeyerZhengFisherWright`,
  `theorem_1_2_random_init`, `theorem_1_2_general`, `theorem_1_2`.
* Section 2.3 (`\label{momcond}`, Example 2.3): `corollary_2_2_a`, `corollary_2_2_b_repaired`,
  `example_2_3_I`, `example_2_3_II`.
* Section 3.1:
  `norm_configCoordLp_sub_smul_rateWeightLp_le`, `ae_tendstoUniformlyOn_lp2_driftAligned`,
  `lemma_3_1`.

## Formalization notes

See `Papers/arxiv_2402_01333/README.md` (`## Formalization Notes`) for off-manifold `S(0)`
(resolved via `effectiveInitMass μ r ν.1`), the Itô SDE normalization, and the exponent in
Corollary 2.2(b).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_01333

open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace BoundedContinuousFunction
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-! ### 1. Four-term triangle inequality (3.12), combined `ℓ²` limit, and Lemma 3.1 -/

section TriangleAndLemmaThreeOne

/-- **Four-term `ℓ²(ℕ)` triangle inequality `(3.12)`**: decomposes
`‖Y^N(σ) - s μ‖₂` into Lyapunov contraction (Term 1), projection alignment (Term 2), empirical
weight convergence (Term 3), and scalar drift-aligned coupling error (Term 4). -/
theorem norm_configCoordLp_sub_smul_rateWeightLp_le (μ : PMF ℕ) {r : ℕ → ℝ}
    (hr_inj : Function.Injective r) (N : ℕ) (R : ℕ → ℝ) (σ : MoranConfig N) (s : ℝ) :
    ‖configCoordLp hr_inj N R σ - s • rateWeightLp μ‖ ≤
      ‖configCoordLp hr_inj N R σ -
          totalMass r N R (configCoord r N R σ) • empWeightLp hr_inj N R‖ +
        ‖totalMass r N R (configCoord r N R σ) • empWeightLp hr_inj N R -
          driftAlignedScalar r N R (configCoord r N R σ) • empWeightLp hr_inj N R‖ +
        ‖driftAlignedScalar r N R (configCoord r N R σ) • empWeightLp hr_inj N R -
          driftAlignedScalar r N R (configCoord r N R σ) • rateWeightLp μ‖ +
        ‖driftAlignedScalar r N R (configCoord r N R σ) • rateWeightLp μ -
          s • rateWeightLp μ‖ := by
  set y0 := configCoordLp hr_inj N R σ
  set y1 := totalMass r N R (configCoord r N R σ) • empWeightLp hr_inj N R
  set y2 := driftAlignedScalar r N R (configCoord r N R σ) • empWeightLp hr_inj N R
  set y3 := driftAlignedScalar r N R (configCoord r N R σ) • rateWeightLp μ
  set y4 := s • rateWeightLp μ
  have h12 : ‖y0 - y2‖ ≤ ‖y0 - y1‖ + ‖y1 - y2‖ := norm_sub_le_norm_sub_add_norm_sub y0 y1 y2
  have h13 : ‖y0 - y3‖ ≤ ‖y0 - y2‖ + ‖y2 - y3‖ := norm_sub_le_norm_sub_add_norm_sub y0 y2 y3
  have h14 : ‖y0 - y4‖ ≤ ‖y0 - y3‖ + ‖y3 - y4‖ := norm_sub_le_norm_sub_add_norm_sub y0 y3 y4
  linarith

/-- **Combined `ℓ²(ℕ)` convergence to the drift-aligned manifold on compacts in `(0, ∞)`**:
under `AssumptionOne μ r`, almost surely in `R` (`disorderLaw μ r`), for any initial Moran laws
`μ₀` and any compact `K ⊆ (0, ∞)`, `𝔼[‖Y^N(t) - Š^N(t) μ‖₂] → 0` uniformly for `t ∈ K`. -/
theorem ae_tendstoUniformlyOn_lp2_driftAligned {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r,
      ∀ (μ₀ : ∀ N, Measure (MoranConfig N)) [∀ N, IsProbabilityMeasure (μ₀ N)]
        {K : Set ℝ≥0}, IsCompact K → K ⊆ Set.Ioi (0 : ℝ≥0) →
        TendstoUniformlyOn
          (fun N t ↦ ∫ ω, ‖configCoordLp h.injective N R (moranPath N t ω) -
            (driftAlignedProcessIcc r N R t ω : ℝ) • rateWeightLp μ‖ ∂(moranLaw N R (μ₀ N)))
          (fun _ ↦ 0) atTop K := by
  have hr_pos := h.pos
  have hr_inj := h.injective
  filter_upwards [ae_mem_range_disorderLaw μ r, ae_tendstoUniformlyOn_term1 h,
    ae_tendstoUniformlyOn_term2 h, ae_tendstoUniformlyOn_term3 h]
    with R hR_range ht1 ht2 ht3 μ₀ _ K hK hK_pos
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp (ht1 μ₀ hK hK_pos)) (ε / 3) (by positivity))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp (ht2 μ₀ hK hK_pos)) (ε / 3) (by positivity))
  obtain ⟨N₃, hN₃⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp (ht3 μ₀ K)) (ε / 3) (by positivity))
  refine eventually_atTop.mpr ⟨max 1 (max N₁ (max N₂ N₃)), fun N hN t htK ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hR_N : ∀ i < N, R i ∈ Set.range r := fun i _ ↦ hR_range i
  have hR_nn : ∀ i < N, 0 ≤ R i := fun i _ ↦ let ⟨k, hk⟩ := hR_range i; hk ▸ (hr_pos k).le
  have _ : IsProbabilityMeasure (moranLaw N R (μ₀ N)) :=
    @isProbabilityMeasure_moranLaw N R hR_nn (μ₀ N) _
  set P := moranLaw N R (μ₀ N)
  have hint₀ : Integrable (fun ω ↦ ‖configCoordLp hr_inj N R (moranPath N t ω) -
      (driftAlignedProcessIcc r N R t ω : ℝ) • rateWeightLp μ‖) P := by
    simpa only [driftAlignedProcessIcc_def, moranCoordProcess_def] using
      integrable_comp_moranPath hR_nn (μ₀ N) (fun σ ↦ ‖configCoordLp hr_inj N R σ -
        (driftAlignedScalarIcc r N R (configCoord r N R σ) : ℝ) • rateWeightLp μ‖) t
  have hint₁ : Integrable (fun ω ↦ ‖configCoordLp hr_inj N R (moranPath N t ω) -
      totalMassProcess r N R t ω • empWeightLp hr_inj N R‖) P := by
    simpa only [totalMassProcess_def, moranCoordProcess_def] using
      integrable_comp_moranPath hR_nn (μ₀ N) (fun σ ↦ ‖configCoordLp hr_inj N R σ -
        totalMass r N R (configCoord r N R σ) • empWeightLp hr_inj N R‖) t
  have hint₂ : Integrable (fun ω ↦ ‖totalMassProcess r N R t ω • empWeightLp hr_inj N R -
      driftAlignedProcess r N R t ω • empWeightLp hr_inj N R‖) P := by
    simpa only [totalMassProcess_def, driftAlignedProcess_def, moranCoordProcess_def] using
      integrable_comp_moranPath hR_nn (μ₀ N) (fun σ ↦
        ‖totalMass r N R (configCoord r N R σ) • empWeightLp hr_inj N R -
          driftAlignedScalar r N R (configCoord r N R σ) • empWeightLp hr_inj N R‖) t
  have hint₃ : Integrable (fun ω ↦ ‖driftAlignedProcess r N R t ω • empWeightLp hr_inj N R -
      driftAlignedProcess r N R t ω • rateWeightLp μ‖) P := by
    simpa only [driftAlignedProcess_def, moranCoordProcess_def] using
      integrable_comp_moranPath hR_nn (μ₀ N) (fun σ ↦
        ‖driftAlignedScalar r N R (configCoord r N R σ) • empWeightLp hr_inj N R -
          driftAlignedScalar r N R (configCoord r N R σ) • rateWeightLp μ‖) t
  have hpt (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)) :
      ‖configCoordLp hr_inj N R (moranPath N t ω) -
          (driftAlignedProcessIcc r N R t ω : ℝ) • rateWeightLp μ‖ ≤
        (‖configCoordLp hr_inj N R (moranPath N t ω) -
            totalMassProcess r N R t ω • empWeightLp hr_inj N R‖ +
          ‖totalMassProcess r N R t ω • empWeightLp hr_inj N R -
            driftAlignedProcess r N R t ω • empWeightLp hr_inj N R‖) +
          ‖driftAlignedProcess r N R t ω • empWeightLp hr_inj N R -
            driftAlignedProcess r N R t ω • rateWeightLp μ‖ := by
    have hcoe : (driftAlignedProcessIcc r N R t ω : ℝ) = driftAlignedProcess r N R t ω := by
      rw [driftAlignedProcessIcc_def, driftAlignedProcess_def]
      exact coe_driftAlignedScalarIcc_of_inStateBox hr_pos hr_inj hN1 hR_N
        (inStateBox_moranCoordProcess r N R t ω)
    rw [hcoe]
    have htri := norm_configCoordLp_sub_smul_rateWeightLp_le μ hr_inj N R (moranPath N t ω)
      (driftAlignedProcess r N R t ω)
    simp only [← totalMassProcess_def, ← driftAlignedProcess_def, ← moranCoordProcess_def,
      sub_self, norm_zero, add_zero] at htri
    exact htri
  have hint_le := (integral_mono hint₀ ((hint₁.add hint₂).add hint₃) hpt).trans_eq
    ((integral_add (hint₁.add hint₂) hint₃).trans (congrArg (· + _) (integral_add hint₁ hint₂)))
  have h1 := hN₁ N (by omega) t htK
  have h2 := hN₂ N (by omega) t htK
  have h3 := hN₃ N (by omega) t htK
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    at h1 h2 h3 ⊢
  linarith

/-- **Lemma 3.1**: under `AssumptionOne μ r`, almost surely in `R`
(`disorderLaw μ r`), for any initial Moran laws `μ₀` and `ν_init : ProbabilityMeasure unitInterval`
such that `Š^N(0) → ν_init` weakly, there exists a Skorokhod coupling `(S_tilde_N, S_tilde)` on
`(unitInterval, volume)` with exact path laws such that all four terms in the triangle inequality
`(3.12)` vanish in expectation uniformly on every compact subset `K ⊆ (0, ∞)`. -/
theorem lemma_3_1 {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r,
      ∀ (μ₀ : ∀ N, Measure (MoranConfig N)) [∀ N, IsProbabilityMeasure (μ₀ N)]
        (ν_init : ProbabilityMeasure unitInterval),
        (∀ f : C(unitInterval, ℝ),
          Tendsto (fun N ↦ ∫ ω, f (driftAlignedProcessIcc r N R 0 ω) ∂(moranLaw N R (μ₀ N)))
            atTop (𝓝 (∫ s, f s ∂(ν_init : Measure unitInterval)))) →
        ∃ (S_tilde_N : ℕ → ℝ≥0 → unitInterval → unitInterval)
          (S_tilde : ℝ≥0 → unitInterval → unitInterval),
          (∀ N, Measurable (Function.uncurry (S_tilde_N N))) ∧
          Measurable (Function.uncurry S_tilde) ∧
          (∀ u, Continuous (fun t ↦ S_tilde t u)) ∧
          (∀ N, (volume : Measure unitInterval).map (fun u t ↦ S_tilde_N N t u) =
            (moranLaw N R (μ₀ N)).map (fun ω t ↦ driftAlignedProcessIcc r N R t ω)) ∧
          (volume : Measure unitInterval).map (fun u t ↦ S_tilde t u) =
            (fwPathLaw (diffusionConst_pos h).le ν_init).map
              (fun ω t ↦ fwProcess (diffusionConst_pos h).le ν_init t ω) ∧
          ∀ {K : Set ℝ≥0}, IsCompact K → K ⊆ Set.Ioi (0 : ℝ≥0) →
            TendstoUniformlyOn (fun N t ↦ ∫ ω, ‖configCoordLp h.injective N R (moranPath N t ω) -
              totalMassProcess r N R t ω • empWeightLp h.injective N R‖ ∂(moranLaw N R (μ₀ N)))
              (fun _ ↦ 0) atTop K ∧
            TendstoUniformlyOn (fun N t ↦ ∫ ω,
              ‖totalMassProcess r N R t ω • empWeightLp h.injective N R -
                driftAlignedProcess r N R t ω • empWeightLp h.injective N R‖
              ∂(moranLaw N R (μ₀ N))) (fun _ ↦ 0) atTop K ∧
            TendstoUniformlyOn (fun N t ↦ ∫ ω,
              ‖driftAlignedProcess r N R t ω • empWeightLp h.injective N R -
                driftAlignedProcess r N R t ω • rateWeightLp μ‖ ∂(moranLaw N R (μ₀ N)))
              (fun _ ↦ 0) atTop K ∧
            TendstoUniformlyOn (fun N t ↦ ∫ u : unitInterval,
              ‖(S_tilde_N N t u : ℝ) • rateWeightLp μ - (S_tilde t u : ℝ) • rateWeightLp μ‖)
              (fun _ ↦ 0) atTop K := by
  filter_upwards [ae_tendstoUniformlyOn_term1 h, ae_tendstoUniformlyOn_term2 h,
    ae_tendstoUniformlyOn_term3 h, ae_exists_coupling_tendstoUniformlyOn_term4 h]
    with R ht1 ht2 ht3 ht4 μ₀ _ ν_init hinit
  obtain ⟨S_tilde_N, S_tilde, h1, h2, h3, h4, h5, _, hK4⟩ := ht4 μ₀ ν_init hinit
  exact ⟨S_tilde_N, S_tilde, h1, h2, h3, h4, h5, fun hK hK_pos ↦
    ⟨ht1 μ₀ hK hK_pos, ht2 μ₀ hK hK_pos, ht3 μ₀ _, (hK4 hK).2.2⟩⟩

end TriangleAndLemmaThreeOne

/-! ### 2. Main quenched Meyer–Zheng convergence theorems (Theorem 1.2) -/

section MainConvergenceTheorems

/-- Quenched Meyer–Zheng weak convergence of `moranSubprobProcess` (in `SubprobMeasure`) and
`moranMeasureProcess` (in `FiniteMeasure ℝ`) to `t ↦ limitingSubprobOfScalar μ r (S t)`, where
`S` is the Fisher–Wright diffusion with diffusion constant `D = diffusionConst μ r` started at
`s₀ : unitInterval`. -/
abbrev TendstoMeyerZhengFisherWright (μ : PMF ℕ) (r : ℕ → ℝ) (h : AssumptionOne μ r)
    (R : ℕ → ℝ) (P_N : ∀ N, Measure ((ℕ → ℝ≥0) × (ℕ → MoranConfig N)))
    [∀ N, IsProbabilityMeasure (P_N N)] (s₀ : unitInterval) : Prop :=
  TendstoInDistribution
    (fun N ω ↦ pseudopath (moranSubprobProcess N R · ω)
      ((measurable_moranSubprobProcess N R).comp
        (measurable_id.prodMk measurable_const)).aemeasurable)
    atTop
    (fun ω' ↦ pseudopath
      (fun t ↦ limitingSubprobOfScalar μ r
        (fwProcess (diffusionConst_pos h).le (diracProba s₀) t ω'))
      (((continuous_limitingSubprobOfScalar μ r).measurable.comp
        (measurable_fwProcess (diffusionConst_pos h).le (diracProba s₀))).comp
        (measurable_id.prodMk measurable_const)).aemeasurable)
    P_N (fwPathLaw (diffusionConst_pos h).le (diracProba s₀)) ∧
  TendstoInDistribution
    (fun N ω ↦ pseudopath (moranMeasureProcess N R · ω)
      ((measurable_moranMeasureProcess N R).comp
        (measurable_id.prodMk measurable_const)).aemeasurable)
    atTop
    (fun ω' ↦ pseudopath
      (fun t ↦ (limitingSubprobOfScalar μ r
        (fwProcess (diffusionConst_pos h).le (diracProba s₀) t ω') : FiniteMeasure ℝ))
      ((continuous_subprobMeasure_val.measurable.comp
        ((continuous_limitingSubprobOfScalar μ r).measurable.comp
          (measurable_fwProcess (diffusionConst_pos h).le (diracProba s₀)))).comp
        (measurable_id.prodMk measurable_const)).aemeasurable)
    P_N (fwPathLaw (diffusionConst_pos h).le (diracProba s₀))

private lemma tendstoInDistribution_congr_measure {ι Ω' E : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {l : Filter ι} {X : ∀ i, Ω i → E} {Z : Ω' → E}
    {μ₁ μ₂ : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (μ₁ i)]
    [∀ i, IsProbabilityMeasure (μ₂ i)] {ν : Measure Ω'} [IsProbabilityMeasure ν]
    (hμ : ∀ i, μ₁ i = μ₂ i) (h : TendstoInDistribution X l Z μ₁ ν) :
    TendstoInDistribution X l Z μ₂ ν := by
  have heq : μ₁ = μ₂ := funext hμ; subst heq; exact h

/-- **Quenched Meyer–Zheng convergence for general random initial laws**: under `AssumptionOne μ
r`, almost surely in `R`, whenever
`moranMeasureProcess N R 0` converges weakly in distribution to `ν : SubprobMeasure`, we have
`(ν.1 : Measure ℝ) ≤ rateLaw μ r` and `moranSubprobProcess` / `moranMeasureProcess` converge in
the Meyer–Zheng topology to `t ↦ limitingSubprobOfScalar μ r (S t)`, where `S` is the Fisher–Wright
diffusion with diffusion constant `D = diffusionConst μ r` started at
`S(0) = effectiveInitMass μ r ν.1 = D ∫_{(0, ∞)} x⁻¹ dν(x)`. -/
theorem theorem_1_2_random_init {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r,
      ∃ (hR_nn : ∀ i, 0 ≤ R i),
        ∀ (μ₀ : ∀ N, Measure (MoranConfig N)) [∀ N, IsProbabilityMeasure (μ₀ N)]
          (ν : SubprobMeasure),
          let _ : ∀ N, IsProbabilityMeasure (moranLaw N R (μ₀ N)) := fun N ↦
            @isProbabilityMeasure_moranLaw N R (fun i _ ↦ hR_nn i) (μ₀ N) _
          TendstoInDistribution (fun N ω ↦ moranMeasureProcess N R 0 ω) atTop
            (fun _ : Unit ↦ ν.1) (fun N ↦ moranLaw N R (μ₀ N)) (Measure.dirac ()) →
          ((ν.1 : Measure ℝ) ≤ rateLaw μ r) ∧
            effectiveInitMass μ r ν.1 =
              diffusionConst μ r * ∫ x in Set.Ioi (0 : ℝ), x⁻¹ ∂(ν.1 : Measure ℝ) ∧
            TendstoMeyerZhengFisherWright μ r h R
              (fun N ↦ moranLaw N R (μ₀ N)) (effectiveInitMassIcc μ r ν.1) := by
  have hr_pos := h.pos
  have hr_inj := h.injective
  have hD : 0 ≤ diffusionConst μ r := (diffusionConst_pos h).le
  filter_upwards [ae_mem_range_disorderLaw μ r, ae_tendsto_l1_empWeight μ hr_inj,
    ae_tendsto_driftAlignedProcess_zero_of_init_tendsto h,
    ae_tendstoUniformlyOn_lp2_driftAligned h,
    ae_tendstoInDistribution_pseudopath_driftAlignedProcessIcc h]
    with R hR_range hl1_emp hinit_bridge hlp2_all ⟨_, hMZ_all⟩
  refine ⟨fun i ↦ let ⟨k, hk⟩ := hR_range i; hk ▸ (hr_pos k).le, fun μ₀ _ ν hdist ↦ ?_⟩
  have hR_nn : ∀ i, 0 ≤ R i := fun i ↦ let ⟨k, hk⟩ := hR_range i; hk ▸ (hr_pos k).le
  let _ : ∀ N, IsProbabilityMeasure (moranLaw N R (μ₀ N)) := fun N ↦
    @isProbabilityMeasure_moranLaw N R (fun i _ ↦ hR_nn i) (μ₀ N) _
  have hinit := tendsto_abs_integral_moranMeasure_zero_of_tendstoInDistribution R μ₀ ν.1 hdist
  obtain ⟨hν_le, _, hinit_icc⟩ := hinit_bridge μ₀ ν.1 hinit
  set ν_init : ProbabilityMeasure unitInterval := diracProba (effectiveInitMassIcc μ r ν.1)
  have hinit_s : ∀ f : C(unitInterval, ℝ),
      Tendsto (fun N ↦ ∫ ω, f (driftAlignedProcessIcc r N R 0 ω) ∂(moranLaw N R (μ₀ N)))
        atTop (𝓝 (∫ s, f s ∂(ν_init : Measure unitInterval))) := fun f ↦ by
    rw [show ((ν_init : ProbabilityMeasure unitInterval) : Measure unitInterval) =
        Measure.dirac (effectiveInitMassIcc μ r ν.1) from rfl, integral_dirac]
    simp_rw [driftAlignedProcessIcc_zero, driftAlignedScalarIcc_def, ← driftAlignedProcess_zero]
    exact hinit_icc f
  have hMZ_s := hMZ_all μ₀ ν_init hinit_s
  refine ⟨hν_le, effectiveInitMass_of_le_rateLaw h hν_le, ?_, ?_⟩
  · exact tendstoInDistribution_pseudopath_moranSubprobProcess_of_lp2 μ hr_inj hR_range hl1_emp μ₀
      (fun N ↦ measurable_driftAlignedProcessIcc r N R)
      (measurable_fwProcess hD ν_init) (hlp2_all μ₀) hMZ_s
  · exact tendstoInDistribution_pseudopath_moranMeasureProcess_of_lp2 μ hr_inj hR_range hl1_emp μ₀
      (fun N ↦ measurable_driftAlignedProcessIcc r N R)
      (measurable_fwProcess hD ν_init) (hlp2_all μ₀) hMZ_s

private lemma tendstoInDistribution_moranMeasure_zero_of_configSubprob {R : ℕ → ℝ}
    (hR_nn : ∀ i, 0 ≤ R i) (σ₀ : ∀ N, MoranConfig N) (ν : SubprobMeasure)
    (hinit : Tendsto (fun N ↦ configSubprob N R (σ₀ N)) atTop (𝓝 ν)) :
    let _ : ∀ N, IsProbabilityMeasure (moranLaw N R (Measure.dirac (σ₀ N))) := fun N ↦
      @isProbabilityMeasure_moranLaw N R (fun i _ ↦ hR_nn i) (Measure.dirac (σ₀ N)) _
    TendstoInDistribution (fun N ω ↦ moranMeasureProcess N R 0 ω) atTop
      (fun _ : Unit ↦ ν.1) (fun N ↦ moranLaw N R (Measure.dirac (σ₀ N))) (Measure.dirac ()) := by
  let _ : ∀ N, IsProbabilityMeasure (moranLaw N R (Measure.dirac (σ₀ N))) := fun N ↦
    @isProbabilityMeasure_moranLaw N R (fun i _ ↦ hR_nn i) (Measure.dirac (σ₀ N)) _
  have htend : Tendsto (fun N ↦ configMeasure N R (σ₀ N)) atTop (𝓝 ν.1) :=
    (continuous_subprobMeasure_val.continuousAt.tendsto.comp hinit).congr
      fun N ↦ val_configSubprob N R (σ₀ N)
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    (fun N ↦ (measurable_moranMeasureProcess_eval N R 0).aemeasurable) aemeasurable_const).mpr
    fun Φ ↦ ?_
  have hrhs : ∫ _ : Unit, Φ ν.1 ∂(Measure.dirac ()) = Φ ν.1 := by simp
  have hlhs (N : ℕ) : ∫ ω, Φ (moranMeasureProcess N R 0 ω)
      ∂(moranLaw N R (Measure.dirac (σ₀ N))) = Φ (configMeasure N R (σ₀ N)) := by
    simp_rw [moranMeasureProcess_zero]
    have h1 := integral_uniformizedCTMC_eq_exp_smul_mulVec (moranGenerator N R)
      (isMarkovGenerator_moranGenerator (fun i _ ↦ hR_nn i)) (σ₀ N) 0
      (fun σ ↦ Φ (configMeasure N R σ))
    simpa only [moranLaw_of_nonneg (fun i _ ↦ hR_nn i), uniformizedCTMCLawDirac_def,
      uniformizedCTMC_zero, NNReal.coe_zero, zero_smul, NormedSpace.exp_zero,
      Matrix.one_mulVec] using h1
  rw [hrhs]; simp_rw [hlhs]
  exact Φ.continuous.continuousAt.tendsto.comp htend

/-- **General deterministic initial-configuration Theorem 1.2**: under `AssumptionOne μ r`,
almost surely in `R`, for any deterministic
configurations `σ₀ : ∀ N, MoranConfig N` with `configSubprob N R (σ₀ N) → ν`, we have
`(ν.1 : Measure ℝ) ≤ rateLaw μ r` and Meyer–Zheng weak convergence of `moranSubprobProcess` and
`moranMeasureProcess` (under `moranLawDirac N R (σ₀ N)`) to `limitingSubprobOfScalar μ r (S t)`
with effective initial state `S(0) = effectiveInitMass μ r ν.1 = D ∫_{(0, ∞)} x⁻¹ dν(x)`. -/
theorem theorem_1_2_general {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r,
      ∃ (hR_nn : ∀ i, 0 ≤ R i),
        ∀ (σ₀ : ∀ N, MoranConfig N) (ν : SubprobMeasure),
          Tendsto (fun N ↦ configSubprob N R (σ₀ N)) atTop (𝓝 ν) →
          let _ : ∀ N, IsProbabilityMeasure (moranLawDirac N R (σ₀ N)) := fun N ↦
            @isProbabilityMeasure_moranLawDirac N R (fun i _ ↦ hR_nn i) (σ₀ N)
          ((ν.1 : Measure ℝ) ≤ rateLaw μ r) ∧
            effectiveInitMass μ r ν.1 =
              diffusionConst μ r * ∫ x in Set.Ioi (0 : ℝ), x⁻¹ ∂(ν.1 : Measure ℝ) ∧
            TendstoMeyerZhengFisherWright μ r h R
              (fun N ↦ moranLawDirac N R (σ₀ N)) (effectiveInitMassIcc μ r ν.1) := by
  filter_upwards [theorem_1_2_random_init h] with R ⟨hR_nn, hrand⟩
  refine ⟨hR_nn, fun σ₀ ν hinit ↦ ?_⟩
  let _ : ∀ N, IsProbabilityMeasure (moranLaw N R (Measure.dirac (σ₀ N))) := fun N ↦
    @isProbabilityMeasure_moranLaw N R (fun i _ ↦ hR_nn i) (Measure.dirac (σ₀ N)) _
  let _ : ∀ N, IsProbabilityMeasure (moranLawDirac N R (σ₀ N)) := fun N ↦
    @isProbabilityMeasure_moranLawDirac N R (fun i _ ↦ hR_nn i) (σ₀ N)
  obtain ⟨hν_le, heff, hMZ_sub, hMZ_meas⟩ := hrand (fun N ↦ Measure.dirac (σ₀ N)) ν
    (tendstoInDistribution_moranMeasure_zero_of_configSubprob hR_nn σ₀ ν hinit)
  exact ⟨hν_le, heff,
    tendstoInDistribution_congr_measure (fun N ↦ (moranLawDirac_def N R (σ₀ N)).symm) hMZ_sub,
    tendstoInDistribution_congr_measure (fun N ↦ (moranLawDirac_def N R (σ₀ N)).symm) hMZ_meas⟩

/-- **On-manifold Theorem 1.2**: under `AssumptionOne μ r`,
almost surely in `R`, for any `s₀ ∈ [0, 1]` and deterministic initial configurations
`σ₀ : ∀ N, MoranConfig N` such that `configSubprob N R (σ₀ N) → ν` where
`ν = limitingSubprobOfScalar μ r ⟨s₀, hs₀⟩` (`ν.1 = Real.toNNReal s₀ • rateLawFiniteMeasure μ r`),
we have `S(0) = s₀ = ν((0, ∞))` and `moranSubprobProcess` / `moranMeasureProcess` converge in
the Meyer–Zheng topology to `t ↦ limitingSubprobOfScalar μ r (S t)`, where `S` is the Fisher–Wright
diffusion with diffusion constant `D = diffusionConst μ r` started at `s₀`. -/
theorem theorem_1_2 {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r,
      ∃ (hR_nn : ∀ i, 0 ≤ R i),
        ∀ (s₀ : ℝ) (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) 1) (σ₀ : ∀ N, MoranConfig N),
          let ν : SubprobMeasure := limitingSubprobOfScalar μ r ⟨s₀, hs₀⟩
          Tendsto (fun N ↦ configSubprob N R (σ₀ N)) atTop (𝓝 ν) →
          let _ : ∀ N, IsProbabilityMeasure (moranLawDirac N R (σ₀ N)) := fun N ↦
            @isProbabilityMeasure_moranLawDirac N R (fun i _ ↦ hR_nn i) (σ₀ N)
          (effectiveInitMass μ r ν.1 = s₀ ∧ (ν.1 : Measure ℝ).real (Set.Ioi 0) = s₀) ∧
            TendstoMeyerZhengFisherWright μ r h R
              (fun N ↦ moranLawDirac N R (σ₀ N)) (⟨s₀, hs₀⟩ : unitInterval) := by
  filter_upwards [theorem_1_2_general h] with R ⟨hR_nn, hgen⟩
  refine ⟨hR_nn, fun s₀ hs₀ σ₀ hinit ↦ ?_⟩
  let ν : SubprobMeasure := limitingSubprobOfScalar μ r ⟨s₀, hs₀⟩
  obtain ⟨_, _, hMZ⟩ := hgen σ₀ ν hinit
  have heff : effectiveInitMass μ r ν.1 = s₀ ∧ (ν.1 : Measure ℝ).real (Set.Ioi 0) = s₀ := by
    rw [show ν.1 = Real.toNNReal s₀ • rateLawFiniteMeasure μ r from
      limitingSubprobOfScalar_def μ r ⟨s₀, hs₀⟩]
    exact effectiveInitMass_smul_rateLaw h hs₀
  have hicc : effectiveInitMassIcc μ r ν.1 = (⟨s₀, hs₀⟩ : unitInterval) :=
    Subtype.ext ((coe_effectiveInitMassIcc μ r ν.1).trans heff.1)
  rw [hicc] at hMZ
  exact ⟨heff, hMZ⟩

end MainConvergenceTheorems

/-! ### 3. Tail criteria recalls and joint non-vacuity witness -/

section TailRecallsAndWitness

/-- **Corollary 2.2(a)**: sufficient condition for `AssumptionOne` under Conditions (I) and (II)
with `2 * max γ δ + 1 / β < 1 - 3 / α`. -/
theorem corollary_2_2_a {μ : PMF ℕ} {r : ℕ → ℝ} {α β γ δ : ℝ}
    (hr_pos : ∀ k, 0 < r k) (hr_inj : Function.Injective r)
    (hI : ConditionI μ r α β) (hII : ConditionII μ γ δ)
    (hpar : 2 * max γ δ + 1 / β < 1 - 3 / α) : AssumptionOne μ r :=
  assumptionOne_of_conditionI_conditionII hr_pos hr_inj hI hII hpar

/-- **Repaired Corollary 2.2(b)**: sharp sufficient condition for `AssumptionOne` under Conditions
(I) and (III) with `2 / χ + 1 / β < 1 - 3 / α`. -/
theorem corollary_2_2_b_repaired {μ : PMF ℕ} {r : ℕ → ℝ} {α β χ : ℝ}
    (hr_pos : ∀ k, 0 < r k) (hr_inj : Function.Injective r)
    (hI : ConditionI μ r α β) (hIII : ConditionIII μ χ)
    (hpar : 2 / χ + 1 / β < 1 - 3 / α) : AssumptionOne μ r :=
  assumptionOne_of_conditionI_conditionIII hr_pos hr_inj hI hIII hpar

/-- **Example 2.3(I)**: geometric weights `geometricPMF p` (`0 < p < 1`) with linear rates
`r k = k + 1` satisfy `AssumptionOne`. -/
theorem example_2_3_I {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    AssumptionOne (geometricPMF p hp0 hp1) (fun k : ℕ ↦ (k + 1 : ℝ)) :=
  assumptionOne_geometric hp0 hp1

/-- **Example 2.3(II)**: power-law weights `zetaPMF χ` (`χ > 3`) with linear rates
`r k = k + 1` satisfy `AssumptionOne`. -/
theorem example_2_3_II {χ : ℝ} (hχ : 3 < χ) :
    AssumptionOne (zetaPMF χ (by linarith)) (fun k : ℕ ↦ (k + 1 : ℝ)) :=
  assumptionOne_zeta hχ

private lemma tendsto_half_div_nat :
    Tendsto (fun N : ℕ ↦ (((N + 1) / 2 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hupp : Tendsto (fun N : ℕ ↦ (1 / 2 : ℝ) + 1 / (2 * (N : ℝ))) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hinv := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
    rw [mul_zero, add_zero] at hinv
    exact hinv.congr fun N ↦ by dsimp only [Function.comp_apply]; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
    (eventually_atTop.mpr ⟨1, fun N hN ↦ by
      rw [div_le_div_iff₀ zero_lt_two (Nat.cast_pos.mpr hN)]
      exact_mod_cast (by omega : 1 * N ≤ ((N + 1) / 2) * 2)⟩)
    (eventually_atTop.mpr ⟨1, fun N hN ↦ by
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      have hle : (((N + 1) / 2 : ℕ) : ℝ) ≤ ((N : ℝ) + 1) / 2 := by
        rw [le_div_iff₀ zero_lt_two]; exact_mod_cast (by omega : ((N + 1) / 2) * 2 ≤ N + 1)
      calc (((N + 1) / 2 : ℕ) : ℝ) / (N : ℝ)
          ≤ (((N : ℝ) + 1) / 2) / (N : ℝ) := div_le_div_of_nonneg_right hle hNpos.le
        _ = (1 / 2 : ℝ) + 1 / (2 * (N : ℝ)) := by field_simp [hNpos.ne']⟩)

private lemma ae_tendsto_configCoord_alternating (μ : PMF ℕ) {r : ℕ → ℝ}
    (hr_inj : Function.Injective r) (k : ℕ) :
    ∀ᵐ R ∂disorderLaw μ r,
      Tendsto (fun N ↦ configCoord r N R (fun i : Fin N ↦ decide (i.val % 2 = 0)) k)
        atTop (𝓝 ((1 / 2 : ℝ) * (μ k).toReal)) := by
  let evens : (ℕ → ℝ) → (ℕ → ℝ) := fun R m ↦ R (2 * m)
  have hevens_mp : MeasurePreserving evens (disorderLaw μ r) (disorderLaw μ r) :=
    ⟨measurable_pi_iff.mpr fun m ↦ measurable_pi_apply (2 * m), by
      rw [disorderLaw_def]
      exact @Measure.map_infinitePi_infinitePi_of_inj ℕ ℕ (fun _ ↦ ℝ) _
        (fun _ ↦ rateLaw μ r) _ (fun m : ℕ ↦ 2 * m)
        (fun m₁ m₂ (h : 2 * m₁ = 2 * m₂) ↦ by omega)⟩
  filter_upwards [hevens_mp.quasiMeasurePreserving.ae (ae_tendsto_empWeight_coord μ hr_inj k)]
    with R hR_even
  have hsub : Tendsto (fun N : ℕ ↦ (N + 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun N hN ↦ by omega⟩
  refine (tendsto_half_div_nat.mul (hR_even.comp hsub)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  classical
  dsimp only [Function.comp_apply, evens]
  set M : ℕ := (N + 1) / 2
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcard : ((Finset.range M).filter fun m ↦ R (2 * m) = r k).card =
      (Finset.univ.filter fun i : Fin N ↦ decide (i.val % 2 = 0) = true ∧ R i.val = r k).card :=
    Finset.card_bij
      (fun m hm ↦ ⟨2 * m, by rw [Finset.mem_filter, Finset.mem_range] at hm; omega⟩)
      (fun m hm ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [Finset.mem_filter] at hm; simp [hm.2]⟩)
      (fun _ _ _ _ h ↦ by have hval := congrArg Fin.val h; dsimp only at hval; omega)
      (fun i hi ↦ by
        rw [Finset.mem_filter] at hi
        have hmod : i.val % 2 = 0 := of_decide_eq_true hi.2.1
        exact ⟨i.val / 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by rw [show 2 * (i.val / 2) = i.val by omega]; exact hi.2.2⟩,
          Fin.ext (by dsimp only; omega)⟩)
  rw [empWeight_def, empCount_def, hcard, configCoord_def]
  field_simp [hM_ne, hN_ne]

private lemma ae_tendsto_configSubprob_alternating (μ : PMF ℕ) {r : ℕ → ℝ}
    (hr_inj : Function.Injective r) :
    ∀ᵐ R ∂disorderLaw μ r,
      Tendsto (fun N ↦ configSubprob N R (fun i : Fin N ↦ decide (i.val % 2 = 0)))
        atTop (𝓝 (limitingSubprobOfScalar μ r ⟨1 / 2, ⟨by norm_num, by norm_num⟩⟩)) := by
  let σ₀ : ∀ N, MoranConfig N := fun N i ↦ decide (i.val % 2 = 0)
  have hall := ae_all_iff.mpr fun k ↦ ae_tendsto_configCoord_alternating μ hr_inj k
  filter_upwards [ae_mem_range_disorderLaw μ r, ae_tendsto_l1_empWeight μ hr_inj, hall]
    with R hR_range hl1_emp hcoord
  have hμ_has : HasSum (fun k ↦ (μ k).toReal) 1 := by
    have h := ENNReal.hasSum_toReal μ.tsum_coe_ne_top
    rwa [← ENNReal.tsum_toReal_eq (fun k ↦ μ.apply_ne_top k), μ.tsum_coe, ENNReal.toReal_one] at h
  have hl1_coord :
      Tendsto (fun N ↦ ∑' k, |configCoord r N R (σ₀ N) k - (1 / 2 : ℝ) * (μ k).toReal|)
        atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    have htail_tend : Tendsto (fun K : ℕ ↦ 2 * ∑' m : ℕ, (μ (m + K)).toReal) atTop (𝓝 0) := by
      have h1 : Tendsto (fun K : ℕ ↦ 1 - ∑ k ∈ Finset.range K, (μ k).toReal) atTop (𝓝 0) := by
        simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hμ_has.tendsto_sum_nat
      have h2 : (fun K : ℕ ↦ 2 * ∑' m : ℕ, (μ (m + K)).toReal) =
          fun K : ℕ ↦ 2 * (1 - ∑ k ∈ Finset.range K, (μ k).toReal) := funext fun K ↦ by
        have hsp := Summable.sum_add_tsum_nat_add K hμ_has.summable
        rw [hμ_has.tsum_eq] at hsp; congr 1; linarith
      simpa only [h2, mul_zero] using (tendsto_const_nhds (x := (2 : ℝ))).mul h1
    obtain ⟨K, hK⟩ := (htail_tend.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).exists
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hl1_emp) (ε / 3) (by positivity)
    have hfin_tend : Tendsto
        (fun N ↦ ∑ k ∈ Finset.range K, |configCoord r N R (σ₀ N) k - (1 / 2 : ℝ) * (μ k).toReal|)
        atTop (𝓝 0) := by
      simpa only [sub_self, abs_zero, Finset.sum_const_zero] using tendsto_finsetSum
        (Finset.range K) fun k _ ↦ ((hcoord k).sub_const ((1 / 2 : ℝ) * (μ k).toReal)).abs
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hfin_tend) (ε / 3) (by positivity)
    refine ⟨max N₁ N₂, fun N hN ↦ ?_⟩
    have hf_sum : Summable (fun k ↦ |configCoord r N R (σ₀ N) k - (1 / 2 : ℝ) * (μ k).toReal|) :=
      ((summable_configCoord hr_inj N R (σ₀ N)).sub (hμ_has.summable.mul_left (1 / 2))).abs
    have hemp_sum : Summable (fun k ↦ |empWeight r N R k - (μ k).toReal|) :=
      ((summable_of_ne_finset_zero (s := activeSupport r N R) fun k hk ↦
        empWeight_eq_zero_of_not_mem_activeSupport hr_inj hk).sub hμ_has.summable).abs
    have hpt (m : ℕ) : |configCoord r N R (σ₀ N) (m + K) - (1 / 2 : ℝ) * (μ (m + K)).toReal| ≤
        |empWeight r N R (m + K) - (μ (m + K)).toReal| + 2 * (μ (m + K)).toReal := by
      have h1 := (abs_sub (configCoord r N R (σ₀ N) (m + K))
        ((1 / 2 : ℝ) * (μ (m + K)).toReal)).trans_eq (by
          rw [abs_of_nonneg (configCoord_nonneg r N R (σ₀ N) _), abs_mul,
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_nonneg ENNReal.toReal_nonneg])
      linarith [configCoord_le_empWeight r N R (σ₀ N) (m + K),
        le_abs_self (empWeight r N R (m + K) - (μ (m + K)).toReal),
        (ENNReal.toReal_nonneg : 0 ≤ (μ (m + K)).toReal)]
    have hs_emp := (summable_nat_add_iff K).mpr hemp_sum
    have hts := ((summable_nat_add_iff K).mpr hf_sum).tsum_le_tsum hpt
      (hs_emp.add ((summable_nat_add_iff K).mpr (hμ_has.summable.mul_left 2)))
    rw [Summable.tsum_add hs_emp ((summable_nat_add_iff K).mpr (hμ_has.summable.mul_left 2)),
      tsum_mul_left] at hts
    have hdrop : (∑' m : ℕ, |empWeight r N R (m + K) - (μ (m + K)).toReal|) ≤
        ∑' k, |empWeight r N R k - (μ k).toReal| := by
      rw [← Summable.sum_add_tsum_nat_add K hemp_sum]
      exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have h1 := hN₁ N (le_of_max_le_left hN)
    have h2 := hN₂ N (le_of_max_le_right hN)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)] at h1 ⊢
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)] at h2
    rw [← Summable.sum_add_tsum_nat_add K hf_sum]
    linarith
  rw [tendsto_subtype_rng]; simp_rw [val_configSubprob]
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (by simpa only [mul_zero] using hl1_coord.const_mul ‖f‖)
  rw [Real.norm_eq_abs, configMeasure_eq_subprobFromWeights_configCoord hr_inj
      (fun i _ ↦ hR_range i) (σ₀ N), limitingSubprobOfScalar_def,
    ← subprobFromWeights_smul_rateLaw μ r (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact abs_integral_subprobFromWeights_sub_le r (configCoord_nonneg r N R (σ₀ N))
    (summable_configCoord hr_inj N R (σ₀ N))
    (fun _ ↦ mul_nonneg (by norm_num) ENNReal.toReal_nonneg)
    (hμ_has.summable.mul_left (1 / 2)) f

/-- **Unconditional joint non-vacuity witness**: for geometric weights `p = 1 / 2`, linear rates
`r k = k + 1`, `s₀ = 1 / 2`, and deterministic alternating initial configurations
`σ₀ N i := decide (i.val % 2 = 0)`:
1. `AssumptionOne μ r` holds and `0 < diffusionConst μ r`.
2. For `ν := limitingSubprobOfScalar μ r ⟨1 / 2, _⟩`, `effectiveInitMass μ r ν.1 = 1 / 2` and
   `(ν.1 : Measure ℝ).real (Set.Ioi 0) = 1 / 2`.
3. The limiting Fisher–Wright diffusion started at `1 / 2` has strictly positive variance at
   `t = 1`.
4. Almost surely in `R` (`disorderLaw μ r`), `configSubprob N R (σ₀ N) → ν`,
   `Š^N(0) → diracProba (1 / 2)` weakly, and `moranSubprobProcess` / `moranMeasureProcess`
   converge in the Meyer–Zheng topology to `t ↦ limitingSubprobOfScalar μ r (S t)`. -/
theorem theorem_1_2_joint_nonvacuity :
    let μ : PMF ℕ := geometricPMF (1 / 2) (by norm_num) (by norm_num)
    let r : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
    let hs₀ : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    let ν : SubprobMeasure := limitingSubprobOfScalar μ r ⟨1 / 2, hs₀⟩
    let σ₀ : ∀ N, MoranConfig N := fun N i ↦ decide (i.val % 2 = 0)
    ∃ (hAss : AssumptionOne μ r),
      0 < diffusionConst μ r ∧
      (effectiveInitMass μ r ν.1 = 1 / 2 ∧ (ν.1 : Measure ℝ).real (Set.Ioi 0) = 1 / 2) ∧
      0 < ∫ ω, ((fwProcess (diffusionConst_pos hAss).le
          (diracProba (⟨1 / 2, hs₀⟩ : unitInterval)) 1 ω : ℝ) - 1 / 2) ^ 2
        ∂(fwPathLaw (diffusionConst_pos hAss).le (diracProba (⟨1 / 2, hs₀⟩ : unitInterval))) ∧
      ∀ᵐ R ∂disorderLaw μ r,
        ∃ (hR_nn : ∀ i, 0 ≤ R i),
          let _ : ∀ N, IsProbabilityMeasure (moranLawDirac N R (σ₀ N)) := fun N ↦
            @isProbabilityMeasure_moranLawDirac N R (fun i _ ↦ hR_nn i) (σ₀ N)
          Tendsto (fun N ↦ configSubprob N R (σ₀ N)) atTop (𝓝 ν) ∧
          (∀ f : C(unitInterval, ℝ),
            Tendsto (fun N ↦ ∫ ω, f (driftAlignedProcessIcc r N R 0 ω)
                ∂(moranLawDirac N R (σ₀ N)))
              atTop (𝓝 (∫ s, f s ∂(diracProba (⟨1 / 2,
                hs₀⟩ : unitInterval) : Measure unitInterval)))) ∧
          TendstoMeyerZhengFisherWright μ r hAss R
            (fun N ↦ moranLawDirac N R (σ₀ N)) (⟨1 / 2, hs₀⟩ : unitInterval) := by
  dsimp only
  set μ : PMF ℕ := geometricPMF (1 / 2) (by norm_num) (by norm_num)
  set r : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hs₀ : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set s₀_icc : unitInterval := ⟨1 / 2, hs₀⟩
  set ν : SubprobMeasure := limitingSubprobOfScalar μ r s₀_icc
  set σ₀ : ∀ N, MoranConfig N := fun N i ↦ decide (i.val % 2 = 0)
  have hAss : AssumptionOne μ r := example_2_3_I (by norm_num) (by norm_num)
  have hD_pos : 0 < diffusionConst μ r := diffusionConst_pos hAss
  have heff : effectiveInitMass μ r ν.1 = 1 / 2 ∧ (ν.1 : Measure ℝ).real (Set.Ioi 0) = 1 / 2 := by
    rw [show ν.1 = Real.toNNReal (1 / 2) • rateLawFiniteMeasure μ r from
      limitingSubprobOfScalar_def μ r s₀_icc]
    exact effectiveInitMass_smul_rateLaw hAss hs₀
  have hvar : 0 < ∫ ω, ((fwProcess hD_pos.le (diracProba s₀_icc) 1 ω : ℝ) - 1 / 2) ^ 2
      ∂(fwPathLaw hD_pos.le (diracProba s₀_icc)) := by
    rw [integral_sq_sub_fwProcess_diracProba_eq_exp hD_pos.le s₀_icc 1]
    simp only [NNReal.coe_one, mul_one]
    dsimp only [s₀_icc]
    have hexp : Real.exp (-2 * diffusionConst μ r) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    nlinarith
  refine ⟨hAss, hD_pos, heff, hvar, ?_⟩
  filter_upwards [ae_tendsto_configSubprob_alternating μ hAss.injective,
    ae_tendsto_driftAlignedProcess_zero_of_init_tendsto hAss, theorem_1_2 hAss]
    with R hsub hinit_bridge ⟨hR_nn, hthm12⟩
  let _ : ∀ N, IsProbabilityMeasure (moranLaw N R (Measure.dirac (σ₀ N))) := fun N ↦
    @isProbabilityMeasure_moranLaw N R (fun i _ ↦ hR_nn i) (Measure.dirac (σ₀ N)) _
  let _ : ∀ N, IsProbabilityMeasure (moranLawDirac N R (σ₀ N)) := fun N ↦
    @isProbabilityMeasure_moranLawDirac N R (fun i _ ↦ hR_nn i) (σ₀ N)
  have hinit_weak : ∀ f : C(unitInterval, ℝ),
      Tendsto (fun N ↦ ∫ ω, f (driftAlignedProcessIcc r N R 0 ω) ∂(moranLawDirac N R (σ₀ N)))
        atTop (𝓝 (∫ s, f s ∂(diracProba s₀_icc : Measure unitInterval))) := by
    obtain ⟨_, _, hinit_icc⟩ := hinit_bridge (fun N ↦ Measure.dirac (σ₀ N)) ν.1
      (tendsto_abs_integral_moranMeasure_zero_of_tendstoInDistribution R
        (fun N ↦ Measure.dirac (σ₀ N)) ν.1
        (tendstoInDistribution_moranMeasure_zero_of_configSubprob hR_nn σ₀ ν hsub))
    have hicc : effectiveInitMassIcc μ r ν.1 = s₀_icc :=
      Subtype.ext ((coe_effectiveInitMassIcc μ r ν.1).trans heff.1)
    intro f
    rw [show ((diracProba s₀_icc : ProbabilityMeasure unitInterval) : Measure unitInterval) =
        Measure.dirac s₀_icc from rfl, integral_dirac, ← hicc]
    simp_rw [moranLawDirac_def, driftAlignedProcessIcc_zero, driftAlignedScalarIcc_def,
      ← driftAlignedProcess_zero]
    exact hinit_icc f
  exact ⟨hR_nn, hsub, hinit_weak, (hthm12 (1 / 2) hs₀ σ₀ hsub).2⟩

end TailRecallsAndWitness

end Papers.arxiv_2402_01333
