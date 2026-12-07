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
public import Papers.arxiv_2402_01333.TermFourCoupling

import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Main Theorem Counterexamples: Off-Manifold Initial Condition and SDE Factor of Two

This module formalizes two genuine-carrier counterexamples refuting the literal formulation of
Theorem 1.2 (eq. (1.13)) in *The Moran model with random resampling rates* (`arXiv:2402.01333v2`)
under standard Lean axioms (`main.tex`, lines 383–398; `\label{dzerotarget}`):
1. Meyer–Zheng pseudopath first moment `s₀` and centered second moment `D / (2 * (2 * D + 1))`
   at `s₀ = 1 / 2`, distinguishing Fisher–Wright limits with distinct `s₀` or `D` vs `D / 2`.
2. Counterexample 1 (`exists_counterexample_thm_1_2_off_manifold_init`): `μ = (1/2) δ₁ + (1/2) δ₂`
   (`D = 4 / 3`), `σ₀ R N i = decide (R i = 1)` converging to `ν = (1/2) δ₁` with `ν(ℝ₊) = 1 / 2`
   and `effectiveInitMass μ r ν.1 = 2 / 3 ≠ 1 / 2`, converging in Meyer–Zheng distribution to the
   `2 / 3` Fisher–Wright limit and not to the `1 / 2` limit.
3. Counterexample 2 (`exists_counterexample_thm_1_2_sde_factor_two`): on-manifold at
   `ν = (1/2) P` (`r_k = k + 1`, `μ = δ₀`, `D = 1`), showing the literal Itô SDE
   `dS(t) = √(D S(t)(1 - S(t))) dW(t)` has generator `(D / 2) s(1 - s) f''(s)` rather than
   `D s(1 - s) f''(s)` and `moranSubprobProcess` does not converge to the `D / 2` limit.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_01333

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

/-! ### 1. Meyer–Zheng pseudopath moment functionals and limit identifiability -/

section PseudopathMomentsAndIdentifiability

private def unitSecondCoordBCF : (ℝ≥0 × unitInterval) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun p : ℝ≥0 × unitInterval ↦ (p.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩ 1
    fun p q ↦ by
      dsimp only [ContinuousMap.coe_mk]; rw [Real.dist_eq, abs_le]
      constructor <;> linarith [p.2.2.1, p.2.2.2, q.2.2.1, q.2.2.2]

private def unitCenteredSqBCF : (ℝ≥0 × unitInterval) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun p : ℝ≥0 × unitInterval ↦ ((p.2 : ℝ) - 1 / 2) ^ 2,
      ((continuous_subtype_val.comp continuous_snd).sub continuous_const).pow 2⟩ 1
    fun p q ↦ by
      dsimp only [ContinuousMap.coe_mk]; rw [Real.dist_eq, abs_le]
      constructor <;> nlinarith [p.2.2.1, p.2.2.2, q.2.2.1, q.2.2.2]

private lemma integral_pseudopath_fwProcess_fubini {D : ℝ} (hD : 0 ≤ D)
    (s₀ : unitInterval) (g : (ℝ≥0 × unitInterval) →ᵇ ℝ) :
    ∫ ω', (∫ p, g p ∂(pseudopath (fwProcess hD (diracProba s₀) · ω')
      ((measurable_fwProcess hD (diracProba s₀)).comp
        (measurable_id.prodMk measurable_const)).aemeasurable :
        Measure (ℝ≥0 × unitInterval))) ∂(fwPathLaw hD (diracProba s₀)) =
      ∫ t, (∫ ω', g (t, fwProcess hD (diracProba s₀) t ω')
        ∂(fwPathLaw hD (diracProba s₀))) ∂expNNRealMeasure := by
  have hint : Integrable (Function.uncurry fun (t : ℝ≥0) (ω' : ℝ≥0 → unitInterval) ↦
      g (t, fwProcess hD (diracProba s₀) t ω'))
      (expNNRealMeasure.prod (fwPathLaw hD (diracProba s₀))) :=
    Integrable.of_bound (g.continuous.measurable.comp
      (measurable_fst.prodMk (measurable_fwProcess hD (diracProba s₀)))).aestronglyMeasurable
      ‖g‖ (Filter.Eventually.of_forall fun _ ↦ g.norm_coe_le_norm _)
  rw [← (MeasureTheory.integral_integral_swap hint).symm]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω' ↦
    integral_pseudopath (fwProcess hD (diracProba s₀) · ω') _ g)

private lemma integral_exp_neg_mul_expNNRealMeasure {a : ℝ} (ha : 0 ≤ a) :
    ∫ t, Real.exp (-a * (t : ℝ)) ∂expNNRealMeasure = (a + 1)⁻¹ := by
  rw [integral_expNNRealMeasure]
  have hcongr : ∫ x in Set.Ioi (0 : ℝ), Real.exp (-a * (x.toNNReal : ℝ)) * Real.exp (-x) =
      ∫ x in Set.Ioi (0 : ℝ), Real.exp (-((a + 1) * x)) :=
    setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ by
      rw [Real.coe_toNNReal x hx.le, ← Real.exp_add]; congr 1; ring
  have hr : 0 < a + 1 := by positivity
  have hexp := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr (fun _ : ℝ ↦ (1 : ℝ))
  have _ : IsProbabilityMeasure (expMeasure (a + 1)) := isProbabilityMeasure_expMeasure hr
  rw [integral_const, probReal_univ, one_smul] at hexp
  simp_rw [smul_eq_mul, mul_one] at hexp; rw [integral_const_mul] at hexp
  exact hcongr.trans (eq_inv_of_mul_eq_one_right hexp.symm)

/-- **Expected Meyer–Zheng pseudopath first moment** for `fwProcess` started at `diracProba s₀`
equals `(s₀ : ℝ)`. -/
theorem integral_expect_pseudopath_fwProcess_eq {D : ℝ} (hD : 0 ≤ D) (s₀ : unitInterval) :
    ∫ ω', (∫ p, (p.2 : ℝ) ∂(pseudopath (fwProcess hD (diracProba s₀) · ω')
      ((measurable_fwProcess hD (diracProba s₀)).comp
        (measurable_id.prodMk measurable_const)).aemeasurable :
        Measure (ℝ≥0 × unitInterval))) ∂(fwPathLaw hD (diracProba s₀)) = (s₀ : ℝ) := by
  change ∫ ω', (∫ p, unitSecondCoordBCF p ∂(pseudopath (fwProcess hD (diracProba s₀) · ω')
    ((measurable_fwProcess hD (diracProba s₀)).comp
      (measurable_id.prodMk measurable_const)).aemeasurable :
      Measure (ℝ≥0 × unitInterval))) ∂(fwPathLaw hD (diracProba s₀)) = (s₀ : ℝ)
  rw [integral_pseudopath_fwProcess_fubini hD s₀ unitSecondCoordBCF]
  simp_rw [show ∀ t : ℝ≥0, ∫ ω', unitSecondCoordBCF (t, fwProcess hD (diracProba s₀) t ω')
    ∂(fwPathLaw hD (diracProba s₀)) = (s₀ : ℝ) from fun t ↦ integral_fwProcess_diracProba hD s₀ t]
  rw [integral_const, probReal_univ, one_smul]

/-- **Expected Meyer–Zheng pseudopath centered second moment** for `fwProcess` started at
`diracProba ⟨1 / 2, _⟩` equals `D / (2 * (2 * D + 1))`. -/
theorem integral_expect_pseudopath_sq_sub_half_fwProcess_eq {D : ℝ} (hD : 0 ≤ D) :
    let s₀ : unitInterval := ⟨1 / 2, by norm_num⟩
    ∫ ω', (∫ p, ((p.2 : ℝ) - 1 / 2) ^ 2 ∂(pseudopath (fwProcess hD (diracProba s₀) · ω')
      ((measurable_fwProcess hD (diracProba s₀)).comp
        (measurable_id.prodMk measurable_const)).aemeasurable :
        Measure (ℝ≥0 × unitInterval))) ∂(fwPathLaw hD (diracProba s₀)) =
      D / (2 * (2 * D + 1)) := by
  intro s₀
  change ∫ ω', (∫ p, unitCenteredSqBCF p ∂(pseudopath (fwProcess hD (diracProba s₀) · ω')
    ((measurable_fwProcess hD (diracProba s₀)).comp
      (measurable_id.prodMk measurable_const)).aemeasurable :
      Measure (ℝ≥0 × unitInterval))) ∂(fwPathLaw hD (diracProba s₀)) = D / (2 * (2 * D + 1))
  rw [integral_pseudopath_fwProcess_fubini hD s₀ unitCenteredSqBCF]
  have hinner : (fun t : ℝ≥0 ↦ ∫ ω', unitCenteredSqBCF (t, fwProcess hD (diracProba s₀) t ω')
      ∂(fwPathLaw hD (diracProba s₀))) =
      fun t : ℝ≥0 ↦ (1 / 4 : ℝ) * (1 - Real.exp (-2 * D * (t : ℝ))) := funext fun t ↦ by
    have hsq := integral_sq_sub_fwProcess_diracProba_eq_exp hD s₀ t
    have hs₀_val : (s₀ : ℝ) = 1 / 2 := rfl; rw [hs₀_val] at hsq; exact hsq.trans (by ring)
  have hint_exp : Integrable (fun t : ℝ≥0 ↦ Real.exp (-2 * D * (t : ℝ))) expNNRealMeasure :=
    integrable_of_bounded_expNNRealMeasure (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_coe_nnreal_real)).aestronglyMeasurable (C := 1) fun t ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        nlinarith [t.coe_nonneg]
  rw [hinner, integral_const_mul, integral_sub (integrable_const (1 : ℝ)) hint_exp,
    integral_const, probReal_univ, one_smul,
    show ∫ t : ℝ≥0, Real.exp (-2 * D * (t : ℝ)) ∂expNNRealMeasure = (2 * D + 1)⁻¹ by
      simpa only [neg_mul] using integral_exp_neg_mul_expNNRealMeasure (by positivity : 0 ≤ 2 * D)]
  have hden : 2 * D + 1 ≠ 0 := by positivity
  field_simp; ring

private lemma integral_pseudopath_fwProcess_eq_of_tendstoInDistribution_subprob
    (μ : PMF ℕ) (r : ℕ → ℝ) (R : ℕ → ℝ)
    (P : ∀ N, Measure ((ℕ → ℝ≥0) × (ℕ → MoranConfig N))) [∀ N, IsProbabilityMeasure (P N)]
    {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (s₁ s₂ : unitInterval)
    (h1 : TendstoInDistribution (fun N ω ↦ pseudopath (moranSubprobProcess N R · ω)
      (measurable_moranSubprobProcess N R
        |>.comp (measurable_id.prodMk measurable_const)).aemeasurable) atTop
      (fun ω' ↦ pseudopath (fun t ↦ limitingSubprobOfScalar μ r
        (fwProcess hD₁ (diracProba s₁) t ω'))
        (((continuous_limitingSubprobOfScalar μ r).measurable.comp
          (measurable_fwProcess hD₁ (diracProba s₁))).comp
            (measurable_id.prodMk measurable_const)).aemeasurable)
      P (fwPathLaw hD₁ (diracProba s₁)))
    (h2 : TendstoInDistribution (fun N ω ↦ pseudopath (moranSubprobProcess N R · ω)
      (measurable_moranSubprobProcess N R
        |>.comp (measurable_id.prodMk measurable_const)).aemeasurable) atTop
      (fun ω' ↦ pseudopath (fun t ↦ limitingSubprobOfScalar μ r
        (fwProcess hD₂ (diracProba s₂) t ω'))
        (((continuous_limitingSubprobOfScalar μ r).measurable.comp
          (measurable_fwProcess hD₂ (diracProba s₂))).comp
            (measurable_id.prodMk measurable_const)).aemeasurable)
      P (fwPathLaw hD₂ (diracProba s₂)))
    (g : (ℝ≥0 × unitInterval) →ᵇ ℝ) :
    ∫ ω', (∫ p, g p ∂(pseudopath (fwProcess hD₁ (diracProba s₁) · ω')
      ((measurable_fwProcess hD₁ (diracProba s₁)).comp
        (measurable_id.prodMk measurable_const)).aemeasurable :
        Measure (ℝ≥0 × unitInterval))) ∂(fwPathLaw hD₁ (diracProba s₁)) =
      ∫ ω', (∫ p, g p ∂(pseudopath (fwProcess hD₂ (diracProba s₂) · ω')
        ((measurable_fwProcess hD₂ (diracProba s₂)).comp
          (measurable_id.prodMk measurable_const)).aemeasurable :
          Measure (ℝ≥0 × unitInterval))) ∂(fwPathLaw hD₂ (diracProba s₂)) := by
  let massUnit : SubprobMeasure → unitInterval := fun ρ ↦
    ⟨min 1 (ρ.1.mass : ℝ), ⟨le_min zero_le_one (NNReal.coe_nonneg _), min_le_left _ _⟩⟩
  have hmass_cont : Continuous massUnit :=
    (continuous_const.min continuous_subprobMeasure_mass_real).subtype_mk _
  have hmass_lim (s : unitInterval) : massUnit (limitingSubprobOfScalar μ r s) = s := by
    apply Subtype.ext; dsimp only [massUnit]
    rw [mass_limitingSubprobOfScalar, Real.coe_toNNReal (s : ℝ) s.2.1, min_eq_right s.2.2]
  have heq_meas := congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique
    (tendstoInDistribution_pseudopath_comp _ _ hmass_cont h1).tendsto
    (tendstoInDistribution_pseudopath_comp _ _ hmass_cont h2).tendsto)
  simp only [ProbabilityMeasure.coe_mk, Function.comp_def, hmass_lim] at heq_meas
  have hΨ_cont : Continuous (fun ψ : ProbabilityMeasure (ℝ≥0 × unitInterval) ↦
      ∫ p, g p ∂(ψ : Measure (ℝ≥0 × unitInterval))) :=
    continuous_iff_continuousAt.mpr fun _ ↦
      (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id) g
  rw [← integral_map (measurable_pseudopath_of_uncurry
      (measurable_fwProcess hD₁ (diracProba s₁))).aemeasurable hΨ_cont.aestronglyMeasurable,
    heq_meas, integral_map (measurable_pseudopath_of_uncurry
      (measurable_fwProcess hD₂ (diracProba s₂))).aemeasurable hΨ_cont.aestronglyMeasurable]

/-- **Distinct initial frequencies cannot share a Meyer–Zheng sub-probability limit**:
if `moranSubprobProcess N R` converges in distribution in the Meyer–Zheng topology to
`limitingSubprobOfScalar μ r ∘ fwProcess hD (diracProba s₁)`, then it cannot also converge to
`limitingSubprobOfScalar μ r ∘ fwProcess hD (diracProba s₂)` when `s₁ ≠ s₂`. -/
theorem not_tendstoInDistribution_pseudopath_subprob_of_init_ne
    (μ : PMF ℕ) (r : ℕ → ℝ) (R : ℕ → ℝ)
    (P : ∀ N, Measure ((ℕ → ℝ≥0) × (ℕ → MoranConfig N))) [∀ N, IsProbabilityMeasure (P N)]
    {D : ℝ} (hD : 0 ≤ D) {s₁ s₂ : unitInterval} (hne : s₁ ≠ s₂)
    (h1 : TendstoInDistribution (fun N ω ↦ pseudopath (moranSubprobProcess N R · ω)
      (measurable_moranSubprobProcess N R
        |>.comp (measurable_id.prodMk measurable_const)).aemeasurable) atTop
      (fun ω' ↦ pseudopath (fun t ↦ limitingSubprobOfScalar μ r (fwProcess hD (diracProba s₁) t ω'))
        (((continuous_limitingSubprobOfScalar μ r).measurable.comp
          (measurable_fwProcess hD (diracProba s₁))).comp
            (measurable_id.prodMk measurable_const)).aemeasurable)
      P (fwPathLaw hD (diracProba s₁))) :
    ¬ TendstoInDistribution (fun N ω ↦ pseudopath (moranSubprobProcess N R · ω)
      (measurable_moranSubprobProcess N R
        |>.comp (measurable_id.prodMk measurable_const)).aemeasurable) atTop
      (fun ω' ↦ pseudopath (fun t ↦ limitingSubprobOfScalar μ r (fwProcess hD (diracProba s₂) t ω'))
        (((continuous_limitingSubprobOfScalar μ r).measurable.comp
          (measurable_fwProcess hD (diracProba s₂))).comp
            (measurable_id.prodMk measurable_const)).aemeasurable)
      P (fwPathLaw hD (diracProba s₂)) := by
  intro h2
  have heq := integral_pseudopath_fwProcess_eq_of_tendstoInDistribution_subprob
    μ r R P hD hD s₁ s₂ h1 h2 unitSecondCoordBCF
  exact hne (Subtype.ext ((integral_expect_pseudopath_fwProcess_eq hD s₁).symm.trans
    (heq.trans (integral_expect_pseudopath_fwProcess_eq hD s₂))))

/-- **Distinct diffusion rates `D` vs `D / 2` cannot share a Meyer–Zheng sub-probability limit**:
for `0 < D`, if `moranSubprobProcess N R` converges in distribution in the Meyer–Zheng topology to
`limitingSubprobOfScalar μ r ∘ fwProcess hD (diracProba ⟨1 / 2, _⟩)`, then it cannot also converge
to `limitingSubprobOfScalar μ r ∘ fwProcess (D / 2) (diracProba ⟨1 / 2, _⟩)`. -/
theorem not_tendstoInDistribution_pseudopath_subprob_half_diffusion
    (μ : PMF ℕ) (r : ℕ → ℝ) (R : ℕ → ℝ)
    (P : ∀ N, Measure ((ℕ → ℝ≥0) × (ℕ → MoranConfig N))) [∀ N, IsProbabilityMeasure (P N)]
    {D : ℝ} (hD : 0 < D)
    (h1 : TendstoInDistribution (fun N ω ↦ pseudopath (moranSubprobProcess N R · ω)
      (measurable_moranSubprobProcess N R
        |>.comp (measurable_id.prodMk measurable_const)).aemeasurable) atTop
      (fun ω' ↦ pseudopath (fun t ↦ limitingSubprobOfScalar μ r
        (fwProcess hD.le (diracProba ⟨1 / 2, by norm_num⟩) t ω'))
        (((continuous_limitingSubprobOfScalar μ r).measurable.comp
          (measurable_fwProcess hD.le (diracProba ⟨1 / 2, by norm_num⟩))).comp
            (measurable_id.prodMk measurable_const)).aemeasurable)
      P (fwPathLaw hD.le (diracProba ⟨1 / 2, by norm_num⟩))) :
    ¬ TendstoInDistribution (fun N ω ↦ pseudopath (moranSubprobProcess N R · ω)
      (measurable_moranSubprobProcess N R
        |>.comp (measurable_id.prodMk measurable_const)).aemeasurable) atTop
      (fun ω' ↦ pseudopath (fun t ↦ limitingSubprobOfScalar μ r
        (fwProcess (by positivity : 0 ≤ D / 2) (diracProba ⟨1 / 2, by norm_num⟩) t ω'))
        (((continuous_limitingSubprobOfScalar μ r).measurable.comp
          (measurable_fwProcess (by positivity : 0 ≤ D / 2)
            (diracProba ⟨1 / 2, by norm_num⟩))).comp
            (measurable_id.prodMk measurable_const)).aemeasurable)
      P (fwPathLaw (by positivity : 0 ≤ D / 2) (diracProba ⟨1 / 2, by norm_num⟩)) := by
  intro h2
  let s₀ : unitInterval := ⟨1 / 2, by norm_num⟩
  have heq := integral_pseudopath_fwProcess_eq_of_tendstoInDistribution_subprob
    μ r R P hD.le (by positivity : 0 ≤ D / 2) s₀ s₀ h1 h2 unitCenteredSqBCF
  have hval : D / (2 * (2 * D + 1)) = (D / 2) / (2 * (2 * (D / 2) + 1)) :=
    (integral_expect_pseudopath_sq_sub_half_fwProcess_eq hD.le).symm.trans
      (heq.trans (integral_expect_pseudopath_sq_sub_half_fwProcess_eq (by positivity : 0 ≤ D / 2)))
  have hd1 : 2 * (2 * D + 1) ≠ 0 := by positivity
  have hd2 : 2 * (2 * (D / 2) + 1) ≠ 0 := by positivity
  field_simp at hval; linarith

end PseudopathMomentsAndIdentifiability

/-! ### 2. Quenched sub-probability Meyer–Zheng convergence bridge -/

section QuenchedSubprobBridge

private lemma tendstoUniformlyOn_lp2_driftAlignedProcessIcc {μ : PMF ℕ} {r : ℕ → ℝ}
    (hr_pos : ∀ k, 0 < r k) (hr_inj : Function.Injective r) {R : ℕ → ℝ}
    (hR_range : ∀ i, R i ∈ Set.range r) (hR_nn : ∀ i, 0 ≤ R i)
    (μ₀ : ∀ N, Measure (MoranConfig N)) [∀ N, IsProbabilityMeasure (μ₀ N)]
    (ht1 : ∀ {K : Set ℝ≥0}, IsCompact K → K ⊆ Set.Ioi (0 : ℝ≥0) →
      TendstoUniformlyOn (fun N t ↦ ∫ ω, ‖configCoordLp hr_inj N R (moranPath N t ω) -
        totalMassProcess r N R t ω • empWeightLp hr_inj N R‖ ∂(moranLaw N R (μ₀ N)))
        (fun _ ↦ 0) atTop K)
    (ht2 : ∀ {K : Set ℝ≥0}, IsCompact K → K ⊆ Set.Ioi (0 : ℝ≥0) →
      TendstoUniformlyOn (fun N t ↦ ∫ ω, ‖totalMassProcess r N R t ω • empWeightLp hr_inj N R -
        driftAlignedProcess r N R t ω • empWeightLp hr_inj N R‖ ∂(moranLaw N R (μ₀ N)))
        (fun _ ↦ 0) atTop K)
    (ht3 : ∀ K : Set ℝ≥0, TendstoUniformlyOn
      (fun N t ↦ ∫ ω, ‖driftAlignedProcess r N R t ω • empWeightLp hr_inj N R -
        driftAlignedProcess r N R t ω • rateWeightLp μ‖ ∂(moranLaw N R (μ₀ N)))
      (fun _ ↦ 0) atTop K)
    {K : Set ℝ≥0} (hK : IsCompact K) (hK_pos : K ⊆ Set.Ioi (0 : ℝ≥0)) :
    TendstoUniformlyOn (fun N t ↦ ∫ ω, ‖configCoordLp hr_inj N R (moranPath N t ω) -
      (driftAlignedProcessIcc r N R t ω : ℝ) • rateWeightLp μ‖ ∂(moranLaw N R (μ₀ N)))
      (fun _ ↦ 0) atTop K := by
  have h123 := ((ht1 hK hK_pos).add (ht2 hK hK_pos)).add (ht3 K)
  rw [Metric.tendstoUniformlyOn_iff] at h123 ⊢; intro ε hε
  filter_upwards [eventually_ge_atTop 1, h123 ε hε] with N hN hN_lt t htK
  have hint (f g : MoranConfig N → lp (fun _ : ℕ ↦ ℝ) 2) :
      Integrable (fun ω ↦ ‖f (moranPath N t ω) - g (moranPath N t ω)‖) (moranLaw N R (μ₀ N)) :=
    integrable_comp_moranPath (fun i _ ↦ hR_nn i) (μ₀ N) (fun σ ↦ ‖f σ - g σ‖) t
  have hi0 := hint (configCoordLp hr_inj N R)
    (fun σ ↦ (driftAlignedScalarIcc r N R (configCoord r N R σ) : ℝ) • rateWeightLp μ)
  have hi1 := hint (configCoordLp hr_inj N R)
    (fun σ ↦ totalMass r N R (configCoord r N R σ) • empWeightLp hr_inj N R)
  have hi2 := hint (fun σ ↦ totalMass r N R (configCoord r N R σ) • empWeightLp hr_inj N R)
    (fun σ ↦ driftAlignedScalar r N R (configCoord r N R σ) • empWeightLp hr_inj N R)
  have hi3 := hint (fun σ ↦ driftAlignedScalar r N R (configCoord r N R σ) • empWeightLp hr_inj N R)
    (fun σ ↦ driftAlignedScalar r N R (configCoord r N R σ) • rateWeightLp μ)
  have hint_le : (∫ ω, ‖configCoordLp hr_inj N R (moranPath N t ω) -
        (driftAlignedProcessIcc r N R t ω : ℝ) • rateWeightLp μ‖ ∂(moranLaw N R (μ₀ N))) ≤
      ((∫ ω, ‖configCoordLp hr_inj N R (moranPath N t ω) -
          totalMassProcess r N R t ω • empWeightLp hr_inj N R‖ ∂(moranLaw N R (μ₀ N))) +
        (∫ ω, ‖totalMassProcess r N R t ω • empWeightLp hr_inj N R -
          driftAlignedProcess r N R t ω • empWeightLp hr_inj N R‖ ∂(moranLaw N R (μ₀ N)))) +
      (∫ ω, ‖driftAlignedProcess r N R t ω • empWeightLp hr_inj N R -
          driftAlignedProcess r N R t ω • rateWeightLp μ‖ ∂(moranLaw N R (μ₀ N))) := by
    simp only [driftAlignedProcessIcc_def, totalMassProcess_def, driftAlignedProcess_def,
      moranCoordProcess_def]
    refine (integral_mono hi0 ((hi1.add hi2).add hi3) fun ω ↦ ?_).trans_eq
      ((integral_add (hi1.add hi2) hi3).trans (congrArg (· + _) (integral_add hi1 hi2)))
    dsimp only [Pi.add_apply]
    rw [coe_driftAlignedScalarIcc_of_inStateBox hr_pos hr_inj hN (fun i _ ↦ hR_range i)
      (inStateBox_configCoord r N R (moranPath N t ω))]
    exact (norm_sub_le_norm_sub_add_norm_sub _
      (driftAlignedScalar r N R (configCoord r N R (moranPath N t ω)) • empWeightLp hr_inj N R)
      _).trans (add_le_add (norm_sub_le_norm_sub_add_norm_sub _
        (totalMass r N R (configCoord r N R (moranPath N t ω)) • empWeightLp hr_inj N R) _) le_rfl)
  have hlt := hN_lt t htK
  simp only [Pi.add_apply, add_zero, Real.dist_eq, zero_sub, abs_neg] at hlt
  rw [abs_of_nonneg (add_nonneg (add_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)
    (integral_nonneg fun _ ↦ norm_nonneg _)) (integral_nonneg fun _ ↦ norm_nonneg _))] at hlt
  rw [Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  exact hint_le.trans_lt hlt

private lemma ae_tendstoInDistribution_pseudopath_moranSubprobProcess_of_init_tendsto
    {μ : PMF ℕ} {r : ℕ → ℝ} (h : AssumptionOne μ r) :
    ∀ᵐ R ∂disorderLaw μ r,
      ∃ (hR_nn : ∀ i, 0 ≤ R i),
        ∀ (σ₀ : ∀ N, MoranConfig N) (ν : SubprobMeasure) (s₀ : unitInterval),
          effectiveInitMass μ r ν.1 = (s₀ : ℝ) →
          Tendsto (fun N ↦ configSubprob N R (σ₀ N)) atTop (𝓝 ν) →
          let _ : ∀ N, IsProbabilityMeasure (moranLawDirac N R (σ₀ N)) := fun N ↦
            isProbabilityMeasure_moranLawDirac (R := R) (fun i _ ↦ hR_nn i) (σ₀ N)
          let hD : 0 ≤ diffusionConst μ r := (diffusionConst_pos h).le
          TendstoInDistribution (fun N ω ↦ pseudopath (moranSubprobProcess N R · ω)
            (measurable_moranSubprobProcess N R
              |>.comp (measurable_id.prodMk measurable_const)).aemeasurable) atTop
            (fun ω' ↦ pseudopath (fun t ↦ limitingSubprobOfScalar μ r
              (fwProcess hD (diracProba s₀) t ω'))
              (((continuous_limitingSubprobOfScalar μ r).measurable.comp
                (measurable_fwProcess hD (diracProba s₀))).comp
                  (measurable_id.prodMk measurable_const)).aemeasurable)
            (fun N ↦ moranLawDirac N R (σ₀ N)) (fwPathLaw hD (diracProba s₀)) := by
  filter_upwards [ae_mem_range_disorderLaw μ r, ae_tendsto_l1_empWeight μ h.injective,
    ae_tendstoUniformlyOn_term1 h, ae_tendstoUniformlyOn_term2 h,
    ae_tendstoUniformlyOn_term3 h, ae_tendsto_driftAlignedProcess_zero_of_init_tendsto h,
    ae_tendstoInDistribution_pseudopath_driftAlignedProcessIcc h] with
    R hR_range hl1_emp ht1 ht2 ht3 hinit0 ⟨hR_nn, hMZ_drift⟩
  refine ⟨hR_nn, ?_⟩; intro σ₀ ν s₀ hs₀ hsub_tend _
  let μ₀ : ∀ N, Measure (MoranConfig N) := fun N ↦ Measure.dirac (σ₀ N)
  have _ : ∀ N, IsProbabilityMeasure (μ₀ N) := fun _ ↦ Measure.dirac.isProbabilityMeasure
  have _ : ∀ N, IsProbabilityMeasure (moranLaw N R (μ₀ N)) := fun N ↦
    isProbabilityMeasure_moranLaw (fun i _ ↦ hR_nn i) (μ₀ N)
  have hmeas_tend : Tendsto (fun N ↦ configMeasure N R (σ₀ N)) atTop (𝓝 ν.1) := by
    simpa only [Function.comp_def, val_configSubprob] using
      continuous_subprobMeasure_val.continuousAt.tendsto.comp hsub_tend
  have hinit_L1 : ∀ g : ℝ →ᵇ ℝ, Tendsto
      (fun N ↦ ∫ ω, |∫ x, g x ∂(moranMeasureProcess N R 0 ω : Measure ℝ) -
        ∫ x, g x ∂(ν.1 : Measure ℝ)| ∂(moranLaw N R (μ₀ N))) atTop (𝓝 0) := fun g ↦ by
    simp_rw [show ∀ N, (∫ ω, |∫ x, g x ∂(moranMeasureProcess N R 0 ω : Measure ℝ) -
        ∫ x, g x ∂(ν.1 : Measure ℝ)| ∂(moranLaw N R (μ₀ N))) =
        |(∫ x, g x ∂(configMeasure N R (σ₀ N) : Measure ℝ)) -
          ∫ x, g x ∂(ν.1 : Measure ℝ)| from fun N ↦ by
      simp_rw [moranMeasureProcess_zero]
      have h1 := integral_uniformizedCTMC_eq_exp_smul_mulVec (moranGenerator N R)
        (isMarkovGenerator_moranGenerator (fun i _ ↦ hR_nn i)) (σ₀ N) 0
        (fun σ ↦ |(∫ x, g x ∂(configMeasure N R σ : Measure ℝ)) - ∫ x, g x ∂(ν.1 : Measure ℝ)|)
      simpa only [μ₀, moranLaw_of_nonneg (fun i _ ↦ hR_nn i), uniformizedCTMCLawDirac_def,
        uniformizedCTMC_zero, NNReal.coe_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
        using h1]
    simpa only [sub_self, abs_zero] using
      (((FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hmeas_tend) g).sub_const
        (∫ x, g x ∂(ν.1 : Measure ℝ))).abs
  obtain ⟨_, _, hinit_icc⟩ := hinit0 μ₀ ν.1 hinit_L1
  have hMZ_s := hMZ_drift μ₀ (diracProba s₀) fun f ↦ by
    rw [show ((diracProba s₀ : ProbabilityMeasure unitInterval) : Measure unitInterval) =
      Measure.dirac s₀ from rfl, integral_dirac,
      ← Subtype.ext ((coe_effectiveInitMassIcc _ _ _).trans hs₀)]
    simp_rw [show ∀ N (ω : (ℕ → ℝ≥0) × (ℕ → MoranConfig N)),
      driftAlignedProcessIcc r N R 0 ω = ⟨max 0 (min 1 (driftAlignedProcess r N R 0 ω)),
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩ from fun N ω ↦ by
      rw [driftAlignedProcessIcc_def, driftAlignedScalarIcc_def, moranCoordProcess_zero,
        driftAlignedProcess_zero]]
    exact hinit_icc f
  have hres := tendstoInDistribution_pseudopath_moranSubprobProcess_of_lp2 μ h.injective hR_range
    hl1_emp μ₀ (fun N ↦ measurable_driftAlignedProcessIcc r N R)
    (measurable_fwProcess (diffusionConst_pos h).le (diracProba s₀))
    (fun hK hK_pos ↦ tendstoUniformlyOn_lp2_driftAlignedProcessIcc h.pos h.injective hR_range
      hR_nn μ₀ (ht1 μ₀) (ht2 μ₀) (ht3 μ₀) hK hK_pos) hMZ_s
  simpa only [show (fun N ↦ moranLaw N R (μ₀ N)) = fun N ↦ moranLawDirac N R (σ₀ N) from
    funext fun N ↦ (moranLawDirac_def N R (σ₀ N)).symm] using hres

private def ceRate (k : ℕ) : ℝ := (k : ℝ) + 1
private lemma ceRate_pos (k : ℕ) : 0 < ceRate k := by dsimp only [ceRate]; positivity
private lemma ceRate_injective : Function.Injective ceRate :=
  fun _ _ h ↦ by dsimp only [ceRate] at h; exact_mod_cast add_right_cancel h

private def halfDiracOneWeight (k : ℕ) : ℝ := if k = 0 then 1 / 2 else 0
private lemma summable_halfDiracOneWeight : Summable halfDiracOneWeight :=
  summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
    dsimp only [halfDiracOneWeight]; exact ite_eq_right fun h0 ↦ hk (Finset.mem_singleton.mpr h0)

private def halfDiracOneSubprob : SubprobMeasure :=
  subprobFromWeightsSubprob ceRate halfDiracOneWeight
    (fun _ ↦ by dsimp only [halfDiracOneWeight]; split_ifs <;> norm_num)
    summable_halfDiracOneWeight (by
      rw [tsum_eq_single 0 fun k hk ↦ by dsimp only [halfDiracOneWeight]; exact ite_eq_right hk]
      simp [halfDiracOneWeight]; norm_num)

private lemma toMeasure_halfDiracOneSubprob :
    (halfDiracOneSubprob.1 : Measure ℝ) = ENNReal.ofReal (1 / 2) • Measure.dirac 1 := by
  ext A hA
  rw [halfDiracOneSubprob, val_subprobFromWeightsSubprob, toMeasure_subprobFromWeights,
    Measure.sum_apply _ hA, tsum_eq_single (0 : ℕ) fun k hk ↦ by
      have h0 : halfDiracOneWeight k = 0 := ite_eq_right hk
      rw [h0, ENNReal.ofReal_zero, zero_smul, FunLike.coe_zero, Pi.zero_apply]]
  have h0 : halfDiracOneWeight 0 = 1 / 2 := rfl
  have hr0 : ceRate 0 = 1 := by norm_num [ceRate]
  rw [h0, hr0]

private lemma real_Ioi_halfDiracOneSubprob :
    ((halfDiracOneSubprob.1 : Measure ℝ).real (Set.Ioi 0)) = 1 / 2 := by
  rw [Measure.real, toMeasure_halfDiracOneSubprob, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_Ioi.mpr zero_lt_one), mul_one,
    ENNReal.toReal_ofReal (by norm_num)]

private lemma tendsto_configSubprob_halfDiracOne {R : ℕ → ℝ}
    (hR_range : ∀ i, R i ∈ Set.range ceRate) (σ : ∀ N, MoranConfig N)
    (hσ_one : ∀ N (i : Fin N), σ N i = true → R i.val = 1)
    (hσ_tend : Tendsto
      (fun N : ℕ ↦ ((Finset.univ.filter fun i : Fin N ↦ σ N i = true).card : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / 2 : ℝ))) :
    Tendsto (fun N ↦ configSubprob N R (σ N)) atTop (𝓝 halfDiracOneSubprob) := by
  have hr0 : ceRate 0 = 1 := by norm_num [ceRate]
  have hcoord_eq (N k : ℕ) : configCoord ceRate N R (σ N) k =
      if k = 0 then ((Finset.univ.filter fun i : Fin N ↦ σ N i = true).card : ℝ) / (N : ℝ)
      else 0 := by
    classical
    rw [configCoord_def]
    by_cases hk : k = 0
    · subst hk; rw [ite_eq_left rfl]; congr 1
      have hflt : (Finset.univ.filter fun i : Fin N ↦ σ N i = true ∧ R i.val = ceRate 0) =
          Finset.univ.filter fun i : Fin N ↦ σ N i = true := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
        intro hσi; exact (hσ_one N i hσi).trans hr0.symm
      rw [hflt]
    · rw [ite_eq_right hk]
      have hemp : (Finset.univ.filter fun i : Fin N ↦ σ N i = true ∧ R i.val = ceRate k) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun i _ hcon ↦
          hk (ceRate_injective (hcon.2.symm.trans ((hσ_one N i hcon.1).trans hr0.symm)))
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
  have hl1 : Tendsto
      (fun N ↦ ∑' k, |configCoord ceRate N R (σ N) k - halfDiracOneWeight k|) atTop (𝓝 0) := by
    have heq (N : ℕ) : (∑' k, |configCoord ceRate N R (σ N) k - halfDiracOneWeight k|) =
        |((Finset.univ.filter fun i : Fin N ↦ σ N i = true).card : ℝ) / (N : ℝ) - 1 / 2| := by
      rw [tsum_eq_single (0 : ℕ) fun k hk ↦ by
        have h2 : halfDiracOneWeight k = 0 := ite_eq_right hk
        rw [hcoord_eq N k, ite_eq_right hk, h2, sub_zero, abs_zero]]
      rw [hcoord_eq N 0, ite_eq_left rfl]; rfl
    simp_rw [heq]; simpa only [sub_self, abs_zero] using (hσ_tend.sub_const (1 / 2 : ℝ)).abs
  rw [tendsto_subtype_rng, FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f; rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hl1) (ε / (‖f‖ + 1)) (div_pos hε (by positivity))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [Real.dist_eq, val_configSubprob,
    configMeasure_eq_subprobFromWeights_configCoord ceRate_injective (fun i _ ↦ hR_range i) (σ N),
    halfDiracOneSubprob, val_subprobFromWeightsSubprob]
  have hbd := abs_integral_subprobFromWeights_sub_le ceRate
    (configCoord_nonneg ceRate N R (σ N)) (summable_configCoord ceRate_injective N R (σ N))
    (fun _ ↦ by dsimp only [halfDiracOneWeight]; split_ifs <;> norm_num)
    summable_halfDiracOneWeight f
  have hlt := hN₀ N hN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ ↦ abs_nonneg _)] at hlt
  exact hbd.trans_lt ((mul_le_mul_of_nonneg_right (by linarith : ‖f‖ ≤ ‖f‖ + 1)
    (tsum_nonneg fun _ ↦ abs_nonneg _)).trans_lt
    ((mul_lt_mul_of_pos_left hlt (by positivity)).trans_eq (mul_div_cancel₀ ε (by positivity))))

end QuenchedSubprobBridge

/-! ### 3. Counterexample 1: off-manifold initial condition `S(0) = ν(ℝ₊)` -/

section CounterexampleOne

private def ce1PMFRaw : ℕ → ℝ≥0∞
  | 0 => 1 / 2
  | 1 => 1 / 2
  | _ + 2 => 0

private def ce1PMF : PMF ℕ := ⟨ce1PMFRaw, by
  have hsum : HasSum ce1PMFRaw (∑ k ∈ ({0, 1} : Finset ℕ), ce1PMFRaw k) :=
    hasSum_sum_of_ne_finset_zero fun k hk ↦ by
      rcases k with _ | _ | m
      · exact absurd (Finset.mem_insert_self 0 {1}) hk
      · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)) hk
      · rfl
  have hval : (∑ k ∈ ({0, 1} : Finset ℕ), ce1PMFRaw k) = 1 := by
    rw [Finset.sum_pair (by norm_num)]; exact ENNReal.add_halves 1
  rwa [hval] at hsum⟩

private lemma assumptionOne_ce1 : AssumptionOne ce1PMF ceRate := by
  refine assumptionOne_of_finite_support ceRate_pos ceRate_injective
    ((({0, 1} : Finset ℕ).finite_toSet).subset fun k hk ↦ ?_)
  rcases k with _ | _ | m
  · exact Finset.mem_insert_self 0 {1}
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)
  · exact absurd rfl hk

private lemma diffusionConst_ce1 : diffusionConst ce1PMF ceRate = 4 / 3 := by
  have hinv : invDiffusionConst ce1PMF ceRate = 3 / 4 := by
    rw [invDiffusionConst_def, tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun k hk ↦ by
      rcases k with _ | _ | m
      · exact absurd (Finset.mem_insert_self 0 {1}) hk
      · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)) hk
      · have hzero : ce1PMF (m + 2) = 0 := rfl; simp [hzero]]
    rw [Finset.sum_pair (by norm_num)]
    have h0 : (ce1PMF 0).toReal = 1 / 2 := by rw [show ce1PMF 0 = 1 / 2 from rfl]; norm_num
    have h1 : (ce1PMF 1).toReal = 1 / 2 := by rw [show ce1PMF 1 = 1 / 2 from rfl]; norm_num
    have hr0 : ceRate 0 = 1 := by norm_num [ceRate]
    have hr1 : ceRate 1 = 2 := by norm_num [ceRate]
    rw [h0, h1, hr0, hr1]; norm_num
  rw [diffusionConst_def, hinv]; norm_num

/-- **Counterexample 1 to `arXiv:2402.01333v2` Theorem 1.2 eq. (1.13) (off-manifold `S(0)`)**:
for `μ = (1/2) δ₁ + (1/2) δ₂` (`D = 4 / 3`) and deterministic initial configurations
`σ₀ R N i := decide (R i = 1)`, `configSubprob N R (σ₀ R N)` converges almost surely to
`ν = (1/2) δ₁` with total mass `ν(ℝ₊) = 1 / 2`, whereas `effectiveInitMass μ r ν.1 = 2 / 3 ≠ 1 / 2`,
`moranSubprobProcess N R` converges in Meyer–Zheng distribution to the Fisher–Wright limit started
at `2 / 3`, and does NOT converge in Meyer–Zheng distribution to the limit started at `1 / 2`. -/
theorem exists_counterexample_thm_1_2_off_manifold_init :
    ∃ (μ : PMF ℕ) (r : ℕ → ℝ) (σ₀ : (ℕ → ℝ) → ∀ N, MoranConfig N) (ν : SubprobMeasure),
      AssumptionOne μ r ∧
      μ 0 = 1 / 2 ∧ μ 1 = 1 / 2 ∧ (∀ k, μ (k + 2) = 0) ∧
      diffusionConst μ r = 4 / 3 ∧
      ((ν.1 : Measure ℝ).real (Set.Ioi 0)) = 1 / 2 ∧
      effectiveInitMass μ r ν.1 = 2 / 3 ∧
      effectiveInitMass μ r ν.1 ≠ ((ν.1 : Measure ℝ).real (Set.Ioi 0)) ∧
      ∃ (hD : 0 ≤ diffusionConst μ r),
        ∀ᵐ R ∂disorderLaw μ r,
          ∃ (hR_nn : ∀ i, 0 ≤ R i),
            let _ : ∀ N, IsProbabilityMeasure (moranLawDirac N R (σ₀ R N)) := fun N ↦
              isProbabilityMeasure_moranLawDirac (R := R) (fun i _ ↦ hR_nn i) (σ₀ R N)
            Tendsto (fun N ↦ configSubprob N R (σ₀ R N)) atTop (𝓝 ν) ∧
            TendstoInDistribution (fun N ω ↦ pseudopath (moranSubprobProcess N R · ω)
              (measurable_moranSubprobProcess N R
                |>.comp (measurable_id.prodMk measurable_const)).aemeasurable) atTop
              (fun ω' ↦ pseudopath (fun t ↦ limitingSubprobOfScalar μ r
                (fwProcess hD (diracProba ⟨2 / 3, by norm_num⟩) t ω'))
                (((continuous_limitingSubprobOfScalar μ r).measurable.comp
                  (measurable_fwProcess hD (diracProba ⟨2 / 3, by norm_num⟩))).comp
                    (measurable_id.prodMk measurable_const)).aemeasurable)
              (fun N ↦ moranLawDirac N R (σ₀ R N))
              (fwPathLaw hD (diracProba ⟨2 / 3, by norm_num⟩)) ∧
            ¬ TendstoInDistribution (fun N ω ↦ pseudopath (moranSubprobProcess N R · ω)
              (measurable_moranSubprobProcess N R
                |>.comp (measurable_id.prodMk measurable_const)).aemeasurable) atTop
              (fun ω' ↦ pseudopath (fun t ↦ limitingSubprobOfScalar μ r
                (fwProcess hD (diracProba ⟨1 / 2, by norm_num⟩) t ω'))
                (((continuous_limitingSubprobOfScalar μ r).measurable.comp
                  (measurable_fwProcess hD (diracProba ⟨1 / 2, by norm_num⟩))).comp
                    (measurable_id.prodMk measurable_const)).aemeasurable)
              (fun N ↦ moranLawDirac N R (σ₀ R N))
              (fwPathLaw hD (diracProba ⟨1 / 2, by norm_num⟩)) := by
  let σ₀ : (ℕ → ℝ) → ∀ N, MoranConfig N := fun R N i ↦ decide (R i.val = 1)
  have hν_eff : effectiveInitMass ce1PMF ceRate halfDiracOneSubprob.1 = 2 / 3 := by
    have hrest : (Measure.dirac (1 : ℝ)).restrict (Set.Ioi 0) = Measure.dirac 1 :=
      Measure.restrict_eq_self_of_ae_mem ((ae_dirac_iff measurableSet_Ioi).mpr zero_lt_one)
    rw [effectiveInitMass_def, diffusionConst_ce1, toMeasure_halfDiracOneSubprob,
      Measure.restrict_smul, integral_smul_measure, hrest, integral_dirac,
      ENNReal.toReal_ofReal (by norm_num), smul_eq_mul, inv_one, mul_one]
    norm_num
  have hD : 0 ≤ diffusionConst ce1PMF ceRate := (diffusionConst_pos assumptionOne_ce1).le
  refine ⟨ce1PMF, ceRate, σ₀, halfDiracOneSubprob, assumptionOne_ce1, rfl, rfl, fun _ ↦ rfl,
    diffusionConst_ce1, real_Ioi_halfDiracOneSubprob, hν_eff,
    by rw [hν_eff, real_Ioi_halfDiracOneSubprob]; norm_num, hD, ?_⟩
  filter_upwards [ae_mem_range_disorderLaw ce1PMF ceRate,
    ae_tendsto_empWeight_coord ce1PMF ceRate_injective 0,
    ae_tendstoInDistribution_pseudopath_moranSubprobProcess_of_init_tendsto assumptionOne_ce1]
    with R hR_range hemp0 ⟨hR_nn, hbridge⟩
  refine ⟨hR_nn, ?_⟩; intro _
  have hσ_tend : Tendsto
      (fun N : ℕ ↦ ((Finset.univ.filter fun i : Fin N ↦ σ₀ R N i = true).card : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
    have heq (N : ℕ) : ((Finset.univ.filter fun i : Fin N ↦ σ₀ R N i = true).card : ℝ) / N =
        empWeight ceRate N R 0 := by
      classical
      rw [empWeight_def, empCount_def]; congr 1
      have hr0 : ceRate 0 = 1 := by norm_num [ceRate]
      exact congrArg Nat.cast (Finset.card_bij (fun i _ ↦ i.val)
        (fun i hi ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr i.isLt, (of_decide_eq_true hi).trans hr0.symm⟩)
        (fun _ _ _ _ hij ↦ Fin.ext hij)
        (fun i hi ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at hi
          exact ⟨⟨i, hi.1⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, decide_eq_true (hi.2.trans hr0)⟩, rfl⟩))
    simp_rw [heq]
    have hμ0 : (ce1PMF 0).toReal = 1 / 2 := by rw [show ce1PMF 0 = 1 / 2 from rfl]; norm_num
    rwa [hμ0] at hemp0
  have hsub_tend := tendsto_configSubprob_halfDiracOne hR_range (σ₀ R)
    (fun _ i hi ↦ of_decide_eq_true hi) hσ_tend
  have hconv := hbridge (σ₀ R) halfDiracOneSubprob ⟨2 / 3, by norm_num⟩ hν_eff hsub_tend
  exact ⟨hsub_tend, hconv, not_tendstoInDistribution_pseudopath_subprob_of_init_ne
    ce1PMF ceRate R (fun N ↦ moranLawDirac N R (σ₀ R N)) hD
    (fun h ↦ by have := congrArg Subtype.val h; norm_num at this) hconv⟩

end CounterexampleOne

/-! ### 4. Counterexample 2: factor-of-two normalization in the limiting Itô SDE -/

section CounterexampleTwo

private lemma diffusionConst_pure_zero : diffusionConst (PMF.pure 0) ceRate = 1 := by
  have hinv : invDiffusionConst (PMF.pure 0) ceRate = 1 := by
    rw [invDiffusionConst_def, tsum_eq_single (0 : ℕ) fun k hk ↦ by simp [PMF.pure_apply, hk]]
    have hr0 : ceRate 0 = 1 := by norm_num [ceRate]
    simp [hr0]
  rw [diffusionConst_def, hinv, inv_one]

private lemma ae_eq_one_disorderLaw_pure_zero :
    ∀ᵐ R ∂disorderLaw (PMF.pure 0) ceRate, ∀ i : ℕ, R i = 1 := by
  rw [ae_all_iff]; intro i
  have hmp : MeasurePreserving (fun R : ℕ → ℝ ↦ R i)
      (disorderLaw (PMF.pure 0) ceRate) (rateLaw (PMF.pure 0) ceRate) := by
    rw [disorderLaw_def]
    exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ rateLaw (PMF.pure 0) ceRate) i
  have hae : ∀ᵐ x ∂rateLaw (PMF.pure 0) ceRate, x = 1 := by
    rw [rateLaw_def, PMF.toMeasure_pure, Measure.map_dirac (f := ceRate) 0,
      ae_dirac_iff (measurableSet_singleton _)]
    norm_num [ceRate]
  exact hmp.quasiMeasurePreserving.ae hae

private lemma even_filter_card_div_tendsto :
    Tendsto
      (fun N : ℕ ↦ ((Finset.univ.filter fun i : Fin N ↦ i.val % 2 = 0).card : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / 2 : ℝ)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_of_max_le_right hN
  set c : ℕ := (Finset.univ.filter fun i : Fin N ↦ i.val % 2 = 0).card
  have hc_lo : N / 2 ≤ c := (Fintype.card_fin (N / 2)).symm.trans_le
    (Finset.card_le_card_of_injOn
      (fun j : Fin (N / 2) ↦ (⟨2 * j.val, by have := j.isLt; omega⟩ : Fin N))
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩))
      (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
  have hc_hi : c ≤ (N + 1) / 2 := (Finset.card_le_card_of_injOn
    (fun i : Fin N ↦ (⟨i.val / 2, by have := i.isLt; omega⟩ : Fin ((N + 1) / 2)))
    (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
    (fun _ hi₁ _ hi₂ h ↦ by
      rw [Finset.mem_coe, Finset.mem_filter] at hi₁ hi₂
      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega))).trans_eq
    (Fintype.card_fin ((N + 1) / 2))
  have hnum : |2 * (c : ℝ) - N| ≤ 1 := by
    have h1 : (N : ℝ) ≤ 2 * ((N / 2 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : N ≤ 2 * (N / 2) + 1)
    have h2 : ((N / 2 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc_lo
    have h3 : 2 * (((N + 1) / 2 : ℕ) : ℝ) ≤ (N : ℝ) + 1 := by
      exact_mod_cast (by omega : 2 * ((N + 1) / 2) ≤ N + 1)
    have h4 : (c : ℝ) ≤ ((N + 1) / 2 : ℕ) := by exact_mod_cast hc_hi
    rw [abs_le]; constructor <;> linarith
  have hdiv : (c : ℝ) / N - 1 / 2 = (2 * (c : ℝ) - N) / (2 * N) := by field_simp
  have habs : |(c : ℝ) / N - 1 / 2| ≤ 1 / ((N : ℝ) + 1) := by
    rw [hdiv, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * N)]
    exact (div_le_div_of_nonneg_right hnum (by positivity)).trans
      (one_div_le_one_div_of_le (by positivity) (by linarith))
  rw [Real.dist_eq]
  exact (habs.trans (one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast Nat.add_le_add_right (le_of_max_le_left hN) 1))).trans_lt hN₀

/-- **Counterexample 2 to `arXiv:2402.01333v2` Theorem 1.2 eq. (1.13) (SDE factor of 2)**:
for `r_k = k + 1`, `μ = δ₀` (`AssumptionOne μ r`, `D = 1`), and alternating initial configurations
`σ₀ N i := decide (i.val % 2 = 0)` converging on-manifold to
`ν = (1 / 2) • rateLawFiniteMeasure μ r` (`ν(ℝ₊) = 1 / 2 = effectiveInitMass μ r ν.1`):
(a) the literal Itô SDE `dS(t) = √(D S(t)(1 - S(t))) dW(t)` has generator `(D / 2) s(1 - s) f''(s)`
    (`fwSemigroup (D / 2)`), differing by a factor of `2` from the true Moran limit generator
    `D s(1 - s) f''(s)` (`fwSemigroup D`, Itô SDE `dS(t) = √(2 D S(t)(1 - S(t))) dW(t)`), and has
    distinct transition laws and centered second moments;
(b) almost surely in `R`, `moranSubprobProcess N R` converges in Meyer–Zheng distribution to
    `limitingSubprobOfScalar μ r ∘ fwProcess hD (diracProba ⟨1 / 2, _⟩)` and does NOT converge in
    Meyer–Zheng distribution to
    `limitingSubprobOfScalar μ r ∘ fwProcess (D / 2) (diracProba ⟨1 / 2, _⟩)`. -/
theorem exists_counterexample_thm_1_2_sde_factor_two :
    ∃ (μ : PMF ℕ) (r : ℕ → ℝ) (σ₀ : ∀ N, MoranConfig N) (ν : SubprobMeasure),
      AssumptionOne μ r ∧
      diffusionConst μ r = 1 ∧
      ν.1 = (1 / 2 : ℝ≥0) • rateLawFiniteMeasure μ r ∧
      ((ν.1 : Measure ℝ).real (Set.Ioi 0)) = 1 / 2 ∧
      effectiveInitMass μ r ν.1 = 1 / 2 ∧
      ∃ (hD : 0 ≤ diffusionConst μ r) (hD_half : 0 ≤ diffusionConst μ r / 2),
        (∀ s : unitInterval,
          (1 / 2 : ℝ) * (Real.sqrt (diffusionConst μ r * (s : ℝ) * (1 - (s : ℝ)))) ^ 2 =
            (diffusionConst μ r / 2) * (s : ℝ) * (1 - (s : ℝ)) ∧
          (1 / 2 : ℝ) * (Real.sqrt (2 * diffusionConst μ r * (s : ℝ) * (1 - (s : ℝ)))) ^ 2 =
            diffusionConst μ r * (s : ℝ) * (1 - (s : ℝ))) ∧
        (∀ (f : C(unitInterval, ℝ)) (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
            (hfg : ∀ s : unitInterval, f s = g (s : ℝ)) (s : unitInterval),
          (fwSemigroup hD_half).toStronglyContinuousSemigroup.generator
              ⟨f, mem_domain_fwSemigroup_of_contDiff_two hD_half hg hfg⟩ s =
            (diffusionConst μ r / 2) * (s : ℝ) * (1 - (s : ℝ)) * deriv (deriv g) (s : ℝ) ∧
          (fwSemigroup hD).toStronglyContinuousSemigroup.generator
              ⟨f, mem_domain_fwSemigroup_of_contDiff_two hD hg hfg⟩ s =
            diffusionConst μ r * (s : ℝ) * (1 - (s : ℝ)) * deriv (deriv g) (s : ℝ)) ∧
        (∀ {t : ℝ≥0}, 0 < t → ∀ {s : unitInterval}, 0 < (s : ℝ) → (s : ℝ) < 1 →
          fwKernel hD t s ≠ fwKernel hD_half t s) ∧
        (∀ t : ℝ≥0,
          ∫ ω, ((fwProcess hD (diracProba ⟨1 / 2, by norm_num⟩) t ω : ℝ) - 1 / 2) ^ 2
              ∂(fwPathLaw hD (diracProba ⟨1 / 2, by norm_num⟩)) =
            (1 / 4 : ℝ) * (1 - Real.exp (-2 * (t : ℝ))) ∧
          ∫ ω, ((fwProcess hD_half (diracProba ⟨1 / 2, by norm_num⟩) t ω : ℝ) - 1 / 2) ^ 2
              ∂(fwPathLaw hD_half (diracProba ⟨1 / 2, by norm_num⟩)) =
            (1 / 4 : ℝ) * (1 - Real.exp (-(t : ℝ)))) ∧
        ((1 / 4 : ℝ) * (1 - Real.exp (-2 : ℝ)) ≠ (1 / 4 : ℝ) * (1 - Real.exp (-1 : ℝ))) ∧
        ∀ᵐ R ∂disorderLaw μ r,
          ∃ (hR_nn : ∀ i, 0 ≤ R i),
            let _ : ∀ N, IsProbabilityMeasure (moranLawDirac N R (σ₀ N)) := fun N ↦
              isProbabilityMeasure_moranLawDirac (R := R) (fun i _ ↦ hR_nn i) (σ₀ N)
            Tendsto (fun N ↦ configSubprob N R (σ₀ N)) atTop (𝓝 ν) ∧
            TendstoInDistribution (fun N ω ↦ pseudopath (moranSubprobProcess N R · ω)
              (measurable_moranSubprobProcess N R
                |>.comp (measurable_id.prodMk measurable_const)).aemeasurable) atTop
              (fun ω' ↦ pseudopath (fun t ↦ limitingSubprobOfScalar μ r
                (fwProcess hD (diracProba ⟨1 / 2, by norm_num⟩) t ω'))
                (((continuous_limitingSubprobOfScalar μ r).measurable.comp
                  (measurable_fwProcess hD (diracProba ⟨1 / 2, by norm_num⟩))).comp
                    (measurable_id.prodMk measurable_const)).aemeasurable)
              (fun N ↦ moranLawDirac N R (σ₀ N))
              (fwPathLaw hD (diracProba ⟨1 / 2, by norm_num⟩)) ∧
            ¬ TendstoInDistribution (fun N ω ↦ pseudopath (moranSubprobProcess N R · ω)
              (measurable_moranSubprobProcess N R
                |>.comp (measurable_id.prodMk measurable_const)).aemeasurable) atTop
              (fun ω' ↦ pseudopath (fun t ↦ limitingSubprobOfScalar μ r
                (fwProcess hD_half (diracProba ⟨1 / 2, by norm_num⟩) t ω'))
                (((continuous_limitingSubprobOfScalar μ r).measurable.comp
                  (measurable_fwProcess hD_half (diracProba ⟨1 / 2, by norm_num⟩))).comp
                    (measurable_id.prodMk measurable_const)).aemeasurable)
              (fun N ↦ moranLawDirac N R (σ₀ N))
              (fwPathLaw hD_half (diracProba ⟨1 / 2, by norm_num⟩)) := by
  let μ : PMF ℕ := PMF.pure 0
  have hAssump : AssumptionOne μ ceRate :=
    assumptionOne_of_finite_support ceRate_pos ceRate_injective
      ((Set.finite_singleton 0).subset fun k hk ↦ by simpa [μ] using hk)
  have hD_eq : diffusionConst μ ceRate = 1 := diffusionConst_pure_zero
  let σ₀ : ∀ N, MoranConfig N := fun N i ↦ decide (i.val % 2 = 0)
  have hsmul : (1 / 2 : ℝ≥0) • rateLawFiniteMeasure μ ceRate =
      Real.toNNReal (1 / 2 : ℝ) • rateLawFiniteMeasure μ ceRate := by congr 1; ext; norm_num
  have hν_val : halfDiracOneSubprob.1 = (1 / 2 : ℝ≥0) • rateLawFiniteMeasure μ ceRate := by
    rw [halfDiracOneSubprob, val_subprobFromWeightsSubprob, hsmul,
      ← subprobFromWeights_smul_rateLaw μ ceRate (by norm_num)]
    congr 1; funext k; by_cases hk : k = 0 <;> simp [halfDiracOneWeight, μ, hk]
  have hν_eff : effectiveInitMass μ ceRate halfDiracOneSubprob.1 = 1 / 2 := by
    rw [hν_val, hsmul]; exact (effectiveInitMass_smul_rateLaw hAssump ⟨by norm_num, by norm_num⟩).1
  have hD : 0 ≤ diffusionConst μ ceRate := (diffusionConst_pos hAssump).le
  have hD_pos : 0 < diffusionConst μ ceRate := diffusionConst_pos hAssump
  have hD_half : 0 ≤ diffusionConst μ ceRate / 2 := by positivity
  refine ⟨μ, ceRate, σ₀, halfDiracOneSubprob, hAssump, hD_eq, hν_val,
    real_Ioi_halfDiracOneSubprob, hν_eff, hD, hD_half,
    fun s ↦ ?_, fun f g hg hfg s ↦ ?_, fun {t} ht {s} hs0 hs1 ↦ ?_, fun t ↦ ?_, ?_, ?_⟩
  · rw [Real.sq_sqrt (mul_nonneg (mul_nonneg hD s.2.1) (sub_nonneg.mpr s.2.2)),
      Real.sq_sqrt (by linarith [mul_nonneg (mul_nonneg hD s.2.1) (sub_nonneg.mpr s.2.2)])]
    constructor <;> ring
  · exact ⟨generator_fwSemigroup_of_contDiff_two hD_half hg hfg s,
      generator_fwSemigroup_of_contDiff_two hD hg hfg s⟩
  · exact fwKernel_ne_of_param_ne hD hD_half (by linarith) ht hs0 hs1
  · let s₀ : unitInterval := ⟨1 / 2, by norm_num⟩
    have h1 := integral_sq_sub_fwProcess_diracProba_eq_exp hD s₀ t
    have h2 := integral_sq_sub_fwProcess_diracProba_eq_exp hD_half s₀ t
    have hs₀_val : (s₀ : ℝ) = 1 / 2 := rfl; rw [hs₀_val] at h1 h2
    exact ⟨h1.trans (by rw [hD_eq]; ring), h2.trans (by rw [hD_eq]; ring)⟩
  · intro heq
    have hinj := Real.exp_injective (by linarith : Real.exp (-2 : ℝ) = Real.exp (-1 : ℝ))
    norm_num at hinj
  · filter_upwards [ae_eq_one_disorderLaw_pure_zero,
      ae_tendstoInDistribution_pseudopath_moranSubprobProcess_of_init_tendsto hAssump]
      with R hR_one ⟨hR_nn, hbridge⟩
    refine ⟨hR_nn, ?_⟩; intro _
    have hsub_tend := tendsto_configSubprob_halfDiracOne
      (fun i ↦ ⟨0, by simp [ceRate, hR_one i]⟩) σ₀ (fun _ i _ ↦ hR_one i.val)
      (by simpa [σ₀] using even_filter_card_div_tendsto)
    have hconv := hbridge σ₀ halfDiracOneSubprob ⟨1 / 2, by norm_num⟩ hν_eff hsub_tend
    exact ⟨hsub_tend, hconv, not_tendstoInDistribution_pseudopath_subprob_half_diffusion
      μ ceRate R (fun N ↦ moranLawDirac N R (σ₀ N)) hD_pos hconv⟩

end CounterexampleTwo

end Papers.arxiv_2402_01333
