module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samiran Ghosh, Malay Banerjee, Vitaly
   Volpert, "An age-distributed immuno-epidemiological model with information-based vaccination
   decision", arXiv:2404.00365 (v1), https://arxiv.org/abs/2404.00365. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00365.FinalSizeTranscendental
public import Papers.arxiv_2404_00365.SimulationKernels
public import Papers.arxiv_2404_00365.WellPosedness

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Intended-Domain Non-Vacuity Witnesses and Formalized Errata Counterexamples

This module provides:

1. **Non-vacuity witness for the age-distributed model (Section 3.3)**:
   `ageEpidemic_nonvacuity_witness` instantiates `exists_and_uniqueOn_ageEpidemicSolution` on a
   non-degenerate biological instance (`A_max = 1`, `T = 1`, `S₀ ≡ 1`, `I₀ ≡ 1/10`, Gamma
   distributed recovery and death rates from Section 5, an exponentially fading Volterra memory
   information index, and the piecewise-linear vaccination policy `\mathcal{P}(m)`), proving that
   all hypotheses of the well-posedness theorem are jointly satisfiable.
2. **Closed-form global age-independent SI-vaccination witness (Section 4.1)**:
   `globalSIVaccSolution_isSolution` constructs an explicit global classical solution on `[0, ∞)`
   with `r = d = 0` and constant vaccination rate `P ≡ k > 0`, computes its exact asymptotic
   susceptible limit `tendsto_globalSIVaccS`, and instantiates `finalSize_bound_repaired` and
   `finalSize_lower_bound_withInit` in `globalSIVacc_repaired_bounds_witness`.
3. **Formalized counterexamples for `README.md#formalization-notes`
   (`paper.tex:592, 650, 654–659`)**:
   * `erratum_finalSize_F_counterexample`: exhibits an explicit global solution with `I₀ > 0`
     violating `\eqref{final_size_F}` (`ln(S₀ / S_f) / (S₀ - S_f) ≤ β (1 - ρ₀) / k`).
   * `erratum_finalSize_F2_counterexample`: exhibits an explicit global solution with `Λ > 1`
     violating `\eqref{final_size_F2}` (`ln x / (x - 1) ≥ Λ` and `x ≤ x*`).
   * `erratum_finalSize_k_monotonicity`: establishes that
     `(β (1 - ρ₀) S₀ / k)⁻¹ ≠ β (1 - ρ₀) S₀ / k` and that `x*(β (1 - ρ₀) S₀ / k)` is strictly
     increasing in `k` on `(0, β (1 - ρ₀) S₀)`.

## Main declarations

* Non-vacuity witnesses:
  `witnessRecoveryRate`, `witnessDeathRate`, `witnessMemoryKernel`, `witnessVaccPolicy`,
  `ageEpidemic_nonvacuity_witness`, `globalSIVaccTau`, `globalSIVaccS`, `globalSIVaccI`,
  `globalSIVaccRho`, `globalSIVaccLimitS`, `globalSIVaccSolution_isSolution`,
  `tendsto_globalSIVaccS`, `globalSIVacc_repaired_bounds_witness`.
* Formalized errata counterexamples:
  `erratum_finalSize_F_counterexample`, `erratum_finalSize_F2_counterexample`,
  `erratum_finalSize_k_monotonicity`.

## Source correspondence

* Section 3.3 (`exists_and_uniqueOn_ageEpidemicSolution`): `ageEpidemic_nonvacuity_witness`.
* Section 4.1 (`\eqref{final_size_F}`, `\eqref{final_size_F2}`, `paper.tex:592, 650, 654–659`):
  `globalSIVaccSolution_isSolution`, `globalSIVacc_repaired_bounds_witness`,
  `erratum_finalSize_F_counterexample`, `erratum_finalSize_F2_counterexample`,
  `erratum_finalSize_k_monotonicity`.

## Formalization Notes

* `erratum_finalSize_F_counterexample`, `erratum_finalSize_F2_counterexample`, and
  `erratum_finalSize_k_monotonicity` provide compiling counterexamples on explicit global
  solutions backing `README.md#formalization-notes`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace Papers.arxiv_2404_00365

/-! ### Non-Vacuity Witness for the Age-Distributed Model -/

section AgeNonVacuity

/-- Age-independent lift of the Gamma recovery rate for non-vacuity instantiation. -/
noncomputable def witnessRecoveryRate (_ : ℝ) (t : ℝ) : ℝ :=
  distributedRecovery simRecoveryFraction simShapeRecovery simScaleRecovery t

/-- Age-independent lift of the Gamma death rate for non-vacuity instantiation. -/
noncomputable def witnessDeathRate (_ : ℝ) (t : ℝ) : ℝ :=
  distributedDeath simRecoveryFraction simShapeDeath simScaleDeath t

/-- Exponentially fading Volterra memory kernel `K(a, ζ) = e^{-ζ}` for non-vacuity
instantiation. -/
noncomputable def witnessMemoryKernel (_ : ℝ) (ζ : ℝ) : ℝ :=
  decayMemoryKernel 1 ζ

/-- Piecewise-linear vaccination uptake function `𝒫(m)` for non-vacuity instantiation. -/
def witnessVaccPolicy : ℝ → ℝ :=
  vaccineUptakeProb simMinVaccProb simInfoSensitivity simInfoThreshold

/-- Joint non-vacuity witness for `exists_and_uniqueOn_ageEpidemicSolution`: on `[0, 1] × [0, 1]`
with `α ≡ 1`, `V ≡ 1`, `S₀ ≡ 1`, `I₀ ≡ 1/10`, `ρ₀ ≡ 0`, Gamma recovery and death rates,
exponentially fading Volterra memory index, and `witnessVaccPolicy`, every hypothesis holds
simultaneously and yields a unique classical solution with `S(0, 0) = 1` and `I(0, 0) = 1/10`. -/
theorem ageEpidemic_nonvacuity_witness :
    ∃ S I R D ρ : ℝ → ℝ → ℝ,
      IsAgeEpidemicSolution 1 1 (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1 / 10)
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        witnessRecoveryRate witnessDeathRate
        (ageMemoryInfoIndex witnessMemoryKernel) witnessVaccPolicy
        S I R D ρ ∧
      S 0 0 = 1 ∧ I 0 0 = 1 / 10 := by
  have hr_cont : ContinuousOn witnessRecoveryRate.uncurry (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    have h1 : ContinuousOn (gammaDensity simShapeRecovery simScaleRecovery) (Set.Icc 0 1) :=
      (continuousOn_gammaDensity_Ici simShapeRecovery_gt_one simScaleRecovery_pos).mono
        Set.Icc_subset_Ici_self
    have h2 : ContinuousOn
        (fun p : ℝ × ℝ ↦ simRecoveryFraction * gammaDensity simShapeRecovery simScaleRecovery p.2)
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      continuousOn_const.mul (h1.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)
    exact h2
  have hd_cont : ContinuousOn witnessDeathRate.uncurry (Set.Icc 0 1 ×ˢ Set.Icc 0 1) := by
    have h1 : ContinuousOn (gammaDensity simShapeDeath simScaleDeath) (Set.Icc 0 1) :=
      (continuousOn_gammaDensity_Ici simShapeDeath_gt_one simScaleDeath_pos).mono
        Set.Icc_subset_Ici_self
    have h2 : ContinuousOn
        (fun p : ℝ × ℝ ↦ (1 - simRecoveryFraction) *
          gammaDensity simShapeDeath simScaleDeath p.2)
        (Set.Icc 0 1 ×ˢ Set.Icc 0 1) :=
      continuousOn_const.mul (h1.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)
    exact h2
  have hr_nonneg : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ witnessRecoveryRate a t :=
    fun _ _ t _ ↦ mul_nonneg simRecoveryFraction_nonneg
      (gammaDensity_nonneg (zero_lt_one.trans simShapeRecovery_gt_one) simScaleRecovery_pos t)
  have hd_nonneg : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ witnessDeathRate a t :=
    fun _ _ t _ ↦ mul_nonneg (sub_nonneg.mpr simRecoveryFraction_le_one)
      (gammaDensity_nonneg (zero_lt_one.trans simShapeDeath_gt_one) simScaleDeath_pos t)
  have hcond : SubunitaryRecoveryDeath witnessRecoveryRate witnessDeathRate 1 1 := by
    rw [subunitaryRecoveryDeath_shifted_iff]
    intro _ _ s hs
    exact (subunitaryRecoveryDeathIndep_shifted_iff _ _).mp
      subunitaryRecoveryDeathIndep_simParams s hs.1
  have hm : IsCausalLipschitzInfo 1 1 1 (ageMemoryInfoIndex witnessMemoryKernel) := by
    refine isCausalLipschitzInfo_ageMemoryInfoIndex zero_le_one ?_ ?_ zero_le_one ?_
    · exact ((continuous_decayMemoryKernel 1).comp continuous_snd).continuousOn
    · intro _ _ ζ _
      exact decayMemoryKernel_nonneg zero_le_one ζ
    · intro _ _
      rw [intervalIntegral.integral_of_le zero_le_one,
        ← integral_Ioi_decayMemoryKernel_eq_one zero_lt_one]
      exact setIntegral_mono_set (integrableOn_decayMemoryKernel_Ioi zero_lt_one)
        (ae_of_all _ fun ζ ↦ decayMemoryKernel_nonneg zero_le_one ζ)
        (Eventually.of_forall Set.Ioc_subset_Ioi_self)
  obtain ⟨S, I, R, D, ρ, hsol, _, _⟩ := exists_and_uniqueOn_ageEpidemicSolution
    zero_le_one zero_le_one continuousOn_const (fun _ _ ↦ zero_le_one)
    continuousOn_const (fun _ _ ↦ zero_le_one)
    hr_cont hr_nonneg hd_cont hd_nonneg hcond
    continuousOn_const (fun _ _ ↦ zero_le_one)
    continuousOn_const (fun _ _ ↦ (by norm_num : (0 : ℝ) ≤ 1 / 10))
    continuousOn_const (fun _ _ ↦ ⟨le_rfl, zero_le_one⟩)
    hm simInfoSensitivity_nonneg lipschitz_vaccineUptakeProb_simParams
    fun x ↦ vaccineUptakeProb_nonneg simMinVaccProb_nonneg simMinVaccProb_le_one
      simInfoSensitivity_nonneg
  refine ⟨S, I, R, D, ρ, hsol, ?_, ?_⟩
  · exact hsol.S_init (a := 0) ⟨le_rfl, zero_le_one⟩
  · exact hsol.I_init (a := 0) ⟨le_rfl, zero_le_one⟩

end AgeNonVacuity

/-! ### Explicit Closed-Form Global Age-Independent Solution -/

section GlobalExplicitWitness

/-- Effective cumulative exposure `τ(t) = (1 - exp (-k * t)) / k` under constant vaccination
rate `k > 0` (`1 - ρ(t) = exp (-k * t)`). -/
noncomputable def globalSIVaccTau (k t : ℝ) : ℝ :=
  (1 - Real.exp (-k * t)) / k

/-- Explicit susceptible trajectory `S(t)` of the global age-independent SI-vaccination model
with `r = d = 0` and constant vaccination rate `P ≡ k > 0`. -/
noncomputable def globalSIVaccS (β S₀ I₀ k t : ℝ) : ℝ :=
  (S₀ + I₀) * S₀ / (S₀ + I₀ * Real.exp (β * (S₀ + I₀) * globalSIVaccTau k t))

/-- Explicit infected trajectory `I(t)` of the global age-independent SI-vaccination model
with `r = d = 0` and constant vaccination rate `P ≡ k > 0`. -/
noncomputable def globalSIVaccI (β S₀ I₀ k t : ℝ) : ℝ :=
  (S₀ + I₀) * I₀ * Real.exp (β * (S₀ + I₀) * globalSIVaccTau k t) /
    (S₀ + I₀ * Real.exp (β * (S₀ + I₀) * globalSIVaccTau k t))

/-- Explicit vaccinated fraction `ρ(t) = 1 - exp (-k * t)` for `P ≡ k` and `ρ₀ = 0`. -/
noncomputable def globalSIVaccRho (k t : ℝ) : ℝ :=
  1 - Real.exp (-k * t)

/-- Exact asymptotic limit `S_f = lim_{t → ∞} S(t)` of `globalSIVaccS`. -/
noncomputable def globalSIVaccLimitS (β S₀ I₀ k : ℝ) : ℝ :=
  (S₀ + I₀) * S₀ / (S₀ + I₀ * Real.exp (β * (S₀ + I₀) / k))

private lemma globalSIVaccDenom_pos {β S₀ I₀ k : ℝ} (hS₀ : 0 < S₀) (hI₀ : 0 ≤ I₀) (t : ℝ) :
    0 < S₀ + I₀ * Real.exp (β * (S₀ + I₀) * globalSIVaccTau k t) := by
  have : 0 ≤ I₀ * Real.exp (β * (S₀ + I₀) * globalSIVaccTau k t) :=
    mul_nonneg hI₀ (Real.exp_nonneg _)
  linarith

private lemma globalSIVaccS_add_I {β S₀ I₀ k : ℝ} (hS₀ : 0 < S₀) (hI₀ : 0 ≤ I₀) (t : ℝ) :
    globalSIVaccS β S₀ I₀ k t + globalSIVaccI β S₀ I₀ k t = S₀ + I₀ := by
  have hden : S₀ + I₀ * Real.exp (β * (S₀ + I₀) * globalSIVaccTau k t) ≠ 0 :=
    (globalSIVaccDenom_pos hS₀ hI₀ t).ne'
  simp only [globalSIVaccS, globalSIVaccI]
  rw [← add_div, div_eq_iff hden]
  ring

private lemma hasDerivAt_globalSIVaccTau {k : ℝ} (hk : 0 < k) (t : ℝ) :
    HasDerivAt (globalSIVaccTau k) (Real.exp (-k * t)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -k * x) (-k) t := by
    simpa using (hasDerivAt_id t).const_mul (-k)
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-k * x)) (-(Real.exp (-k * t) * -k)) t :=
    (Real.hasDerivAt_exp _ |>.comp t h1).const_sub 1
  refine (h2.div_const k).congr_deriv ?_
  field_simp [hk.ne']

private lemma hasDerivAt_globalSIVaccS {β S₀ I₀ k : ℝ} (hS₀ : 0 < S₀) (hI₀ : 0 ≤ I₀) (hk : 0 < k)
    (t : ℝ) :
    HasDerivAt (globalSIVaccS β S₀ I₀ k)
      (-newlyInfectedIndep β (globalSIVaccS β S₀ I₀ k) (globalSIVaccI β S₀ I₀ k)
        (globalSIVaccRho k) t) t := by
  let N : ℝ := S₀ + I₀
  let E : ℝ → ℝ := fun x ↦ Real.exp (β * N * globalSIVaccTau k x)
  let D : ℝ → ℝ := fun x ↦ S₀ + I₀ * E x
  have hE : HasDerivAt E (E t * (β * N * Real.exp (-k * t))) t :=
    (Real.hasDerivAt_exp _).comp t ((hasDerivAt_globalSIVaccTau hk t).const_mul (β * N))
  have hD : HasDerivAt D (I₀ * (E t * (β * N * Real.exp (-k * t)))) t :=
    (hE.const_mul I₀).const_add S₀
  have hD_ne : D t ≠ 0 := (globalSIVaccDenom_pos hS₀ hI₀ t).ne'
  have hS : HasDerivAt (fun x ↦ N * S₀ * (D x)⁻¹)
      (N * S₀ * (-(I₀ * (E t * (β * N * Real.exp (-k * t)))) / D t ^ 2)) t :=
    (hD.inv hD_ne).const_mul (N * S₀)
  have heq_fn : (fun x ↦ N * S₀ * (D x)⁻¹) = globalSIVaccS β S₀ I₀ k := by
    ext x
    simp [globalSIVaccS, div_eq_mul_inv, N, E, D]
  rw [heq_fn] at hS
  refine hS.congr_deriv ?_
  simp only [newlyInfectedIndep_apply, globalSIVaccS, globalSIVaccI, globalSIVaccRho, N, E, D]
  field_simp [hD_ne]
  ring

private lemma hasDerivAt_globalSIVaccI {β S₀ I₀ k : ℝ} (hS₀ : 0 < S₀) (hI₀ : 0 ≤ I₀) (hk : 0 < k)
    (t : ℝ) :
    HasDerivAt (globalSIVaccI β S₀ I₀ k)
      (newlyInfectedIndep β (globalSIVaccS β S₀ I₀ k) (globalSIVaccI β S₀ I₀ k)
        (globalSIVaccRho k) t) t := by
  have hsum : ∀ x, globalSIVaccI β S₀ I₀ k x = (S₀ + I₀) - globalSIVaccS β S₀ I₀ k x := fun x ↦ by
    linarith [globalSIVaccS_add_I (β := β) (k := k) hS₀ hI₀ x]
  refine (((hasDerivAt_globalSIVaccS (β := β) hS₀ hI₀ hk t).const_sub
    (S₀ + I₀)).congr_of_eventuallyEq (Eventually.of_forall hsum)).congr_deriv ?_
  simp only [newlyInfectedIndep_apply]
  ring

private lemma hasDerivAt_globalSIVaccRho {k : ℝ} (t : ℝ) :
    HasDerivAt (globalSIVaccRho k) (k * (1 - globalSIVaccRho k t)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -k * x) (-k) t := by
    simpa using (hasDerivAt_id t).const_mul (-k)
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-k * x)) (-(Real.exp (-k * t) * -k)) t :=
    (Real.hasDerivAt_exp _ |>.comp t h1).const_sub 1
  refine h2.congr_deriv ?_
  simp only [globalSIVaccRho]
  ring

/-- For every `β > 0`, `S₀ > 0`, `I₀ ≥ 0`, and `k > 0`, the explicit closed-form trajectory
`(globalSIVaccS, globalSIVaccI, 0, 0, globalSIVaccRho)` is a global classical solution on `[0, ∞)`
of the reduced age-independent system (`IsGlobalAgeIndepEpidemicSolution`). -/
theorem globalSIVaccSolution_isSolution {β S₀ I₀ k : ℝ} (hS₀ : 0 < S₀) (hI₀ : 0 ≤ I₀) (hk : 0 < k) :
    IsGlobalAgeIndepEpidemicSolution β S₀ I₀ 0 0 0 (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ ↦ k)
      (globalSIVaccS β S₀ I₀ k) (globalSIVaccI β S₀ I₀ k) (fun _ ↦ 0) (fun _ ↦ 0)
      (globalSIVaccRho k) := by
  refine ⟨?_, ?_, continuousOn_const, continuousOn_const, ?_, ?_, ?_, rfl, rfl, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact (Differentiable.continuous fun t ↦
      (hasDerivAt_globalSIVaccS hS₀ hI₀ hk t).differentiableAt).continuousOn
  · exact (Differentiable.continuous fun t ↦
      (hasDerivAt_globalSIVaccI hS₀ hI₀ hk t).differentiableAt).continuousOn
  · exact (Differentiable.continuous fun t ↦
      (hasDerivAt_globalSIVaccRho t).differentiableAt).continuousOn
  · have hden : S₀ + I₀ ≠ 0 := by linarith
    simp [globalSIVaccS, globalSIVaccTau, mul_div_cancel_left₀ _ hden]
  · have hden : S₀ + I₀ ≠ 0 := by linarith
    simp [globalSIVaccI, globalSIVaccTau, mul_div_cancel_left₀ _ hden]
  · simp [globalSIVaccRho]
  · exact fun t _ ↦ (hasDerivAt_globalSIVaccS hS₀ hI₀ hk t).hasDerivWithinAt
  · intro t _
    simpa using (hasDerivAt_globalSIVaccI hS₀ hI₀ hk t).hasDerivWithinAt
  · intro t _
    simpa using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  · intro t _
    simpa using (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt
  · intro t _
    simpa using (hasDerivAt_globalSIVaccRho t).hasDerivWithinAt

/-- Asymptotic convergence `S(t) → globalSIVaccLimitS β S₀ I₀ k` as `t → +∞`. -/
theorem tendsto_globalSIVaccS {β S₀ I₀ k : ℝ} (hS₀ : 0 < S₀) (hI₀ : 0 ≤ I₀) (hk : 0 < k) :
    Tendsto (globalSIVaccS β S₀ I₀ k) atTop (𝓝 (globalSIVaccLimitS β S₀ I₀ k)) := by
  have hlin : Tendsto (fun t : ℝ ↦ -k * t) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hk) tendsto_id
  have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-k * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  have htau : Tendsto (globalSIVaccTau k) atTop (𝓝 (1 / k)) := by
    have h1 : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-k * t)) / k) atTop (𝓝 ((1 - 0) / k)) :=
      (tendsto_const_nhds.sub hexp0).div_const k
    change Tendsto (fun t : ℝ ↦ (1 - Real.exp (-k * t)) / k) atTop (𝓝 (1 / k))
    simpa only [sub_zero] using h1
  have harg : Tendsto (fun t : ℝ ↦ β * (S₀ + I₀) * globalSIVaccTau k t) atTop
      (𝓝 (β * (S₀ + I₀) / k)) := by
    have h1 : Tendsto (fun t : ℝ ↦ β * (S₀ + I₀) * globalSIVaccTau k t) atTop
        (𝓝 (β * (S₀ + I₀) * (1 / k))) :=
      htau.const_mul (β * (S₀ + I₀))
    simpa only [mul_one_div] using h1
  have hden : Tendsto (fun t : ℝ ↦ S₀ + I₀ * Real.exp (β * (S₀ + I₀) * globalSIVaccTau k t))
      atTop (𝓝 (S₀ + I₀ * Real.exp (β * (S₀ + I₀) / k))) :=
    tendsto_const_nhds.add ((Real.continuous_exp.tendsto _).comp harg |>.const_mul I₀)
  have hlim_ne : S₀ + I₀ * Real.exp (β * (S₀ + I₀) / k) ≠ 0 := by
    have : 0 ≤ I₀ * Real.exp (β * (S₀ + I₀) / k) := mul_nonneg hI₀ (Real.exp_nonneg _)
    linarith
  exact tendsto_const_nhds.div hden hlim_ne

/-- Joint non-vacuity instantiation of `finalSize_bound_repaired` and
`finalSize_lower_bound_withInit` on the explicit global SI-vaccination solution. -/
theorem globalSIVacc_repaired_bounds_witness {β S₀ I₀ k : ℝ}
    (hβ : 0 < β) (hS₀ : 0 < S₀) (hI₀ : 0 < I₀) (hk : 0 < k) :
    let S_f := globalSIVaccLimitS β S₀ I₀ k
    let x_star := finalSizeRootWithInit (I₀ / S₀) (β * (1 - 0) * S₀ / k)
    S_f < S₀ ∧
    Real.log (S₀ / S_f) / (I₀ + S₀ - S_f) ≤ β * (1 - 0) / k ∧
    x_star ≤ S_f / S₀ ∧ S₀ * x_star ≤ S_f := by
  have hsol := globalSIVaccSolution_isSolution (β := β) hS₀ hI₀.le hk
  have htend := tendsto_globalSIVaccS (β := β) hS₀ hI₀.le hk
  have hcond : SubunitaryRecoveryDeathIndep (fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (0 : ℝ)) := by
    rw [subunitaryRecoveryDeathIndep_shifted_iff]
    intro _ _
    simp
  have hb₁ := finalSize_bound_repaired hsol hβ continuousOn_const (fun _ _ ↦ le_rfl)
    continuousOn_const (fun _ _ ↦ le_rfl) hcond hS₀ hI₀ rfl rfl ⟨le_rfl, zero_lt_one⟩
    continuousOn_const hk (fun _ _ ↦ le_rfl) htend
  have hb₂ := finalSize_lower_bound_withInit hsol hβ continuousOn_const (fun _ _ ↦ le_rfl)
    continuousOn_const (fun _ _ ↦ le_rfl) hcond hS₀ hI₀ rfl rfl ⟨le_rfl, zero_lt_one⟩
    continuousOn_const hk (fun _ _ ↦ le_rfl) htend
  exact ⟨hb₁.1, hb₁.2, hb₂.2.2.1, hb₂.2.2.2⟩

end GlobalExplicitWitness

/-! ### Compiling Counterexamples for `README.md#formalization-notes`
(`paper.tex:592, 650, 654–659`) -/

section ErrataCounterexamples

/-- Counterexample showing that for an explicit global solution with `S₀ = 1`, `I₀ = 1`,
`β = 1/4`, `k = 1/2`, `ρ₀ = 0`, the asymptotic limit `S_f` satisfies `S_f ∈ (0, 1)`,
`(β * (1 - 0) / k) * (S₀ - S_f) < Real.log (S₀ / S_f)`, and
`β * (1 - 0) / k < Real.log (S₀ / S_f) / (S₀ - S_f)` strictly. -/
theorem erratum_finalSize_F_counterexample :
    ∃ (β S₀ I₀ k : ℝ) (S I R D ρ : ℝ → ℝ) (S_f : ℝ),
      0 < β ∧ 0 < S₀ ∧ 0 < I₀ ∧ 0 < k ∧ k ≤ 1 ∧
      IsGlobalAgeIndepEpidemicSolution β S₀ I₀ 0 0 0 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 0) (fun _ ↦ k) S I R D ρ ∧
      Tendsto S atTop (𝓝 S_f) ∧
      S_f ∈ Set.Ioo 0 S₀ ∧
      (β * (1 - 0) / k) * (S₀ - S_f) < Real.log (S₀ / S_f) ∧
      β * (1 - 0) / k < Real.log (S₀ / S_f) / (S₀ - S_f) := by
  refine ⟨1 / 4, 1, 1, 1 / 2,
    globalSIVaccS (1 / 4) 1 1 (1 / 2), globalSIVaccI (1 / 4) 1 1 (1 / 2),
    fun _ ↦ 0, fun _ ↦ 0, globalSIVaccRho (1 / 2),
    globalSIVaccLimitS (1 / 4) 1 1 (1 / 2),
    by norm_num, zero_lt_one, zero_lt_one, by norm_num, by norm_num,
    globalSIVaccSolution_isSolution zero_lt_one zero_le_one (by norm_num),
    tendsto_globalSIVaccS zero_lt_one zero_le_one (by norm_num), ?_, ?_, ?_⟩
  · simp only [globalSIVaccLimitS, Set.mem_Ioo]
    have hexp_gt : 1 < Real.exp ((1 / 4 : ℝ) * (1 + 1) / (1 / 2)) :=
      Real.one_lt_exp_iff.mpr (by norm_num)
    refine ⟨div_pos (by norm_num) (by linarith), ?_⟩
    rw [div_lt_one (by linarith)]
    linarith
  all_goals
    set Sf : ℝ := globalSIVaccLimitS (1 / 4) 1 1 (1 / 2)
    have hSf_pos : 0 < Sf := by
      simp only [Sf, globalSIVaccLimitS]
      have : 0 < Real.exp ((1 / 4 : ℝ) * (1 + 1) / (1 / 2)) := Real.exp_pos _
      positivity
    have hSf_lt_one : Sf < 1 := by
      simp only [Sf, globalSIVaccLimitS]
      have hexp_gt : 1 < Real.exp ((1 / 4 : ℝ) * (1 + 1) / (1 / 2)) :=
        Real.one_lt_exp_iff.mpr (by norm_num)
      rw [div_lt_one (by linarith)]
      linarith
    have hlog : Real.log Sf < Sf - 1 := Real.log_lt_sub_one_of_pos hSf_pos hSf_lt_one.ne
    have hlog_div : 1 - Sf < Real.log (1 / Sf) := by
      rw [one_div, Real.log_inv]
      linarith
    have hprod : ((1 / 4 : ℝ) * (1 - 0) / (1 / 2)) * (1 - Sf) < Real.log (1 / Sf) := by
      have hcoeff : ((1 / 4 : ℝ) * (1 - 0) / (1 / 2)) * (1 - Sf) = (1 / 2 : ℝ) * (1 - Sf) := by
        ring
      rw [hcoeff]
      linarith
  · exact hprod
  · rw [lt_div_iff₀ (sub_pos.mpr hSf_lt_one)]
    exact hprod

/-- Counterexample showing that on the explicit global solution with `S₀ = 1`, `I₀ = 1/1000`,
`β = 2`, `k = 1/2`, `ρ₀ = 0`, we have `Λ = 4 > 1`, `x = S_f / S₀ ∈ (0, 1)`,
`finalSizeRatioFn x < Λ`, and `finalSizeRoot Λ < x`. -/
theorem erratum_finalSize_F2_counterexample :
    ∃ (β S₀ I₀ k : ℝ) (S I R D ρ : ℝ → ℝ) (S_f : ℝ),
      0 < β ∧ 0 < S₀ ∧ 0 < I₀ ∧ 0 < k ∧ k ≤ 1 ∧
      1 < β * (1 - 0) * S₀ / k ∧
      IsGlobalAgeIndepEpidemicSolution β S₀ I₀ 0 0 0 (fun _ ↦ 0) (fun _ ↦ 0)
        (fun _ _ ↦ 0) (fun _ ↦ k) S I R D ρ ∧
      Tendsto S atTop (𝓝 S_f) ∧
      S_f / S₀ ∈ Set.Ioo 0 1 ∧
      finalSizeRatioFn (S_f / S₀) < β * (1 - 0) * S₀ / k ∧
      finalSizeRoot (β * (1 - 0) * S₀ / k) < S_f / S₀ := by
  refine ⟨2, 1, 1 / 1000, 1 / 2,
    globalSIVaccS 2 1 (1 / 1000) (1 / 2), globalSIVaccI 2 1 (1 / 1000) (1 / 2),
    fun _ ↦ 0, fun _ ↦ 0, globalSIVaccRho (1 / 2),
    globalSIVaccLimitS 2 1 (1 / 1000) (1 / 2),
    by norm_num, zero_lt_one, by norm_num, by norm_num, by norm_num, by norm_num,
    globalSIVaccSolution_isSolution zero_lt_one (by norm_num) (by norm_num),
    tendsto_globalSIVaccS zero_lt_one (by norm_num) (by norm_num), ?_, ?_, ?_⟩
  all_goals
    set Sf : ℝ := globalSIVaccLimitS 2 1 (1 / 1000) (1 / 2)
    have hexp_gt : 1 < Real.exp (2 * (1 + 1 / 1000) / (1 / 2)) :=
      Real.one_lt_exp_iff.mpr (by norm_num)
    have hexp_le : Real.exp (2 * (1 + 1 / 1000) / (1 / 2)) ≤ 243 := by
      have harg : 2 * (1 + 1 / 1000) / (1 / 2 : ℝ) ≤ 5 := by norm_num
      have h5 : Real.exp 5 = (Real.exp 1) ^ 5 := by
        rw [← Real.exp_nat_mul]
        norm_num
      have he1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      calc Real.exp (2 * (1 + 1 / 1000) / (1 / 2))
          ≤ Real.exp 5 := Real.exp_le_exp.mpr harg
        _ = (Real.exp 1) ^ 5 := h5
        _ ≤ 3 ^ 5 := pow_le_pow_left₀ (Real.exp_nonneg 1) he1 5
        _ = 243 := by norm_num
    have hSf_gt : (4 / 5 : ℝ) < Sf := by
      simp only [Sf, globalSIVaccLimitS]
      rw [lt_div_iff₀ (by linarith)]
      linarith
    have hSf_lt_one : Sf < 1 := by
      simp only [Sf, globalSIVaccLimitS]
      rw [div_lt_one (by linarith)]
      linarith
    have hSf_mem : Sf / 1 ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [div_one]
      exact ⟨by linarith, hSf_lt_one⟩
    have hratio_lt : finalSizeRatioFn (Sf / 1) < 2 * (1 - 0) * 1 / (1 / 2) := by
      rw [div_one]
      have hle_inv : finalSizeRatioFn Sf ≤ 1 / Sf := by
        rw [finalSizeRatioFn_apply]
        have hlog_ge : 1 - 1 / Sf ≤ Real.log Sf := by
          rw [one_div]
          exact Real.one_sub_inv_le_log_of_pos (by linarith)
        have hneg_div : Real.log Sf / (Sf - 1) = (-Real.log Sf) / (1 - Sf) := by
          rw [← neg_div_neg_eq, neg_sub]
        rw [hneg_div, div_le_div_iff₀ (by linarith) (by linarith)]
        have hmul : (1 - 1 / Sf) * Sf ≤ Real.log Sf * Sf :=
          mul_le_mul_of_nonneg_right hlog_ge (by linarith)
        have h1 : (1 - 1 / Sf) * Sf = Sf - 1 := by
          field_simp [(by linarith : Sf ≠ 0)]
        linarith
      have hinv_lt : 1 / Sf < 5 / 4 := by
        rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith
  · exact hSf_mem
  · exact hratio_lt
  · have hΛ : (1 : ℝ) < 2 * (1 - 0) * 1 / (1 / 2) := by norm_num
    have hstrict := strictAntiOn_finalSizeRatioFn
    by_contra hnot
    push Not at hnot
    rcases eq_or_lt_of_le hnot with heq | hlt
    · have := finalSizeRatioFn_finalSizeRoot hΛ
      rw [← heq] at this
      linarith
    · have := hstrict hSf_mem (finalSizeRoot_mem_Ioo hΛ) hlt
      rw [finalSizeRatioFn_finalSizeRoot hΛ] at this
      linarith

/-- For `β > 0`, `1 - ρ₀ > 0`, `S₀ > 0`, and `0 < k₁ < k₂ < β (1 - ρ₀) S₀`, the reciprocal
`(β (1 - ρ₀) S₀ / k₁)⁻¹` differs from `β (1 - ρ₀) S₀ / k₁` (since `Λ > 1`), and the unique root
`x*(Λ)` of `ln x / (x - 1) = Λ` with `Λ = β (1 - ρ₀) S₀ / k` is strictly increasing in `k`. -/
theorem erratum_finalSize_k_monotonicity {β ρ₀ S₀ k₁ k₂ : ℝ}
    (hβ : 0 < β) (hρ₀ : ρ₀ < 1) (hS₀ : 0 < S₀)
    (hk₁ : 0 < k₁) (hk₁₂ : k₁ < k₂) (hk₂ : k₂ < β * (1 - ρ₀) * S₀) :
    (β * (1 - ρ₀) * S₀ / k₁)⁻¹ ≠ β * (1 - ρ₀) * S₀ / k₁ ∧
    finalSizeRoot (β * (1 - ρ₀) * S₀ / k₁) < finalSizeRoot (β * (1 - ρ₀) * S₀ / k₂) := by
  have hnum : 0 < β * (1 - ρ₀) * S₀ := mul_pos (mul_pos hβ (sub_pos.mpr hρ₀)) hS₀
  have hΛ₂ : 1 < β * (1 - ρ₀) * S₀ / k₂ := (one_lt_div (hk₁.trans hk₁₂)).mpr hk₂
  have hΛ₁₂ : β * (1 - ρ₀) * S₀ / k₂ < β * (1 - ρ₀) * S₀ / k₁ :=
    div_lt_div_of_pos_left hnum hk₁ hk₁₂
  have hΛ₁ : 1 < β * (1 - ρ₀) * S₀ / k₁ := hΛ₂.trans hΛ₁₂
  have hinv_lt : (β * (1 - ρ₀) * S₀ / k₁)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hΛ₁
  exact ⟨(hinv_lt.trans hΛ₁).ne, strictAntiOn_finalSizeRoot hΛ₂ hΛ₁ hΛ₁₂⟩

end ErrataCounterexamples

end Papers.arxiv_2404_00365
