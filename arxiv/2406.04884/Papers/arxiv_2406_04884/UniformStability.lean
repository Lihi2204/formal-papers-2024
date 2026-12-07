module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedetta Bertoli, Benjamin D. Goddard,
   Grigorios A. Pavliotis, "Stability of stationary states for mean field models with
   multichromatic interaction potentials", arXiv:2406.04884 (v3),
   https://arxiv.org/abs/2406.04884v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04884.Defs

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2406_04884.TrigIntegrals

/-!
# Stability Analysis of the Uniform State

Linear stability analysis of the spatially uniform density `ρ₀ = 1 / (2π)` for the
no-confinement (`V = 0`, `κ = 1`) multichromatic McKean–Vlasov equation via both the second
variation of the free energy and direct linearization of the PDE, establishing the critical
inverse temperature `β_c = min { -2 / a_k | 1 ≤ k ≤ n, a_k < 0 }`.

## Main declarations

- `secondVariationFreeEnergy`, `secondVarEigenOp`, `secondVarEigenOpPaper`, `secondVarEigenvalue`
- `secondVariation_eq_half_iteratedDeriv_freeEnergy`, `secondVariationFreeEnergy_fourier_eq`
- `interaction_secondVariation_ibp`, `entropy_secondVariation_ibp`,
  `secondVariationFreeEnergy_deriv_eq`, `secondVariationFreeEnergy_cosPoly_uniformDensity_deriv_eq`
- `secondVarEigenOp_sin_mode`, `secondVarEigenOp_cos_mode`
- `criticalBeta_pos`, `criticalBeta_le_of_neg`, `exists_eq_criticalBeta`,
  `secondVarEigenvalue_pos_iff_lt_criticalBeta`,
  `exists_secondVarEigenvalue_neg_iff_gt_criticalBeta`,
  `secondVariationFreeEnergy_pos_of_lt_criticalBeta`,
  `secondVariationFreeEnergy_cos_mode`,
  `exists_secondVariationFreeEnergy_neg_of_gt_criticalBeta`
- `criticalBeta_kuramoto`, `criticalBeta_neg3_neg1`, `criticalBeta_neg1_neg1_neg3`,
  `criticalBeta_neg1_neg2`
- `linearizedUniformOp`, `growthRateIntegral`, `growthRate`,
  `deriv_mckeanVlasovOp_uniformDensity`, `growthRateIntegral_cosPoly`,
  `linearizedUniformOp_cos_mode`, `linearizedUniformOp_sin_mode`,
  `growthRate_eq_neg_inv_mul_secondVarEigenvalue`,
  `growthRate_neg_iff_lt_criticalBeta`, `exists_growthRate_pos_iff_gt_criticalBeta`
- `secondVarEigenOpPaper_line598_counterexample`, `secondVarEigenvalue_line612_counterexample`,
  `growthRate_line690_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2406.04884v3`):
  Section 3 (`sec:stability_analysis`), Subsection 3.1 (`subsec_free_energy`,
  Eqs. `(e:second_variation_energy)` and `(evalue)`), and Subsection 3.2
  (linearization of the McKean–Vlasov PDE).

## Formalization Notes

- In `arXiv:2406.04884v3`, Eq. `(evalue)` (Section 3.1) writes `+ β` instead of `- β` before
  the integral term; `secondVarEigenOpPaper_line598_counterexample` exhibits the resulting sign
  discrepancy, while `secondVarEigenOp` uses the consistent `- β` sign.
- In Section 3.1 (immediately following the eigenvalue formula), the positivity condition for
  `λ_s` is written as `β a_s < -2` and `β < -a_s / 2` instead of `β a_s > -2` and
  `β < -2 / a_s`; `secondVarEigenvalue_line612_counterexample` witnesses both discrepancies.
- In Section 3.2 (linearization for `j ≤ n`), the display for `γ_j` drops a factor of `j`
  compared with the preceding integral identity, giving `-j a_j / 2 - β⁻¹ j` instead of
  `-j² (a_j / 2 + β⁻¹)`; `growthRate_line690_counterexample` witnesses this at `j = 2`.
-/

@[expose] public section

namespace Papers.arxiv_2406_04884

open Real MeasureTheory Set Filter
open scoped Topology

/-! ### Section 3.1: Second variation of the free energy -/

/-- Second variation of the free energy functional at `ρ` in direction `δρ`:
`δ² F[δρ, δρ] = (1 / 2) ∫_0^{2π} δρ(x) (W ⋆ δρ)(x) dx + (β⁻¹ / 2) ∫_0^{2π} δρ(x)² / ρ(x) dx`. -/
noncomputable def secondVariationFreeEnergy (β : ℝ) (W ρ δρ : ℝ → ℝ) : ℝ :=
  (1 / 2) * (∫ x in (0 : ℝ)..(2 * π), δρ x * periodicConv W δρ x) +
    (β⁻¹ / 2) * (∫ x in (0 : ℝ)..(2 * π), (δρ x) ^ 2 / ρ x)

/-- Eigenvalue operator for the cumulative perturbation `q` in the second variation of the free
energy around the uniform density (with the `- β` sign consistent with the integration-by-parts
quadratic form and the eigenvalue formula `λ_s = (π s² / 2) (2 + β a_s)`). -/
noncomputable def secondVarEigenOp (β : ℝ) (a : ℕ → ℝ) (n : ℕ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * π * iteratedDeriv 2 q x -
    β * ∫ y in (0 : ℝ)..(2 * π),
      q y * (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * a k * Real.cos ((k : ℝ) * (x - y)))

/-- Literal operator with `+ β` as printed in `arXiv:2406.04884v3`, Eq. `(evalue)`, kept solely to
state the sign-discrepancy counterexample. -/
noncomputable def secondVarEigenOpPaper (β : ℝ) (a : ℕ → ℝ) (n : ℕ) (q : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * π * iteratedDeriv 2 q x +
    β * ∫ y in (0 : ℝ)..(2 * π),
      q y * (∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * a k * Real.cos ((k : ℝ) * (x - y)))

/-- Eigenvalue `λ_s` of the second-variation operator on Fourier mode `s`:
`(π s² / 2) (2 + β a_s)` for `s ≤ n` and `π s²` for `s > n`. -/
noncomputable def secondVarEigenvalue (β : ℝ) (a : ℕ → ℝ) (n s : ℕ) : ℝ :=
  if s ≤ n then (π * (s : ℝ) ^ 2 / 2) * (2 + β * a s) else π * (s : ℝ) ^ 2

/-! #### Rigorous Gâteaux second variation -/

private lemma hasDerivAt_entropy_integrand {ρ δρ : ℝ → ℝ} {ε x : ℝ}
    (hpos : 0 < ρ x + ε * δρ x) :
    HasDerivAt (fun t ↦ (ρ x + t * δρ x) * Real.log (ρ x + t * δρ x))
      (δρ x * (Real.log (ρ x + ε * δρ x) + 1)) ε := by
  have hlin : HasDerivAt (fun t ↦ ρ x + t * δρ x) (δρ x) ε := by
    simpa [one_mul] using ((hasDerivAt_id' ε).mul_const (δρ x)).const_add (ρ x)
  have hmul := hlin.fun_mul (hlin.log hpos.ne')
  convert hmul using 1
  rw [mul_div_cancel₀ _ hpos.ne']
  ring

private lemma hasDerivAt_entropy_deriv_integrand {ρ δρ : ℝ → ℝ} {ε x : ℝ}
    (hpos : 0 < ρ x + ε * δρ x) :
    HasDerivAt (fun t ↦ δρ x * (Real.log (ρ x + t * δρ x) + 1))
      ((δρ x) ^ 2 / (ρ x + ε * δρ x)) ε := by
  have hlin : HasDerivAt (fun t ↦ ρ x + t * δρ x) (δρ x) ε := by
    simpa [one_mul] using ((hasDerivAt_id' ε).mul_const (δρ x)).const_add (ρ x)
  convert ((hlin.log hpos.ne').add_const 1).const_mul (δρ x) using 1
  ring

private lemma entropy_hasDerivAt_ball {ρ δρ : ℝ → ℝ} (hρ : Continuous ρ)
    (hρ_pos : ∀ x ∈ Icc (0 : ℝ) (2 * π), 0 < ρ x) (hδρ : Continuous δρ) :
    ∃ r > 0,
      (∀ ε ∈ Metric.ball (0 : ℝ) r,
        HasDerivAt (fun t ↦ ∫ x in (0 : ℝ)..(2 * π),
            (ρ x + t * δρ x) * Real.log (ρ x + t * δρ x))
          (∫ x in (0 : ℝ)..(2 * π), δρ x * (Real.log (ρ x + ε * δρ x) + 1)) ε) ∧
      HasDerivAt (fun ε ↦ ∫ x in (0 : ℝ)..(2 * π),
          δρ x * (Real.log (ρ x + ε * δρ x) + 1))
        (∫ x in (0 : ℝ)..(2 * π), (δρ x) ^ 2 / ρ x) 0 := by
  have hpi : (0 : ℝ) ≤ 2 * π := by positivity
  obtain ⟨x_min, hx_min, hmin_le⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, ⟨le_rfl, hpi⟩⟩ hρ.continuousOn
  set m : ℝ := ρ x_min
  have hm : 0 < m := hρ_pos x_min hx_min
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := δρ)
    hδρ.continuousOn (s := Icc 0 (2 * π))
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (δρ 0)) (hM 0 ⟨le_rfl, hpi⟩)
  set r : ℝ := m / (2 * (M + 1))
  have hr : 0 < r := by positivity
  have hpos_unif : ∀ t ∈ Icc (-r) r, ∀ x ∈ Icc (0 : ℝ) (2 * π), m / 2 ≤ ρ x + t * δρ x := by
    intro t ht x hx
    have hρx : m ≤ ρ x := hmin_le hx
    have hδx : |δρ x| ≤ M := by simpa [Real.norm_eq_abs] using hM x hx
    have hprod : |t * δρ x| ≤ m / 2 := by
      rw [abs_mul]
      calc |t| * |δρ x| ≤ r * M :=
            mul_le_mul (abs_le.mpr ht) hδx (abs_nonneg _) hr.le
        _ ≤ r * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hr.le
        _ = m / 2 := by simp only [r]; field_simp
    linarith [(abs_le.mp hprod).1]
  have hball_sub : Metric.ball (0 : ℝ) r ⊆ Icc (-r) r := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
    exact ⟨ht.1.le, ht.2.le⟩
  let μ : Measure ℝ := volume.restrict (Ioc 0 (2 * π))
  have : IsFiniteMeasure μ := ⟨by
    simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_lt_top⟩
  have hcont_add : Continuous (fun p : ℝ × ℝ ↦ ρ p.2 + p.1 * δρ p.2) :=
    (hρ.comp continuous_snd).add (continuous_fst.mul (hδρ.comp continuous_snd))
  have hcont_log : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log (ρ p.2 + p.1 * δρ p.2))
      (Icc (-r) r ×ˢ Icc 0 (2 * π)) :=
    ContinuousOn.log hcont_add.continuousOn fun p hp ↦
      (lt_of_lt_of_le (by positivity : 0 < m / 2) (hpos_unif p.1 hp.1 p.2 hp.2)).ne'
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    ((hδρ.comp continuous_snd).continuousOn.mul (hcont_log.add continuousOn_const))
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (((hδρ.comp continuous_snd).pow 2).continuousOn.div hcont_add.continuousOn fun p hp ↦
      (lt_of_lt_of_le (by positivity) (hpos_unif p.1 hp.1 p.2 hp.2)).ne')
  refine ⟨r, hr, ?_, ?_⟩
  · intro ε hε
    simp_rw [intervalIntegral.integral_of_le hpi]
    have hc : ContinuousOn (fun x ↦ (ρ x + ε * δρ x) * Real.log (ρ x + ε * δρ x))
        (Icc 0 (2 * π)) :=
      (hρ.add (continuous_const.mul hδρ)).continuousOn.mul
        (ContinuousOn.log (hρ.add (continuous_const.mul hδρ)).continuousOn fun x hx ↦
          (lt_of_lt_of_le (by positivity) (hpos_unif ε (hball_sub hε) x hx)).ne')
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun t x ↦ (ρ x + t * δρ x) * Real.log (ρ x + t * δρ x))
      (F' := fun t x ↦ δρ x * (Real.log (ρ x + t * δρ x) + 1))
      (bound := fun _ ↦ B₁) (Metric.isOpen_ball.mem_nhds hε)
      (Eventually.of_forall fun t ↦
        ((hρ.add (continuous_const.mul hδρ)).measurable.mul
          ((hρ.add (continuous_const.mul hδρ)).measurable.log)).aestronglyMeasurable)
      (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      ((hδρ.measurable.mul (((hρ.add (continuous_const.mul hδρ)).measurable.log).add
        measurable_const)).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx t ht ↦
        hB₁ (t, x) ⟨hball_sub ht, Ioc_subset_Icc_self hx⟩)
      (integrable_const B₁)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx t ht ↦
        hasDerivAt_entropy_integrand (lt_of_lt_of_le (by positivity)
          (hpos_unif t (hball_sub ht) x (Ioc_subset_Icc_self hx))))).2
  · simp_rw [intervalIntegral.integral_of_le hpi]
    have hc : ContinuousOn (fun x ↦ δρ x * (Real.log (ρ x + 0 * δρ x) + 1))
        (Icc 0 (2 * π)) := by
      have hlin0 : ContinuousOn (fun x ↦ ρ x + 0 * δρ x) (Icc 0 (2 * π)) :=
        (hρ.add (continuous_const.mul hδρ)).continuousOn
      exact hδρ.continuousOn.mul ((ContinuousOn.log hlin0 fun x hx ↦ by
        simp only [zero_mul, add_zero]; exact (hρ_pos x hx).ne').add continuousOn_const)
    have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun t x ↦ δρ x * (Real.log (ρ x + t * δρ x) + 1))
      (F' := fun t x ↦ (δρ x) ^ 2 / (ρ x + t * δρ x))
      (bound := fun _ ↦ B₂) (Metric.ball_mem_nhds 0 hr)
      (Eventually.of_forall fun t ↦
        (hδρ.measurable.mul (((hρ.add (continuous_const.mul hδρ)).measurable.log).add
          measurable_const)).aestronglyMeasurable)
      (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (((hδρ.pow 2).measurable.div
        (hρ.add (continuous_const.mul hδρ)).measurable).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx t ht ↦
        hB₂ (t, x) ⟨hball_sub ht, Ioc_subset_Icc_self hx⟩)
      (integrable_const B₂)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx t ht ↦
        hasDerivAt_entropy_deriv_integrand (lt_of_lt_of_le (by positivity)
          (hpos_unif t (hball_sub ht) x (Ioc_subset_Icc_self hx))))).2
    simpa only [zero_mul, add_zero] using hres

private lemma interaction_quadratic_expansion {W ρ δρ : ℝ → ℝ}
    (hW : Continuous W) (hρ : Continuous ρ) (hδρ : Continuous δρ) :
    ∃ C₀ C₁ : ℝ, ∀ ε : ℝ,
      (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π),
          W (x - y) * (ρ x + ε * δρ x) * (ρ y + ε * δρ y)) =
        C₀ + C₁ * ε + (∫ x in (0 : ℝ)..(2 * π), δρ x * periodicConv W δρ x) * ε ^ 2 := by
  let f₀ : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..(2 * π), W (x - y) * ρ x * ρ y
  let f₁ : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..(2 * π),
    (W (x - y) * ρ x * δρ y + W (x - y) * δρ x * ρ y)
  let f₂ : ℝ → ℝ := fun x ↦ ∫ y in (0 : ℝ)..(2 * π), W (x - y) * δρ x * δρ y
  have hWp : Continuous (fun p : ℝ × ℝ ↦ W (p.1 - p.2)) :=
    hW.comp (continuous_fst.sub continuous_snd)
  have hf₀ : Continuous f₀ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((hWp.mul (hρ.comp continuous_fst)).mul (hρ.comp continuous_snd)) 0 (2 * π)
  have hf₁ : Continuous f₁ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (((hWp.mul (hρ.comp continuous_fst)).mul (hδρ.comp continuous_snd)).add
      ((hWp.mul (hδρ.comp continuous_fst)).mul (hρ.comp continuous_snd))) 0 (2 * π)
  have hf₂ : Continuous f₂ := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    ((hWp.mul (hδρ.comp continuous_fst)).mul (hδρ.comp continuous_snd)) 0 (2 * π)
  refine ⟨∫ x in (0 : ℝ)..(2 * π), f₀ x, ∫ x in (0 : ℝ)..(2 * π), f₁ x, fun ε ↦ ?_⟩
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..(2 * π), W (x - y) * (ρ x + ε * δρ x) * (ρ y + ε * δρ y)) =
        f₀ x + ε * f₁ x + ε ^ 2 * f₂ x := by
    intro x
    have hsplit : (fun y ↦ W (x - y) * (ρ x + ε * δρ x) * (ρ y + ε * δρ y)) =
        fun y ↦ (W (x - y) * ρ x * ρ y +
          ε * (W (x - y) * ρ x * δρ y + W (x - y) * δρ x * ρ y)) +
          ε ^ 2 * (W (x - y) * δρ x * δρ y) := by ext y; ring
    have hWx : Continuous (fun y ↦ W (x - y)) := hW.comp (continuous_const.sub continuous_id)
    have hi₀ : IntervalIntegrable (fun y ↦ W (x - y) * ρ x * ρ y) volume 0 (2 * π) :=
      ((hWx.mul continuous_const).mul hρ).intervalIntegrable _ _
    have hi₁ : IntervalIntegrable
        (fun y ↦ W (x - y) * ρ x * δρ y + W (x - y) * δρ x * ρ y) volume 0 (2 * π) :=
      (((hWx.mul continuous_const).mul hδρ).add
        ((hWx.mul continuous_const).mul hρ)).intervalIntegrable _ _
    have hi₂ : IntervalIntegrable (fun y ↦ W (x - y) * δρ x * δρ y) volume 0 (2 * π) :=
      ((hWx.mul continuous_const).mul hδρ).intervalIntegrable _ _
    rw [hsplit, intervalIntegral.integral_add (hi₀.add (hi₁.const_mul ε)) (hi₂.const_mul (ε ^ 2)),
      intervalIntegral.integral_add hi₀ (hi₁.const_mul ε),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp_rw [hinner]
  rw [intervalIntegral.integral_add
      ((hf₀.intervalIntegrable _ _).add ((hf₁.intervalIntegrable _ _).const_mul ε))
      ((hf₂.intervalIntegrable _ _).const_mul (ε ^ 2)),
    intervalIntegral.integral_add (hf₀.intervalIntegrable _ _)
      ((hf₁.intervalIntegrable _ _).const_mul ε),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hf₂_eq : f₂ = fun x ↦ δρ x * periodicConv W δρ x := by
    ext x
    simp only [f₂, periodicConv_apply, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun y _ ↦ by ring
  rw [hf₂_eq]
  ring

/-- Rigorous Gâteaux second variation of the no-confinement free energy:
the second derivative of `ε ↦ freeEnergy β 1 0 W (ρ + ε δρ)` at `ε = 0` equals
`2 * secondVariationFreeEnergy β W ρ δρ`. -/
theorem secondVariation_eq_half_iteratedDeriv_freeEnergy (β : ℝ) {W ρ δρ : ℝ → ℝ}
    (hW : Continuous W) (hρ : Continuous ρ) (hρ_pos : ∀ x ∈ Icc (0 : ℝ) (2 * π), 0 < ρ x)
    (hδρ : Continuous δρ) :
    iteratedDeriv 2 (fun ε ↦ freeEnergy β 1 0 W (fun x ↦ ρ x + ε * δρ x)) 0 =
      2 * secondVariationFreeEnergy β W ρ δρ := by
  obtain ⟨C₀, C₁, hquad⟩ := interaction_quadratic_expansion hW hρ hδρ
  obtain ⟨r, hr, hE_d1, hE₁_d1⟩ := entropy_hasDerivAt_ball hρ hρ_pos hδρ
  set E : ℝ → ℝ := fun ε ↦
    ∫ x in (0 : ℝ)..(2 * π), (ρ x + ε * δρ x) * Real.log (ρ x + ε * δρ x)
  set E₁ : ℝ → ℝ := fun ε ↦
    ∫ x in (0 : ℝ)..(2 * π), δρ x * (Real.log (ρ x + ε * δρ x) + 1)
  set I₂ : ℝ := ∫ x in (0 : ℝ)..(2 * π), δρ x * periodicConv W δρ x
  set Q : ℝ → ℝ := fun ε ↦ (1 / 2) * (C₀ + C₁ * ε + I₂ * ε ^ 2)
  have hF_eq : (fun ε ↦ freeEnergy β 1 0 W (fun x ↦ ρ x + ε * δρ x)) =
      fun ε ↦ β⁻¹ * E ε + Q ε := by
    ext ε
    simp only [freeEnergy_def, Pi.zero_apply, zero_mul, intervalIntegral.integral_zero, add_zero,
      hquad ε, E, I₂, Q]
  have hQ_d1 : ∀ ε : ℝ, HasDerivAt Q ((1 / 2) * (C₁ + 2 * I₂ * ε)) ε := fun ε ↦ by
    have h1 : HasDerivAt (fun t ↦ C₀ + C₁ * t) C₁ ε := by
      simpa using ((hasDerivAt_id' ε).const_mul C₁).const_add C₀
    have h2 : HasDerivAt (fun t ↦ I₂ * t ^ 2) (I₂ * (2 * ε)) ε := by
      simpa [pow_one] using (hasDerivAt_pow 2 ε).const_mul I₂
    convert (h1.fun_add h2).const_mul (1 / 2 : ℝ) using 1
    ring
  have hQ_d2 : HasDerivAt (fun ε ↦ (1 / 2) * (C₁ + 2 * I₂ * ε)) I₂ 0 := by
    have h := (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * I₂)).const_add C₁).const_mul (1 / 2 : ℝ)
    convert h using 1
    ring
  have hd1_eq : deriv (fun ε ↦ β⁻¹ * E ε + Q ε) =ᶠ[𝓝 0]
      fun ε ↦ β⁻¹ * E₁ ε + (1 / 2) * (C₁ + 2 * I₂ * ε) := by
    filter_upwards [Metric.ball_mem_nhds 0 hr] with ε hε
    exact (((hE_d1 ε hε).const_mul β⁻¹).fun_add (hQ_d1 ε)).deriv
  rw [hF_eq, iteratedDeriv_succ, iteratedDeriv_one, hd1_eq.deriv_eq]
  have hd2 := (hE₁_d1.const_mul β⁻¹).fun_add hQ_d2
  rw [hd2.deriv, secondVariationFreeEnergy]
  simp only [I₂]
  ring

/-! #### Fourier representation of the second variation at the uniform state -/

private lemma memLp_ofReal_continuous {δρ : ℝ → ℝ} (hcont : Continuous δρ) :
    MemLp (fun x ↦ (δρ x : ℂ)) 2 (volume.restrict (Ioc (0 : ℝ) (2 * π))) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (2 * π))) := ⟨by
    simp only [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_lt_top⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Complex.continuous_ofReal.comp hcont).continuousOn (s := Icc (0 : ℝ) (2 * π))
  exact MemLp.of_bound (Complex.continuous_ofReal.comp hcont).aestronglyMeasurable C
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hC x (Ioc_subset_Icc_self hx))

private lemma fourier_neg_nat_two_pi {T : ℝ} (hT : T = 2 * π) (j : ℕ) (x : ℝ) :
    fourier (-(j : ℤ)) (x : AddCircle T) =
      (Real.cos ((j : ℝ) * x) : ℂ) - (Real.sin ((j : ℝ) * x) : ℂ) * Complex.I := by
  subst hT
  rw [fourier_coe_apply]
  have hpi : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (0 : ℝ) < 2 * π).ne'
  have harg : (2 * π * Complex.I * (-(j : ℤ) : ℤ) * (x : ℂ)) / ((2 * π : ℝ) : ℂ) =
      (-((j : ℝ) * x) : ℂ) * Complex.I := by
    push_cast
    field_simp [hpi]
  rw [harg, Complex.exp_mul_I]
  have hcos : Complex.cos (-((j : ℝ) * x) : ℂ) = (Real.cos ((j : ℝ) * x) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_cos, Real.cos_neg]
  have hsin : Complex.sin (-((j : ℝ) * x) : ℂ) = -(Real.sin ((j : ℝ) * x) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_neg, ← Complex.ofReal_sin, Real.sin_neg,
      Complex.ofReal_neg]
  rw [hcos, hsin]
  ring

private lemma moments_sq_eq_fourierCoeffOn_norm_sq {δρ : ℝ → ℝ} (hcont : Continuous δρ) (j : ℕ) :
    cosineMoment δρ j ^ 2 + sineMoment δρ j ^ 2 =
      (2 * π) ^ 2 *
        ‖fourierCoeffOn (by positivity : (0 : ℝ) < 2 * π) (fun x ↦ (δρ x : ℂ)) (j : ℤ)‖ ^ 2 := by
  have hcoeff :
      fourierCoeffOn (by positivity : (0 : ℝ) < 2 * π) (fun x ↦ (δρ x : ℂ)) (j : ℤ) =
        (((2 * π)⁻¹ * cosineMoment δρ j : ℝ) : ℂ) -
          (((2 * π)⁻¹ * sineMoment δρ j : ℝ) : ℂ) * Complex.I := by
    rw [fourierCoeffOn_eq_integral]
    have hint_eq : (∫ x in (0 : ℝ)..(2 * π),
        fourier (-(j : ℤ)) (x : AddCircle (2 * π - 0)) • (δρ x : ℂ)) =
        ∫ x in (0 : ℝ)..(2 * π),
          (((Real.cos ((j : ℝ) * x) * δρ x : ℝ) : ℂ) -
            ((Real.sin ((j : ℝ) * x) * δρ x : ℝ) : ℂ) * Complex.I) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [smul_eq_mul, fourier_neg_nat_two_pi (sub_zero _) j x]
      push_cast; ring
    have hc : IntervalIntegrable (fun x : ℝ ↦ ((Real.cos ((j : ℝ) * x) * δρ x : ℝ) : ℂ))
        volume 0 (2 * π) :=
      (Complex.continuous_ofReal.comp
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
          hcont)).intervalIntegrable _ _
    have hs : IntervalIntegrable
        (fun x : ℝ ↦ ((Real.sin ((j : ℝ) * x) * δρ x : ℝ) : ℂ) * Complex.I) volume 0 (2 * π) :=
      ((Complex.continuous_ofReal.comp
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
          hcont)).mul continuous_const).intervalIntegrable _ _
    rw [hint_eq, sub_zero, one_div, Complex.real_smul, intervalIntegral.integral_sub hc hs,
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
    simp only [cosineMoment_def, sineMoment_def, Complex.ofReal_mul]
    ring
  rw [hcoeff]
  set r : ℝ := (2 * π)⁻¹ * cosineMoment δρ j
  set s : ℝ := (2 * π)⁻¹ * sineMoment δρ j
  have hnorm : ‖(r : ℂ) - (s : ℂ) * Complex.I‖ ^ 2 = r ^ 2 + s ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
    ring
  rw [hnorm]
  have hpi : (2 * π : ℝ) ≠ 0 := (by positivity : (0 : ℝ) < 2 * π).ne'
  simp only [r, s]
  field_simp [hpi]

private lemma fourierCoeffOn_ofReal_neg (δρ : ℝ → ℝ) (z : ℤ) :
    fourierCoeffOn (by positivity : (0 : ℝ) < 2 * π) (fun x ↦ (δρ x : ℂ)) (-z) =
      starRingEnd ℂ
        (fourierCoeffOn (by positivity : (0 : ℝ) < 2 * π) (fun x ↦ (δρ x : ℂ)) z) := by
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
  simp only [neg_neg, one_div, smul_eq_mul, Complex.real_smul, map_mul, Complex.conj_ofReal]
  congr 1
  have hconj := (Complex.conjLIE.toLinearIsometry.intervalIntegral_comp_comm
    (a := (0 : ℝ)) (b := 2 * π) (μ := volume)
    (fun x ↦ fourier (-z) (x : AddCircle (2 * π - 0)) * (δρ x : ℂ))).symm
  change (∫ x in (0 : ℝ)..(2 * π), fourier z (x : AddCircle (2 * π - 0)) * (δρ x : ℂ)) =
    Complex.conjLIE.toLinearIsometry
      (∫ x in (0 : ℝ)..(2 * π), fourier (-z) (x : AddCircle (2 * π - 0)) * (δρ x : ℂ))
  rw [hconj]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  change fourier z (x : AddCircle (2 * π - 0)) * (δρ x : ℂ) =
    starRingEnd ℂ (fourier (-z) (x : AddCircle (2 * π - 0)) * (δρ x : ℂ))
  rw [map_mul, Complex.conj_ofReal, fourier_neg, starRingEnd_self_apply]

private lemma fourierCoeffOn_ofReal_zero (δρ : ℝ → ℝ) :
    fourierCoeffOn (by positivity : (0 : ℝ) < 2 * π) (fun x ↦ (δρ x : ℂ)) 0 =
      ((2 * π)⁻¹ * ∫ x in (0 : ℝ)..(2 * π), δρ x : ℂ) := by
  rw [fourierCoeffOn_eq_integral]
  simp only [sub_zero, neg_zero, fourier_zero, one_smul, one_div, Complex.real_smul,
    intervalIntegral.integral_ofReal]

private lemma tsum_int_of_even_zero {g : ℤ → ℝ} (hg : Summable g) (h0 : g 0 = 0)
    (heven : ∀ z : ℤ, g (-z) = g z) :
    ∑' z : ℤ, g z = 2 * ∑' j : ℕ, if 1 ≤ j then g (j : ℤ) else 0 := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim Int.ofNat Int.negSucc
      invFun := fun z ↦ match z with | Int.ofNat n => Sum.inl n | Int.negSucc n => Sum.inr n
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun z ↦ by cases z <;> rfl }
  have hpos_sum : Summable (fun n : ℕ ↦ g (n : ℤ)) := hg.comp_injective Int.ofNat_injective
  have hneg_sum : Summable (fun n : ℕ ↦ g (Int.negSucc n)) :=
    hg.comp_injective fun _ _ h ↦ Int.negSucc.inj h
  rw [← Equiv.tsum_eq e g, Summable.tsum_sum hpos_sum hneg_sum]
  simp only [e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
  have hneg_eq : (fun n : ℕ ↦ g (Int.negSucc n)) = fun n : ℕ ↦ g ((n + 1 : ℕ) : ℤ) := by
    ext n; exact heven ((n + 1 : ℕ) : ℤ)
  have hofNat : (fun n : ℕ ↦ g (Int.ofNat n)) = fun n : ℕ ↦ g (n : ℤ) := rfl
  rw [hneg_eq, hofNat, hpos_sum.tsum_eq_zero_add, Int.natCast_zero, h0, zero_add]
  have hite_sum : Summable (fun j : ℕ ↦ if 1 ≤ j then g (j : ℤ) else 0) :=
    hpos_sum.congr_cofinite (Filter.eventually_cofinite.mpr
      ((Set.finite_singleton (0 : ℕ)).subset fun j hj ↦ by
        by_contra hne
        simp only [Set.mem_singleton_iff] at hne
        have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hne
        exact hj (by simp [hj1])))
  rw [hite_sum.tsum_eq_zero_add]
  simp only [show ¬(1 ≤ 0) by decide, ↓reduceIte, zero_add, Nat.le_add_left]
  ring

private lemma integral_mul_periodicConv_cosPoly (a : ℕ → ℝ) (n : ℕ) {δρ : ℝ → ℝ}
    (hcont : Continuous δρ) :
    ∫ x in (0 : ℝ)..(2 * π), δρ x * periodicConv (cosPoly a n) δρ x =
      ∑ k ∈ Finset.Icc 1 n, a k * (cosineMoment δρ k ^ 2 + sineMoment δρ k ^ 2) := by
  have hconv : ∀ x : ℝ, periodicConv (cosPoly a n) δρ x =
      ∑ k ∈ Finset.Icc 1 n,
        a k * (cosineMoment δρ k * Real.cos ((k : ℝ) * x) +
          sineMoment δρ k * Real.sin ((k : ℝ) * x)) :=
    fun x ↦ periodicConv_cosPoly (hcont.intervalIntegrable _ _) x
  simp_rw [hconv, Finset.mul_sum]
  rw [intervalIntegral_finset_sum_real]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hrew : (fun x : ℝ ↦ δρ x * (a k * (cosineMoment δρ k * Real.cos ((k : ℝ) * x) +
        sineMoment δρ k * Real.sin ((k : ℝ) * x)))) =
        fun x ↦ (a k * cosineMoment δρ k) * (Real.cos ((k : ℝ) * x) * δρ x) +
          (a k * sineMoment δρ k) * (Real.sin ((k : ℝ) * x) * δρ x) := by ext x; ring
    have hc : IntervalIntegrable (fun x : ℝ ↦ Real.cos ((k : ℝ) * x) * δρ x) volume 0 (2 * π) :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
        hcont).intervalIntegrable _ _
    have hs : IntervalIntegrable (fun x : ℝ ↦ Real.sin ((k : ℝ) * x) * δρ x) volume 0 (2 * π) :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
        hcont).intervalIntegrable _ _
    rw [hrew, intervalIntegral.integral_add (hc.const_mul _) (hs.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [cosineMoment_def, sineMoment_def]; ring
  · intro k _
    exact (Continuous.intervalIntegrable (by fun_prop) _ _)

/-- Exact Fourier representation of the second variation of the free energy at the uniform density
`ρ₀ = 1 / (2π)` for any continuous mean-zero perturbation `δρ` and cosine-polynomial interaction
`W = cosPoly a n`. -/
theorem secondVariationFreeEnergy_fourier_eq (β : ℝ) (a : ℕ → ℝ) (n : ℕ) {δρ : ℝ → ℝ}
    (hcont : Continuous δρ) (hmean : ∫ x in (0 : ℝ)..(2 * π), δρ x = 0) :
    secondVariationFreeEnergy β (cosPoly a n) uniformDensity δρ =
      (2 * π) ^ 2 * ∑' j : ℕ,
        if 1 ≤ j then
          (β⁻¹ + if j ≤ n then a j / 2 else 0) *
            ‖fourierCoeffOn (by positivity : (0 : ℝ) < 2 * π)
              (fun x ↦ (δρ x : ℂ)) (j : ℤ)‖ ^ 2
        else 0 := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  set c : ℤ → ℂ := fourierCoeffOn h2pi (fun x ↦ (δρ x : ℂ))
  have hParseval := hasSum_sq_fourierCoeffOn h2pi (memLp_ofReal_continuous hcont)
  have hsum_z : Summable (fun z : ℤ ↦ ‖c z‖ ^ 2) := hParseval.summable
  have hc0 : ‖c 0‖ ^ 2 = 0 := by
    simp only [c, fourierCoeffOn_ofReal_zero, hmean, mul_zero, Complex.ofReal_zero, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hceven : ∀ z : ℤ, ‖c (-z)‖ ^ 2 = ‖c z‖ ^ 2 := fun z ↦ by
    simp only [c, fourierCoeffOn_ofReal_neg, Complex.norm_conj]
  have htsum_eq : ∑' z : ℤ, ‖c z‖ ^ 2 = 2 * ∑' j : ℕ, if 1 ≤ j then ‖c (j : ℤ)‖ ^ 2 else 0 :=
    tsum_int_of_even_zero hsum_z hc0 hceven
  have hnorm_int : ∫ x in (0 : ℝ)..(2 * π), (δρ x) ^ 2 =
      4 * π * ∑' j : ℕ, if 1 ≤ j then ‖c (j : ℤ)‖ ^ 2 else 0 := by
    have hp := hParseval.tsum_eq
    simp only [sub_zero, smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hp
    rw [htsum_eq] at hp
    have hmul := congr_arg (fun t ↦ (2 * π) * t) hp
    simp only [← mul_assoc, mul_inv_cancel₀ h2pi.ne', one_mul] at hmul
    linarith [hmul]
  have hentropy : (β⁻¹ / 2) * (∫ x in (0 : ℝ)..(2 * π), (δρ x) ^ 2 / uniformDensity x) =
      (2 * π) ^ 2 * ∑' j : ℕ, if 1 ≤ j then β⁻¹ * ‖c (j : ℤ)‖ ^ 2 else 0 := by
    simp only [uniformDensity_apply, div_inv_eq_mul, intervalIntegral.integral_mul_const]
    rw [hnorm_int]
    have hpull : (∑' j : ℕ, if 1 ≤ j then β⁻¹ * ‖c (j : ℤ)‖ ^ 2 else 0) =
        β⁻¹ * ∑' j : ℕ, if 1 ≤ j then ‖c (j : ℤ)‖ ^ 2 else 0 := by
      rw [← tsum_mul_left]; congr 1; ext j; split_ifs <;> ring
    rw [hpull]; ring
  have hinter : (1 / 2) * (∫ x in (0 : ℝ)..(2 * π), δρ x * periodicConv (cosPoly a n) δρ x) =
      (2 * π) ^ 2 * ∑' j : ℕ,
        if 1 ≤ j then (if j ≤ n then a j / 2 else 0) * ‖c (j : ℤ)‖ ^ 2 else 0 := by
    rw [integral_mul_periodicConv_cosPoly a n hcont]
    have hsum_fin : (∑' j : ℕ,
        if 1 ≤ j then (if j ≤ n then a j / 2 else 0) * ‖c (j : ℤ)‖ ^ 2 else 0) =
        ∑ k ∈ Finset.Icc 1 n, (a k / 2) * ‖c (k : ℤ)‖ ^ 2 := by
      rw [tsum_eq_sum (s := Finset.Icc 1 n)]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
        simp [h1, h2]
      · intro k hk
        simp only [Finset.mem_Icc, not_and_or, not_le] at hk
        rcases hk with h1 | h2
        · simp [show ¬(1 ≤ k) by omega]
        · simp [show ¬(k ≤ n) by omega]
    rw [hsum_fin, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [moments_sq_eq_fourierCoeffOn_norm_sq hcont k]
    simp only [c]; ring
  have hsum_base : Summable (fun j : ℕ ↦ if 1 ≤ j then β⁻¹ * ‖c (j : ℤ)‖ ^ 2 else 0) :=
    ((hsum_z.comp_injective Int.ofNat_injective).mul_left β⁻¹).congr_cofinite
      (Filter.eventually_cofinite.mpr ((Set.finite_singleton (0 : ℕ)).subset fun j hj ↦ by
        by_contra hne
        simp only [Set.mem_singleton_iff] at hne
        exact hj (by simp [Nat.one_le_iff_ne_zero.mpr hne])))
  have hsum_fin : Summable (fun j : ℕ ↦
      if 1 ≤ j then (if j ≤ n then a j / 2 else 0) * ‖c (j : ℤ)‖ ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := Finset.Icc 1 n) fun j hj ↦ by
      simp only [Finset.mem_Icc, not_and_or, not_le] at hj
      rcases hj with h1 | h2
      · simp [show ¬(1 ≤ j) by omega]
      · simp [show ¬(j ≤ n) by omega]
  rw [secondVariationFreeEnergy, hinter, hentropy, ← mul_add, ← hsum_fin.tsum_add hsum_base]
  congr 1
  refine tsum_congr fun j ↦ ?_
  split_ifs <;> ring

/-! #### Cumulative perturbation integration-by-parts identities (lines 562–595) -/

private lemma periodic_deriv {f : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic f T) :
    Function.Periodic (deriv f) T := fun x ↦ by
  have h := congr_fun (congr_arg deriv (funext hper)) x
  simpa [deriv_comp_add_const] using h

private lemma contDiff_one_deriv_of_contDiff_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) := by
  have h2 : ContDiff ℝ (((1 : ℕ) : WithTop ℕ∞) + 1) f := by convert hf using 1; norm_num
  exact (contDiff_succ_iff_deriv.mp h2).2.2

private lemma periodicConv_deriv_right {W q : ℝ → ℝ}
    (hW : ContDiff ℝ 1 W) (hWper : Function.Periodic W (2 * π))
    (hq : ContDiff ℝ 1 q) (hqper : Function.Periodic q (2 * π)) (x : ℝ) :
    periodicConv W (deriv q) x = periodicConv (deriv W) q x := by
  simp only [periodicConv_apply]
  have hu : ∀ y ∈ uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun t ↦ W (x - t)) (-deriv W (x - y)) y := fun y _ ↦ by
    simpa [Function.comp_def, mul_neg, mul_one] using
      (hW.differentiable one_ne_zero (x - y)).hasDerivAt.comp y ((hasDerivAt_id y).const_sub x)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu
    (fun y _ ↦ (hq.differentiable one_ne_zero y).hasDerivAt)
    (((hW.continuous_deriv le_rfl).comp (continuous_const.sub continuous_id)).neg.intervalIntegrable
      _ _)
    ((hq.continuous_deriv le_rfl).intervalIntegrable _ _)
  have hbdry : W (x - 2 * π) * q (2 * π) - W (x - 0) * q 0 = 0 := by
    have hq2 : q (2 * π) = q 0 := by simpa only [zero_add] using hqper 0
    rw [hq2, hWper.sub_eq x, sub_zero, sub_self]
  rw [hbdry, zero_sub] at hibp
  have hneg : (fun y ↦ -deriv W (x - y) * q y) = fun y ↦ -(deriv W (x - y) * q y) := by
    ext y; ring
  rw [hibp, hneg, intervalIntegral.integral_neg, neg_neg]

/-- Integration-by-parts identity for the interaction term of the second variation under
`δρ = q'`. -/
theorem interaction_secondVariation_ibp {W q : ℝ → ℝ}
    (hW : ContDiff ℝ 2 W) (hWper : Function.Periodic W (2 * π))
    (hq : ContDiff ℝ 2 q) (hqper : Function.Periodic q (2 * π)) :
    (1 / 2) * (∫ x in (0 : ℝ)..(2 * π), deriv q x * periodicConv W (deriv q) x) =
      (1 / 2) * (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π),
        q x * (-iteratedDeriv 2 W (x - y)) * q y) := by
  congr 1
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by norm_num)
  have hq1 : ContDiff ℝ 1 q := hq.of_le (by norm_num)
  have hW'1 : ContDiff ℝ 1 (deriv W) := contDiff_one_deriv_of_contDiff_two hW
  have hW'per : Function.Periodic (deriv W) (2 * π) := periodic_deriv hWper
  have hstep1 : (fun x ↦ deriv q x * periodicConv W (deriv q) x) =
      fun x ↦ periodicConv (deriv W) q x * deriv q x := by
    ext x; rw [periodicConv_deriv_right hW1 hWper hq1 hqper x, mul_comm]
  rw [hstep1]
  have hu' : IntervalIntegrable (periodicConv (deriv (deriv W)) q) volume 0 (2 * π) :=
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((hW'1.continuous_deriv le_rfl).comp (continuous_fst.sub continuous_snd)).mul
        (hq.continuous.comp continuous_snd)) 0 (2 * π)).intervalIntegrable _ _
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ ↦ hasDerivAt_periodicConv hW'1 hq.continuous x)
    (fun x _ ↦ (hq1.differentiable one_ne_zero x).hasDerivAt)
    hu' ((hq1.continuous_deriv le_rfl).intervalIntegrable _ _)
  have hbdry : periodicConv (deriv W) q (2 * π) * q (2 * π) -
      periodicConv (deriv W) q 0 * q 0 = 0 := by
    have hq2 : q (2 * π) = q 0 := by simpa only [zero_add] using hqper 0
    have hc2 : periodicConv (deriv W) q (2 * π) = periodicConv (deriv W) q 0 := by
      simpa only [zero_add] using periodicConv_periodic hW'per (ρ := q) 0
    rw [hq2, hc2, sub_self]
  rw [hibp, hbdry, zero_sub, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [periodicConv_apply, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [iteratedDeriv_succ, iteratedDeriv_one]; ring

/-- Integration-by-parts identity for the entropy term of the second variation under
`δρ = q'`. -/
theorem entropy_secondVariation_ibp (β : ℝ) {ρ q : ℝ → ℝ}
    (hρ : ContDiff ℝ 1 ρ) (hρper : Function.Periodic ρ (2 * π)) (hρpos : ∀ x, 0 < ρ x)
    (hq : ContDiff ℝ 2 q) (hqper : Function.Periodic q (2 * π)) :
    (β⁻¹ / 2) * (∫ x in (0 : ℝ)..(2 * π), (deriv q x) ^ 2 / ρ x) =
      -(β⁻¹ / 2) * (∫ x in (0 : ℝ)..(2 * π), q x * deriv (fun t ↦ deriv q t / ρ t) x) := by
  have hq'1 : ContDiff ℝ 1 (deriv q) := contDiff_one_deriv_of_contDiff_two hq
  have hu1 : ContDiff ℝ 1 (fun t ↦ deriv q t / ρ t) := hq'1.div hρ fun x ↦ (hρpos x).ne'
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := (0 : ℝ)) (b := 2 * π)
    (fun x _ ↦ (hu1.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ ↦ ((hq.of_le (by norm_num)).differentiable one_ne_zero x).hasDerivAt)
    ((hu1.continuous_deriv le_rfl).intervalIntegrable _ _) (hq'1.continuous.intervalIntegrable _ _)
  have hbdry : (deriv q (2 * π) / ρ (2 * π)) * q (2 * π) - (deriv q 0 / ρ 0) * q 0 = 0 := by
    have hq2 : q (2 * π) = q 0 := by simpa only [zero_add] using hqper 0
    have hq'2 : deriv q (2 * π) = deriv q 0 := by
      simpa only [zero_add] using periodic_deriv hqper 0
    have hρ2 : ρ (2 * π) = ρ 0 := by simpa only [zero_add] using hρper 0
    rw [hq2, hq'2, hρ2, sub_self]
  rw [hbdry, zero_sub] at hibp
  have hlhs : (fun x ↦ (deriv q x) ^ 2 / ρ x) = fun x ↦ (deriv q x / ρ x) * deriv q x := by
    ext x; ring
  have hrhs : (fun x ↦ deriv (fun t ↦ deriv q t / ρ t) x * q x) =
      fun x ↦ q x * deriv (fun t ↦ deriv q t / ρ t) x := by ext x; ring
  rw [hlhs, hibp, hrhs]; ring

/-- Combined integration-by-parts representation of `secondVariationFreeEnergy β W ρ (deriv q)`
in terms of the cumulative perturbation `q`. -/
theorem secondVariationFreeEnergy_deriv_eq (β : ℝ) {W ρ q : ℝ → ℝ}
    (hW : ContDiff ℝ 2 W) (hWper : Function.Periodic W (2 * π))
    (hρ : ContDiff ℝ 1 ρ) (hρper : Function.Periodic ρ (2 * π)) (hρpos : ∀ x, 0 < ρ x)
    (hq : ContDiff ℝ 2 q) (hqper : Function.Periodic q (2 * π)) :
    secondVariationFreeEnergy β W ρ (deriv q) =
      (1 / 2) * (∫ x in (0 : ℝ)..(2 * π), ∫ y in (0 : ℝ)..(2 * π),
        q x * (-iteratedDeriv 2 W (x - y)) * q y) -
      (β⁻¹ / 2) * (∫ x in (0 : ℝ)..(2 * π), q x * deriv (fun t ↦ deriv q t / ρ t) x) := by
  rw [secondVariationFreeEnergy, interaction_secondVariation_ibp hW hWper hq hqper,
    entropy_secondVariation_ibp β hρ hρper hρpos hq hqper]
  ring

/-- At `W = cosPoly a n` and `ρ = uniformDensity`, the cumulative-perturbation second variation
is the quadratic form of `-(2 β)⁻¹ secondVarEigenOp β a n`. -/
theorem secondVariationFreeEnergy_cosPoly_uniformDensity_deriv_eq {β : ℝ} (hβ : β ≠ 0)
    (a : ℕ → ℝ) (n : ℕ) {q : ℝ → ℝ}
    (hq : ContDiff ℝ 2 q) (hqper : Function.Periodic q (2 * π)) :
    secondVariationFreeEnergy β (cosPoly a n) uniformDensity (deriv q) =
      -(2 * β)⁻¹ * ∫ x in (0 : ℝ)..(2 * π), q x * secondVarEigenOp β a n q x := by
  have hW2 : ContDiff ℝ 2 (cosPoly a n) := (contDiff_cosPoly a n).of_le (by simp)
  have hρ1 : ContDiff ℝ 1 uniformDensity := contDiff_const
  rw [secondVariationFreeEnergy_deriv_eq β hW2 (cosPoly_periodic a n) hρ1
    (fun _ ↦ rfl) (fun _ ↦ by simp only [uniformDensity_apply]; positivity) hq hqper]
  have hd_unif : ∀ x, deriv (fun t ↦ deriv q t / uniformDensity t) x =
      2 * π * iteratedDeriv 2 q x := fun x ↦ by
    have hfun : (fun t ↦ deriv q t / uniformDensity t) = fun t ↦ (2 * π) * deriv q t := by
      ext t; simp only [uniformDensity_apply, div_inv_eq_mul]; ring
    rw [hfun, iteratedDeriv_succ, iteratedDeriv_one]
    exact (((contDiff_one_deriv_of_contDiff_two hq).differentiable one_ne_zero
      x).hasDerivAt.const_mul (2 * π)).deriv
  have hint_eq : ∀ x, (∫ y in (0 : ℝ)..(2 * π),
      q x * (-iteratedDeriv 2 (cosPoly a n) (x - y)) * q y) =
      q x * ∫ y in (0 : ℝ)..(2 * π),
        q y * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * a k * Real.cos ((k : ℝ) * (x - y)) := by
    intro x
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    rw [iteratedDeriv_two_cosPoly, neg_neg]; ring
  simp_rw [hd_unif, hint_eq]
  have hq'' : Continuous (iteratedDeriv 2 q) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    exact (contDiff_one_deriv_of_contDiff_two hq).continuous_deriv le_rfl
  have hi1 : IntervalIntegrable (fun x ↦ q x * (2 * π * iteratedDeriv 2 q x))
      volume 0 (2 * π) :=
    (hq.continuous.mul (continuous_const.mul hq'')).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun x ↦ q x * ∫ y in (0 : ℝ)..(2 * π),
      q y * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * a k * Real.cos ((k : ℝ) * (x - y)))
      volume 0 (2 * π) := by
    have hker : Continuous (fun p : ℝ × ℝ ↦
        q p.2 * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * a k * Real.cos ((k : ℝ) * (p.1 - p.2))) := by
      have hqcont : Continuous q := hq.continuous
      fun_prop
    exact (hq.continuous.mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hker 0 (2 * π))).intervalIntegrable _ _
  have hsplit : (fun x ↦ q x * secondVarEigenOp β a n q x) =
      fun x ↦ q x * (2 * π * iteratedDeriv 2 q x) -
        β * (q x * ∫ y in (0 : ℝ)..(2 * π),
          q y * ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * a k * Real.cos ((k : ℝ) * (x - y))) := by
    ext x; simp only [secondVarEigenOp]; ring
  rw [hsplit, intervalIntegral.integral_sub hi1 (hi2.const_mul β),
    intervalIntegral.integral_const_mul]
  field_simp [hβ]; ring

/-! #### Eigenvalue problem and Section 3.1 errata counterexamples -/

private lemma iteratedDeriv_two_sin_mode (A : ℝ) (s : ℕ) (x : ℝ) :
    iteratedDeriv 2 (fun t ↦ A * Real.sin ((s : ℝ) * t)) x =
      -((s : ℝ) ^ 2) * (A * Real.sin ((s : ℝ) * x)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun t ↦ A * Real.sin ((s : ℝ) * t)) =
      fun t ↦ A * (s : ℝ) * Real.cos ((s : ℝ) * t) := by
    ext t
    have h : HasDerivAt (fun y ↦ A * Real.sin ((s : ℝ) * y))
        (A * (Real.cos ((s : ℝ) * t) * ((s : ℝ) * 1))) t := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_sin ((s : ℝ) * t)).comp t
        ((hasDerivAt_id' t).const_mul (s : ℝ))).const_mul A
    rw [h.deriv]; ring
  rw [hd1]
  have hd2 : HasDerivAt (fun y ↦ A * (s : ℝ) * Real.cos ((s : ℝ) * y))
      (A * (s : ℝ) * (-Real.sin ((s : ℝ) * x) * ((s : ℝ) * 1))) x := by
    simpa [Function.comp_def] using ((Real.hasDerivAt_cos ((s : ℝ) * x)).comp x
      ((hasDerivAt_id' x).const_mul (s : ℝ))).const_mul (A * (s : ℝ))
  rw [hd2.deriv]; ring

private lemma iteratedDeriv_two_cos_mode (A : ℝ) (s : ℕ) (x : ℝ) :
    iteratedDeriv 2 (fun t ↦ A * Real.cos ((s : ℝ) * t)) x =
      -((s : ℝ) ^ 2) * (A * Real.cos ((s : ℝ) * x)) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv (fun t ↦ A * Real.cos ((s : ℝ) * t)) =
      fun t ↦ -(A * (s : ℝ) * Real.sin ((s : ℝ) * t)) := by
    ext t
    have h : HasDerivAt (fun y ↦ A * Real.cos ((s : ℝ) * y))
        (A * (-Real.sin ((s : ℝ) * t) * ((s : ℝ) * 1))) t := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_cos ((s : ℝ) * t)).comp t
        ((hasDerivAt_id' t).const_mul (s : ℝ))).const_mul A
    rw [h.deriv]; ring
  rw [hd1]
  have hd2 : HasDerivAt (fun y ↦ -(A * (s : ℝ) * Real.sin ((s : ℝ) * y)))
      (-(A * (s : ℝ) * (Real.cos ((s : ℝ) * x) * ((s : ℝ) * 1)))) x := by
    simpa [Function.comp_def] using (((Real.hasDerivAt_sin ((s : ℝ) * x)).comp x
      ((hasDerivAt_id' x).const_mul (s : ℝ))).const_mul (A * (s : ℝ))).fun_neg
  rw [hd2.deriv]; ring

private lemma periodicConv_cosPoly_sin_mode (c : ℕ → ℝ) (n : ℕ) {s : ℕ} (hs : 1 ≤ s)
    (A x : ℝ) :
    periodicConv (cosPoly c n) (fun y ↦ A * Real.sin ((s : ℝ) * y)) x =
      if s ≤ n then π * c s * (A * Real.sin ((s : ℝ) * x)) else 0 := by
  rw [periodicConv_cosPoly (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hcm : ∀ k : ℕ, cosineMoment (fun y ↦ A * Real.sin ((s : ℝ) * y)) k = 0 := fun k ↦ by
    simp only [cosineMoment_def]
    have h1 : (fun y ↦ Real.cos ((k : ℝ) * y) * (A * Real.sin ((s : ℝ) * y))) =
        fun y ↦ A * (Real.cos ((k : ℝ) * y) * Real.sin ((s : ℝ) * y)) := by ext y; ring
    rw [h1, intervalIntegral.integral_const_mul, integral_cos_mul_sin, mul_zero]
  have hsm : ∀ k : ℕ, sineMoment (fun y ↦ A * Real.sin ((s : ℝ) * y)) k =
      if k = s then A * π else 0 := fun k ↦ by
    simp only [sineMoment_def]
    have h1 : (fun y ↦ Real.sin ((k : ℝ) * y) * (A * Real.sin ((s : ℝ) * y))) =
        fun y ↦ A * (Real.sin ((k : ℝ) * y) * Real.sin ((s : ℝ) * y)) := by ext y; ring
    rw [h1, intervalIntegral.integral_const_mul, integral_sin_mul_sin]
    by_cases hks : k = s
    · subst hks; simp [show k ≠ 0 by omega]
    · simp [hks]
  simp_rw [hcm, hsm, zero_mul, zero_add]
  have hsum : (∑ k ∈ Finset.Icc 1 n, c k * ((if k = s then A * π else 0) *
      Real.sin ((k : ℝ) * x))) =
      ∑ k ∈ Finset.Icc 1 n, if k = s then π * c k * (A * Real.sin ((k : ℝ) * x)) else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  rw [hsum, Finset.sum_ite_eq']
  simp only [Finset.mem_Icc, hs, true_and]

private lemma periodicConv_cosPoly_cos_mode (c : ℕ → ℝ) (n : ℕ) {s : ℕ} (hs : 1 ≤ s)
    (A x : ℝ) :
    periodicConv (cosPoly c n) (fun y ↦ A * Real.cos ((s : ℝ) * y)) x =
      if s ≤ n then π * c s * (A * Real.cos ((s : ℝ) * x)) else 0 := by
  rw [periodicConv_cosPoly (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hsm : ∀ k : ℕ, sineMoment (fun y ↦ A * Real.cos ((s : ℝ) * y)) k = 0 := fun k ↦ by
    simp only [sineMoment_def]
    have h1 : (fun y ↦ Real.sin ((k : ℝ) * y) * (A * Real.cos ((s : ℝ) * y))) =
        fun y ↦ A * (Real.cos ((s : ℝ) * y) * Real.sin ((k : ℝ) * y)) := by ext y; ring
    rw [h1, intervalIntegral.integral_const_mul, integral_cos_mul_sin, mul_zero]
  have hcm : ∀ k : ℕ, cosineMoment (fun y ↦ A * Real.cos ((s : ℝ) * y)) k =
      if k = s then A * π else 0 := fun k ↦ by
    simp only [cosineMoment_def]
    have h1 : (fun y ↦ Real.cos ((k : ℝ) * y) * (A * Real.cos ((s : ℝ) * y))) =
        fun y ↦ A * (Real.cos ((k : ℝ) * y) * Real.cos ((s : ℝ) * y)) := by ext y; ring
    rw [h1, intervalIntegral.integral_const_mul, integral_cos_mul_cos]
    by_cases hks : k = s
    · subst hks; simp [show k ≠ 0 by omega]
    · simp [hks]
  simp_rw [hcm, hsm, zero_mul, add_zero]
  have hsum : (∑ k ∈ Finset.Icc 1 n, c k * ((if k = s then A * π else 0) *
      Real.cos ((k : ℝ) * x))) =
      ∑ k ∈ Finset.Icc 1 n, if k = s then π * c k * (A * Real.cos ((k : ℝ) * x)) else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> ring
  rw [hsum, Finset.sum_ite_eq']
  simp only [Finset.mem_Icc, hs, true_and]

/-- Exact eigenfunction identity on sine modes `q_s(x) = A sin(s x)` (`s ≥ 1`) for the
second-variation operator `secondVarEigenOp`. -/
theorem secondVarEigenOp_sin_mode (β : ℝ) (a : ℕ → ℝ) (n : ℕ) {s : ℕ} (hs : 1 ≤ s)
    (A x : ℝ) :
    secondVarEigenOp β a n (fun t ↦ A * Real.sin ((s : ℝ) * t)) x =
      -2 * secondVarEigenvalue β a n s * (A * Real.sin ((s : ℝ) * x)) := by
  have hint : (∫ y in (0 : ℝ)..(2 * π), (A * Real.sin ((s : ℝ) * y)) *
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * a k * Real.cos ((k : ℝ) * (x - y))) =
      if s ≤ n then π * ((s : ℝ) ^ 2 * a s) * (A * Real.sin ((s : ℝ) * x)) else 0 := by
    have hEq := periodicConv_cosPoly_sin_mode (fun k ↦ (k : ℝ) ^ 2 * a k) n hs A x
    simpa only [periodicConv_apply, cosPoly_apply, mul_comm (A * Real.sin _)] using hEq
  simp only [secondVarEigenOp, secondVarEigenvalue, iteratedDeriv_two_sin_mode, hint]
  split_ifs <;> ring

/-- Exact eigenfunction identity on cosine modes `q_s(x) = A cos(s x)` (`s ≥ 1`) for the
second-variation operator `secondVarEigenOp`. -/
theorem secondVarEigenOp_cos_mode (β : ℝ) (a : ℕ → ℝ) (n : ℕ) {s : ℕ} (hs : 1 ≤ s)
    (A x : ℝ) :
    secondVarEigenOp β a n (fun t ↦ A * Real.cos ((s : ℝ) * t)) x =
      -2 * secondVarEigenvalue β a n s * (A * Real.cos ((s : ℝ) * x)) := by
  have hint : (∫ y in (0 : ℝ)..(2 * π), (A * Real.cos ((s : ℝ) * y)) *
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 * a k * Real.cos ((k : ℝ) * (x - y))) =
      if s ≤ n then π * ((s : ℝ) ^ 2 * a s) * (A * Real.cos ((s : ℝ) * x)) else 0 := by
    have hEq := periodicConv_cosPoly_cos_mode (fun k ↦ (k : ℝ) ^ 2 * a k) n hs A x
    simpa only [periodicConv_apply, cosPoly_apply, mul_comm (A * Real.cos _)] using hEq
  simp only [secondVarEigenOp, secondVarEigenvalue, iteratedDeriv_two_cos_mode, hint]
  split_ifs <;> ring

/-- Counterexample to the `+ β` sign printed in Eq. `(evalue)` of `arXiv:2406.04884v3`:
for the Kuramoto potential `a 1 = -1` at `β = 4 > β_c = 2` and `q(x) = sin x`, the literal `+ β`
operator gives eigenvalue `3π > 0` instead of `secondVarEigenvalue 4 a 1 1 = -π < 0`. -/
theorem secondVarEigenOpPaper_line598_counterexample :
    let a : ℕ → ℝ := fun k ↦ if k = 1 then -1 else 0
    secondVarEigenOpPaper 4 a 1 (fun x ↦ Real.sin x) (π / 2) =
        -2 * (3 * π) * Real.sin (π / 2) ∧
      secondVarEigenvalue 4 a 1 1 = -π ∧
      secondVarEigenOpPaper 4 a 1 (fun x ↦ Real.sin x) (π / 2) ≠
        -2 * secondVarEigenvalue 4 a 1 1 * Real.sin (π / 2) := by
  intro a
  have hfun : (fun x : ℝ ↦ Real.sin x) = fun x ↦ (1 : ℝ) * Real.sin (((1 : ℕ) : ℝ) * x) := by
    ext x; simp
  have hd : iteratedDeriv 2 (fun x : ℝ ↦ Real.sin x) (π / 2) = -Real.sin (π / 2) := by
    rw [hfun, iteratedDeriv_two_sin_mode]; simp
  have hint : (∫ y in (0 : ℝ)..(2 * π),
      Real.sin y * ∑ k ∈ Finset.Icc (1 : ℕ) 1,
        (k : ℝ) ^ 2 * a k * Real.cos ((k : ℝ) * (π / 2 - y))) =
      -π * Real.sin (π / 2) := by
    have h := periodicConv_cosPoly_sin_mode (fun k ↦ (k : ℝ) ^ 2 * a k) 1 le_rfl 1 (π / 2)
    have hcomm : (∫ y in (0 : ℝ)..(2 * π),
        Real.sin y * ∑ k ∈ Finset.Icc (1 : ℕ) 1,
          (k : ℝ) ^ 2 * a k * Real.cos ((k : ℝ) * (π / 2 - y))) =
        periodicConv (cosPoly (fun k ↦ (k : ℝ) ^ 2 * a k) 1)
          (fun y ↦ (1 : ℝ) * Real.sin (((1 : ℕ) : ℝ) * y)) (π / 2) := by
      simp only [periodicConv_apply, cosPoly_apply, Nat.cast_one, one_mul]
      exact intervalIntegral.integral_congr fun y _ ↦ mul_comm _ _
    rw [hcomm, h]
    simp [a]
  have hpaper : secondVarEigenOpPaper 4 a 1 (fun x ↦ Real.sin x) (π / 2) =
      -2 * (3 * π) * Real.sin (π / 2) := by
    simp only [secondVarEigenOpPaper, hd, hint]; ring
  have hval : secondVarEigenvalue 4 a 1 1 = -π := by
    simp only [secondVarEigenvalue, le_rfl, ↓reduceIte, a]; ring
  refine ⟨hpaper, hval, ?_⟩
  rw [hpaper, hval, Real.sin_pi_div_two]
  intro heq
  exact Real.pi_ne_zero (by linarith)

/-- Counterexample to the positivity inequalities `β a_s < -2` and `β < -a_s / 2` printed in
Section 3.1 of `arXiv:2406.04884v3`: for `a 1 = -1` and `β = 1`, `secondVarEigenvalue 1 a 1 1`
is strictly positive (`π / 2 > 0`), yet both `β * a 1 < -2` and `β < -a 1 / 2` are false,
whereas the sharp condition `β < -2 / a 1 = 2` holds. -/
theorem secondVarEigenvalue_line612_counterexample :
    let a : ℕ → ℝ := fun k ↦ if k = 1 then -1 else 0
    0 < secondVarEigenvalue 1 a 1 1 ∧
      ¬((1 : ℝ) * a 1 < -2) ∧
      ¬((1 : ℝ) < -a 1 / 2) ∧
      (1 : ℝ) < -2 / a 1 := by
  intro a
  refine ⟨?_, by norm_num [a], by norm_num [a], by norm_num [a]⟩
  simp only [secondVarEigenvalue, le_rfl, ↓reduceIte, a]
  linarith [Real.pi_pos]

/-! #### Critical inverse temperature `β_c`, stability threshold, and examples -/

private lemma criticalBeta_image_eq (a : ℕ → ℝ) (n : ℕ) :
    ((fun k ↦ -2 / a k) '' {k : ℕ | 1 ≤ k ∧ k ≤ n ∧ a k < 0}) =
      ((((Finset.Icc 1 n).filter (fun k ↦ a k < 0)).image (fun k ↦ -2 / a k)) : Set ℝ) := by
  classical
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.coe_image, Finset.mem_coe,
    Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- The infimum defining `criticalBeta a n` is attained at some mode `k ∈ [1, n]` with `a k < 0`. -/
theorem exists_eq_criticalBeta {a : ℕ → ℝ} {n : ℕ}
    (ha_neg : ∃ k ∈ Finset.Icc 1 n, a k < 0) :
    ∃ k ∈ Finset.Icc 1 n, a k < 0 ∧ criticalBeta a n = -2 / a k := by
  classical
  let T : Finset ℕ := (Finset.Icc 1 n).filter (fun k ↦ a k < 0)
  have hTne : T.Nonempty := by
    obtain ⟨k, hk, hneg⟩ := ha_neg
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hneg⟩⟩
  let S : Finset ℝ := T.image (fun k ↦ -2 / a k)
  have hSne : S.Nonempty := hTne.image _
  have hmin : criticalBeta a n = S.min' hSne := by
    rw [criticalBeta_def, criticalBeta_image_eq]
    exact IsLeast.csInf_eq ⟨Finset.min'_mem S hSne, fun y hy ↦ Finset.min'_le S y hy⟩
  obtain ⟨k, hkT, hk_eq⟩ := Finset.mem_image.mp (Finset.min'_mem S hSne)
  obtain ⟨hkIcc, hkneg⟩ := Finset.mem_filter.mp hkT
  exact ⟨k, hkIcc, hkneg, hmin.trans hk_eq.symm⟩

/-- Whenever at least one interaction mode `k ∈ [1, n]` has `a k < 0`, `criticalBeta a n > 0`. -/
theorem criticalBeta_pos {a : ℕ → ℝ} {n : ℕ}
    (ha_neg : ∃ k ∈ Finset.Icc 1 n, a k < 0) :
    0 < criticalBeta a n := by
  obtain ⟨k, _, hkneg, hEq⟩ := exists_eq_criticalBeta ha_neg
  rw [hEq]
  exact div_pos_of_neg_of_neg (by norm_num) hkneg

/-- Upper bound `criticalBeta a n ≤ -2 / a k` for every attractive mode `k ∈ [1, n]` with
`a k < 0`. -/
theorem criticalBeta_le_of_neg {a : ℕ → ℝ} {n k : ℕ}
    (hk : k ∈ Finset.Icc 1 n) (hak : a k < 0) :
    criticalBeta a n ≤ -2 / a k := by
  classical
  rw [criticalBeta_def, criticalBeta_image_eq]
  exact csInf_le (((Finset.Icc 1 n).filter (fun j ↦ a j < 0)).image _).bddBelow
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hk, hak⟩)))

/-- All second-variation eigenvalues `λ_s` (`s ≥ 1`) are strictly positive if and only if
`β < criticalBeta a n`. -/
theorem secondVarEigenvalue_pos_iff_lt_criticalBeta {a : ℕ → ℝ} {n : ℕ} {β : ℝ}
    (ha_neg : ∃ k ∈ Finset.Icc 1 n, a k < 0) (hβ : 0 < β) :
    (∀ s, 1 ≤ s → 0 < secondVarEigenvalue β a n s) ↔ β < criticalBeta a n := by
  constructor
  · intro hall
    obtain ⟨k, hkIcc, hkneg, hEq⟩ := exists_eq_criticalBeta ha_neg
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hkIcc
    have hpos := hall k hk1
    simp only [secondVarEigenvalue, hkn, ↓reduceIte] at hpos
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have h2 : 0 < 2 + β * a k := pos_of_mul_pos_right hpos (by positivity)
    rw [hEq, lt_div_iff_of_neg hkneg]; linarith
  · intro hlt s hs
    simp only [secondVarEigenvalue]
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    split_ifs with hsn
    · refine mul_pos (by positivity) ?_
      by_cases has : a s < 0
      · have hβs := lt_of_lt_of_le hlt
          (criticalBeta_le_of_neg (Finset.mem_Icc.mpr ⟨hs, hsn⟩) has)
        linarith [(lt_div_iff_of_neg has).mp hβs]
      · push Not at has; nlinarith
    · positivity

/-- There exists an unstable mode (`λ_s < 0`, `s ≥ 1`) if and only if `criticalBeta a n < β`. -/
theorem exists_secondVarEigenvalue_neg_iff_gt_criticalBeta {a : ℕ → ℝ} {n : ℕ} {β : ℝ}
    (ha_neg : ∃ k ∈ Finset.Icc 1 n, a k < 0) (hβ : 0 < β) :
    (∃ s, 1 ≤ s ∧ secondVarEigenvalue β a n s < 0) ↔ criticalBeta a n < β := by
  constructor
  · rintro ⟨s, hs, hneg⟩
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    simp only [secondVarEigenvalue] at hneg
    split_ifs at hneg with hsn
    · have hfac : 0 < π * (s : ℝ) ^ 2 / 2 := by positivity
      have h2 : 2 + β * a s < 0 := by nlinarith
      have has : a s < 0 := by nlinarith
      exact lt_of_le_of_lt (criticalBeta_le_of_neg (Finset.mem_Icc.mpr ⟨hs, hsn⟩) has)
        ((div_lt_iff_of_neg has).mpr (by linarith))
    · linarith [show (0 : ℝ) < π * (s : ℝ) ^ 2 by positivity]
  · intro hgt
    obtain ⟨k, hkIcc, hkneg, hEq⟩ := exists_eq_criticalBeta ha_neg
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hkIcc
    refine ⟨k, hk1, ?_⟩
    simp only [secondVarEigenvalue, hkn, ↓reduceIte]
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hEq] at hgt
    exact mul_neg_of_pos_of_neg (by positivity) (by linarith [(div_lt_iff_of_neg hkneg).mp hgt])

/-- Below the critical inverse temperature (`0 < β < criticalBeta a n`), the second variation of
the free energy at the uniform state is strictly positive on every nonzero continuous
`2π`-periodic mean-zero perturbation `δρ`. -/
theorem secondVariationFreeEnergy_pos_of_lt_criticalBeta {a : ℕ → ℝ} {n : ℕ} {β : ℝ}
    (ha_neg : ∃ k ∈ Finset.Icc 1 n, a k < 0) (hβ_pos : 0 < β) (hβ_lt : β < criticalBeta a n)
    {δρ : ℝ → ℝ} (hcont : Continuous δρ) (hper : Function.Periodic δρ (2 * π))
    (hmean : ∫ x in (0 : ℝ)..(2 * π), δρ x = 0) (hne : ∃ x, δρ x ≠ 0) :
    0 < secondVariationFreeEnergy β (cosPoly a n) uniformDensity δρ := by
  have h2pi : (0 : ℝ) < 2 * π := by positivity
  rw [secondVariationFreeEnergy_fourier_eq β a n hcont hmean]
  set c : ℤ → ℂ := fourierCoeffOn h2pi (fun x ↦ (δρ x : ℂ))
  set term : ℕ → ℝ := fun j ↦
    if 1 ≤ j then (β⁻¹ + if j ≤ n then a j / 2 else 0) * ‖c (j : ℤ)‖ ^ 2 else 0
  have hcoeff_pos : ∀ j : ℕ, 1 ≤ j → 0 < β⁻¹ + if j ≤ n then a j / 2 else 0 := by
    intro j hj
    have hev := (secondVarEigenvalue_pos_iff_lt_criticalBeta ha_neg hβ_pos).mpr hβ_lt j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    by_cases hjn : j ≤ n
    · simp only [secondVarEigenvalue, hjn, ↓reduceIte] at hev ⊢
      have h2 : 0 < 2 + β * a j := pos_of_mul_pos_right hev (by positivity)
      have hrew : β⁻¹ + a j / 2 = (2 + β * a j) / (2 * β) := by field_simp [hβ_pos.ne']
      rw [hrew]; exact div_pos h2 (by positivity)
    · simp only [hjn, ↓reduceIte, add_zero]; exact inv_pos.mpr hβ_pos
  have hParseval := hasSum_sq_fourierCoeffOn h2pi (memLp_ofReal_continuous hcont)
  have hsum_z : Summable (fun z : ℤ ↦ ‖c z‖ ^ 2) := hParseval.summable
  have hterm_sum : Summable term :=
    ((hsum_z.comp_injective Int.ofNat_injective).mul_left β⁻¹).congr_cofinite
      (Filter.eventually_cofinite.mpr ((Set.finite_le_nat n).subset fun j hj ↦ by
        by_contra hnot
        simp only [Set.mem_ofPred_eq, not_le] at hnot
        exact hj (by simp [term, show 1 ≤ j by omega, show ¬(j ≤ n) by omega])))
  have hterm_nonneg : ∀ j : ℕ, 0 ≤ term j := fun j ↦ by
    by_cases hj : 1 ≤ j
    · simp only [term, hj, ↓reduceIte]
      exact mul_nonneg (hcoeff_pos j hj).le (sq_nonneg _)
    · simp only [term, hj, ↓reduceIte, le_rfl]
  have hint_pos : 0 < ∫ x in (0 : ℝ)..(2 * π), (δρ x) ^ 2 := by
    obtain ⟨x, hx⟩ := hne
    set m : ℤ := ⌊x / (2 * π)⌋
    set x₀ : ℝ := x - (m : ℝ) * (2 * π)
    have hx₀_mem : x₀ ∈ Icc (0 : ℝ) (2 * π) :=
      ⟨by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (x / (2 * π)))],
        by linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (x / (2 * π)))]⟩
    have hx₀_ne : δρ x₀ ≠ 0 := by
      have hper_m : δρ (x₀ + (m : ℝ) * (2 * π)) = δρ x₀ := by
        simpa [zsmul_eq_mul] using hper.int_mul m x₀
      have heq : x₀ + (m : ℝ) * (2 * π) = x := by simp only [x₀]; ring
      rw [heq] at hper_m
      rwa [← hper_m]
    exact intervalIntegral.integral_pos h2pi (hcont.pow 2).continuousOn
      (fun y _ ↦ sq_nonneg _) ⟨x₀, hx₀_mem, sq_pos_of_ne_zero hx₀_ne⟩
  have hex_mode : ∃ j₀ : ℕ, 1 ≤ j₀ ∧ 0 < ‖c (j₀ : ℤ)‖ ^ 2 := by
    by_contra hall
    push Not at hall
    have hzero : ∀ j : ℕ, (if 1 ≤ j then ‖c (j : ℤ)‖ ^ 2 else 0) = 0 := fun j ↦ by
      split_ifs with hj
      · exact le_antisymm (hall j hj) (sq_nonneg _)
      · rfl
    have hc0 : ‖c 0‖ ^ 2 = 0 := by
      simp only [c, fourierCoeffOn_ofReal_zero, hmean, mul_zero, Complex.ofReal_zero, norm_zero,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have hts := tsum_int_of_even_zero hsum_z hc0 fun z ↦ by
      simp only [c, fourierCoeffOn_ofReal_neg, Complex.norm_conj]
    simp_rw [hzero] at hts
    simp only [tsum_zero, mul_zero] at hts
    have hp := hParseval.tsum_eq
    simp only [sub_zero, smul_eq_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hp
    rw [hts] at hp
    linarith [(mul_eq_zero.mp hp.symm).resolve_left (inv_ne_zero h2pi.ne')]
  obtain ⟨j₀, hj₀, hnorm_pos⟩ := hex_mode
  have hterm_j₀ : 0 < term j₀ := by
    simp only [term, hj₀, ↓reduceIte]
    exact mul_pos (hcoeff_pos j₀ hj₀) hnorm_pos
  exact mul_pos (by positivity)
    (lt_of_lt_of_le hterm_j₀ (hterm_sum.le_tsum j₀ fun j _ ↦ hterm_nonneg j))

/-- Exact evaluation of the second variation at the uniform state on a single cosine mode
`δρ(x) = cos(s x)` (`1 ≤ s ≤ n`). -/
theorem secondVariationFreeEnergy_cos_mode (β : ℝ) (a : ℕ → ℝ) (n : ℕ) {s : ℕ}
    (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    secondVariationFreeEnergy β (cosPoly a n) uniformDensity
        (fun x ↦ Real.cos ((s : ℝ) * x)) =
      π ^ 2 * (β⁻¹ + a s / 2) := by
  have hs0 : s ≠ 0 := by omega
  have hconv : ∀ x : ℝ, periodicConv (cosPoly a n) (fun y ↦ Real.cos ((s : ℝ) * y)) x =
      π * a s * Real.cos ((s : ℝ) * x) := fun x ↦ by
    simpa [hsn] using periodicConv_cosPoly_cos_mode a n hs1 1 x
  simp only [secondVariationFreeEnergy, hconv, uniformDensity_apply, div_inv_eq_mul]
  have h1 : (fun x : ℝ ↦ Real.cos ((s : ℝ) * x) * (π * a s * Real.cos ((s : ℝ) * x))) =
      fun x ↦ (π * a s) * Real.cos ((s : ℝ) * x) ^ 2 := by ext x; ring
  rw [h1, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const,
    integral_cos_sq_nat_mul hs0]
  ring

/-- Above the critical inverse temperature (`criticalBeta a n < β`), there exists a mode
`s ∈ [1, n]` on which the second variation of the free energy at the uniform state is strictly
negative. -/
theorem exists_secondVariationFreeEnergy_neg_of_gt_criticalBeta {a : ℕ → ℝ} {n : ℕ} {β : ℝ}
    (ha_neg : ∃ k ∈ Finset.Icc 1 n, a k < 0) (hβ_gt : criticalBeta a n < β) :
    ∃ s ∈ Finset.Icc 1 n,
      secondVariationFreeEnergy β (cosPoly a n) uniformDensity
        (fun x ↦ Real.cos ((s : ℝ) * x)) < 0 := by
  have hβ_pos : 0 < β := lt_trans (criticalBeta_pos ha_neg) hβ_gt
  obtain ⟨s, hsIcc, hsneg, hEq⟩ := exists_eq_criticalBeta ha_neg
  obtain ⟨hs1, hsn⟩ := Finset.mem_Icc.mp hsIcc
  refine ⟨s, hsIcc, ?_⟩
  rw [secondVariationFreeEnergy_cos_mode β a n hs1 hsn]
  rw [hEq] at hβ_gt
  have h2 : 2 + β * a s < 0 := by linarith [(div_lt_iff_of_neg hsneg).mp hβ_gt]
  have hrew : β⁻¹ + a s / 2 = (2 + β * a s) / (2 * β) := by field_simp [hβ_pos.ne']
  rw [hrew]
  exact mul_neg_of_pos_of_neg (by positivity) (div_neg_of_neg_of_pos h2 (by positivity))

/-- Critical inverse temperature of the Kuramoto model `W(x) = -cos x`: `β_c = 2`. -/
theorem criticalBeta_kuramoto :
    criticalBeta (fun k ↦ if k = 1 then -1 else 0) 1 = 2 := by
  let a : ℕ → ℝ := fun k ↦ if k = 1 then -1 else 0
  refine le_antisymm
    (by simpa [a] using criticalBeta_le_of_neg (a := a) (n := 1) (k := 1) (by simp) (by simp [a]))
    ?_
  obtain ⟨k, hk, _, hEq⟩ := exists_eq_criticalBeta (a := a) (n := 1) ⟨1, by simp, by simp [a]⟩
  rw [hEq]
  have hk1 : k = 1 := by simp only [Finset.mem_Icc] at hk; omega
  subst hk1; simp [a]

/-- Critical inverse temperature for `W(x) = -3 cos x - cos(2x)`: `β_c = 2 / 3`. -/
theorem criticalBeta_neg3_neg1 :
    criticalBeta (fun k ↦ if k = 1 then -3 else if k = 2 then -1 else 0) 2 = 2 / 3 := by
  let a : ℕ → ℝ := fun k ↦ if k = 1 then -3 else if k = 2 then -1 else 0
  refine le_antisymm
    (by simpa [a] using criticalBeta_le_of_neg (a := a) (n := 2) (k := 1) (by simp) (by simp [a]))
    ?_
  obtain ⟨k, hk, _, hEq⟩ := exists_eq_criticalBeta (a := a) (n := 2) ⟨1, by simp, by simp [a]⟩
  rw [hEq]
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  interval_cases k <;> norm_num [a]

/-- Critical inverse temperature for `W(x) = -3 cos x - cos(2x) - cos(3x)`: `β_c = 2 / 3`. -/
theorem criticalBeta_neg3_neg1_neg1 :
    criticalBeta
        (fun k ↦ if k = 1 then -3 else if k = 2 then -1 else if k = 3 then -1 else 0) 3 =
      2 / 3 := by
  let a : ℕ → ℝ := fun k ↦ if k = 1 then -3 else if k = 2 then -1 else if k = 3 then -1 else 0
  refine le_antisymm
    (by simpa [a] using criticalBeta_le_of_neg (a := a) (n := 3) (k := 1) (by simp) (by simp [a]))
    ?_
  obtain ⟨k, hk, _, hEq⟩ := exists_eq_criticalBeta (a := a) (n := 3) ⟨1, by simp, by simp [a]⟩
  rw [hEq]
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  interval_cases k <;> norm_num [a]

/-- Critical inverse temperature for `W(x) = -cos x - cos(2x) - 3 cos(3x)`: `β_c = 2 / 3`. -/
theorem criticalBeta_neg1_neg1_neg3 :
    criticalBeta
        (fun k ↦ if k = 1 then -1 else if k = 2 then -1 else if k = 3 then -3 else 0) 3 =
      2 / 3 := by
  let a : ℕ → ℝ := fun k ↦ if k = 1 then -1 else if k = 2 then -1 else if k = 3 then -3 else 0
  refine le_antisymm
    (by simpa [a] using criticalBeta_le_of_neg (a := a) (n := 3) (k := 3) (by simp) (by simp [a]))
    ?_
  obtain ⟨k, hk, _, hEq⟩ := exists_eq_criticalBeta (a := a) (n := 3) ⟨3, by simp, by simp [a]⟩
  rw [hEq]
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  interval_cases k <;> norm_num [a]

/-- Critical inverse temperature for `W(x) = -cos x - 2 cos(2x)`: `β_c = 1`. -/
theorem criticalBeta_neg1_neg2 :
    criticalBeta (fun k ↦ if k = 1 then -1 else if k = 2 then -2 else 0) 2 = 1 := by
  let a : ℕ → ℝ := fun k ↦ if k = 1 then -1 else if k = 2 then -2 else 0
  refine le_antisymm
    (by simpa [a] using criticalBeta_le_of_neg (a := a) (n := 2) (k := 2) (by simp) (by simp [a]))
    ?_
  obtain ⟨k, hk, _, hEq⟩ := exists_eq_criticalBeta (a := a) (n := 2) ⟨2, by simp, by simp [a]⟩
  rw [hEq]
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  interval_cases k <;> norm_num [a]

/-- Critical inverse temperature for the Hodgkin–Huxley interaction potential
`W(x) = -cos x + (1/2) cos(2x)` (Section 5.2): `β_c = 2`. -/
theorem criticalBeta_hodgkinHuxley :
    criticalBeta (fun k ↦ if k = 1 then -1 else if k = 2 then (1 / 2 : ℝ) else 0) 2 = 2 := by
  let a : ℕ → ℝ := fun k ↦ if k = 1 then -1 else if k = 2 then (1 / 2 : ℝ) else 0
  refine le_antisymm
    (by simpa [a] using criticalBeta_le_of_neg (a := a) (n := 2) (k := 1) (by simp) (by simp [a]))
    ?_
  obtain ⟨k, hk, hkneg, hEq⟩ := exists_eq_criticalBeta (a := a) (n := 2) ⟨1, by simp, by simp [a]⟩
  rw [hEq]
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
  interval_cases k
  · norm_num [a]
  · norm_num [a] at hkneg

/-! ### Section 3.2: Linearisation of the McKean–Vlasov equation -/

/-- Linearization of the no-confinement (`V = 0`, `κ = 1`) McKean–Vlasov PDE around the uniform
density `ρ₀ = 1 / (2π)`: `L ρ₁ = β⁻¹ ρ₁'' + (2π)⁻¹ (W' ⋆ ρ₁)'`. -/
noncomputable def linearizedUniformOp (β : ℝ) (W ρ₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  β⁻¹ * iteratedDeriv 2 ρ₁ x + uniformDensity 0 * deriv (periodicConv (deriv W) ρ₁) x

/-- Integral formula for the `j`-th Fourier-mode growth rate of the linearized McKean–Vlasov
equation around the uniform density: `γ_j = (2π)⁻¹ j ∫_0^{2π} sin(j y) W'(y) dy - β⁻¹ j²`. -/
noncomputable def growthRateIntegral (β : ℝ) (W : ℝ → ℝ) (j : ℕ) : ℝ :=
  uniformDensity 0 * (j : ℝ) *
      (∫ y in (0 : ℝ)..(2 * π), Real.sin ((j : ℝ) * y) * deriv W y) -
    β⁻¹ * (j : ℝ) ^ 2

/-- Explicit `j`-th Fourier-mode growth rate for `W = cosPoly a n`:
`-j² (a_j / 2 + β⁻¹)` for `j ≤ n` and `-β⁻¹ j²` for `j > n`. -/
noncomputable def growthRate (β : ℝ) (a : ℕ → ℝ) (n j : ℕ) : ℝ :=
  if j ≤ n then -(j : ℝ) ^ 2 * (a j / 2 + β⁻¹) else -(β⁻¹ * (j : ℝ) ^ 2)

/-- Rigorous Gâteaux linearization: the derivative with respect to `ε` at `ε = 0` of
`mckeanVlasovOp β 1 0 W (uniformDensity + ε ρ₁) x` equals `linearizedUniformOp β W ρ₁ x`. -/
theorem deriv_mckeanVlasovOp_uniformDensity (β : ℝ) {W ρ₁ : ℝ → ℝ}
    (hW : ContDiff ℝ 2 W) (hWper : Function.Periodic W (2 * π))
    (hρ₁ : ContDiff ℝ 2 ρ₁) (x : ℝ) :
    deriv (fun ε ↦ mckeanVlasovOp β 1 0 W (fun t ↦ uniformDensity t + ε * ρ₁ t) x) 0 =
      linearizedUniformOp β W ρ₁ x := by
  have hW1 : ContDiff ℝ 1 W := hW.of_le (by norm_num)
  have hW'1 : ContDiff ℝ 1 (deriv W) := contDiff_one_deriv_of_contDiff_two hW
  have hconv_unif : ∀ t : ℝ, periodicConv (deriv W) uniformDensity t = 0 := fun t ↦ by
    simp only [periodicConv_apply, uniformDensity_apply, intervalIntegral.integral_mul_const]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 2 * π)
      (f := fun y ↦ -W (t - y)) (f' := fun y ↦ deriv W (t - y))
      (fun y _ ↦ by
        simpa [Function.comp_def] using
          ((hW1.differentiable one_ne_zero (t - y)).hasDerivAt.comp y
            ((hasDerivAt_id y).const_sub t)).fun_neg)
      (((hW1.continuous_deriv le_rfl).comp
        (continuous_const.sub continuous_id)).intervalIntegrable _ _)
    rw [hftc, hWper.sub_eq t, sub_zero, sub_self, zero_mul]
  have hconv_lin : ∀ ε t : ℝ,
      periodicConv (deriv W) (fun y ↦ uniformDensity y + ε * ρ₁ y) t =
        ε * periodicConv (deriv W) ρ₁ t := fun ε t ↦ by
    simp only [periodicConv_apply]
    have hsplit : (fun y ↦ deriv W (t - y) * (uniformDensity y + ε * ρ₁ y)) =
        fun y ↦ deriv W (t - y) * uniformDensity y + ε * (deriv W (t - y) * ρ₁ y) := by
      ext y; ring
    have hW't : Continuous (fun y ↦ deriv W (t - y)) :=
      (hW1.continuous_deriv le_rfl).comp (continuous_const.sub continuous_id)
    have hi1 : IntervalIntegrable (fun y ↦ deriv W (t - y) * uniformDensity y) volume 0 (2 * π) :=
      (hW't.mul continuous_const).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun y ↦ deriv W (t - y) * ρ₁ y) volume 0 (2 * π) :=
      (hW't.mul hρ₁.continuous).intervalIntegrable _ _
    rw [hsplit, intervalIntegral.integral_add hi1 (hi2.const_mul ε),
      intervalIntegral.integral_const_mul]
    have h0 : ∫ y in (0 : ℝ)..(2 * π), deriv W (t - y) * uniformDensity y = 0 := hconv_unif t
    rw [h0, zero_add]
  have hconv_diff : Differentiable ℝ (periodicConv (deriv W) ρ₁) :=
    (contDiff_one_periodicConv hW'1 hρ₁.continuous).differentiable one_ne_zero
  have hρ₁_diff : Differentiable ℝ ρ₁ := (hρ₁.of_le (by norm_num)).differentiable one_ne_zero
  have hρ₁'_diff : Differentiable ℝ (deriv ρ₁) :=
    (contDiff_one_deriv_of_contDiff_two hρ₁).differentiable one_ne_zero
  have hquad : (fun ε ↦ mckeanVlasovOp β 1 0 W (fun t ↦ uniformDensity t + ε * ρ₁ t) x) =
      fun ε ↦ ε * linearizedUniformOp β W ρ₁ x +
        ε ^ 2 * deriv (fun t ↦ periodicConv (deriv W) ρ₁ t * ρ₁ t) x := by
    ext ε
    simp only [mckeanVlasovOp_apply, one_mul]
    have hV0 : deriv (fun t ↦ deriv (0 : ℝ → ℝ) t * (uniformDensity t + ε * ρ₁ t)) x = 0 := by
      have : (fun t ↦ deriv (0 : ℝ → ℝ) t * (uniformDensity t + ε * ρ₁ t)) = fun _ ↦ 0 := by
        ext t; simp
      rw [this, deriv_const]
    have hd2 : iteratedDeriv 2 (fun t ↦ uniformDensity t + ε * ρ₁ t) x =
        ε * iteratedDeriv 2 ρ₁ x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
      have hd1 : deriv (fun t ↦ uniformDensity t + ε * ρ₁ t) = fun t ↦ ε * deriv ρ₁ t := by
        ext t
        exact (((hρ₁_diff t).hasDerivAt.const_mul ε).const_add (uniformDensity t)).deriv
      rw [hd1]
      exact ((hρ₁'_diff x).hasDerivAt.const_mul ε).deriv
    have hflux : deriv (fun t ↦ periodicConv (deriv W) (fun y ↦ uniformDensity y + ε * ρ₁ y) t *
          (uniformDensity t + ε * ρ₁ t)) x =
        ε * (uniformDensity 0 * deriv (periodicConv (deriv W) ρ₁) x) +
          ε ^ 2 * deriv (fun t ↦ periodicConv (deriv W) ρ₁ t * ρ₁ t) x := by
      have hfun : (fun t ↦ periodicConv (deriv W) (fun y ↦ uniformDensity y + ε * ρ₁ y) t *
            (uniformDensity t + ε * ρ₁ t)) =
          fun t ↦ (ε * uniformDensity 0) * periodicConv (deriv W) ρ₁ t +
            ε ^ 2 * (periodicConv (deriv W) ρ₁ t * ρ₁ t) := by
        ext t; rw [hconv_lin ε t]; simp only [uniformDensity_apply]; ring
      rw [hfun]
      have hd := ((hconv_diff x).hasDerivAt.const_mul (ε * uniformDensity 0)).fun_add
        (((hconv_diff x).fun_mul (hρ₁_diff x)).hasDerivAt.const_mul (ε ^ 2))
      rw [hd.deriv]; ring
    rw [hV0, add_zero, hd2, hflux, linearizedUniformOp]; ring
  rw [hquad]
  have hd : HasDerivAt (fun ε : ℝ ↦ ε * linearizedUniformOp β W ρ₁ x +
      ε ^ 2 * deriv (fun t ↦ periodicConv (deriv W) ρ₁ t * ρ₁ t) x)
      (linearizedUniformOp β W ρ₁ x) 0 := by
    have h1 := (hasDerivAt_id' (0 : ℝ)).mul_const (linearizedUniformOp β W ρ₁ x)
    have h2 := (hasDerivAt_pow 2 (0 : ℝ)).mul_const
      (deriv (fun t ↦ periodicConv (deriv W) ρ₁ t * ρ₁ t) x)
    convert h1.fun_add h2 using 1
    ring
  exact hd.deriv

/-- Evaluation of the integral growth-rate formula `growthRateIntegral` for `W = cosPoly a n`
and `j ≥ 1`. -/
theorem growthRateIntegral_cosPoly (β : ℝ) (a : ℕ → ℝ) (n : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    growthRateIntegral β (cosPoly a n) j = growthRate β a n j := by
  simp only [growthRateIntegral, growthRate, uniformDensity_apply]
  have hfun : (fun y : ℝ ↦ Real.sin ((j : ℝ) * y) * deriv (cosPoly a n) y) =
      fun y ↦ -(∑ k ∈ Finset.Icc 1 n,
        ((k : ℝ) * a k) * (Real.sin ((j : ℝ) * y) * Real.sin ((k : ℝ) * y))) := by
    ext y; rw [deriv_cosPoly, mul_neg, Finset.mul_sum]
    congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfun, intervalIntegral.integral_neg, intervalIntegral_finset_sum_real]
  · have hterm : ∀ k ∈ Finset.Icc 1 n,
        (∫ y in (0 : ℝ)..(2 * π),
          ((k : ℝ) * a k) * (Real.sin ((j : ℝ) * y) * Real.sin ((k : ℝ) * y))) =
        if k = j then (j : ℝ) * a j * π else 0 := fun k _ ↦ by
      rw [intervalIntegral.integral_const_mul, integral_sin_mul_sin]
      by_cases hkj : k = j
      · subst hkj; simp [show k ≠ 0 by omega]
      · simp [hkj, Ne.symm hkj]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    simp only [Finset.mem_Icc, hj, true_and]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    split_ifs <;> field_simp [hpi] <;> ring
  · intro k _; exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Action of the linearized McKean–Vlasov operator at the uniform state on cosine modes
`ρ₁(x) = cos(j x)` (`j ≥ 1`). -/
theorem linearizedUniformOp_cos_mode (β : ℝ) (a : ℕ → ℝ) (n : ℕ) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    linearizedUniformOp β (cosPoly a n) (fun t ↦ Real.cos ((j : ℝ) * t)) x =
      growthRate β a n j * Real.cos ((j : ℝ) * x) := by
  have hW1 : ContDiff ℝ 1 (cosPoly a n) := (contDiff_cosPoly a n).of_le (by simp)
  have hconv : periodicConv (cosPoly a n) (fun t ↦ Real.cos ((j : ℝ) * t)) =
      fun t ↦ if j ≤ n then (π * a j) * Real.cos ((j : ℝ) * t) else 0 := by
    ext t; simpa using periodicConv_cosPoly_cos_mode a n hj 1 t
  have hd_conv : deriv (periodicConv (deriv (cosPoly a n)) (fun t ↦ Real.cos ((j : ℝ) * t))) x =
      if j ≤ n then -((j : ℝ) ^ 2 * (π * a j) * Real.cos ((j : ℝ) * x)) else 0 := by
    rw [← deriv_periodicConv hW1 (by fun_prop), hconv]
    split_ifs with hjn
    · have h := iteratedDeriv_two_cos_mode (π * a j) j x
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h
      rw [h]; ring
    · simp
  have hd2 : iteratedDeriv 2 (fun t ↦ Real.cos ((j : ℝ) * t)) x =
      -((j : ℝ) ^ 2) * Real.cos ((j : ℝ) * x) := by
    simpa using iteratedDeriv_two_cos_mode 1 j x
  simp only [linearizedUniformOp, growthRate, uniformDensity_apply, hd2, hd_conv]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  split_ifs <;> field_simp [hpi] <;> ring

/-- Action of the linearized McKean–Vlasov operator at the uniform state on sine modes
`ρ₁(x) = sin(j x)` (`j ≥ 1`). -/
theorem linearizedUniformOp_sin_mode (β : ℝ) (a : ℕ → ℝ) (n : ℕ) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    linearizedUniformOp β (cosPoly a n) (fun t ↦ Real.sin ((j : ℝ) * t)) x =
      growthRate β a n j * Real.sin ((j : ℝ) * x) := by
  have hW1 : ContDiff ℝ 1 (cosPoly a n) := (contDiff_cosPoly a n).of_le (by simp)
  have hconv : periodicConv (cosPoly a n) (fun t ↦ Real.sin ((j : ℝ) * t)) =
      fun t ↦ if j ≤ n then (π * a j) * Real.sin ((j : ℝ) * t) else 0 := by
    ext t; simpa using periodicConv_cosPoly_sin_mode a n hj 1 t
  have hd_conv : deriv (periodicConv (deriv (cosPoly a n)) (fun t ↦ Real.sin ((j : ℝ) * t))) x =
      if j ≤ n then -((j : ℝ) ^ 2 * (π * a j) * Real.sin ((j : ℝ) * x)) else 0 := by
    rw [← deriv_periodicConv hW1 (by fun_prop), hconv]
    split_ifs with hjn
    · have h := iteratedDeriv_two_sin_mode (π * a j) j x
      rw [iteratedDeriv_succ, iteratedDeriv_one] at h
      rw [h]; ring
    · simp
  have hd2 : iteratedDeriv 2 (fun t ↦ Real.sin ((j : ℝ) * t)) x =
      -((j : ℝ) ^ 2) * Real.sin ((j : ℝ) * x) := by
    simpa using iteratedDeriv_two_sin_mode 1 j x
  simp only [linearizedUniformOp, growthRate, uniformDensity_apply, hd2, hd_conv]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  split_ifs <;> field_simp [hpi] <;> ring

/-- Direct proportionality between the PDE linearization growth rate `γ_j` and the
second-variation eigenvalue `λ_j`: `γ_j = -(π β)⁻¹ λ_j`. -/
theorem growthRate_eq_neg_inv_mul_secondVarEigenvalue {β : ℝ} (hβ : β ≠ 0)
    (a : ℕ → ℝ) (n j : ℕ) :
    growthRate β a n j = -(π * β)⁻¹ * secondVarEigenvalue β a n j := by
  simp only [growthRate, secondVarEigenvalue]
  have hpi : π ≠ 0 := Real.pi_ne_zero
  split_ifs
  · field_simp [hβ, hpi]; ring
  · field_simp [hβ, hpi]

/-- All Fourier-mode growth rates `γ_j` (`j ≥ 1`) are strictly negative if and only if
`β < criticalBeta a n`. -/
theorem growthRate_neg_iff_lt_criticalBeta {a : ℕ → ℝ} {n : ℕ} {β : ℝ}
    (ha_neg : ∃ k ∈ Finset.Icc 1 n, a k < 0) (hβ : 0 < β) :
    (∀ j, 1 ≤ j → growthRate β a n j < 0) ↔ β < criticalBeta a n := by
  rw [← secondVarEigenvalue_pos_iff_lt_criticalBeta ha_neg hβ]
  have hfac : 0 < (π * β)⁻¹ := by positivity
  refine forall₂_congr fun j _ ↦ ?_
  rw [growthRate_eq_neg_inv_mul_secondVarEigenvalue hβ.ne']
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- There exists an exponentially growing Fourier mode (`γ_j > 0`, `j ≥ 1`) if and only if
`criticalBeta a n < β`. -/
theorem exists_growthRate_pos_iff_gt_criticalBeta {a : ℕ → ℝ} {n : ℕ} {β : ℝ}
    (ha_neg : ∃ k ∈ Finset.Icc 1 n, a k < 0) (hβ : 0 < β) :
    (∃ j, 1 ≤ j ∧ 0 < growthRate β a n j) ↔ criticalBeta a n < β := by
  rw [← exists_secondVarEigenvalue_neg_iff_gt_criticalBeta ha_neg hβ]
  have hfac : 0 < (π * β)⁻¹ := by positivity
  refine exists_congr fun j ↦ and_congr_right fun _ ↦ ?_
  rw [growthRate_eq_neg_inv_mul_secondVarEigenvalue hβ.ne']
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith⟩

/-- Counterexample to the missing factor of `j` in the `j ≤ n` growth-rate display of Section 3.2
of `arXiv:2406.04884v3`: for `j = 2`, `n = 2`, `a 2 = -1`, `β = 1`, the exact integral gives
`growthRateIntegral 1 (cosPoly a 2) 2 = -2`, whereas `-j a_j / 2 - β⁻¹ j` evaluates to `-1`. -/
theorem growthRate_line690_counterexample :
    let a : ℕ → ℝ := fun k ↦ if k = 2 then -1 else 0
    growthRateIntegral 1 (cosPoly a 2) 2 = -2 ∧
      -(2 : ℝ) * a 2 / 2 - (1 : ℝ)⁻¹ * 2 = -1 ∧
      growthRateIntegral 1 (cosPoly a 2) 2 ≠ -(2 : ℝ) * a 2 / 2 - (1 : ℝ)⁻¹ * 2 := by
  intro a
  have hval : growthRateIntegral 1 (cosPoly a 2) 2 = -2 := by
    rw [growthRateIntegral_cosPoly 1 a 2 (by omega)]
    simp [growthRate, a]; norm_num
  have hpaper : -(2 : ℝ) * a 2 / 2 - (1 : ℝ)⁻¹ * 2 = -1 := by
    simp [a]; norm_num
  refine ⟨hval, hpaper, ?_⟩
  rw [hval, hpaper]; norm_num

end Papers.arxiv_2406_04884
